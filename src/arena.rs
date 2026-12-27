use crate::trees::*;
use vstd::bits::nat_count_ones;
use vstd::prelude::*;
use vstd::std_specs::bits::*;
verus! {

global size_of usize == 8;

// ---------------------------------------------------------------------------
// The same trees as SumN and ChoiceN, but in one Vec of 8-byte words. A node is a header
// followed by a word for each child, in order of cell or letter. New nodes go at `tip`, and
// going back to an earlier tip frees everything added since. What's past it is junk.
#[derive(Clone, Copy)]
pub struct W { pub x: u32, pub y: u32 }
// A sum's header has its bound in x. y has its points in the top half, and a bit for each cell
// that it has a child for in the bottom half.
// A choice's header has its bound in x, and a bit in y for each letter that it has a child for.
// A child has its index in x, and its cell or letter in y.

// No bound can be more than this. A node's points have to fit in 16 bits.
pub const LIMIT: u32 = u32::MAX;
// The nodes with no children and at most this many points are shared. Node i has i points.
pub const LEAVES: u32 = 128;

// The ghost maps say what tree each node stands for.
pub struct Arena { pub v: Vec<W>, pub tip: usize, pub sums: Ghost<Map<nat, Sum>>, pub choices: Ghost<Map<nat, Choice>>, pub cells: Ghost<nat> }

// ---------------------------------------------------------------------------
// Bitmasks.
pub open spec fn bit(m: u32, i: nat) -> bool { i < 32 && (m >> (i as u32)) & 1 == 1 }
pub open spec fn ones(m: u32) -> nat { nat_count_ones(m as nat) }
// The mask has a bit for each child.
pub open spec fn has<T>(m: u32, kids: Seq<Option<T>>) -> bool { forall|c: nat| #[trigger] bit(m, c) == (c < kids.len() && kids[c as int] is Some) }
// rest is what's left of m from bit f on.
pub open spec fn left(m: u32, rest: u32, f: nat) -> bool { forall|i: nat| #[trigger] bit(rest, i) == (i >= f && bit(m, i)) }
proof fn ones_drop(m: u32)
    requires m != 0
    ensures ones(m) == 1 + ones(m & sub(m, 1)), (m & sub(m, 1)) < m
    decreases m
{
    let r = m & sub(m, 1);
    assert(r < m) by (bit_vector) requires m != 0, r == m & sub(m, 1);
    reveal_with_fuel(nat_count_ones, 2);
    if m % 2 == 1 {
        assert(r % 2 == 0 && r / 2 == m / 2) by (bit_vector) requires m % 2 == 1, r == m & sub(m, 1);
    } else {
        let h = m / 2;
        assert(h != 0 && r % 2 == 0 && r / 2 == h & sub(h, 1)) by (bit_vector) requires m != 0, m % 2 == 0, h == m / 2, r == m & sub(m, 1);
        ones_drop(h);
    }
}
pub proof fn no_bits()
    ensures ones(0) == 0, forall|i: nat| !#[trigger] bit(0, i)
{ assert forall|i: nat| !#[trigger] bit(0, i) by { if i < 32 { let k = i as u32; assert((0u32 >> k) & 1 == 0) by (bit_vector); } } }
pub proof fn all_left(m: u32) ensures left(m, m, 0) {}
// The lowest bit that's left, and what's left after it.
pub proof fn next_bit(m: u32, rest: u32, f: nat) -> (t: nat)
    requires left(m, rest, f), rest != 0
    ensures t == u32_trailing_zeros(rest), f <= t < 32, bit(m, t), forall|i: nat| f <= i < t ==> !#[trigger] bit(m, i), left(m, rest & (rest - 1) as u32, t + 1),
        rest & !((rest - 1) as u32) == 1u32 << (t as u32), ones(rest) == 1 + ones(rest & (rest - 1) as u32), (rest & (rest - 1) as u32) < rest,
{
    axiom_u32_trailing_zeros(rest);
    let t = u32_trailing_zeros(rest);
    let r = rest & sub(rest, 1);
    ones_drop(rest);
    assert(bit(rest, t as nat));
    assert forall|i: nat| f <= i < t implies !#[trigger] bit(m, i) by { let k = i as u32; assert((rest >> k) & 1u32 == 0u32); assert(!bit(rest, i)); }
    assert(rest & !sub(rest, 1) == 1u32 << t) by (bit_vector) requires t < 32, (rest >> t) & 1 == 1, rest << sub(32, t) == 0;
    assert forall|i: nat| #[trigger] bit(r, i) == (i >= t + 1 && bit(m, i)) by {
        if i < 32 {
            let k = i as u32;
            assert((r >> k) & 1 == (if k == t { 0 } else { (rest >> k) & 1 })) by (bit_vector) requires k < 32, t < 32, (rest >> t) & 1 == 1, rest << sub(32, t) == 0, r == rest & sub(rest, 1);
            if i < t { assert((rest >> k) & 1u32 == 0u32); }
            assert(bit(rest, i) == (i >= f && bit(m, i)));
        }
    }
    t as nat
}
proof fn bit_test(m: u32, t: nat)
    requires t < 32
    ensures (m & (1u32 << (t as u32)) != 0) == bit(m, t)
{ let k = t as u32; assert((m & (1u32 << k) != 0) == ((m >> k) & 1 == 1)) by (bit_vector) requires k < 32; }
proof fn bit_or(a: u32, b: u32)
    ensures forall|i: nat| #[trigger] bit(a | b, i) == (bit(a, i) || bit(b, i))
{ assert forall|i: nat| #[trigger] bit(a | b, i) == (bit(a, i) || bit(b, i)) by { if i < 32 { let k = i as u32; assert(((a | b) >> k) & 1 == 1 <==> ((a >> k) & 1 == 1 || (b >> k) & 1 == 1)) by (bit_vector); } } }
proof fn neither(a: u32, b: u32, f: nat, t: nat)
    requires forall|i: nat| f <= i < t ==> !#[trigger] bit(a | b, i), bit(a | b, t)
    ensures bit(a, t) || bit(b, t), forall|i: nat| f <= i < t ==> !#[trigger] bit(a, i), forall|i: nat| f <= i < t ==> !#[trigger] bit(b, i)
{
    bit_or(a, b);
    assert forall|i: nat| f <= i < t implies !#[trigger] bit(a, i) by { assert(!bit(a | b, i)); }
    assert forall|i: nat| f <= i < t implies !#[trigger] bit(b, i) by { assert(!bit(a | b, i)); }
}
// Turning on a bit above all the others.
pub proof fn bit_on(m: u32, next: u32, c: u32)
    requires next <= c < 32, (m as u64) < (1u64 << (next as u64))
    ensures ones(m | (1u32 << c)) == ones(m) + 1, ((m | (1u32 << c)) as u64) < (1u64 << ((c + 1) as u64)), forall|i: nat| #[trigger] bit(m | (1u32 << c), i) == (bit(m, i) || i == c)
{
    let b = 1u32 << c;
    assert(m < b) by (bit_vector) requires (m as u64) < (1u64 << (next as u64)), next <= c, c < 32, b == 1u32 << c;
    ones_on(m, c);
    assert(((m | b) as u64) < (1u64 << (add(c, 1) as u64))) by (bit_vector) requires m < b, b == 1u32 << c, c < 32;
    bit_set(m, c);
}
pub proof fn bit_set(m: u32, c: u32)
    requires c < 32
    ensures forall|i: nat| #[trigger] bit(m | (1u32 << c), i) == (bit(m, i) || i == c)
{
    let b = 1u32 << c;
    assert forall|i: nat| #[trigger] bit(m | b, i) == (bit(m, i) || i == c) by {
        if i < 32 { let k = i as u32; assert((((m | b) >> k) & 1 == 1) == ((m >> k) & 1 == 1 || k == c)) by (bit_vector) requires b == 1u32 << c, k < 32, c < 32; }
    }
}
proof fn ones_on(m: u32, c: u32)
    requires c < 32, m < (1u32 << c)
    ensures ones(m | (1u32 << c)) == ones(m) + 1
    decreases m
{
    let b = 1u32 << c;
    no_bits();
    assert(m | b != 0) by (bit_vector) requires b == 1u32 << c, c < 32;
    ones_drop(m | b);
    if m == 0 {
        assert((m | b) & sub(m | b, 1) == 0) by (bit_vector) requires m == 0, b == 1u32 << c, c < 32;
    } else {
        ones_drop(m);
        let r = m & sub(m, 1);
        assert((m | b) & sub(m | b, 1) == r | b) by (bit_vector) requires m != 0, m < b, b == 1u32 << c, c < 32, r == m & sub(m, 1);
        ones_on(r, c);
    }
}
// Leaving out bit c as we go.
proof fn skip_bit(rest: u32, t: nat, c: u32)
    requires t < 32, c < 32, rest != 0, rest & !((rest - 1) as u32) == 1u32 << (t as u32)
    ensures ones(rest & !(1u32 << c)) == ones((rest & (rest - 1) as u32) & !(1u32 << c)) + (if t == c { 0nat } else { 1 })
{
    let (k, b, r) = (t as u32, 1u32 << c, rest & sub(rest, 1));
    let q = rest & !b;
    if t == c {
        assert(q == r & !b) by (bit_vector) requires rest != 0, rest & !sub(rest, 1) == 1u32 << k, k == c, b == 1u32 << c, r == rest & sub(rest, 1), q == rest & !b;
    } else {
        assert(q != 0 && q & sub(q, 1) == r & !b) by (bit_vector) requires rest != 0, rest & !sub(rest, 1) == 1u32 << k, k != c, k < 32, c < 32, b == 1u32 << c, r == rest & sub(rest, 1), q == rest & !b;
        ones_drop(q);
    }
}
proof fn bit_off(m: u32, c: u32)
    requires c < 32
    ensures forall|i: nat| #[trigger] bit(m & !(1u32 << c), i) == (bit(m, i) && i != c)
{
    assert forall|i: nat| #[trigger] bit(m & !(1u32 << c), i) == (bit(m, i) && i != c) by {
        if i < 32 { let k = i as u32; assert((((m & !(1u32 << c)) >> k) & 1 == 1) == ((m >> k) & 1 == 1 && k != c)) by (bit_vector) requires k < 32, c < 32; }
    }
}
proof fn header(p: u32, m: u32)
    requires p <= 0xffff, m <= 0xffff
    ensures ((p << 16) | m) >> 16 == p, ((p << 16) | m) & 0xffff == m
{ assert(((p << 16) | m) >> 16 == p && ((p << 16) | m) & 0xffff == m) by (bit_vector) requires p <= 0xffff, m <= 0xffff; }
proof fn half(y: u32)
    ensures y & 0xffff <= 0xffff, y >> 16 <= 0xffff
{ assert(y & 0xffff <= 0xffff && y >> 16 <= 0xffff) by (bit_vector); }

// ---------------------------------------------------------------------------
// ws lists the children in kids[0..f], in order.
pub open spec fn lists_to<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, f: nat) -> bool {
    &&& forall|j: int, k: int| 0 <= j < k < ws.len() ==> (#[trigger] ws[j]).y < (#[trigger] ws[k]).y
    &&& forall|k: int| 0 <= k < ws.len() ==> (#[trigger] ws[k]).y < f && m.contains_key(ws[k].x as nat) && kids[ws[k].y as int] == Some(m[ws[k].x as nat])
    &&& forall|c: int| 0 <= c < f && (#[trigger] kids[c]) is Some ==> exists|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == c
}
pub open spec fn lists<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>) -> bool { lists_to(ws, m, kids, kids.len()) }
// The children of the node at i, if it has n of them.
pub open spec fn kw(v: Seq<W>, i: nat, n: nat) -> Seq<W> { v.subrange(i as int + 1, i as int + 1 + n as int) }

pub open spec fn cells_in(w: W) -> u32 { w.y & 0xffff }
pub open spec fn sum_rel(v: Seq<W>, tip: nat, cs: Map<nat, Choice>, cells: nat, i: nat, s: Sum) -> bool {
    let m = cells_in(v[i as int]);
    i + 1 + ones(m) <= tip && has(m, s.kids) && v[i as int].x == bound(s) && bound(s) <= LIMIT && v[i as int].y >> 16 == s.points && wf(s, cells) && lists(kw(v, i, ones(m)), cs, s.kids)
}
pub open spec fn choice_rel(v: Seq<W>, tip: nat, ss: Map<nat, Sum>, cells: nat, i: nat, c: Choice) -> bool {
    let m = v[i as int].y;
    i + 1 + ones(m) <= tip && has(m, c.kids) && v[i as int].x == cbound(c) && cbound(c) <= LIMIT && c.kids.len() == 32 && cwf(c, cells) && lists(kw(v, i, ones(m)), ss, c.kids)
}
pub open spec fn leaf(points: nat, cells: nat) -> Sum { Sum { points, kids: Seq::new(cells, |i: int| None) } }
#[verifier::opaque]
pub open spec fn arena_ok(v: Seq<W>, tip: nat, ss: Map<nat, Sum>, cs: Map<nat, Choice>, cells: nat) -> bool {
    &&& cells <= 16 && tip <= v.len()
    &&& forall|i: nat| #[trigger] ss.contains_key(i) ==> sum_rel(v, tip, cs, cells, i, ss[i])
    &&& forall|i: nat| #[trigger] cs.contains_key(i) ==> choice_rel(v, tip, ss, cells, i, cs[i])
    &&& forall|p: nat| p <= LEAVES ==> #[trigger] ss.contains_key(p) && ss[p] == leaf(p, cells)
}
// No node uses the words from lo to hi.
#[verifier::opaque]
pub open spec fn unused(v: Seq<W>, ss: Map<nat, Sum>, cs: Map<nat, Choice>, lo: nat, hi: nat) -> bool {
    &&& forall|i: nat| #[trigger] ss.contains_key(i) ==> i + 1 + ones(cells_in(v[i as int])) <= lo || i >= hi
    &&& forall|i: nat| #[trigger] cs.contains_key(i) ==> i + 1 + ones(v[i as int].y) <= lo || i >= hi
}
pub open spec fn extends_map<T>(a: Map<nat, T>, b: Map<nat, T>) -> bool { forall|i: nat| #[trigger] a.contains_key(i) ==> b.contains_key(i) && b[i] == a[i] }
// Everything in a is still in b, and what's been added is past a's tip.
pub open spec fn added_past<T>(a: Map<nat, T>, b: Map<nat, T>, tip: nat) -> bool { forall|i: nat| #[trigger] b.contains_key(i) ==> a.contains_key(i) || i >= tip }
pub open spec fn grows(a: Arena, b: Arena) -> bool {
    a.cells == b.cells && a.tip <= b.tip && a.tip <= a.v@.len() <= b.v@.len() && (forall|i: int| 0 <= i < a.tip ==> #[trigger] b.v@[i] == a.v@[i]) && extends_map(a.sums@, b.sums@) && extends_map(a.choices@, b.choices@)
        && added_past(a.sums@, b.sums@, a.tip as nat) && added_past(a.choices@, b.choices@, a.tip as nat)
}
impl Arena {
    pub open spec fn ok(self) -> bool { self.tip <= self.v@.len() && arena_ok(self.v@, self.tip as nat, self.sums@, self.choices@, self.cells@) }
    pub open spec fn has_sum(self, i: u32) -> bool { self.sums@.contains_key(i as nat) }
    pub open spec fn has_choice(self, i: u32) -> bool { self.choices@.contains_key(i as nat) }
    pub open spec fn sum(self, i: u32) -> Sum { self.sums@[i as nat] }
    pub open spec fn choice(self, i: u32) -> Choice { self.choices@[i as nat] }
    pub open spec fn unused(self, lo: nat, hi: nat) -> bool { hi <= self.tip && unused(self.v@, self.sums@, self.choices@, lo, hi) }
    // The same but for the junk.
    pub open spec fn same(self, o: Arena) -> bool { self.tip == o.tip && o.v@.len() <= self.v@.len() && (forall|i: int| 0 <= i < o.tip ==> #[trigger] self.v@[i] == o.v@[i]) && self.sums@ == o.sums@ && self.choices@ == o.choices@ && self.cells@ == o.cells@ }
}

// ---------------------------------------------------------------------------
// Lists of children.
pub proof fn lists_grow<T>(ws: Seq<W>, m: Map<nat, T>, m2: Map<nat, T>, kids: Seq<Option<T>>, f: nat)
    requires lists_to(ws, m, kids, f), extends_map(m, m2)
    ensures lists_to(ws, m2, kids, f)
{}
// Everything before place j is below f, and the rest isn't.
pub open spec fn split(ws: Seq<W>, j: int, f: nat) -> bool { 0 <= j <= ws.len() && (forall|k: int| 0 <= k < j ==> (#[trigger] ws[k]).y < f) && forall|k: int| j <= k < ws.len() ==> (#[trigger] ws[k]).y >= f }
pub proof fn split_next(ws: Seq<W>, j: int, f: nat, t: nat)
    requires split(ws, j, f), f <= t, forall|j: int, k: int| 0 <= j < k < ws.len() ==> (#[trigger] ws[j]).y < (#[trigger] ws[k]).y, j < ws.len() ==> t <= ws[j].y
    ensures j < ws.len() && ws[j].y == t ==> split(ws, j + 1, t + 1), !(j < ws.len() && ws[j].y == t) ==> split(ws, j, t + 1)
{
    if j < ws.len() { assert forall|k: int| j < k < ws.len() implies (#[trigger] ws[k]).y > ws[j].y by {} }
}
pub proof fn lists_push<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, f: nat, w: W)
    requires lists_to(ws, m, kids, f), f <= w.y < kids.len(), forall|c: int| f <= c < w.y ==> #[trigger] kids[c] is None, m.contains_key(w.x as nat), kids[w.y as int] == Some(m[w.x as nat])
    ensures lists_to(ws.push(w), m, kids, (w.y + 1) as nat)
{
    let q = ws.push(w);
    assert forall|c: int| 0 <= c < w.y + 1 && (#[trigger] kids[c]) is Some implies exists|k: int| 0 <= k < q.len() && (#[trigger] q[k]).y == c by {
        if c == w.y { assert(q[ws.len() as int].y == c); } else { let k = choose|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == c; assert(q[k].y == c); }
    }
}
pub proof fn lists_end<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, f: nat)
    requires lists_to(ws, m, kids, f), f <= kids.len(), forall|c: int| f <= c < kids.len() ==> #[trigger] kids[c] is None
    ensures lists(ws, m, kids)
{}
// Whether there's a child at t, when there are none from f to t.
pub proof fn here<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, j: int, f: nat, t: nat)
    requires lists(ws, m, kids), has(mask, kids), split(ws, j, f), f <= t < 32, forall|i: nat| f <= i < t ==> !#[trigger] bit(mask, i)
    ensures forall|c: int| f <= c < t && c < kids.len() ==> #[trigger] kids[c] is None,
        bit(mask, t) ==> t < kids.len() && j < ws.len() && ws[j].y == t && m.contains_key(ws[j].x as nat) && kids[t as int] == Some(m[ws[j].x as nat]) && split(ws, j + 1, t + 1),
        !bit(mask, t) ==> split(ws, j, t + 1) && (t < kids.len() ==> kids[t as int] is None),
{
    assert forall|c: int| f <= c < t && c < kids.len() implies #[trigger] kids[c] is None by { assert(!bit(mask, c as nat)); }
    if j < ws.len() {
        let y = ws[j].y as nat;
        assert(kids[y as int] is Some);
        assert(bit(mask, y) == (y < kids.len() && kids[y as int] is Some));
        assert(y >= t);
    }
    if bit(mask, t) {
        let k = choose|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == t;
        assert(k >= j);
        if k > j { assert(ws[j].y < ws[k].y); }
    }
    split_next(ws, j, f, t);
    if j < ws.len() { assert forall|k: int| j < k < ws.len() implies (#[trigger] ws[k]).y > ws[j].y by {} }
}
// What a node's words say about it.
pub proof fn sum_facts(ar: Arena, i: u32)
    requires ar.ok(), ar.has_sum(i)
    ensures ({
        let s = ar.sum(i);
        let m = cells_in(ar.v@[i as int]);
        sum_rel(ar.v@, ar.tip as nat, ar.choices@, ar.cells@, i as nat, s) && i < ar.tip <= ar.v@.len() && s.kids.len() == ar.cells@ && s.points <= bound(s) && kw(ar.v@, i as nat, ones(m)).len() == ones(m) && ar.cells@ <= 16
    })
{ reveal(arena_ok); }
pub proof fn choice_facts(ar: Arena, i: u32)
    requires ar.ok(), ar.has_choice(i)
    ensures choice_rel(ar.v@, ar.tip as nat, ar.sums@, ar.cells@, i as nat, ar.choice(i)), i < ar.tip <= ar.v@.len(), kw(ar.v@, i as nat, ones(ar.v@[i as int].y)).len() == ones(ar.v@[i as int].y)
{ reveal(arena_ok); }

// ---------------------------------------------------------------------------
// Adding nodes. First make room for one, then fill it in. Other nodes can be added in between.

// Nodes don't notice changes to words that they don't use.
proof fn rels_keep(v: Seq<W>, tip: nat, v2: Seq<W>, tip2: nat, ss: Map<nat, Sum>, ss2: Map<nat, Sum>, cs: Map<nat, Choice>, cs2: Map<nat, Choice>, cells: nat, lo: nat, hi: nat)
    requires arena_ok(v, tip, ss, cs, cells), unused(v, ss, cs, lo, hi), tip <= tip2, v.len() <= v2.len(), forall|i: int| 0 <= i < tip && !(lo <= i < hi) ==> #[trigger] v2[i] == v[i], extends_map(ss, ss2), extends_map(cs, cs2)
    ensures forall|i: nat| #[trigger] ss.contains_key(i) ==> sum_rel(v2, tip2, cs2, cells, i, ss[i]) && v2[i as int] == v[i as int], forall|i: nat| #[trigger] cs.contains_key(i) ==> choice_rel(v2, tip2, ss2, cells, i, cs[i]) && v2[i as int] == v[i as int]
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to);
    reveal(arena_ok); reveal(unused);
    assert forall|i: nat| #[trigger] ss.contains_key(i) implies sum_rel(v2, tip2, cs2, cells, i, ss[i]) && v2[i as int] == v[i as int] by {
        assert(sum_rel(v, tip, cs, cells, i, ss[i]));
        let n = ones(cells_in(v[i as int]));
        assert(kw(v, i, n) =~= kw(v2, i, n));
        lists_grow(kw(v, i, n), cs, cs2, ss[i].kids, ss[i].kids.len());
    }
    assert forall|i: nat| #[trigger] cs.contains_key(i) implies choice_rel(v2, tip2, ss2, cells, i, cs[i]) && v2[i as int] == v[i as int] by {
        assert(choice_rel(v, tip, ss, cells, i, cs[i]));
        let n = ones(v[i as int].y);
        assert(kw(v, i, n) =~= kw(v2, i, n));
        lists_grow(kw(v, i, n), ss, ss2, cs[i].kids, cs[i].kids.len());
    }
}
// Adding nodes past the tip doesn't use what was unused below it.
proof fn still_unused(a: Arena, b: Arena, lo: nat, hi: nat)
    requires a.ok(), a.unused(lo, hi), grows(a, b)
    ensures b.unused(lo, hi)
{
    reveal(arena_ok); reveal(unused);
    assert forall|i: nat| #[trigger] b.sums@.contains_key(i) implies i + 1 + ones(cells_in(b.v@[i as int])) <= lo || i >= hi by { if a.sums@.contains_key(i) { assert(sum_rel(a.v@, a.tip as nat, a.choices@, a.cells@, i, a.sums@[i])); } }
    assert forall|i: nat| #[trigger] b.choices@.contains_key(i) implies i + 1 + ones(b.v@[i as int].y) <= lo || i >= hi by { if a.choices@.contains_key(i) { assert(choice_rel(a.v@, a.tip as nat, a.sums@, a.cells@, i, a.choices@[i])); } }
}
proof fn past_tip(ar: Arena, hi: nat)
    requires ar.ok()
    ensures unused(ar.v@, ar.sums@, ar.choices@, ar.tip as nat, hi)
{
    reveal(arena_ok); reveal(unused);
    let tip = ar.tip as nat;
    assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies i + 1 + ones(cells_in(ar.v@[i as int])) <= tip by { assert(sum_rel(ar.v@, tip, ar.choices@, ar.cells@, i, ar.sums@[i])); }
    assert forall|i: nat| #[trigger] ar.choices@.contains_key(i) implies i + 1 + ones(ar.v@[i as int].y) <= tip by { assert(choice_rel(ar.v@, tip, ar.sums@, ar.cells@, i, ar.choices@[i])); }
}
// Make the array longer, a lot at a time.
#[cold]
#[inline(never)]
fn lengthen(v: &mut Vec<W>, need: usize) -> (ok: bool)
    ensures ok ==> final(v)@.len() >= need && final(v)@.len() >= old(v)@.len() && forall|i: int| 0 <= i < old(v)@.len() ==> #[trigger] final(v)@[i] == old(v)@[i]
{
    let n = v.len();
    let more = if n < 1024 { 1024 } else if n < 0x80_0000 { n } else { 0x80_0000 };
    if n > u32::MAX as usize || need > n + more { return false; }
    v.resize(n + more, W { x: 0, y: 0 });
    true
}
// Room for a node with n children.
#[inline(always)]
fn reserve(ar: &mut Arena, n: u32) -> (r: Option<usize>)
    requires old(ar).ok(), n <= 32
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && r->0 == old(ar).tip && r->0 <= u32::MAX && final(ar).tip == r->0 + 1 + n && final(ar).unused(r->0 as nat, final(ar).tip as nat) && final(ar).sums == old(ar).sums && final(ar).choices == old(ar).choices
{
    let ghost ar0 = *ar;
    let at = ar.tip;
    if at > u32::MAX as usize { return None; }
    let end = at + 1 + n as usize;
    if end > ar.v.len() && !lengthen(&mut ar.v, end) { return None; }
    ar.tip = end;
    proof {
        past_tip(ar0, end as nat);
        rels_keep(ar0.v@, at as nat, ar.v@, end as nat, ar0.sums@, ar0.sums@, ar0.choices@, ar0.choices@, ar0.cells@, at as nat, end as nat);
        reveal(arena_ok); reveal(unused);
    }
    Some(at)
}
// Fill in one word of the room from lo to hi.
#[inline(always)]
fn fill(ar: &mut Arena, o: usize, w: W, Ghost(lo): Ghost<nat>, Ghost(hi): Ghost<nat>)
    requires old(ar).ok(), old(ar).unused(lo, hi), lo <= o < hi
    ensures final(ar).ok(), final(ar).unused(lo, hi), final(ar).v@ == old(ar).v@.update(o as int, w), final(ar).tip == old(ar).tip, final(ar).sums == old(ar).sums, final(ar).choices == old(ar).choices, final(ar).cells == old(ar).cells
{
    let ghost ar0 = *ar;
    proof { reveal(arena_ok); }
    ar.v[o] = w;
    proof {
        rels_keep(ar0.v@, ar0.tip as nat, ar.v@, ar0.tip as nat, ar0.sums@, ar0.sums@, ar0.choices@, ar0.choices@, ar0.cells@, lo, hi);
        reveal(unused);
    }
}
proof fn filled(a: Arena, b: Arena, c: Arena, o: int, w: W)
    requires grows(a, b), a.tip <= o < b.tip, b.tip <= b.v@.len(), c.v@ == b.v@.update(o, w), c.tip == b.tip, c.sums == b.sums, c.choices == b.choices, c.cells == b.cells
    ensures grows(a, c)
{}
// The room is a node now.
fn finish_sum(ar: &mut Arena, at: usize, points: u32, mask: u32, bnd: u32, Ghost(s): Ghost<Sum>)
    requires old(ar).ok(), at + 1 + ones(mask) <= old(ar).tip, old(ar).unused(at as nat, (at + 1 + ones(mask)) as nat), has(mask, s.kids), mask <= 0xffff, points <= 0xffff, points == s.points, bnd == bound(s), bnd <= LIMIT, wf(s, old(ar).cells@), lists(kw(old(ar).v@, at as nat, ones(mask)), old(ar).choices@, s.kids)
    ensures final(ar).ok(), final(ar).sums@ == old(ar).sums@.insert(at as nat, s), !old(ar).sums@.contains_key(at as nat), final(ar).choices == old(ar).choices, final(ar).cells == old(ar).cells, final(ar).tip == old(ar).tip, final(ar).v@.len() == old(ar).v@.len(), forall|i: int| 0 <= i < old(ar).tip && i != at ==> #[trigger] final(ar).v@[i] == old(ar).v@[i]
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(has);
    let ghost ar0 = *ar;
    let ghost hi = (at + 1 + ones(mask)) as nat;
    fill(ar, at, W { x: bnd, y: (points << 16) | mask }, Ghost(at as nat), Ghost(hi));
    let ghost ar1 = *ar;
    ar.sums = Ghost(ar.sums@.insert(at as nat, s));
    proof {
        header(points, mask);
        assert(!ar0.sums@.contains_key(at as nat)) by { reveal(unused); }
        rels_keep(ar1.v@, ar1.tip as nat, ar1.v@, ar1.tip as nat, ar1.sums@, ar.sums@, ar1.choices@, ar1.choices@, ar1.cells@, at as nat, hi);
        assert(kw(ar1.v@, at as nat, ones(mask)) =~= kw(ar0.v@, at as nat, ones(mask)));
        reveal(arena_ok);
        assert forall|p: nat| p <= LEAVES implies #[trigger] ar.sums@.contains_key(p) && ar.sums@[p] == leaf(p, ar.cells@) by { assert(ar1.sums@.contains_key(p)); }
        assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies sum_rel(ar.v@, ar.tip as nat, ar.choices@, ar.cells@, i, ar.sums@[i]) by { if i != at { assert(ar1.sums@.contains_key(i)); } }
    }
}
fn finish_choice(ar: &mut Arena, at: usize, mask: u32, bnd: u32, Ghost(c): Ghost<Choice>)
    requires old(ar).ok(), at + 1 + ones(mask) <= old(ar).tip, old(ar).unused(at as nat, (at + 1 + ones(mask)) as nat), has(mask, c.kids), c.kids.len() == 32, bnd == cbound(c), bnd <= LIMIT, cwf(c, old(ar).cells@), lists(kw(old(ar).v@, at as nat, ones(mask)), old(ar).sums@, c.kids)
    ensures final(ar).ok(), final(ar).choices@ == old(ar).choices@.insert(at as nat, c), !old(ar).choices@.contains_key(at as nat), final(ar).sums == old(ar).sums, final(ar).cells == old(ar).cells, final(ar).tip == old(ar).tip, final(ar).v@.len() == old(ar).v@.len(), forall|i: int| 0 <= i < old(ar).tip && i != at ==> #[trigger] final(ar).v@[i] == old(ar).v@[i]
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(has);
    let ghost ar0 = *ar;
    let ghost hi = (at + 1 + ones(mask)) as nat;
    fill(ar, at, W { x: bnd, y: mask }, Ghost(at as nat), Ghost(hi));
    let ghost ar1 = *ar;
    ar.choices = Ghost(ar.choices@.insert(at as nat, c));
    proof {
        assert(!ar0.choices@.contains_key(at as nat)) by { reveal(unused); }
        rels_keep(ar1.v@, ar1.tip as nat, ar1.v@, ar1.tip as nat, ar1.sums@, ar1.sums@, ar1.choices@, ar.choices@, ar1.cells@, at as nat, hi);
        assert(kw(ar1.v@, at as nat, ones(mask)) =~= kw(ar0.v@, at as nat, ones(mask)));
        reveal(arena_ok);
        assert forall|i: nat| #[trigger] ar.choices@.contains_key(i) implies choice_rel(ar.v@, ar.tip as nat, ar.sums@, ar.cells@, i, ar.choices@[i]) by { if i != at { assert(ar1.choices@.contains_key(i)); } }
    }
}
// Give back everything that's been added since.
pub fn rewind(ar: &mut Arena, tip: usize, Ghost(ar0): Ghost<Arena>)
    requires ar0.ok(), grows(ar0, *old(ar)), tip == ar0.tip
    ensures final(ar).ok(), final(ar).same(ar0)
{
    ar.tip = tip;
    ar.sums = Ghost(ar0.sums@);
    ar.choices = Ghost(ar0.choices@);
    proof {
        past_tip(ar0, tip as nat);
        rels_keep(ar0.v@, tip as nat, ar.v@, tip as nat, ar0.sums@, ar0.sums@, ar0.choices@, ar0.choices@, ar0.cells@, tip as nat, tip as nat);
        reveal(arena_ok);
    }
}
// Copy a node's children into its room. scratch[from..] has them, and this takes them off it.
fn copy_kids(ar: &mut Arena, scratch: &mut Vec<W>, from: usize) -> (r: Option<usize>)
    requires old(ar).ok(), from <= old(scratch)@.len() <= from + 32
    ensures r is Some ==> ({
        let (at, n) = (r->0 as nat, (old(scratch)@.len() - from) as nat);
        final(ar).ok() && grows(*old(ar), *final(ar)) && at == old(ar).tip && at <= u32::MAX && final(ar).tip == at + 1 + n && final(ar).unused(at, at + 1 + n) && final(ar).sums == old(ar).sums && final(ar).choices == old(ar).choices
            && kw(final(ar).v@, at, n) == old(scratch)@.skip(from as int) && final(scratch)@ == old(scratch)@.take(from as int)
    })
{
    hide(unused);
    let ghost ar0 = *ar;
    let n = scratch.len();
    let at = reserve(ar, (n - from) as u32)?;
    let mut k = from;
    let ghost hi = ar.tip as nat;
    while k < n
        invariant from <= k <= n, n == scratch@.len(), scratch@ == old(scratch)@, ar.ok(), ar.unused(at as nat, hi), hi == ar.tip == at + 1 + n - from, grows(ar0, *ar), at == ar0.tip, ar.sums == ar0.sums, ar.choices == ar0.choices,
            ar.tip <= ar.v@.len(), forall|i: int| from <= i < k ==> #[trigger] ar.v@[at + 1 + i - from] == scratch@[i],
        decreases n - k
    {
        let ghost ar1 = *ar;
        let w = scratch[k];
        fill(ar, at + 1 + (k - from), w, Ghost(at as nat), Ghost(hi));
        proof { filled(ar0, ar1, *ar, at + 1 + k - from, w); }
        k += 1;
    }
    scratch.truncate(from);
    proof {
        assert(scratch@ =~= old(scratch)@.take(from as int));
        let (a, b) = (kw(ar.v@, at as nat, (n - from) as nat), old(scratch)@.skip(from as int));
        assert forall|i: int| 0 <= i < n - from implies a[i] == b[i] by { assert(ar.v@[at + 1 + (from + i) - from] == old(scratch)@[from + i]); }
        assert(a =~= b);
    }
    Some(at)
}
pub fn add_sum(ar: &mut Arena, scratch: &mut Vec<W>, from: usize, points: u32, mask: u32, bnd: u32, Ghost(s): Ghost<Sum>) -> (r: Option<u32>)
    requires old(ar).ok(), from <= old(scratch)@.len(), lists(old(scratch)@.skip(from as int), old(ar).choices@, s.kids), has(mask, s.kids), ones(mask) == old(scratch)@.len() - from, wf(s, old(ar).cells@), points == s.points, bnd == bound(s), bnd <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == s && final(scratch)@ == old(scratch)@.take(from as int)
{
    hide(wf); hide(cwf); hide(cbound); hide(lists_to);
    if points > 0xffff { return None; }
    proof {
        assert(s.kids.len() == ar.cells@ && ar.cells@ <= 16) by { reveal(wf); reveal(arena_ok); }
        few_ones(mask); low_half(mask, s.kids);
    }
    let at = copy_kids(ar, scratch, from)?;
    finish_sum(ar, at, points, mask, bnd, Ghost(s));
    Some(at as u32)
}
pub fn add_choice(ar: &mut Arena, scratch: &mut Vec<W>, from: usize, mask: u32, bnd: u32, Ghost(c): Ghost<Choice>) -> (r: Option<u32>)
    requires old(ar).ok(), from <= old(scratch)@.len(), lists(old(scratch)@.skip(from as int), old(ar).sums@, c.kids), has(mask, c.kids), ones(mask) == old(scratch)@.len() - from, cwf(c, old(ar).cells@), c.kids.len() == 32, bnd == cbound(c), bnd <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_choice(r->0) && final(ar).choice(r->0) == c && final(scratch)@ == old(scratch)@.take(from as int)
{
    hide(wf); hide(cwf); hide(cbound); hide(lists_to);
    proof { few_ones(mask); }
    let at = copy_kids(ar, scratch, from)?;
    finish_choice(ar, at, mask, bnd, Ghost(c));
    Some(at as u32)
}
pub proof fn few_ones(m: u32) ensures ones(m) <= 32 { vstd::arithmetic::power2::lemma2_to64(); vstd::bits::lemma_nat_count_ones_bound(m as nat, 32); }
proof fn low_half<T>(m: u32, kids: Seq<Option<T>>)
    requires has(m, kids), kids.len() <= 16
    ensures m <= 0xffff
{
    assert(!bit(m, 16) && !bit(m, 17) && !bit(m, 18) && !bit(m, 19) && !bit(m, 20) && !bit(m, 21) && !bit(m, 22) && !bit(m, 23));
    assert(!bit(m, 24) && !bit(m, 25) && !bit(m, 26) && !bit(m, 27) && !bit(m, 28) && !bit(m, 29) && !bit(m, 30) && !bit(m, 31));
    assert(m <= 0xffff) by (bit_vector) requires
        (m >> 16) & 1 != 1, (m >> 17) & 1 != 1, (m >> 18) & 1 != 1, (m >> 19) & 1 != 1, (m >> 20) & 1 != 1, (m >> 21) & 1 != 1, (m >> 22) & 1 != 1, (m >> 23) & 1 != 1,
        (m >> 24) & 1 != 1, (m >> 25) & 1 != 1, (m >> 26) & 1 != 1, (m >> 27) & 1 != 1, (m >> 28) & 1 != 1, (m >> 29) & 1 != 1, (m >> 30) & 1 != 1, (m >> 31) & 1 != 1;
}
pub proof fn leaf_facts(p: nat, cells: nat, n: nat)
    requires n <= cells
    ensures bound_upto(leaf(p, cells), n) == 0, wf(leaf(p, cells), cells), n == cells ==> bound(leaf(p, cells)) == p
    decreases n
{ if n > 0 { leaf_facts(p, cells, (n - 1) as nat); } }
// An arena with nothing but the shared leaves.
pub fn new_arena(cells: usize) -> (ar: Arena)
    requires cells <= 16
    ensures ar.ok(), ar.cells@ == cells
{
    let mut v: Vec<W> = Vec::new();
    let mut p: u32 = 0;
    let ghost n = cells as nat;
    let ghost mut ss: Map<nat, Sum> = Map::empty();
    while p <= LEAVES
        invariant p <= LEAVES + 1, forall|i: nat| #[trigger] ss.contains_key(i) <==> i < p, forall|i: nat| i < p ==> #[trigger] ss[i] == leaf(i, n), v@.len() == p, forall|i: int| 0 <= i < p ==> #[trigger] v@[i] == (W { x: i as u32, y: (i as u32) << 16 }),
        decreases LEAVES + 1 - p
    { v.push(W { x: p, y: p << 16 }); proof { ss = ss.insert(p as nat, leaf(p as nat, n)); } p += 1; }
    let tip = v.len();
    let ar = Arena { v, tip, sums: Ghost(ss), choices: Ghost(Map::empty()), cells: Ghost(n) };
    proof {
        reveal(arena_ok);
        no_bits();
        assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies sum_rel(ar.v@, tip as nat, ar.choices@, n, i, ar.sums@[i]) by {
            leaf_facts(i, n, n);
            let k = i as u32;
            assert(ar.v@[i as int] == (W { x: k, y: k << 16 }));
            assert((k << 16) >> 16 == k && (k << 16) & 0xffff == 0) by (bit_vector) requires k <= 128;
        }
    }
    ar
}

// ---------------------------------------------------------------------------
// Merging and forcing.
// The word for `tag`, which is somewhere at or after `at`.
#[inline(always)]
fn find(v: &Vec<W>, at: usize, tag: u32, Ghost(ws): Ghost<Seq<W>>) -> (r: u32)
    requires at + ws.len() <= v@.len(), ws == v@.subrange(at as int, at + ws.len()), exists|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == tag
    ensures exists|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == tag && ws[k].x == r
{
    let mut k = at;
    let len = v.len();
    loop
        invariant_except_break at <= k < at + ws.len(), at + ws.len() <= v@.len() == len, ws == v@.subrange(at as int, at + ws.len()), exists|q: int| k - at <= q < ws.len() && (#[trigger] ws[q]).y == tag,
        ensures at <= k < at + ws.len(), at + ws.len() <= v@.len(), ws == v@.subrange(at as int, at + ws.len()), ws[k - at].y == tag,
        decreases at + ws.len() - k
    {
        assert(ws[k - at] == v@[k as int]);
        if v[k].y == tag { break; }
        proof { let q = choose|q: int| k - at <= q < ws.len() && (#[trigger] ws[q]).y == tag; assert(q != k - at); }
        k += 1;
    }
    assert(ws[k - at] == v@[k as int]);
    v[k].x
}
#[inline(always)]
pub fn kid_of(ar: &Arena, c: u32, l: u32) -> (r: Option<u32>)
    requires ar.ok(), ar.has_choice(c), l < 32
    ensures match r { None => kid(ar.choice(c), l as nat) is None, Some(s) => ar.has_sum(s) && kid(ar.choice(c), l as nat) == Some(ar.sum(s)) }
{
    hide(cwf); hide(cbound);
    proof { choice_facts(*ar, c); }
    let m = ar.v[c as usize].y;
    assert(bit(m, l as nat) == ((m >> l) & 1 == 1));
    assert((m >> l) & 1 == 0 || (m >> l) & 1 == 1) by (bit_vector);
    if (m >> l) & 1 == 0 { return None; }
    assert(ar.choice(c).kids[l as int] is Some);
    Some(find(&ar.v, c as usize + 1, l, Ghost(kw(ar.v@, c as nat, ones(m)))))
}
pub proof fn partial_bound_jump(x: Sum, y: Sum, f: nat, t: nat, cells: nat)
    requires wf(x, cells), wf(y, cells), f <= t <= cells, forall|c: int| f <= c < t ==> #[trigger] x.kids[c] is None, forall|c: int| f <= c < t ==> #[trigger] y.kids[c] is None
    ensures partial_bound(x, y, t) == partial_bound(x, y, f)
    decreases t - f
{ if f < t { partial_bound_jump(x, y, f, (t - 1) as nat, cells); partial_bound_step(x, y, (t - 1) as nat, cells); } }
pub proof fn cbound_jump(c: Choice, f: nat, t: nat)
    requires f <= t <= c.kids.len(), forall|l: int| f <= l < t ==> #[trigger] c.kids[l] is None
    ensures cbound_upto(c, t) == cbound_upto(c, f)
    decreases t - f
{ if f < t { cbound_jump(c, f, (t - 1) as nat); } }
pub proof fn cbound_next(c: Choice, t: nat)
    requires t < c.kids.len(), c.kids[t as int] is Some
    ensures cbound_upto(c, (t + 1) as nat) == max(cbound_upto(c, t), bound(c.kids[t as int]->0))
{}
// The merged node's child at t, and everything before it.
proof fn merge_kids(x: Sum, y: Sum, f: nat, t: nat, cells: nat)
    requires wf(x, cells), wf(y, cells), f <= t <= cells, forall|c: int| f <= c < t ==> #[trigger] x.kids[c] is None, forall|c: int| f <= c < t ==> #[trigger] y.kids[c] is None
    ensures merge(x, y).kids.len() == cells, forall|c: int| f <= c < t ==> #[trigger] merge(x, y).kids[c] is None, partial_bound(x, y, t) == partial_bound(x, y, f),
        t < cells ==> ({
            let (c, d) = (x.kids[t as int], y.kids[t as int]);
            &&& merge(x, y).kids[t as int] == (match (c, d) { (Some(c), Some(d)) => Some(cmerge(c, d)), (Some(c), None) => Some(c), (None, o) => o })
            &&& partial_bound(x, y, (t + 1) as nat) == partial_bound(x, y, t) + (if c is Some && d is Some { cbound(cmerge(c->0, d->0)) - cbound(c->0) - cbound(d->0) } else { 0 })
            &&& c is Some && d is Some ==> cbound(c->0) + cbound(d->0) <= partial_bound(x, y, t) && cbound(cmerge(c->0, d->0)) <= cbound(c->0) + cbound(d->0) && cbound(c->0) + cbound(d->0) <= bound(x) + bound(y)
        }),
{
    partial_bound_jump(x, y, f, t, cells);
    assert forall|c: int| f <= c < t implies #[trigger] merge(x, y).kids[c] is None by { assert(x.kids[c] is None && y.kids[c] is None); }
    if t < cells {
        partial_bound_step(x, y, t, cells);
        merge_cell_model(x, y, t, cells);
    }
}
proof fn cmerge_kids(x: Choice, y: Choice, f: nat, t: nat, cells: nat)
    requires cwf(x, cells), cwf(y, cells), x.kids.len() == 32, y.kids.len() == 32, f <= t <= 32, forall|c: int| f <= c < t ==> #[trigger] x.kids[c] is None, forall|c: int| f <= c < t ==> #[trigger] y.kids[c] is None
    ensures cmerge(x, y).kids.len() == 32, cbound_upto(cmerge(x, y), t) == cbound_upto(cmerge(x, y), f), forall|c: int| f <= c < t ==> #[trigger] cmerge(x, y).kids[c] is None,
        t < 32 ==> cmerge(x, y).kids[t as int] == merge_kid(x.kids[t as int], y.kids[t as int])
            && (x.kids[t as int] is Some ==> bound(x.kids[t as int]->0) <= cbound(x)) && (y.kids[t as int] is Some ==> bound(y.kids[t as int]->0) <= cbound(y)),
{
    assert forall|c: int| f <= c < t implies #[trigger] cmerge(x, y).kids[c] is None by { assert(x.kids[c] is None && y.kids[c] is None); }
    cbound_jump(cmerge(x, y), f, t);
    if t < 32 { cmerge_kid(x, y, t, cells); }
}
pub proof fn grows_trans(a: Arena, b: Arena, c: Arena)
    requires grows(a, b), grows(b, c)
    ensures grows(a, c)
{ assert forall|i: int| 0 <= i < a.tip implies #[trigger] c.v@[i] == a.v@[i] by { assert(b.v@[i] == a.v@[i]); } }
// One more child on the list.
pub proof fn scratch_push(s0: Seq<W>, s1: Seq<W>, w: W, from: int)
    requires 0 <= from <= s1.len(), s1.take(from) == s0
    ensures s1.push(w).skip(from) == s1.skip(from).push(w), s1.push(w).take(from) == s0
{ assert(s1.push(w).skip(from) =~= s1.skip(from).push(w)); assert(s1.push(w).take(from) =~= s1.take(from)); }

// One more child filled in at o.
proof fn one_more<T>(v0: Seq<W>, v: Seq<W>, at: int, o: int, w: W, m0: Map<nat, T>, m: Map<nat, T>, kids: Seq<Option<T>>, f: nat, t: nat)
    requires 0 <= at < o < v0.len(), v == v0.update(o, w), lists_to(v0.subrange(at + 1, o), m0, kids, f), extends_map(m0, m), f <= t < kids.len(), t == w.y, forall|c: int| f <= c < t ==> #[trigger] kids[c] is None, m.contains_key(w.x as nat), kids[t as int] == Some(m[w.x as nat])
    ensures lists_to(v.subrange(at + 1, o + 1), m, kids, t + 1)
{
    let ws = v0.subrange(at + 1, o);
    lists_grow(ws, m0, m, kids, f);
    lists_push(ws, m, kids, f, w);
    assert(v.subrange(at + 1, o + 1) =~= ws.push(w));
}

// merge_orderly_tree. Children that only one of the nodes has are shared.
fn merge_sums(ar: &mut Arena, a: u32, b: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(a), old(ar).has_sum(b), bound(old(ar).sum(a)) + bound(old(ar).sum(b)) <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == merge(old(ar).sum(a), old(ar).sum(b))
    decreases old(ar).sum(a), 1nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(partial_bound); hide(lists_to); hide(split); hide(grows); hide(has); hide(left); hide(bit);
    let ghost ar0 = *ar;
    let ghost (x, y, cells) = (ar.sum(a), ar.sum(b), ar.cells@);
    let ghost m = merge(x, y);
    proof { sum_facts(ar0, a); sum_facts(ar0, b); }
    let (ha, hb) = (ar.v[a as usize], ar.v[b as usize]);
    let (am, bm) = (ha.y & 0xffff, hb.y & 0xffff);
    proof { half(ha.y); half(hb.y); }
    let points = (ha.y >> 16) + (hb.y >> 16);
    let total = ha.x + hb.x;
    let all = am | bm;
    let ghost (wa, wb) = (kw(ar0.v@, a as nat, ones(am)), kw(ar0.v@, b as nat, ones(bm)));
    proof { merge_start(ar0, x, y, wa, wb, am, bm); }
    if all == 0 && points <= LEAVES { return Some(points); }
    if points > 0xffff { return None; }
    proof { few_ones(all); }
    let at = reserve(ar, all.count_ones())?;
    let ghost hi = ar.tip as nat;
    let (mut j, mut k, mut o, mut rest, mut bnd) = (a as usize + 1, b as usize + 1, at + 1, all, total);
    let ghost mut f: nat = 0;
    proof { reveal(grows); all_left(all); assert(kw(ar.v@, at as nat, 0) =~= Seq::empty()); }
    while rest != 0
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a), ar0.has_sum(b), x == ar0.sum(a), y == ar0.sum(b), cells == ar0.cells@, cells == ar.cells@, cells <= 16, m == merge(x, y), m.kids.len() == cells,
            ar0 == *old(ar), wf(x, cells), wf(y, cells), x.kids.len() == cells, y.kids.len() == cells, bound(x) + bound(y) == total, total <= LIMIT,
            wa == kw(ar0.v@, a as nat, ones(am)), wb == kw(ar0.v@, b as nat, ones(bm)), wa.len() == ones(am), wb.len() == ones(bm), a + 1 + ones(am) <= ar0.tip, b + 1 + ones(bm) <= ar0.tip,
            has(am, x.kids), has(bm, y.kids), has(all, m.kids), all == am | bm, left(all, rest, f),
            lists(wa, ar0.choices@, x.kids), lists(wb, ar0.choices@, y.kids), a < j, b < k, split(wa, j - a - 1, f), split(wb, k - b - 1, f), f <= 32,
            ar0.tip == at < o, o + ones(rest) == hi, hi == at + 1 + ones(all), hi <= ar.tip <= ar.v@.len(), ar.unused(at as nat, hi), lists_to(ar.v@.subrange(at + 1, o as int), ar.choices@, m.kids, f),
            f <= cells ==> bnd == partial_bound(x, y, f), f <= cells, bnd <= total,
        decreases rest
    {
        let ghost ar1 = *ar;
        let ghost t = next_bit(all, rest, f);
        proof {
            reveal(grows); reveal(split);
            bit_test(am, t); bit_test(bm, t); neither(am, bm, f, t);
            here(wa, ar0.choices@, x.kids, am, j - a - 1, f, t); here(wb, ar0.choices@, y.kids, bm, k - b - 1, f, t);
            assert(t < cells) by { reveal(has); }
            merge_kids(x, y, f, t, cells);
        }
        let low = rest & !(rest - 1);
        let w = if am & low != 0 && bm & low != 0 {
            let (wj, wk) = (ar.v[j], ar.v[k]);
            assert(wj == wa[j - a - 1] && wk == wb[k - b - 1]);
            let ghost (c, d) = (ar0.choice(wj.x), ar0.choice(wk.x));
            proof { choice_facts(ar1, wj.x); choice_facts(ar1, wk.x); assert(x.kids[t as int] == Some(c)); }
            let e = merge_choices(ar, wj.x, wk.x)?;
            proof { choice_facts(ar1, wj.x); choice_facts(ar1, wk.x); choice_facts(*ar, e); grows_trans(ar0, ar1, *ar); still_unused(ar1, *ar, at as nat, hi); }
            let (cb, db, eb) = (ar.v[wj.x as usize].x, ar.v[wk.x as usize].x, ar.v[e as usize].x);
            bnd = bnd - cb - db + eb;
            j += 1;
            k += 1;
            W { x: e, y: wj.y }
        } else if am & low != 0 {
            let w = ar.v[j];
            assert(w == wa[j - a - 1]);
            j += 1;
            w
        } else {
            let w = ar.v[k];
            assert(w == wb[k - b - 1]);
            k += 1;
            w
        };
        let ghost ar2 = *ar;
        proof { no_bits_left(rest); assert(ar2.v@.subrange(at + 1, o as int) =~= ar1.v@.subrange(at + 1, o as int)); }
        fill(ar, o, w, Ghost(at as nat), Ghost(hi));
        proof {
            filled(ar0, ar2, *ar, o as int, w);
            one_more(ar2.v@, ar.v@, at as int, o as int, w, ar1.choices@, ar.choices@, m.kids, f, t);
            f = t + 1;
        }
        o += 1;
        rest = rest & (rest - 1);
    }
    proof {
        no_bits();
        nothing_left(all, m.kids, f);
        nothing_left_or(am, bm, x.kids, y.kids, f);
        merge_kids(x, y, f, cells, cells);
        lists_end(ar.v@.subrange(at + 1, o as int), ar.choices@, m.kids, f);
        merge_end(x, y, cells);
        low_half(all, m.kids);
    }
    let ghost ar2 = *ar;
    finish_sum(ar, at, points, all, bnd, Ghost(m));
    proof { reveal(grows); }
    Some(at as u32)
}
proof fn no_bits_left(rest: u32) requires rest != 0 ensures ones(rest) > 0 { ones_drop(rest); }
// There are no children from f on.
pub proof fn nothing_left<T>(m: u32, kids: Seq<Option<T>>, f: nat)
    requires has(m, kids), left(m, 0, f)
    ensures forall|c: int| f <= c < kids.len() ==> #[trigger] kids[c] is None
{ no_bits(); assert forall|c: int| f <= c < kids.len() implies #[trigger] kids[c] is None by { assert(!bit(0, c as nat)); assert(!bit(m, c as nat)); } }
proof fn nothing_left_or<T>(a: u32, b: u32, x: Seq<Option<T>>, y: Seq<Option<T>>, f: nat)
    requires has(a, x), has(b, y), left(a | b, 0, f)
    ensures forall|c: int| f <= c < x.len() ==> #[trigger] x[c] is None, forall|c: int| f <= c < y.len() ==> #[trigger] y[c] is None
{
    no_bits();
    bit_or(a, b);
    assert forall|c: int| f <= c < x.len() implies #[trigger] x[c] is None by { assert(!bit(0, c as nat)); assert(!bit(a | b, c as nat)); assert(!bit(a, c as nat)); }
    assert forall|c: int| f <= c < y.len() implies #[trigger] y[c] is None by { assert(!bit(0, c as nat)); assert(!bit(a | b, c as nat)); assert(!bit(b, c as nat)); }
}
proof fn merge_start(ar: Arena, x: Sum, y: Sum, wa: Seq<W>, wb: Seq<W>, am: u32, bm: u32)
    requires ar.ok(), wf(x, ar.cells@), wf(y, ar.cells@), lists(wa, ar.choices@, x.kids), lists(wb, ar.choices@, y.kids), has(am, x.kids), has(bm, y.kids)
    ensures split(wa, 0, 0), split(wb, 0, 0), merge(x, y).kids.len() == ar.cells@, merge(x, y).points == x.points + y.points, ar.cells@ <= 16, partial_bound(x, y, 0) == bound(x) + bound(y), grows(ar, ar),
        lists_to(Seq::<W>::empty(), ar.choices@, merge(x, y).kids, 0), has(am | bm, merge(x, y).kids),
        am | bm == 0 && x.points + y.points <= LEAVES ==> ar.sums@.contains_key(x.points + y.points) && ar.sums@[x.points + y.points] == merge(x, y),
{
    reveal(arena_ok);
    let cells = ar.cells@;
    bit_or(am, bm);
    assert(has(am | bm, merge(x, y).kids)) by {
        assert forall|c: nat| #[trigger] bit(am | bm, c) == (c < cells && merge(x, y).kids[c as int] is Some) by { assert(bit(am, c) == (c < cells && x.kids[c as int] is Some)); assert(bit(bm, c) == (c < cells && y.kids[c as int] is Some)); if c < cells { merge_kids(x, y, c, c, cells); } }
    }
    if am | bm == 0 && x.points + y.points <= LEAVES {
        no_bits();
        assert forall|c: int| 0 <= c < cells implies #[trigger] merge(x, y).kids[c] is None by { assert(!bit(am | bm, c as nat)); }
        assert(merge(x, y).kids =~= leaf(x.points + y.points, cells).kids);
        assert(ar.sums@.contains_key(x.points + y.points));
    }
}
proof fn merge_end(x: Sum, y: Sum, cells: nat)
    requires wf(x, cells), wf(y, cells)
    ensures wf(merge(x, y), cells), partial_bound(x, y, cells) == bound(merge(x, y))
{ merge_wf(x, y, cells); }
// merge_orderly_choice_children.
fn merge_choices(ar: &mut Arena, a: u32, b: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_choice(a), old(ar).has_choice(b), cbound(old(ar).choice(a)) + cbound(old(ar).choice(b)) <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_choice(r->0) && final(ar).choice(r->0) == cmerge(old(ar).choice(a), old(ar).choice(b))
    decreases old(ar).choice(a), 1nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(split); hide(grows); hide(has); hide(left); hide(bit);
    let ghost ar0 = *ar;
    let ghost (x, y, cells) = (ar.choice(a), ar.choice(b), ar.cells@);
    let ghost m = cmerge(x, y);
    proof { choice_facts(ar0, a); choice_facts(ar0, b); }
    let (am, bm) = (ar.v[a as usize].y, ar.v[b as usize].y);
    let all = am | bm;
    let ghost (wa, wb) = (kw(ar0.v@, a as nat, ones(am)), kw(ar0.v@, b as nat, ones(bm)));
    proof { cmerge_start(ar0, x, y, wa, wb, am, bm); few_ones(all); }
    let at = reserve(ar, all.count_ones())?;
    let ghost hi = ar.tip as nat;
    let (mut j, mut k, mut o, mut rest, mut bnd) = (a as usize + 1, b as usize + 1, at + 1, all, 0u32);
    let ghost mut f: nat = 0;
    proof { reveal(grows); all_left(all); assert(kw(ar.v@, at as nat, 0) =~= Seq::empty()); }
    while rest != 0
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_choice(a), ar0.has_choice(b), x == ar0.choice(a), y == ar0.choice(b), cells == ar0.cells@, m == cmerge(x, y), m.kids.len() == 32,
            ar0 == *old(ar), cwf(x, cells), cwf(y, cells), x.kids.len() == 32, y.kids.len() == 32, cbound(x) + cbound(y) <= LIMIT,
            wa == kw(ar0.v@, a as nat, ones(am)), wb == kw(ar0.v@, b as nat, ones(bm)), wa.len() == ones(am), wb.len() == ones(bm), a + 1 + ones(am) <= ar0.tip, b + 1 + ones(bm) <= ar0.tip,
            has(am, x.kids), has(bm, y.kids), has(all, m.kids), all == am | bm, left(all, rest, f),
            lists(wa, ar0.sums@, x.kids), lists(wb, ar0.sums@, y.kids), a < j, b < k, split(wa, j - a - 1, f), split(wb, k - b - 1, f), f <= 32,
            ar0.tip == at < o, o + ones(rest) == hi, hi == at + 1 + ones(all), hi <= ar.tip <= ar.v@.len(), ar.unused(at as nat, hi), lists_to(ar.v@.subrange(at + 1, o as int), ar.sums@, m.kids, f),
            bnd == cbound_upto(m, f),
        decreases rest
    {
        let ghost ar1 = *ar;
        let ghost t = next_bit(all, rest, f);
        proof {
            reveal(grows); reveal(split);
            bit_test(am, t); bit_test(bm, t); neither(am, bm, f, t);
            here(wa, ar0.sums@, x.kids, am, j - a - 1, f, t); here(wb, ar0.sums@, y.kids, bm, k - b - 1, f, t);
            cmerge_kids(x, y, f, t, cells);
        }
        let low = rest & !(rest - 1);
        let w = if am & low != 0 && bm & low != 0 {
            let (wj, wk) = (ar.v[j], ar.v[k]);
            assert(wj == wa[j - a - 1] && wk == wb[k - b - 1]);
            assert(x.kids[t as int] == Some(ar0.sum(wj.x)));
            let e = merge_sums(ar, wj.x, wk.x)?;
            proof { grows_trans(ar0, ar1, *ar); still_unused(ar1, *ar, at as nat, hi); }
            j += 1;
            k += 1;
            W { x: e, y: wj.y }
        } else if am & low != 0 {
            let w = ar.v[j];
            assert(w == wa[j - a - 1]);
            j += 1;
            w
        } else {
            let w = ar.v[k];
            assert(w == wb[k - b - 1]);
            k += 1;
            w
        };
        assert(ar.has_sum(w.x) && m.kids[t as int] == Some(ar.sum(w.x)));
        proof { sum_facts(*ar, w.x); }
        let kb = ar.v[w.x as usize].x;
        proof { cbound_next(m, t); }
        if kb > bnd { bnd = kb; }
        let ghost ar2 = *ar;
        proof { no_bits_left(rest); assert(ar2.v@.subrange(at + 1, o as int) =~= ar1.v@.subrange(at + 1, o as int)); }
        fill(ar, o, w, Ghost(at as nat), Ghost(hi));
        proof {
            filled(ar0, ar2, *ar, o as int, w);
            one_more(ar2.v@, ar.v@, at as int, o as int, w, ar1.sums@, ar.sums@, m.kids, f, t);
            f = t + 1;
        }
        o += 1;
        rest = rest & (rest - 1);
    }
    proof {
        no_bits();
        nothing_left(all, m.kids, f);
        nothing_left_or(am, bm, x.kids, y.kids, f);
        cmerge_kids(x, y, f, 32, cells);
        lists_end(ar.v@.subrange(at + 1, o as int), ar.sums@, m.kids, f);
        cmerge_end(x, y, cells);
    }
    finish_choice(ar, at, all, bnd, Ghost(m));
    proof { reveal(grows); }
    Some(at as u32)
}
proof fn cmerge_start(ar: Arena, x: Choice, y: Choice, wa: Seq<W>, wb: Seq<W>, am: u32, bm: u32)
    requires x.kids.len() == 32, y.kids.len() == 32, cwf(x, ar.cells@), cwf(y, ar.cells@), ar.ok(), has(am, x.kids), has(bm, y.kids)
    ensures split(wa, 0, 0), split(wb, 0, 0), cmerge(x, y).kids.len() == 32, cbound_upto(cmerge(x, y), 0) == 0, grows(ar, ar), lists_to(Seq::<W>::empty(), ar.sums@, cmerge(x, y).kids, 0), has(am | bm, cmerge(x, y).kids)
{
    reveal(arena_ok);
    bit_or(am, bm);
    assert forall|c: nat| #[trigger] bit(am | bm, c) == (c < 32 && cmerge(x, y).kids[c as int] is Some) by { assert(bit(am, c) == (c < 32 && x.kids[c as int] is Some)); assert(bit(bm, c) == (c < 32 && y.kids[c as int] is Some)); if c < 32 { cmerge_kid(x, y, c, ar.cells@); } }
}
proof fn cmerge_end(x: Choice, y: Choice, cells: nat)
    requires cwf(x, cells), cwf(y, cells), x.kids.len() == 32, y.kids.len() == 32
    ensures cwf(cmerge(x, y), cells), cbound_upto(cmerge(x, y), 32) == cbound(cmerge(x, y)), cbound(cmerge(x, y)) <= cbound(x) + cbound(y)
{ cmerge_wf(x, y, cells); cmerge_bound(x, y, cells); }

// The node without its choice on one cell.
fn drop_cell(ar: &mut Arena, s: u32, cell: u32, top: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(s), cell < old(ar).cells@, old(ar).has_choice(top), old(ar).sum(s).kids[cell as int] == Some(old(ar).choice(top))
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == without(old(ar).sum(s), cell as int)
        && bound(final(ar).sum(r->0)) + cbound(old(ar).choice(top)) == bound(old(ar).sum(s))
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(split); hide(grows); hide(has); hide(left); hide(bit);
    let ghost (ar0, x, cells) = (*ar, ar.sum(s), ar.cells@);
    let ghost m = without(x, cell as int);
    proof { sum_facts(ar0, s); choice_facts(ar0, top); without_wf(x, cell as int, cells); without_facts(x, cell as int); }
    let h = ar.v[s as usize];
    let tb = ar.v[top as usize].x;
    let cs = h.y & 0xffff;
    let keep = cs & !(1u32 << cell);
    let ghost ws = kw(ar0.v@, s as nat, ones(cs));
    proof { half(h.y); few_ones(keep); }
    let at = reserve(ar, keep.count_ones())?;
    let ghost hi = ar.tip as nat;
    let (mut j, mut o, mut rest) = (s as usize + 1, at + 1, cs);
    let ghost mut f: nat = 0;
    proof {
        reveal(grows); reveal(split); all_left(cs); assert(kw(ar.v@, at as nat, 0) =~= Seq::empty());
        assert(lists_to(Seq::<W>::empty(), ar0.choices@, m.kids, 0)) by { reveal(lists_to); }
        assert(has(keep, m.kids)) by { reveal(has); bit_off(cs, cell); assert forall|c: nat| #[trigger] bit(keep, c) == (c < cells && m.kids[c as int] is Some) by { assert(bit(cs, c) == (c < cells && x.kids[c as int] is Some)); } }
    }
    while rest != 0
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar.sums == ar0.sums, ar.choices == ar0.choices, m == without(x, cell as int), x.kids.len() == cells, m.kids.len() == cells, cell < cells <= 16,
            ws == kw(ar0.v@, s as nat, ones(cs)), ws.len() == ones(cs), s + 1 + ones(cs) <= ar0.tip, has(cs, x.kids), left(cs, rest, f), lists(ws, ar0.choices@, x.kids), s < j, split(ws, j - s - 1, f), f <= cells,
            ar0.tip == at < o, o + ones(rest & !(1u32 << cell)) == hi, hi <= ar.tip <= ar.v@.len(), ar.unused(at as nat, hi), lists_to(ar.v@.subrange(at + 1, o as int), ar0.choices@, m.kids, f),
        decreases rest
    {
        let ghost ar1 = *ar;
        let ghost t = next_bit(cs, rest, f);
        proof {
            reveal(grows); reveal(split);
            here(ws, ar0.choices@, x.kids, cs, j - s - 1, f, t);
            skip_bit(rest, t, cell);
            assert forall|c: int| f <= c < t implies #[trigger] m.kids[c] is None by { assert(x.kids[c] is None); }
        }
        let w = ar.v[j];
        assert(w == ws[j - s - 1]);
        if w.y != cell {
            fill(ar, o, w, Ghost(at as nat), Ghost(hi));
            proof { filled(ar0, ar1, *ar, o as int, w); one_more(ar1.v@, ar.v@, at as int, o as int, w, ar0.choices@, ar0.choices@, m.kids, f, t); }
            o += 1;
        } else {
            proof { assert(m.kids[cell as int] is None); reveal(lists_to); }
        }
        proof { f = t + 1; }
        j += 1;
        rest = rest & (rest - 1);
    }
    proof {
        assert(0u32 & !(1u32 << cell) == 0) by (bit_vector);
        no_bits();
        nothing_left(cs, x.kids, f);
        assert forall|c: int| f <= c < cells implies #[trigger] m.kids[c] is None by { assert(x.kids[c] is None); }
        lists_end(ar.v@.subrange(at + 1, o as int), ar0.choices@, m.kids, f);
        low_half(keep, m.kids);
        reveal(grows);
    }
    finish_sum(ar, at, h.y >> 16, keep, h.x - tb, Ghost(m));
    Some(at as u32)
}
proof fn without_facts(s: Sum, cell: int)
    requires 0 <= cell < s.kids.len(), s.kids[cell] is Some
    ensures bound(without(s, cell)) + cbound(s.kids[cell]->0) == bound(s)
{ without_bound(s, cell, s.kids.len()); }
// OrderlyForceCell: the tree for the boards with letter l on this cell.
pub fn force_node(ar: &mut Arena, s: u32, cell: u32, l: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(s), cell < old(ar).cells@, l < 32
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == force(old(ar).sum(s), cell as int, l as int)
{
    hide(merge); hide(wf); hide(cwf); hide(bound); hide(cbound);
    let ghost ar0 = *ar;
    let ghost x = ar.sum(s);
    proof { sum_facts(ar0, s); }
    let cs = ar.v[s as usize].y & 0xffff;
    assert(bit(cs, cell as nat) == ((cs >> cell) & 1 == 1));
    assert((cs >> cell) & 1 == 0 || (cs >> cell) & 1 == 1) by (bit_vector);
    if (cs >> cell) & 1 == 0 {
        assert(x.kids[cell as int] is None);
        return Some(s);
    }
    assert(x.kids[cell as int] is Some);
    let top = find(&ar.v, s as usize + 1, cell, Ghost(kw(ar0.v@, s as nat, ones(cs))));
    proof { choice_facts(ar0, top); }
    let w = drop_cell(ar, s, cell, top)?;
    assert(ar.choice(top) == ar0.choice(top));
    match kid_of(ar, top, l) {
        None => Some(w),
        Some(k) => {
            let ghost ar1 = *ar;
            proof { cbound_covers(ar.choice(top), l as nat, 32); assert(cbound(ar.choice(top)) == cbound_upto(ar.choice(top), 32)) by { reveal(cbound); } }
            let r = merge_sums(ar, k, w)?;
            proof { grows_trans(ar0, ar1, *ar); }
            Some(r)
        }
    }
}
}
