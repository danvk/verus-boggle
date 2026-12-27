use crate::trees::*;
use vstd::bits::nat_count_ones;
use vstd::prelude::*;
use vstd::std_specs::bits::*;
verus! {

global size_of usize == 8;

// ---------------------------------------------------------------------------
// The same trees as SumN and ChoiceN, but in one Vec of 4-byte words. A node is two words of
// header, then the index of each child, in order of cell or letter. New nodes go at `tip`, and
// going back to an earlier tip frees everything added since. What's past it is junk.
//
// The first word is the node's bound. A sum's second word has its points in the top half, and a
// bit for each cell that it has a child for in the bottom half. A choice's second word has a bit
// for each letter that it has a child for.

// No bound can be more than this. A node's points have to fit in 16 bits.
pub const LIMIT: u32 = u32::MAX;
// The nodes with no children and at most this many points are shared. Node 2 * p has p points.
pub const LEAVES: u32 = 128;

// The ghost maps say what tree each node stands for.
pub struct Arena { pub v: Vec<u32>, pub tip: usize, pub sums: Ghost<Map<nat, Sum>>, pub choices: Ghost<Map<nat, Choice>>, pub cells: Ghost<nat> }

// ---------------------------------------------------------------------------
// Bitmasks.
pub open spec fn bit(m: u32, i: nat) -> bool { i < 32 && (m >> (i as u32)) & 1 == 1 }
pub open spec fn ones(m: u32) -> nat { nat_count_ones(m as nat) }
// The mask has a bit for each child.
pub open spec fn has<T>(m: u32, kids: Seq<Option<T>>) -> bool { forall|c: nat| #[trigger] bit(m, c) == (c < kids.len() && kids[c as int] is Some) }
// rest is what's left of m from bit f on.
pub open spec fn left(m: u32, rest: u32, f: nat) -> bool { forall|i: nat| #[trigger] bit(rest, i) == (i >= f && bit(m, i)) }
// How many bits there are below c.
pub open spec fn rank(m: u32, c: nat) -> nat decreases c { if c == 0 { 0 } else { rank(m, (c - 1) as nat) + (if bit(m, (c - 1) as nat) { 1nat } else { 0 }) } }
pub proof fn rank_grows(m: u32, c: nat, d: nat)
    requires c <= d
    ensures rank(m, c) <= rank(m, d) <= rank(m, c) + d - c
    decreases d - c
{ if c < d { rank_grows(m, c, (d - 1) as nat); } }
proof fn rank_jump(m: u32, c: nat, d: nat)
    requires c <= d, forall|i: nat| c <= i < d ==> !#[trigger] bit(m, i)
    ensures rank(m, c) == rank(m, d)
    decreases d - c
{ if c < d { assert(!bit(m, (d - 1) as nat)); rank_jump(m, c, (d - 1) as nat); } }
proof fn rank_same(a: u32, b: u32, c: nat)
    requires forall|i: nat| i < c ==> #[trigger] bit(a, i) == bit(b, i)
    ensures rank(a, c) == rank(b, c)
    decreases c
{ if c > 0 { assert(bit(a, (c - 1) as nat) == bit(b, (c - 1) as nat)); rank_same(a, b, (c - 1) as nat); } }
// Counting the bits below c with a mask.
pub proof fn rank_ones(m: u32, c: u32)
    requires c < 32
    ensures ones(m & sub(1u32 << c, 1)) == rank(m, c as nat), 1u32 << c > 0
    decreases c
{
    let lo = m & sub(1u32 << c, 1);
    assert(1u32 << c > 0) by (bit_vector) requires c < 32;
    if c == 0 { no_bits(); assert(lo == 0) by (bit_vector) requires c == 0, lo == m & sub(1u32 << c, 1); } else {
        let d = (c - 1) as u32;
        let below = m & sub(1u32 << d, 1);
        rank_ones(m, d);
        if bit(m, d as nat) {
            assert(lo == below | (1u32 << d) && below < (1u32 << d)) by (bit_vector) requires c < 32, c > 0, d == sub(c, 1), (m >> d) & 1 == 1, lo == m & sub(1u32 << c, 1), below == m & sub(1u32 << d, 1);
            ones_on(below, d);
        } else {
            assert((m >> d) & 1 != 1);
            assert(lo == below) by (bit_vector) requires c < 32, c > 0, d == sub(c, 1), (m >> d) & 1 != 1, lo == m & sub(1u32 << c, 1), below == m & sub(1u32 << d, 1);
        }
    }
}
pub proof fn rank_all(m: u32)
    ensures rank(m, 32) == ones(m) <= 32
{
    let below = m & sub(1u32 << 31u32, 1);
    rank_ones(m, 31);
    rank_grows(m, 0, 32);
    assert(rank(m, 32) == rank(m, 31) + (if bit(m, 31) { 1nat } else { 0 }));
    if bit(m, 31) {
        assert(m == below | (1u32 << 31u32) && below < (1u32 << 31u32)) by (bit_vector) requires (m >> 31u32) & 1 == 1, below == m & sub(1u32 << 31u32, 1);
        ones_on(below, 31);
    } else {
        assert((m >> 31u32) & 1 != 1);
        assert(m == below) by (bit_vector) requires (m >> 31u32) & 1 != 1, below == m & sub(1u32 << 31u32, 1);
    }
}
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
pub proof fn all_left(m: u32) ensures left(m, m, 0), rank(m, 0) == 0 {}
// The lowest bit that's left, and what's left after it.
pub proof fn next_bit(m: u32, rest: u32, f: nat) -> (t: nat)
    requires left(m, rest, f), rest != 0
    ensures t == u32_trailing_zeros(rest), f <= t < 32, bit(m, t), forall|i: nat| f <= i < t ==> !#[trigger] bit(m, i), left(m, rest & (rest - 1) as u32, t + 1),
        rest & !((rest - 1) as u32) == 1u32 << (t as u32), (rest & (rest - 1) as u32) < rest,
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
pub proof fn bit_off(m: u32, c: u32)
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
pub proof fn half(y: u32)
    ensures y & 0xffff <= 0xffff, y >> 16 <= 0xffff
{ assert(y & 0xffff <= 0xffff && y >> 16 <= 0xffff) by (bit_vector); }

// ---------------------------------------------------------------------------
// ws lists the children in kids[0..f]. The one for bit c is at its rank.
pub open spec fn lists_to<T>(ws: Seq<u32>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, f: nat) -> bool {
    ws.len() == rank(mask, f) && forall|c: nat| c < f && #[trigger] bit(mask, c) ==> rank(mask, c) < ws.len() && m.contains_key(ws[rank(mask, c) as int] as nat) && kids[c as int] == Some(m[ws[rank(mask, c) as int] as nat])
}
pub open spec fn lists<T>(ws: Seq<u32>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32) -> bool { lists_to(ws, m, kids, mask, 32) }
// The children of the node at i, if it has n of them.
pub open spec fn kw(v: Seq<u32>, i: nat, n: nat) -> Seq<u32> { v.subrange(i as int + 2, i as int + 2 + n as int) }

// The cells that the sum at i has children for.
pub open spec fn cells_in(v: Seq<u32>, i: nat) -> u32 { v[i as int + 1] & 0xffff }
pub open spec fn letters_in(v: Seq<u32>, i: nat) -> u32 { v[i as int + 1] }
pub open spec fn sum_rel(v: Seq<u32>, tip: nat, cs: Map<nat, Choice>, cells: nat, i: nat, s: Sum) -> bool {
    let m = cells_in(v, i);
    i + 2 + ones(m) <= tip && has(m, s.kids) && v[i as int] == bound(s) && bound(s) <= LIMIT && v[i as int + 1] >> 16 == s.points && wf(s, cells) && lists(kw(v, i, ones(m)), cs, s.kids, m)
}
pub open spec fn choice_rel(v: Seq<u32>, tip: nat, ss: Map<nat, Sum>, cells: nat, i: nat, c: Choice) -> bool {
    let m = letters_in(v, i);
    i + 2 + ones(m) <= tip && has(m, c.kids) && v[i as int] == cbound(c) && cbound(c) <= LIMIT && c.kids.len() == 32 && cwf(c, cells) && lists(kw(v, i, ones(m)), ss, c.kids, m)
}
pub open spec fn leaf(points: nat, cells: nat) -> Sum { Sum { points, kids: Seq::new(cells, |i: int| None) } }
pub open spec fn leaf_at(ss: Map<nat, Sum>, p: nat, cells: nat) -> bool { ss.contains_key(2 * p) && ss[2 * p] == leaf(p, cells) }
#[verifier::opaque]
pub open spec fn arena_ok(v: Seq<u32>, tip: nat, ss: Map<nat, Sum>, cs: Map<nat, Choice>, cells: nat) -> bool {
    &&& cells <= 16 && tip <= v.len()
    &&& forall|i: nat| #[trigger] ss.contains_key(i) ==> sum_rel(v, tip, cs, cells, i, ss[i])
    &&& forall|i: nat| #[trigger] cs.contains_key(i) ==> choice_rel(v, tip, ss, cells, i, cs[i])
    &&& forall|p: nat| p <= LEAVES ==> #[trigger] leaf_at(ss, p, cells)
}
// No node uses the words from lo to hi.
#[verifier::opaque]
pub open spec fn unused(v: Seq<u32>, ss: Map<nat, Sum>, cs: Map<nat, Choice>, lo: nat, hi: nat) -> bool {
    &&& forall|i: nat| #[trigger] ss.contains_key(i) ==> i + 2 + ones(cells_in(v, i)) <= lo || i >= hi
    &&& forall|i: nat| #[trigger] cs.contains_key(i) ==> i + 2 + ones(letters_in(v, i)) <= lo || i >= hi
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
pub proof fn lists_grow<T>(ws: Seq<u32>, m: Map<nat, T>, m2: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, f: nat)
    requires lists_to(ws, m, kids, mask, f), extends_map(m, m2)
    ensures lists_to(ws, m2, kids, mask, f)
{}
// The next child, which is the one for bit t.
pub proof fn lists_push<T>(ws: Seq<u32>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, f: nat, t: nat, w: u32)
    requires lists_to(ws, m, kids, mask, f), f <= t, bit(mask, t), forall|i: nat| f <= i < t ==> !#[trigger] bit(mask, i), m.contains_key(w as nat), kids[t as int] == Some(m[w as nat])
    ensures lists_to(ws.push(w), m, kids, mask, t + 1)
{
    let q = ws.push(w);
    rank_jump(mask, f, t);
    assert(rank(mask, t + 1) == rank(mask, t) + 1);
    assert forall|c: nat| c < t + 1 && #[trigger] bit(mask, c) implies rank(mask, c) < q.len() && m.contains_key(q[rank(mask, c) as int] as nat) && kids[c as int] == Some(m[q[rank(mask, c) as int] as nat]) by { if c != t { assert(c < f); } }
}
pub proof fn lists_end<T>(ws: Seq<u32>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, f: nat)
    requires lists_to(ws, m, kids, mask, f), f <= 32, left(mask, 0, f)
    ensures lists(ws, m, kids, mask), rank(mask, f) == ones(mask)
{
    no_bits();
    assert forall|i: nat| f <= i implies !#[trigger] bit(mask, i) by { assert(!bit(0, i)); }
    rank_jump(mask, f, 32);
    rank_all(mask);
}
// Another child after all the others.
pub proof fn lists_add<T>(ws: Seq<u32>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, mask2: u32, c: nat, w: u32)
    requires lists(ws, m, kids, mask), has(mask, kids), c < 32, c < kids.len(), forall|i: nat| i >= c ==> !#[trigger] bit(mask, i), forall|i: nat| #[trigger] bit(mask2, i) == (bit(mask, i) || i == c), m.contains_key(w as nat)
    ensures lists(ws.push(w), m, kids.update(c as int, Some(m[w as nat])), mask2), has(mask2, kids.update(c as int, Some(m[w as nat])))
{
    let (q, u) = (ws.push(w), kids.update(c as int, Some(m[w as nat])));
    rank_jump(mask, c, 32);
    rank_same(mask, mask2, c);
    rank_jump(mask2, c + 1, 32);
    assert(bit(mask2, c));
    assert(rank(mask2, c + 1) == rank(mask2, c) + 1);
    assert forall|i: nat| i < 32 && #[trigger] bit(mask2, i) implies rank(mask2, i) < q.len() && m.contains_key(q[rank(mask2, i) as int] as nat) && u[i as int] == Some(m[q[rank(mask2, i) as int] as nat]) by {
        if i != c { assert(bit(mask, i)); assert(i < c); rank_same(mask, mask2, i); }
    }
    assert forall|i: nat| #[trigger] bit(mask2, i) == (i < u.len() && u[i as int] is Some) by { assert(bit(mask, i) == (i < kids.len() && kids[i as int] is Some)); }
}
// Whether there's a child at t, when there are none from f to t.
pub proof fn here<T>(ws: Seq<u32>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, f: nat, t: nat)
    requires lists(ws, m, kids, mask), has(mask, kids), f <= t < 32, forall|i: nat| f <= i < t ==> !#[trigger] bit(mask, i)
    ensures forall|c: int| f <= c < t && c < kids.len() ==> #[trigger] kids[c] is None, rank(mask, t + 1) == rank(mask, f) + (if bit(mask, t) { 1nat } else { 0 }) <= ws.len(),
        bit(mask, t) ==> t < kids.len() && ({ let w = ws[rank(mask, f) as int] as nat; m.contains_key(w) && kids[t as int] == Some(m[w]) }),
        !bit(mask, t) ==> (t < kids.len() ==> kids[t as int] is None),
{
    assert forall|c: int| f <= c < t && c < kids.len() implies #[trigger] kids[c] is None by { assert(!bit(mask, c as nat)); }
    rank_jump(mask, f, t);
    rank_grows(mask, t + 1, 32);
}
// What a node's words say about it.
pub proof fn sum_facts(ar: Arena, i: u32)
    requires ar.ok(), ar.has_sum(i)
    ensures ({
        let s = ar.sum(i);
        let m = cells_in(ar.v@, i as nat);
        sum_rel(ar.v@, ar.tip as nat, ar.choices@, ar.cells@, i as nat, s) && i + 1 < ar.tip <= ar.v@.len() && s.kids.len() == ar.cells@ && s.points <= bound(s) && kw(ar.v@, i as nat, ones(m)).len() == ones(m) && ar.cells@ <= 16
    })
{ reveal(arena_ok); }
pub proof fn choice_facts(ar: Arena, i: u32)
    requires ar.ok(), ar.has_choice(i)
    ensures choice_rel(ar.v@, ar.tip as nat, ar.sums@, ar.cells@, i as nat, ar.choice(i)), i + 1 < ar.tip <= ar.v@.len(), kw(ar.v@, i as nat, ones(letters_in(ar.v@, i as nat))).len() == ones(letters_in(ar.v@, i as nat))
{ reveal(arena_ok); }

// ---------------------------------------------------------------------------
// Adding nodes. First make room for one, then fill it in. Other nodes can be added in between.

// Nodes don't notice changes to words that they don't use.
proof fn rels_keep(v: Seq<u32>, tip: nat, v2: Seq<u32>, tip2: nat, ss: Map<nat, Sum>, ss2: Map<nat, Sum>, cs: Map<nat, Choice>, cs2: Map<nat, Choice>, cells: nat, lo: nat, hi: nat)
    requires arena_ok(v, tip, ss, cs, cells), unused(v, ss, cs, lo, hi), tip <= tip2, v.len() <= v2.len(), forall|i: int| 0 <= i < tip && !(lo <= i < hi) ==> #[trigger] v2[i] == v[i], extends_map(ss, ss2), extends_map(cs, cs2)
    ensures forall|i: nat| #[trigger] ss.contains_key(i) ==> sum_rel(v2, tip2, cs2, cells, i, ss[i]) && v2[i as int + 1] == v[i as int + 1], forall|i: nat| #[trigger] cs.contains_key(i) ==> choice_rel(v2, tip2, ss2, cells, i, cs[i]) && v2[i as int + 1] == v[i as int + 1]
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to);
    reveal(arena_ok); reveal(unused);
    assert forall|i: nat| #[trigger] ss.contains_key(i) implies sum_rel(v2, tip2, cs2, cells, i, ss[i]) && v2[i as int + 1] == v[i as int + 1] by {
        assert(sum_rel(v, tip, cs, cells, i, ss[i]));
        let n = ones(cells_in(v, i));
        assert(kw(v, i, n) =~= kw(v2, i, n));
        lists_grow(kw(v, i, n), cs, cs2, ss[i].kids, cells_in(v, i), 32);
    }
    assert forall|i: nat| #[trigger] cs.contains_key(i) implies choice_rel(v2, tip2, ss2, cells, i, cs[i]) && v2[i as int + 1] == v[i as int + 1] by {
        assert(choice_rel(v, tip, ss, cells, i, cs[i]));
        let n = ones(letters_in(v, i));
        assert(kw(v, i, n) =~= kw(v2, i, n));
        lists_grow(kw(v, i, n), ss, ss2, cs[i].kids, letters_in(v, i), 32);
    }
}
// Adding nodes past the tip doesn't use what was unused below it.
proof fn still_unused(a: Arena, b: Arena, lo: nat, hi: nat)
    requires a.ok(), a.unused(lo, hi), grows(a, b)
    ensures b.unused(lo, hi)
{
    reveal(arena_ok); reveal(unused);
    assert forall|i: nat| #[trigger] b.sums@.contains_key(i) implies i + 2 + ones(cells_in(b.v@, i)) <= lo || i >= hi by { if a.sums@.contains_key(i) { assert(sum_rel(a.v@, a.tip as nat, a.choices@, a.cells@, i, a.sums@[i])); } }
    assert forall|i: nat| #[trigger] b.choices@.contains_key(i) implies i + 2 + ones(letters_in(b.v@, i)) <= lo || i >= hi by { if a.choices@.contains_key(i) { assert(choice_rel(a.v@, a.tip as nat, a.sums@, a.cells@, i, a.choices@[i])); } }
}
proof fn past_tip(ar: Arena, hi: nat)
    requires ar.ok()
    ensures unused(ar.v@, ar.sums@, ar.choices@, ar.tip as nat, hi)
{
    reveal(arena_ok); reveal(unused);
    let tip = ar.tip as nat;
    assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies i + 2 + ones(cells_in(ar.v@, i)) <= tip by { assert(sum_rel(ar.v@, tip, ar.choices@, ar.cells@, i, ar.sums@[i])); }
    assert forall|i: nat| #[trigger] ar.choices@.contains_key(i) implies i + 2 + ones(letters_in(ar.v@, i)) <= tip by { assert(choice_rel(ar.v@, tip, ar.sums@, ar.cells@, i, ar.choices@[i])); }
}
// Make the array longer, a lot at a time.
#[cold]
#[inline(never)]
fn lengthen(v: &mut Vec<u32>, need: usize) -> (ok: bool)
    ensures ok ==> final(v)@.len() >= need && final(v)@.len() >= old(v)@.len() && forall|i: int| 0 <= i < old(v)@.len() ==> #[trigger] final(v)@[i] == old(v)@[i]
{
    let n = v.len();
    let more = if n < 2048 { 2048 } else if n < 0x100_0000 { n } else { 0x100_0000 };
    if n > u32::MAX as usize || need > n + more { return false; }
    v.resize(n + more, 0);
    true
}
// Room for a node with n children.
#[inline(always)]
fn reserve(ar: &mut Arena, n: u32) -> (r: Option<usize>)
    requires old(ar).ok(), n <= 32
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && r->0 == old(ar).tip && r->0 <= u32::MAX && final(ar).tip == r->0 + 2 + n && final(ar).unused(r->0 as nat, final(ar).tip as nat) && final(ar).sums == old(ar).sums && final(ar).choices == old(ar).choices
{
    let ghost ar0 = *ar;
    let at = ar.tip;
    if at > u32::MAX as usize { return None; }
    let end = at + 2 + n as usize;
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
fn fill(ar: &mut Arena, o: usize, w: u32, Ghost(lo): Ghost<nat>, Ghost(hi): Ghost<nat>)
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
proof fn filled(a: Arena, b: Arena, c: Arena, o: int, w: u32)
    requires grows(a, b), a.tip <= o < b.tip, b.tip <= b.v@.len(), c.v@ == b.v@.update(o, w), c.tip == b.tip, c.sums == b.sums, c.choices == b.choices, c.cells == b.cells
    ensures grows(a, c)
{}
// The room is a node now.
fn finish_sum(ar: &mut Arena, at: usize, points: u32, mask: u32, bnd: u32, Ghost(s): Ghost<Sum>)
    requires old(ar).ok(), at + 2 + ones(mask) <= old(ar).tip, old(ar).unused(at as nat, (at + 2 + ones(mask)) as nat), has(mask, s.kids), mask <= 0xffff, points <= 0xffff, points == s.points, bnd == bound(s), bnd <= LIMIT, wf(s, old(ar).cells@), lists(kw(old(ar).v@, at as nat, ones(mask)), old(ar).choices@, s.kids, mask)
    ensures final(ar).ok(), final(ar).sums@ == old(ar).sums@.insert(at as nat, s), !old(ar).sums@.contains_key(at as nat), final(ar).choices == old(ar).choices, final(ar).cells == old(ar).cells, final(ar).tip == old(ar).tip, final(ar).v@.len() == old(ar).v@.len(), forall|i: int| 0 <= i < old(ar).tip && i != at && i != at + 1 ==> #[trigger] final(ar).v@[i] == old(ar).v@[i]
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(has);
    let ghost ar0 = *ar;
    let ghost hi = (at + 2 + ones(mask)) as nat;
    fill(ar, at, bnd, Ghost(at as nat), Ghost(hi));
    fill(ar, at + 1, (points << 16) | mask, Ghost(at as nat), Ghost(hi));
    let ghost ar1 = *ar;
    ar.sums = Ghost(ar.sums@.insert(at as nat, s));
    proof {
        header(points, mask);
        assert(!ar0.sums@.contains_key(at as nat)) by { reveal(unused); }
        rels_keep(ar1.v@, ar1.tip as nat, ar1.v@, ar1.tip as nat, ar1.sums@, ar.sums@, ar1.choices@, ar1.choices@, ar1.cells@, at as nat, hi);
        assert(kw(ar1.v@, at as nat, ones(mask)) =~= kw(ar0.v@, at as nat, ones(mask)));
        reveal(arena_ok);
        assert forall|p: nat| p <= LEAVES implies #[trigger] leaf_at(ar.sums@, p, ar.cells@) by { assert(leaf_at(ar1.sums@, p, ar.cells@)); }
        assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies sum_rel(ar.v@, ar.tip as nat, ar.choices@, ar.cells@, i, ar.sums@[i]) by { if i != at { assert(ar1.sums@.contains_key(i)); } }
    }
}
fn finish_choice(ar: &mut Arena, at: usize, mask: u32, bnd: u32, Ghost(c): Ghost<Choice>)
    requires old(ar).ok(), at + 2 + ones(mask) <= old(ar).tip, old(ar).unused(at as nat, (at + 2 + ones(mask)) as nat), has(mask, c.kids), c.kids.len() == 32, bnd == cbound(c), bnd <= LIMIT, cwf(c, old(ar).cells@), lists(kw(old(ar).v@, at as nat, ones(mask)), old(ar).sums@, c.kids, mask)
    ensures final(ar).ok(), final(ar).choices@ == old(ar).choices@.insert(at as nat, c), !old(ar).choices@.contains_key(at as nat), final(ar).sums == old(ar).sums, final(ar).cells == old(ar).cells, final(ar).tip == old(ar).tip, final(ar).v@.len() == old(ar).v@.len(), forall|i: int| 0 <= i < old(ar).tip && i != at && i != at + 1 ==> #[trigger] final(ar).v@[i] == old(ar).v@[i]
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(has);
    let ghost ar0 = *ar;
    let ghost hi = (at + 2 + ones(mask)) as nat;
    fill(ar, at, bnd, Ghost(at as nat), Ghost(hi));
    fill(ar, at + 1, mask, Ghost(at as nat), Ghost(hi));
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
fn copy_kids(ar: &mut Arena, scratch: &mut Vec<u32>, from: usize) -> (r: Option<usize>)
    requires old(ar).ok(), from <= old(scratch)@.len() <= from + 32
    ensures r is Some ==> ({
        let (at, n) = (r->0 as nat, (old(scratch)@.len() - from) as nat);
        final(ar).ok() && grows(*old(ar), *final(ar)) && at == old(ar).tip && at <= u32::MAX && final(ar).tip == at + 2 + n && final(ar).unused(at, at + 2 + n) && final(ar).sums == old(ar).sums && final(ar).choices == old(ar).choices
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
        invariant from <= k <= n, n == scratch@.len(), scratch@ == old(scratch)@, ar.ok(), ar.unused(at as nat, hi), hi == ar.tip == at + 2 + n - from, grows(ar0, *ar), at == ar0.tip, ar.sums == ar0.sums, ar.choices == ar0.choices,
            ar.tip <= ar.v@.len(), forall|i: int| from <= i < k ==> #[trigger] ar.v@[at + 2 + i - from] == scratch@[i],
        decreases n - k
    {
        let ghost ar1 = *ar;
        let w = scratch[k];
        fill(ar, at + 2 + (k - from), w, Ghost(at as nat), Ghost(hi));
        proof { filled(ar0, ar1, *ar, at + 2 + k - from, w); }
        k += 1;
    }
    scratch.truncate(from);
    proof {
        assert(scratch@ =~= old(scratch)@.take(from as int));
        let (a, b) = (kw(ar.v@, at as nat, (n - from) as nat), old(scratch)@.skip(from as int));
        assert forall|i: int| 0 <= i < n - from implies a[i] == b[i] by { assert(ar.v@[at + 2 + (from + i) - from] == old(scratch)@[from + i]); }
        assert(a =~= b);
    }
    Some(at)
}
pub fn add_sum(ar: &mut Arena, scratch: &mut Vec<u32>, from: usize, points: u32, mask: u32, bnd: u32, Ghost(s): Ghost<Sum>) -> (r: Option<u32>)
    requires old(ar).ok(), from <= old(scratch)@.len(), lists(old(scratch)@.skip(from as int), old(ar).choices@, s.kids, mask), has(mask, s.kids), wf(s, old(ar).cells@), points == s.points, bnd == bound(s), bnd <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == s && final(scratch)@ == old(scratch)@.take(from as int)
{
    hide(wf); hide(cwf); hide(cbound); hide(lists_to);
    if points > 0xffff { return None; }
    proof {
        assert(s.kids.len() == ar.cells@ && ar.cells@ <= 16) by { reveal(wf); reveal(arena_ok); }
        assert(old(scratch)@.skip(from as int).len() == ones(mask)) by { rank_all(mask); reveal(lists_to); }
        few_ones(mask); low_half(mask, s.kids);
    }
    let at = copy_kids(ar, scratch, from)?;
    finish_sum(ar, at, points, mask, bnd, Ghost(s));
    Some(at as u32)
}
pub fn add_choice(ar: &mut Arena, scratch: &mut Vec<u32>, from: usize, mask: u32, bnd: u32, Ghost(c): Ghost<Choice>) -> (r: Option<u32>)
    requires old(ar).ok(), from <= old(scratch)@.len(), lists(old(scratch)@.skip(from as int), old(ar).sums@, c.kids, mask), has(mask, c.kids), cwf(c, old(ar).cells@), c.kids.len() == 32, bnd == cbound(c), bnd <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_choice(r->0) && final(ar).choice(r->0) == c && final(scratch)@ == old(scratch)@.take(from as int)
{
    hide(wf); hide(cwf); hide(cbound); hide(lists_to);
    proof { few_ones(mask); assert(old(scratch)@.skip(from as int).len() == ones(mask)) by { rank_all(mask); reveal(lists_to); } }
    let at = copy_kids(ar, scratch, from)?;
    finish_choice(ar, at, mask, bnd, Ghost(c));
    Some(at as u32)
}
pub proof fn few_ones(m: u32) ensures ones(m) <= 32 { rank_all(m); }
pub proof fn low_half<T>(m: u32, kids: Seq<Option<T>>)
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
    let mut v: Vec<u32> = Vec::new();
    let mut p: u32 = 0;
    let ghost n = cells as nat;
    let ghost mut ss: Map<nat, Sum> = Map::empty();
    while p <= LEAVES
        invariant p <= LEAVES + 1, forall|i: nat| #[trigger] ss.contains_key(i) ==> i % 2 == 0 && i / 2 < p && ss[i] == leaf(i / 2, n), forall|i: nat| i < p ==> #[trigger] leaf_at(ss, i, n),
            v@.len() == 2 * p, forall|i: int| 0 <= i < 2 * p ==> #[trigger] v@[i] == (if i % 2 == 0 { (i / 2) as u32 } else { ((i / 2) as u32) << 16 }),
        decreases LEAVES + 1 - p
    {
        let ghost s0 = ss;
        v.push(p);
        v.push(p << 16);
        proof {
            ss = ss.insert(2 * p as nat, leaf(p as nat, n));
            assert forall|i: nat| i < p + 1 implies #[trigger] leaf_at(ss, i, n) by { if i < p { assert(leaf_at(s0, i, n)); } }
        }
        p += 1;
    }
    let tip = v.len();
    let ar = Arena { v, tip, sums: Ghost(ss), choices: Ghost(Map::empty()), cells: Ghost(n) };
    proof {
        reveal(arena_ok);
        no_bits();
        rank_all(0);
        assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies sum_rel(ar.v@, tip as nat, ar.choices@, n, i, ar.sums@[i]) by {
            leaf_facts(i / 2, n, n);
            let k = (i / 2) as u32;
            assert(ar.v@[i as int] == k && ar.v@[i as int + 1] == k << 16);
            assert((k << 16) >> 16 == k && (k << 16) & 0xffff == 0) by (bit_vector) requires k <= 128;
        }
    }
    ar
}

// ---------------------------------------------------------------------------
// Merging and forcing.
// The child for bit c of a node's mask, if it has one.
#[inline(always)]
fn child_at<T>(ar: &Arena, i: u32, m: u32, c: u32, Ghost(mp): Ghost<Map<nat, T>>, Ghost(kids): Ghost<Seq<Option<T>>>) -> (r: Option<u32>)
    requires c < 32, i + 2 + ones(m) <= ar.v@.len(), has(m, kids), lists(kw(ar.v@, i as nat, ones(m)), mp, kids, m)
    ensures match r { None => c < kids.len() ==> kids[c as int] is None, Some(k) => c < kids.len() && mp.contains_key(k as nat) && kids[c as int] == Some(mp[k as nat]) }
{
    proof {
        rank_ones(m, c); rank_grows(m, c as nat, 32); rank_all(m);
        assert(bit(m, c as nat) == ((m >> c) & 1 == 1));
        assert((m >> c) & 1 == 0 || (m >> c) & 1 == 1) by (bit_vector);
    }
    if (m >> c) & 1 == 0 { return None; }
    let k = (m & ((1u32 << c) - 1)).count_ones() as usize;
    assert(kw(ar.v@, i as nat, ones(m))[k as int] == ar.v@[i + 2 + k]);
    Some(ar.v[i as usize + 2 + k])
}
#[inline(always)]
pub fn kid_of(ar: &Arena, c: u32, l: u32) -> (r: Option<u32>)
    requires ar.ok(), ar.has_choice(c), l < 32
    ensures match r { None => kid(ar.choice(c), l as nat) is None, Some(s) => ar.has_sum(s) && kid(ar.choice(c), l as nat) == Some(ar.sum(s)) }
{
    hide(cwf); hide(cbound);
    proof { choice_facts(*ar, c); }
    child_at::<Sum>(ar, c, ar.v[c as usize + 1], l, Ghost(ar.sums@), Ghost(ar.choice(c).kids))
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
pub proof fn scratch_push(s0: Seq<u32>, s1: Seq<u32>, w: u32, from: int)
    requires 0 <= from <= s1.len(), s1.take(from) == s0
    ensures s1.push(w).skip(from) == s1.skip(from).push(w), s1.push(w).take(from) == s0
{ assert(s1.push(w).skip(from) =~= s1.skip(from).push(w)); assert(s1.push(w).take(from) =~= s1.take(from)); }

// One more child filled in at o.
proof fn one_more<T>(v0: Seq<u32>, v: Seq<u32>, at: int, o: int, w: u32, m0: Map<nat, T>, m: Map<nat, T>, kids: Seq<Option<T>>, mask: u32, f: nat, t: nat)
    requires 0 <= at, at + 2 <= o < v0.len(), v == v0.update(o, w), lists_to(v0.subrange(at + 2, o), m0, kids, mask, f), extends_map(m0, m), f <= t, bit(mask, t), forall|i: nat| f <= i < t ==> !#[trigger] bit(mask, i), m.contains_key(w as nat), kids[t as int] == Some(m[w as nat])
    ensures lists_to(v.subrange(at + 2, o + 1), m, kids, mask, t + 1)
{
    let ws = v0.subrange(at + 2, o);
    lists_grow(ws, m0, m, kids, mask, f);
    lists_push(ws, m, kids, mask, f, t, w);
    assert(v.subrange(at + 2, o + 1) =~= ws.push(w));
}
// Where the next child goes.
proof fn next_place(m: u32, f: nat, t: nat)
    requires f <= t < 32, bit(m, t), forall|i: nat| f <= i < t ==> !#[trigger] bit(m, i)
    ensures rank(m, t + 1) == rank(m, f) + 1 <= ones(m)
{ rank_jump(m, f, t); rank_grows(m, t + 1, 32); rank_all(m); }

// merge_orderly_tree. Children that only one of the nodes has are shared.
fn merge_sums(ar: &mut Arena, a: u32, b: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(a), old(ar).has_sum(b), bound(old(ar).sum(a)) + bound(old(ar).sum(b)) <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == merge(old(ar).sum(a), old(ar).sum(b))
    decreases old(ar).sum(a), 1nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(partial_bound); hide(lists_to); hide(grows); hide(has); hide(left); hide(bit);
    let ghost ar0 = *ar;
    let ghost (x, y, cells) = (ar.sum(a), ar.sum(b), ar.cells@);
    let ghost m = merge(x, y);
    proof { sum_facts(ar0, a); sum_facts(ar0, b); }
    let (ha, hb) = (ar.v[a as usize + 1], ar.v[b as usize + 1]);
    let (am, bm) = (ha & 0xffff, hb & 0xffff);
    proof { half(ha); half(hb); }
    let points = (ha >> 16) + (hb >> 16);
    let total = ar.v[a as usize] + ar.v[b as usize];
    let all = am | bm;
    let ghost (wa, wb) = (kw(ar0.v@, a as nat, ones(am)), kw(ar0.v@, b as nat, ones(bm)));
    proof { merge_start(ar0, x, y, am, bm); }
    if all == 0 && points <= LEAVES { return Some(points * 2); }
    if points > 0xffff { return None; }
    proof { few_ones(all); }
    let at = reserve(ar, all.count_ones())?;
    let ghost hi = ar.tip as nat;
    let (mut j, mut k, mut o, mut rest, mut bnd) = (a as usize + 2, b as usize + 2, at + 2, all, total);
    let ghost mut f: nat = 0;
    proof { reveal(grows); all_left(all); assert(kw(ar.v@, at as nat, 0) =~= Seq::empty()); all_left(am); all_left(bm); rank_all(am); rank_all(bm); }
    while rest != 0
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a), ar0.has_sum(b), x == ar0.sum(a), y == ar0.sum(b), cells == ar0.cells@, cells == ar.cells@, cells <= 16, m == merge(x, y), m.kids.len() == cells,
            ar0 == *old(ar), wf(x, cells), wf(y, cells), x.kids.len() == cells, y.kids.len() == cells, bound(x) + bound(y) == total, total <= LIMIT,
            wa == kw(ar0.v@, a as nat, ones(am)), wb == kw(ar0.v@, b as nat, ones(bm)), wa.len() == ones(am), wb.len() == ones(bm), a + 2 + ones(am) <= ar0.tip, b + 2 + ones(bm) <= ar0.tip,
            has(am, x.kids), has(bm, y.kids), has(all, m.kids), all == am | bm, left(all, rest, f),
            lists(wa, ar0.choices@, x.kids, am), lists(wb, ar0.choices@, y.kids, bm), j == a + 2 + rank(am, f), k == b + 2 + rank(bm, f), f <= 32,
            ar0.tip == at, o == at + 2 + rank(all, f) <= hi, hi == at + 2 + ones(all), hi <= ar.tip <= ar.v@.len(), ar.unused(at as nat, hi), lists_to(ar.v@.subrange(at + 2, o as int), ar.choices@, m.kids, all, f),
            f <= cells ==> bnd == partial_bound(x, y, f), f <= cells, bnd <= total,
        decreases rest
    {
        let ghost ar1 = *ar;
        let ghost t = next_bit(all, rest, f);
        proof {
            reveal(grows);
            bit_test(am, t); bit_test(bm, t); neither(am, bm, f, t);
            here(wa, ar0.choices@, x.kids, am, f, t); here(wb, ar0.choices@, y.kids, bm, f, t); next_place(all, f, t);
            assert(t < cells) by { reveal(has); }
            merge_kids(x, y, f, t, cells);
        }
        let low = rest & !(rest - 1);
        let w = if am & low != 0 && bm & low != 0 {
            let (wj, wk) = (ar.v[j], ar.v[k]);
            assert(wj == wa[j - a - 2] && wk == wb[k - b - 2]);
            let ghost (c, d) = (ar0.choice(wj), ar0.choice(wk));
            proof { choice_facts(ar1, wj); choice_facts(ar1, wk); assert(x.kids[t as int] == Some(c)); }
            let e = merge_choices(ar, wj, wk)?;
            proof { choice_facts(ar1, wj); choice_facts(ar1, wk); choice_facts(*ar, e); grows_trans(ar0, ar1, *ar); still_unused(ar1, *ar, at as nat, hi); }
            let (cb, db, eb) = (ar.v[wj as usize], ar.v[wk as usize], ar.v[e as usize]);
            bnd = bnd - cb - db + eb;
            j += 1;
            k += 1;
            e
        } else if am & low != 0 {
            let w = ar.v[j];
            assert(w == wa[j - a - 2]);
            j += 1;
            w
        } else {
            let w = ar.v[k];
            assert(w == wb[k - b - 2]);
            k += 1;
            w
        };
        let ghost ar2 = *ar;
        proof { assert(ar2.v@.subrange(at + 2, o as int) =~= ar1.v@.subrange(at + 2, o as int)); }
        fill(ar, o, w, Ghost(at as nat), Ghost(hi));
        proof {
            filled(ar0, ar2, *ar, o as int, w);
            one_more(ar2.v@, ar.v@, at as int, o as int, w, ar1.choices@, ar.choices@, m.kids, all, f, t);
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
        lists_end(ar.v@.subrange(at + 2, o as int), ar.choices@, m.kids, all, f);
        merge_end(x, y, cells);
        low_half(all, m.kids);
    }
    let ghost ar2 = *ar;
    finish_sum(ar, at, points, all, bnd, Ghost(m));
    proof { reveal(grows); }
    Some(at as u32)
}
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
proof fn merge_start(ar: Arena, x: Sum, y: Sum, am: u32, bm: u32)
    requires ar.ok(), wf(x, ar.cells@), wf(y, ar.cells@), has(am, x.kids), has(bm, y.kids)
    ensures merge(x, y).kids.len() == ar.cells@, merge(x, y).points == x.points + y.points, ar.cells@ <= 16, partial_bound(x, y, 0) == bound(x) + bound(y), grows(ar, ar),
        lists_to(Seq::<u32>::empty(), ar.choices@, merge(x, y).kids, am | bm, 0), has(am | bm, merge(x, y).kids),
        am | bm == 0 && x.points + y.points <= LEAVES ==> ar.sums@.contains_key(2 * (x.points + y.points)) && ar.sums@[2 * (x.points + y.points)] == merge(x, y),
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
        assert(leaf_at(ar.sums@, x.points + y.points, cells));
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
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(grows); hide(has); hide(left); hide(bit);
    let ghost ar0 = *ar;
    let ghost (x, y, cells) = (ar.choice(a), ar.choice(b), ar.cells@);
    let ghost m = cmerge(x, y);
    proof { choice_facts(ar0, a); choice_facts(ar0, b); }
    let (am, bm) = (ar.v[a as usize + 1], ar.v[b as usize + 1]);
    let all = am | bm;
    let ghost (wa, wb) = (kw(ar0.v@, a as nat, ones(am)), kw(ar0.v@, b as nat, ones(bm)));
    proof { cmerge_start(ar0, x, y, am, bm); few_ones(all); }
    let at = reserve(ar, all.count_ones())?;
    let ghost hi = ar.tip as nat;
    let (mut j, mut k, mut o, mut rest, mut bnd) = (a as usize + 2, b as usize + 2, at + 2, all, 0u32);
    let ghost mut f: nat = 0;
    proof { reveal(grows); all_left(all); assert(kw(ar.v@, at as nat, 0) =~= Seq::empty()); all_left(am); all_left(bm); rank_all(am); rank_all(bm); }
    while rest != 0
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_choice(a), ar0.has_choice(b), x == ar0.choice(a), y == ar0.choice(b), cells == ar0.cells@, m == cmerge(x, y), m.kids.len() == 32,
            ar0 == *old(ar), cwf(x, cells), cwf(y, cells), x.kids.len() == 32, y.kids.len() == 32, cbound(x) + cbound(y) <= LIMIT,
            wa == kw(ar0.v@, a as nat, ones(am)), wb == kw(ar0.v@, b as nat, ones(bm)), wa.len() == ones(am), wb.len() == ones(bm), a + 2 + ones(am) <= ar0.tip, b + 2 + ones(bm) <= ar0.tip,
            has(am, x.kids), has(bm, y.kids), has(all, m.kids), all == am | bm, left(all, rest, f),
            lists(wa, ar0.sums@, x.kids, am), lists(wb, ar0.sums@, y.kids, bm), j == a + 2 + rank(am, f), k == b + 2 + rank(bm, f), f <= 32,
            ar0.tip == at, o == at + 2 + rank(all, f) <= hi, hi == at + 2 + ones(all), hi <= ar.tip <= ar.v@.len(), ar.unused(at as nat, hi), lists_to(ar.v@.subrange(at + 2, o as int), ar.sums@, m.kids, all, f),
            bnd == cbound_upto(m, f),
        decreases rest
    {
        let ghost ar1 = *ar;
        let ghost t = next_bit(all, rest, f);
        proof {
            reveal(grows);
            bit_test(am, t); bit_test(bm, t); neither(am, bm, f, t);
            here(wa, ar0.sums@, x.kids, am, f, t); here(wb, ar0.sums@, y.kids, bm, f, t); next_place(all, f, t);
            cmerge_kids(x, y, f, t, cells);
        }
        let low = rest & !(rest - 1);
        let w = if am & low != 0 && bm & low != 0 {
            let (wj, wk) = (ar.v[j], ar.v[k]);
            assert(wj == wa[j - a - 2] && wk == wb[k - b - 2]);
            assert(x.kids[t as int] == Some(ar0.sum(wj)));
            let e = merge_sums(ar, wj, wk)?;
            proof { grows_trans(ar0, ar1, *ar); still_unused(ar1, *ar, at as nat, hi); }
            j += 1;
            k += 1;
            e
        } else if am & low != 0 {
            let w = ar.v[j];
            assert(w == wa[j - a - 2]);
            j += 1;
            w
        } else {
            let w = ar.v[k];
            assert(w == wb[k - b - 2]);
            k += 1;
            w
        };
        assert(ar.has_sum(w) && m.kids[t as int] == Some(ar.sum(w)));
        proof { sum_facts(*ar, w); }
        let kb = ar.v[w as usize];
        proof { cbound_next(m, t); }
        if kb > bnd { bnd = kb; }
        let ghost ar2 = *ar;
        proof { assert(ar2.v@.subrange(at + 2, o as int) =~= ar1.v@.subrange(at + 2, o as int)); }
        fill(ar, o, w, Ghost(at as nat), Ghost(hi));
        proof {
            filled(ar0, ar2, *ar, o as int, w);
            one_more(ar2.v@, ar.v@, at as int, o as int, w, ar1.sums@, ar.sums@, m.kids, all, f, t);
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
        lists_end(ar.v@.subrange(at + 2, o as int), ar.sums@, m.kids, all, f);
        cmerge_end(x, y, cells);
    }
    finish_choice(ar, at, all, bnd, Ghost(m));
    proof { reveal(grows); }
    Some(at as u32)
}
proof fn cmerge_start(ar: Arena, x: Choice, y: Choice, am: u32, bm: u32)
    requires x.kids.len() == 32, y.kids.len() == 32, cwf(x, ar.cells@), cwf(y, ar.cells@), ar.ok(), has(am, x.kids), has(bm, y.kids)
    ensures cmerge(x, y).kids.len() == 32, cbound_upto(cmerge(x, y), 0) == 0, grows(ar, ar), lists_to(Seq::<u32>::empty(), ar.sums@, cmerge(x, y).kids, am | bm, 0), has(am | bm, cmerge(x, y).kids)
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
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(grows); hide(has); hide(left); hide(bit);
    let ghost (ar0, x, cells) = (*ar, ar.sum(s), ar.cells@);
    let ghost m = without(x, cell as int);
    proof { sum_facts(ar0, s); choice_facts(ar0, top); without_wf(x, cell as int, cells); without_facts(x, cell as int); }
    let (h, tb) = (ar.v[s as usize + 1], ar.v[top as usize]);
    let bnd = ar.v[s as usize];
    let cs = h & 0xffff;
    let keep = cs & !(1u32 << cell);
    let ghost ws = kw(ar0.v@, s as nat, ones(cs));
    proof { half(h); rank_ones(cs, cell); kept_ranks(cs, keep, cell, x.kids); few_ones(keep); few_ones(cs); }
    // The dropped cell's place in the list.
    let skip = (cs & ((1u32 << cell) - 1)).count_ones() as usize;
    let n = keep.count_ones() as usize;
    let at = reserve(ar, n as u32)?;
    let ghost hi = ar.tip as nat;
    let mut k = 0;
    while k < n
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar.sums == ar0.sums, ar.choices == ar0.choices, k <= n == ones(keep) <= 32, ones(cs) == n + 1, skip <= n,
            ws == kw(ar0.v@, s as nat, ones(cs)), s + 2 + ones(cs) <= ar0.tip <= ar0.v@.len(), ar0.tip == at, hi == at + 2 + n, hi == ar.tip <= ar.v@.len(), ar.unused(at as nat, hi),
            forall|i: int| 0 <= i < k ==> #[trigger] ar.v@[at + 2 + i] == ws[if i < skip { i } else { i + 1 }],
        decreases n - k
    {
        let ghost ar1 = *ar;
        let w = ar.v[s as usize + 2 + k + (if k >= skip { 1 } else { 0 })];
        proof { reveal(grows); assert(w == ws[if k < skip { k as int } else { k + 1 }]); }
        fill(ar, at + 2 + k, w, Ghost(at as nat), Ghost(hi));
        proof { filled(ar0, ar1, *ar, at + 2 + k, w); }
        k += 1;
    }
    proof {
        let q = kw(ar.v@, at as nat, n as nat);
        rank_all(keep);
        assert(lists(q, ar0.choices@, m.kids, keep)) by {
            reveal(lists_to);
            assert forall|c: nat| c < 32 && #[trigger] bit(keep, c) implies rank(keep, c) < q.len() && ar0.choices@.contains_key(q[rank(keep, c) as int] as nat) && m.kids[c as int] == Some(ar0.choices@[q[rank(keep, c) as int] as nat]) by {
                assert(bit(cs, c) && c != cell);
                let p = rank(keep, c) as int;
                assert(q[p] == ar.v@[at + 2 + p]);
                assert(c < x.kids.len()) by { reveal(has); }
            }
        }
        assert(has(keep, m.kids)) by { reveal(has); assert forall|c: nat| #[trigger] bit(keep, c) == (c < cells && m.kids[c as int] is Some) by { assert(bit(cs, c) == (c < cells && x.kids[c as int] is Some)); } }
        low_half(keep, m.kids);
        reveal(grows);
    }
    finish_sum(ar, at, h >> 16, keep, bnd - tb, Ghost(m));
    Some(at as u32)
}
// Without this cell's bit, everything after it moves down one place.
proof fn kept_ranks<T>(m: u32, keep: u32, cell: u32, kids: Seq<Option<T>>)
    requires cell < 32, keep == m & !(1u32 << cell), has(m, kids), cell < kids.len(), kids[cell as int] is Some
    ensures ones(m) == ones(keep) + 1, rank(m, cell as nat) <= ones(keep), forall|c: nat| #[trigger] bit(keep, c) == (bit(m, c) && c != cell),
        forall|c: nat| c < 32 && #[trigger] bit(keep, c) ==> rank(keep, c) < ones(keep) && rank(m, c) == (if rank(keep, c) < rank(m, cell as nat) { rank(keep, c) } else { rank(keep, c) + 1 }),
{
    let d = cell as nat;
    bit_off(m, cell);
    rank_all(m);
    rank_all(keep);
    assert(bit(m, d));
    rank_same(m, keep, d);
    drop_ranks(m, keep, d, 32);
    rank_grows(keep, d, 32);
    assert forall|c: nat| c < 32 && #[trigger] bit(keep, c) implies rank(keep, c) < ones(keep) && rank(m, c) == (if rank(keep, c) < rank(m, d) { rank(keep, c) } else { rank(keep, c) + 1 }) by {
        assert(rank(keep, c + 1) == rank(keep, c) + 1);
        rank_grows(keep, c + 1, 32);
        if c < d { rank_same(m, keep, c); rank_grows(keep, c + 1, d); } else { drop_ranks(m, keep, d, c); rank_grows(keep, d, c); }
    }
}
proof fn drop_ranks(m: u32, keep: u32, d: nat, c: nat)
    requires d < c, bit(m, d), forall|i: nat| #[trigger] bit(keep, i) == (bit(m, i) && i != d)
    ensures rank(m, c) == rank(keep, c) + 1
    decreases c
{
    let e = (c - 1) as nat;
    assert(bit(keep, e) == (bit(m, e) && e != d));
    if e == d { rank_same(m, keep, d); } else { drop_ranks(m, keep, d, e); }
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
    let top = match child_at::<Choice>(ar, s, ar.v[s as usize + 1] & 0xffff, cell, Ghost(ar.choices@), Ghost(x.kids)) { None => { return Some(s); } Some(top) => top };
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
