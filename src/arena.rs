use crate::trees::*;
use vstd::prelude::*;
verus! {

global size_of usize == 8;

// ---------------------------------------------------------------------------
// The same trees as SumN and ChoiceN, but in one Vec of 8-byte words. A node is a header
// followed by a word for each child, in order of cell or letter. Nodes are only ever added at
// the end, and going back to an earlier length frees everything added since.
#[derive(Clone, Copy)]
pub struct W { pub x: u32, pub y: u32 }
// A sum's header has its bound in x, and 64 * points + (number of children) in y.
// A choice's header has its bound in x and its number of children in y.
// A child has its index in x, and its cell or letter in y.

// No bound can be more than this, so that the points fit.
pub const LIMIT: u32 = 0x3ff_ffff;
// The nodes with no children and at most this many points are shared. Node i has i points.
pub const LEAVES: u32 = 128;

// The ghost maps say what tree each node stands for.
pub struct Arena { pub v: Vec<W>, pub sums: Ghost<Map<nat, Sum>>, pub choices: Ghost<Map<nat, Choice>>, pub cells: Ghost<nat> }

// ws lists the children in kids[0..f], in order.
pub open spec fn lists_to<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, f: nat) -> bool {
    &&& forall|j: int, k: int| 0 <= j < k < ws.len() ==> (#[trigger] ws[j]).y < (#[trigger] ws[k]).y
    &&& forall|k: int| 0 <= k < ws.len() ==> (#[trigger] ws[k]).y < f && m.contains_key(ws[k].x as nat) && kids[ws[k].y as int] == Some(m[ws[k].x as nat])
    &&& forall|c: int| 0 <= c < f && (#[trigger] kids[c]) is Some ==> exists|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == c
}
pub open spec fn lists<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>) -> bool { lists_to(ws, m, kids, kids.len()) }
// The children of the node at i, if it has n of them.
pub open spec fn kw(v: Seq<W>, i: nat, n: nat) -> Seq<W> { v.subrange(i as int + 1, i as int + 1 + n as int) }

pub open spec fn sum_rel(v: Seq<W>, cs: Map<nat, Choice>, cells: nat, i: nat, s: Sum) -> bool {
    let n = (v[i as int].y % 64) as nat;
    i + 1 + n <= v.len() && v[i as int].x == bound(s) && bound(s) <= LIMIT && v[i as int].y / 64 == s.points && wf(s, cells) && lists(kw(v, i, n), cs, s.kids)
}
pub open spec fn choice_rel(v: Seq<W>, ss: Map<nat, Sum>, cells: nat, i: nat, c: Choice) -> bool {
    let n = v[i as int].y as nat;
    i + 1 + n <= v.len() && v[i as int].x == cbound(c) && cbound(c) <= LIMIT && c.kids.len() == 32 && cwf(c, cells) && lists(kw(v, i, n), ss, c.kids)
}
pub open spec fn leaf(points: nat, cells: nat) -> Sum { Sum { points, kids: Seq::new(cells, |i: int| None) } }
#[verifier::opaque]
pub open spec fn arena_ok(v: Seq<W>, ss: Map<nat, Sum>, cs: Map<nat, Choice>, cells: nat) -> bool {
    &&& cells <= 32
    &&& forall|i: nat| #[trigger] ss.contains_key(i) ==> sum_rel(v, cs, cells, i, ss[i])
    &&& forall|i: nat| #[trigger] cs.contains_key(i) ==> choice_rel(v, ss, cells, i, cs[i])
    &&& forall|p: nat| p <= LEAVES ==> #[trigger] ss.contains_key(p) && ss[p] == leaf(p, cells)
}
pub open spec fn extends_map<T>(a: Map<nat, T>, b: Map<nat, T>) -> bool { forall|i: nat| #[trigger] a.contains_key(i) ==> b.contains_key(i) && b[i] == a[i] }
pub open spec fn grows(a: Arena, b: Arena) -> bool {
    a.cells == b.cells && a.v@.len() <= b.v@.len() && (forall|i: int| 0 <= i < a.v@.len() ==> #[trigger] b.v@[i] == a.v@[i]) && extends_map(a.sums@, b.sums@) && extends_map(a.choices@, b.choices@)
}
impl Arena {
    pub open spec fn ok(self) -> bool { arena_ok(self.v@, self.sums@, self.choices@, self.cells@) }
    pub open spec fn has_sum(self, i: u32) -> bool { self.sums@.contains_key(i as nat) }
    pub open spec fn has_choice(self, i: u32) -> bool { self.choices@.contains_key(i as nat) }
    pub open spec fn sum(self, i: u32) -> Sum { self.sums@[i as nat] }
    pub open spec fn choice(self, i: u32) -> Choice { self.choices@[i as nat] }
    pub open spec fn same(self, o: Arena) -> bool { self.v@ == o.v@ && self.sums@ == o.sums@ && self.choices@ == o.choices@ && self.cells@ == o.cells@ }
}

// ---------------------------------------------------------------------------
// Lists of children.
pub proof fn lists_grow<T>(ws: Seq<W>, m: Map<nat, T>, m2: Map<nat, T>, kids: Seq<Option<T>>, f: nat)
    requires lists_to(ws, m, kids, f), extends_map(m, m2)
    ensures lists_to(ws, m2, kids, f)
{}
// Everything before place j is below f, and the rest isn't.
pub open spec fn split(ws: Seq<W>, j: int, f: nat) -> bool { 0 <= j <= ws.len() && (forall|k: int| 0 <= k < j ==> (#[trigger] ws[k]).y < f) && forall|k: int| j <= k < ws.len() ==> (#[trigger] ws[k]).y >= f }
pub proof fn none_before<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, j: int, f: nat, t: nat)
    requires lists(ws, m, kids), split(ws, j, f), f <= t <= kids.len(), j < ws.len() ==> t <= ws[j].y
    ensures forall|c: int| f <= c < t ==> #[trigger] kids[c] is None
{
    assert forall|c: int| f <= c < t implies #[trigger] kids[c] is None by {
        if kids[c] is Some {
            let k = choose|k: int| 0 <= k < ws.len() && (#[trigger] ws[k]).y == c;
            if k > j { assert(ws[j].y < ws[k].y); }
        }
    }
}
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
// There can't be more children than cells or letters.
pub proof fn lists_len<T>(ws: Seq<W>, m: Map<nat, T>, kids: Seq<Option<T>>, f: nat)
    requires lists_to(ws, m, kids, f)
    ensures ws.len() <= f
{ if ws.len() > 0 { tags_climb(ws, ws.len() - 1); } }
proof fn tags_climb(ws: Seq<W>, k: int)
    requires 0 <= k < ws.len(), forall|j: int, k: int| 0 <= j < k < ws.len() ==> (#[trigger] ws[j]).y < (#[trigger] ws[k]).y
    ensures ws[k].y >= k
    decreases k
{ if k > 0 { tags_climb(ws, k - 1); assert(ws[k - 1].y < ws[k].y); } }
// What a node's words say about it.
pub proof fn sum_facts(ar: Arena, i: u32)
    requires ar.ok(), ar.has_sum(i)
    ensures ({
        let s = ar.sum(i);
        let n = (ar.v@[i as int].y % 64) as nat;
        sum_rel(ar.v@, ar.choices@, ar.cells@, i as nat, s) && i < ar.v@.len() && s.kids.len() == ar.cells@ && s.points <= bound(s) && kw(ar.v@, i as nat, n).len() == n && n <= ar.cells@ <= 32
    })
{ reveal(arena_ok); let n = (ar.v@[i as int].y % 64) as nat; lists_len(kw(ar.v@, i as nat, n), ar.choices@, ar.sum(i).kids, ar.sum(i).kids.len()); }
pub proof fn choice_facts(ar: Arena, i: u32)
    requires ar.ok(), ar.has_choice(i)
    ensures choice_rel(ar.v@, ar.sums@, ar.cells@, i as nat, ar.choice(i)), i < ar.v@.len(), kw(ar.v@, i as nat, ar.v@[i as int].y as nat).len() == ar.v@[i as int].y, ar.v@[i as int].y <= 32
{ reveal(arena_ok); lists_len(kw(ar.v@, i as nat, ar.v@[i as int].y as nat), ar.sums@, ar.choice(i).kids, 32); }

// ---------------------------------------------------------------------------
// Adding nodes. scratch[from..] has the new node's children, and this takes them off it.
fn append(v: &mut Vec<W>, head: W, scratch: &mut Vec<W>, from: usize) -> (r: Option<u32>)
    requires from <= old(scratch)@.len()
    ensures r is Some ==> r->0 == old(v)@.len() && final(v)@ == old(v)@.push(head) + old(scratch)@.skip(from as int) && final(scratch)@ == old(scratch)@.take(from as int)
{
    let at = v.len();
    if at > u32::MAX as usize { return None; }
    let ghost v0 = v@;
    v.push(head);
    let n = scratch.len();
    let mut k = from;
    while k < n
        invariant from <= k <= n, n == scratch@.len(), scratch@ == old(scratch)@, v@ == v0.push(head) + scratch@.subrange(from as int, k as int),
        decreases n - k
    {
        v.push(scratch[k]);
        proof { assert(scratch@.subrange(from as int, k + 1) =~= scratch@.subrange(from as int, k as int).push(scratch@[k as int])); assert(v@ =~= v0.push(head) + scratch@.subrange(from as int, k + 1)); }
        k += 1;
    }
    proof { assert(scratch@.subrange(from as int, n as int) =~= scratch@.skip(from as int)); }
    scratch.truncate(from);
    proof { assert(scratch@ =~= old(scratch)@.take(from as int)); }
    Some(at as u32)
}
// Old nodes don't notice new ones.
proof fn rels_keep(v: Seq<W>, v2: Seq<W>, ss: Map<nat, Sum>, ss2: Map<nat, Sum>, cs: Map<nat, Choice>, cs2: Map<nat, Choice>, cells: nat)
    requires arena_ok(v, ss, cs, cells), v.len() <= v2.len(), forall|i: int| 0 <= i < v.len() ==> #[trigger] v2[i] == v[i], extends_map(ss, ss2), extends_map(cs, cs2)
    ensures forall|i: nat| #[trigger] ss.contains_key(i) ==> sum_rel(v2, cs2, cells, i, ss[i]), forall|i: nat| #[trigger] cs.contains_key(i) ==> choice_rel(v2, ss2, cells, i, cs[i])
{
    reveal(arena_ok);
    assert forall|i: nat| #[trigger] ss.contains_key(i) implies sum_rel(v2, cs2, cells, i, ss[i]) by {
        let n = (v[i as int].y % 64) as nat;
        assert(sum_rel(v, cs, cells, i, ss[i]));
        assert(kw(v, i, n) =~= kw(v2, i, n));
        lists_grow(kw(v, i, n), cs, cs2, ss[i].kids, ss[i].kids.len());
    }
    assert forall|i: nat| #[trigger] cs.contains_key(i) implies choice_rel(v2, ss2, cells, i, cs[i]) by {
        let n = v[i as int].y as nat;
        assert(choice_rel(v, ss, cells, i, cs[i]));
        assert(kw(v, i, n) =~= kw(v2, i, n));
        lists_grow(kw(v, i, n), ss, ss2, cs[i].kids, cs[i].kids.len());
    }
}
proof fn sum_added(v0: Seq<W>, v: Seq<W>, ss: Map<nat, Sum>, cs: Map<nat, Choice>, cells: nat, r: nat, s: Sum, ws: Seq<W>, head: W)
    requires arena_ok(v0, ss, cs, cells), r == v0.len(), v == v0.push(head) + ws, head.x == bound(s), bound(s) <= LIMIT, head.y / 64 == s.points, head.y % 64 == ws.len(), wf(s, cells), lists(ws, cs, s.kids)
    ensures arena_ok(v, ss.insert(r, s), cs, cells), extends_map(ss, ss.insert(r, s)), forall|i: int| 0 <= i < v0.len() ==> #[trigger] v[i] == v0[i]
{
    hide(lists_to); hide(wf); hide(bound);
    reveal(arena_ok);
    let ss2 = ss.insert(r, s);
    assert forall|i: nat| #[trigger] ss.contains_key(i) implies i < v0.len() by { assert(sum_rel(v0, cs, cells, i, ss[i])); }
    assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v[i] == v0[i] by {}
    rels_keep(v0, v, ss, ss2, cs, cs, cells);
    assert(v[r as int] == head);
    assert(kw(v, r, ws.len()) =~= ws);
    assert forall|i: nat| #[trigger] ss2.contains_key(i) implies sum_rel(v, cs, cells, i, ss2[i]) by { if i != r { assert(ss.contains_key(i)); } }
    assert forall|p: nat| p <= LEAVES implies #[trigger] ss2.contains_key(p) && ss2[p] == leaf(p, cells) by { assert(ss.contains_key(p)); }
}
proof fn choice_added(v0: Seq<W>, v: Seq<W>, ss: Map<nat, Sum>, cs: Map<nat, Choice>, cells: nat, r: nat, c: Choice, ws: Seq<W>, head: W)
    requires arena_ok(v0, ss, cs, cells), r == v0.len(), v == v0.push(head) + ws, head.x == cbound(c), cbound(c) <= LIMIT, head.y == ws.len(), c.kids.len() == 32, cwf(c, cells), lists(ws, ss, c.kids)
    ensures arena_ok(v, ss, cs.insert(r, c), cells), extends_map(cs, cs.insert(r, c)), forall|i: int| 0 <= i < v0.len() ==> #[trigger] v[i] == v0[i]
{
    hide(lists_to); hide(cwf); hide(cbound);
    reveal(arena_ok);
    let cs2 = cs.insert(r, c);
    assert forall|i: nat| #[trigger] cs.contains_key(i) implies i < v0.len() by { assert(choice_rel(v0, ss, cells, i, cs[i])); }
    assert forall|i: int| 0 <= i < v0.len() implies #[trigger] v[i] == v0[i] by {}
    rels_keep(v0, v, ss, ss, cs, cs2, cells);
    assert(v[r as int] == head);
    assert(kw(v, r, ws.len()) =~= ws);
    assert forall|i: nat| #[trigger] cs2.contains_key(i) implies choice_rel(v, ss, cells, i, cs2[i]) by { if i != r { assert(cs.contains_key(i)); } }
}
pub fn add_sum(ar: &mut Arena, scratch: &mut Vec<W>, from: usize, points: u32, bnd: u32, Ghost(s): Ghost<Sum>) -> (r: Option<u32>)
    requires old(ar).ok(), from <= old(scratch)@.len(), lists(old(scratch)@.skip(from as int), old(ar).choices@, s.kids), wf(s, old(ar).cells@), points == s.points, bnd == bound(s), bnd <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == s && final(scratch)@ == old(scratch)@.take(from as int)
{
    hide(wf); hide(cwf); hide(cbound); hide(lists_to);
    let ghost ws = scratch@.skip(from as int);
    let ghost (v0, ss, cs, cells) = (ar.v@, ar.sums@, ar.choices@, ar.cells@);
    proof { lists_len(ws, cs, s.kids, s.kids.len()); points_le_bound(s); assert(s.kids.len() == cells && cells <= 32) by { reveal(wf); reveal(arena_ok); } }
    let n = (scratch.len() - from) as u32;
    let r = append(&mut ar.v, W { x: bnd, y: points * 64 + n }, scratch, from)?;
    ar.sums = Ghost(ss.insert(r as nat, s));
    proof { sum_added(v0, ar.v@, ss, cs, cells, r as nat, s, ws, W { x: bnd, y: (points * 64 + n) as u32 }); }
    Some(r)
}
pub fn add_choice(ar: &mut Arena, scratch: &mut Vec<W>, from: usize, bnd: u32, Ghost(c): Ghost<Choice>) -> (r: Option<u32>)
    requires old(ar).ok(), from <= old(scratch)@.len(), lists(old(scratch)@.skip(from as int), old(ar).sums@, c.kids), cwf(c, old(ar).cells@), c.kids.len() == 32, bnd == cbound(c), bnd <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_choice(r->0) && final(ar).choice(r->0) == c && final(scratch)@ == old(scratch)@.take(from as int)
{
    hide(wf); hide(cwf); hide(cbound); hide(lists_to);
    let ghost ws = scratch@.skip(from as int);
    let ghost (v0, ss, cs, cells) = (ar.v@, ar.sums@, ar.choices@, ar.cells@);
    proof { reveal(arena_ok); lists_len(ws, ss, c.kids, c.kids.len()); }
    let n = (scratch.len() - from) as u32;
    let r = append(&mut ar.v, W { x: bnd, y: n }, scratch, from)?;
    ar.choices = Ghost(cs.insert(r as nat, c));
    proof { choice_added(v0, ar.v@, ss, cs, cells, r as nat, c, ws, W { x: bnd, y: n }); }
    Some(r)
}
pub proof fn leaf_facts(p: nat, cells: nat, n: nat)
    requires n <= cells
    ensures bound_upto(leaf(p, cells), n) == 0, wf(leaf(p, cells), cells), n == cells ==> bound(leaf(p, cells)) == p
    decreases n
{ if n > 0 { leaf_facts(p, cells, (n - 1) as nat); } }
// An arena with nothing but the shared leaves.
pub fn new_arena(cells: usize) -> (ar: Arena)
    requires cells <= 32
    ensures ar.ok(), ar.cells@ == cells
{
    let mut v: Vec<W> = Vec::new();
    let mut p: u32 = 0;
    let ghost n = cells as nat;
    let ghost mut ss: Map<nat, Sum> = Map::empty();
    while p <= LEAVES
        invariant p <= LEAVES + 1, forall|i: nat| #[trigger] ss.contains_key(i) <==> i < p, forall|i: nat| i < p ==> #[trigger] ss[i] == leaf(i, n), v@.len() == p, forall|i: int| 0 <= i < p ==> #[trigger] v@[i] == (W { x: i as u32, y: (i * 64) as u32 }),
        decreases LEAVES + 1 - p
    { v.push(W { x: p, y: p * 64 }); proof { ss = ss.insert(p as nat, leaf(p as nat, n)); } p += 1; }
    let ar = Arena { v, sums: Ghost(ss), choices: Ghost(Map::empty()), cells: Ghost(n) };
    proof {
        reveal(arena_ok);
        assert forall|i: nat| #[trigger] ar.sums@.contains_key(i) implies sum_rel(ar.v@, ar.choices@, n, i, ar.sums@[i]) by {
            leaf_facts(i, n, n);
            assert(ar.v@[i as int] == (W { x: i as u32, y: (i * 64) as u32 }));
        }
    }
    ar
}

// ---------------------------------------------------------------------------
// Merging and forcing.
// The word for `tag` among the n at `at`.
#[inline(always)]
pub fn find(v: &Vec<W>, at: usize, n: usize, tag: u32) -> (r: Option<u32>)
    requires at + n <= v@.len()
    ensures ({
        let ws = v@.subrange(at as int, at + n);
        match r { None => forall|k: int| 0 <= k < n ==> (#[trigger] ws[k]).y != tag, Some(x) => exists|k: int| 0 <= k < n && (#[trigger] ws[k]).y == tag && ws[k].x == x }
    })
{
    let ghost ws = v@.subrange(at as int, at + n);
    let mut k = 0;
    let len = v.len();
    while k < n
        invariant k <= n, at + n <= len, len == v@.len(), ws == v@.subrange(at as int, at + n), forall|q: int| 0 <= q < k ==> (#[trigger] ws[q]).y != tag,
        decreases n - k
    {
        let w = v[at + k];
        assert(ws[k as int] == w);
        if w.y == tag { return Some(w.x); }
        k += 1;
    }
    None
}
#[inline(always)]
pub fn kid_of(ar: &Arena, c: u32, l: u32) -> (r: Option<u32>)
    requires ar.ok(), ar.has_choice(c)
    ensures match r { None => kid(ar.choice(c), l as nat) is None, Some(s) => ar.has_sum(s) && kid(ar.choice(c), l as nat) == Some(ar.sum(s)) }
{
    hide(cwf); hide(cbound);
    proof { choice_facts(*ar, c); }
    let n = ar.v[c as usize].y as usize;
    find(&ar.v, c as usize + 1, n, l)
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
pub open spec fn min_tag(a: Seq<W>, j: int, b: Seq<W>, k: int, end: nat) -> nat {
    let s = if j < a.len() { a[j].y as nat } else { end };
    let t = if k < b.len() { b[k].y as nat } else { end };
    if s <= t { s } else { t }
}
// The next cell or letter that either list has.
proof fn next_tag<T>(a: Seq<W>, x: Seq<Option<T>>, j: int, b: Seq<W>, y: Seq<Option<T>>, k: int, f: nat, m: Map<nat, T>)
    requires lists(a, m, x), lists(b, m, y), split(a, j, f), split(b, k, f), x.len() == y.len(), f <= x.len()
    ensures ({
        let t = min_tag(a, j, b, k, x.len());
        let ina = j < a.len() && a[j].y == t;
        let inb = k < b.len() && b[k].y == t;
        &&& f <= t <= x.len()
        &&& forall|c: int| f <= c < t ==> #[trigger] x[c] is None
        &&& forall|c: int| f <= c < t ==> #[trigger] y[c] is None
        &&& split(a, if ina { j + 1 } else { j }, t + 1) && split(b, if inb { k + 1 } else { k }, t + 1)
        &&& t < x.len() ==> (if ina { x[t as int] == Some(m[a[j].x as nat]) && m.contains_key(a[j].x as nat) } else { x[t as int] is None }) && (if inb { y[t as int] == Some(m[b[k].x as nat]) && m.contains_key(b[k].x as nat) } else { y[t as int] is None })
    })
{
    let t = min_tag(a, j, b, k, x.len());
    none_before(a, m, x, j, f, t);
    none_before(b, m, y, k, f, t);
    split_next(a, j, f, t);
    split_next(b, k, f, t);
    if t < x.len() {
        if !(j < a.len() && a[j].y == t) { none_before(a, m, x, j, f, t + 1); }
        if !(k < b.len() && b[k].y == t) { none_before(b, m, y, k, f, t + 1); }
    }
}
pub proof fn grows_trans(a: Arena, b: Arena, c: Arena)
    requires grows(a, b), grows(b, c)
    ensures grows(a, c)
{ assert forall|i: int| 0 <= i < a.v@.len() implies #[trigger] c.v@[i] == a.v@[i] by { assert(b.v@[i] == a.v@[i]); } }
// One more child on the list.
pub proof fn scratch_push(s0: Seq<W>, s1: Seq<W>, w: W, from: int)
    requires 0 <= from <= s1.len(), s1.take(from) == s0
    ensures s1.push(w).skip(from) == s1.skip(from).push(w), s1.push(w).take(from) == s0
{ assert(s1.push(w).skip(from) =~= s1.skip(from).push(w)); assert(s1.push(w).take(from) =~= s1.take(from)); }

// merge_orderly_tree. Children that only one of the nodes has are shared.
fn merge_sums(ar: &mut Arena, scratch: &mut Vec<W>, a: u32, b: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(a), old(ar).has_sum(b), bound(old(ar).sum(a)) + bound(old(ar).sum(b)) <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == merge(old(ar).sum(a), old(ar).sum(b)) && final(scratch)@ == old(scratch)@
    decreases old(ar).sum(a), 1nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(partial_bound); hide(lists_to); hide(split); hide(grows);
    let ghost ar0 = *ar;
    let ghost (x, y, cells) = (ar.sum(a), ar.sum(b), ar.cells@);
    let ghost m = merge(x, y);
    proof { sum_facts(ar0, a); sum_facts(ar0, b); }
    let (ha, hb) = (ar.v[a as usize], ar.v[b as usize]);
    let (an, bn) = ((ha.y % 64) as usize, (hb.y % 64) as usize);
    let points = ha.y / 64 + hb.y / 64;
    let total = ha.x + hb.x;
    let ghost (wa, wb) = (kw(ar0.v@, a as nat, an as nat), kw(ar0.v@, b as nat, bn as nat));
    proof { merge_start(ar0, x, y, wa, wb); }
    if an == 0 && bn == 0 && points <= LEAVES { return Some(points); }
    let from = scratch.len();
    let ghost s0 = scratch@;
    proof { assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= Seq::empty()); }
    let (mut j, mut k, mut bnd) = (0usize, 0usize, total);
    let ghost mut f: nat = 0;
    while j < an || k < bn
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a), ar0.has_sum(b), x == ar0.sum(a), y == ar0.sum(b), cells == ar0.cells@, cells == ar.cells@, cells <= 32, m == merge(x, y), m.kids.len() == cells,
            ar0 == *old(ar), wf(x, cells), wf(y, cells), x.kids.len() == cells, y.kids.len() == cells, bound(x) + bound(y) == total, total <= LIMIT,
            wa == kw(ar0.v@, a as nat, an as nat), wb == kw(ar0.v@, b as nat, bn as nat), wa.len() == an, wb.len() == bn, a + 1 + an <= ar0.v@.len(), b + 1 + bn <= ar0.v@.len(),
            lists(wa, ar0.choices@, x.kids), lists(wb, ar0.choices@, y.kids), split(wa, j as int, f), split(wb, k as int, f), j <= an <= 32, k <= bn <= 32, f <= cells,
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists_to(scratch@.skip(from as int), ar.choices@, m.kids, f),
            bnd == partial_bound(x, y, f), bnd <= total,
        decreases an - j + bn - k
    {
        let ghost ar1 = *ar;
        let ghost s1 = scratch@;
        let ghost t = min_tag(wa, j as int, wb, k as int, cells);
        proof { reveal(grows); reveal(split); next_tag(wa, x.kids, j as int, wb, y.kids, k as int, f, ar0.choices@); merge_kids(x, y, f, t, cells); reveal(lists_to); }
        let wj = if j < an { ar.v[a as usize + 1 + j] } else { W { x: 0, y: 64 } };
        let wk = if k < bn { ar.v[b as usize + 1 + k] } else { W { x: 0, y: 64 } };
        assert(j < an ==> wj == wa[j as int]);
        assert(k < bn ==> wk == wb[k as int]);
        let w = if wj.y < wk.y {
            j += 1;
            wj
        } else if wk.y < wj.y {
            k += 1;
            wk
        } else {
            let ghost (c, d) = (ar0.choice(wj.x), ar0.choice(wk.x));
            proof { choice_facts(ar0, wj.x); choice_facts(ar0, wk.x); assert(x.kids[t as int] == Some(c)); }
            let e = merge_choices(ar, scratch, wj.x, wk.x)?;
            proof { choice_facts(ar1, wj.x); choice_facts(ar1, wk.x); choice_facts(*ar, e); grows_trans(ar0, ar1, *ar); }
            let (cb, db, eb) = (ar.v[wj.x as usize].x, ar.v[wk.x as usize].x, ar.v[e as usize].x);
            bnd = bnd - cb - db + eb;
            j += 1;
            k += 1;
            W { x: e, y: wj.y }
        };
        scratch.push(w);
        proof {
            scratch_push(s0, s1, w, from as int);
            lists_grow(s1.skip(from as int), ar1.choices@, ar.choices@, m.kids, f);
            lists_push(s1.skip(from as int), ar.choices@, m.kids, f, w);
            f = t + 1;
        }
    }
    proof {
        reveal(split);
        none_before(wa, ar0.choices@, x.kids, j as int, f, cells);
        none_before(wb, ar0.choices@, y.kids, k as int, f, cells);
        merge_kids(x, y, f, cells, cells);
        lists_end(scratch@.skip(from as int), ar.choices@, m.kids, f);
        merge_end(x, y, cells);
    }
    let ghost ar2 = *ar;
    let r = add_sum(ar, scratch, from, points, bnd, Ghost(m))?;
    proof { grows_trans(ar0, ar2, *ar); }
    Some(r)
}
proof fn merge_start(ar: Arena, x: Sum, y: Sum, wa: Seq<W>, wb: Seq<W>)
    requires ar.ok(), wf(x, ar.cells@), wf(y, ar.cells@), lists(wa, ar.choices@, x.kids), lists(wb, ar.choices@, y.kids)
    ensures split(wa, 0, 0), split(wb, 0, 0), merge(x, y).kids.len() == ar.cells@, merge(x, y).points == x.points + y.points, ar.cells@ <= 32, partial_bound(x, y, 0) == bound(x) + bound(y), grows(ar, ar),
        lists_to(Seq::<W>::empty(), ar.choices@, merge(x, y).kids, 0),
        wa.len() == 0 && wb.len() == 0 && x.points + y.points <= LEAVES ==> ar.sums@.contains_key(x.points + y.points) && ar.sums@[x.points + y.points] == merge(x, y),
{
    reveal(arena_ok);
    let cells = ar.cells@;
    if wa.len() == 0 && wb.len() == 0 && x.points + y.points <= LEAVES {
        none_before(wa, ar.choices@, x.kids, 0, 0, cells);
        none_before(wb, ar.choices@, y.kids, 0, 0, cells);
        merge_kids(x, y, 0, cells, cells);
        assert(merge(x, y).kids =~= leaf(x.points + y.points, cells).kids);
        assert(ar.sums@.contains_key(x.points + y.points));
    }
}
proof fn merge_end(x: Sum, y: Sum, cells: nat)
    requires wf(x, cells), wf(y, cells)
    ensures wf(merge(x, y), cells), partial_bound(x, y, cells) == bound(merge(x, y))
{ merge_wf(x, y, cells); }
// merge_orderly_choice_children.
fn merge_choices(ar: &mut Arena, scratch: &mut Vec<W>, a: u32, b: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_choice(a), old(ar).has_choice(b), cbound(old(ar).choice(a)) + cbound(old(ar).choice(b)) <= LIMIT
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_choice(r->0) && final(ar).choice(r->0) == cmerge(old(ar).choice(a), old(ar).choice(b)) && final(scratch)@ == old(scratch)@
    decreases old(ar).choice(a), 1nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(split); hide(grows);
    let ghost ar0 = *ar;
    let ghost (x, y, cells) = (ar.choice(a), ar.choice(b), ar.cells@);
    let ghost m = cmerge(x, y);
    proof { choice_facts(ar0, a); choice_facts(ar0, b); }
    let (ha, hb) = (ar.v[a as usize], ar.v[b as usize]);
    let (an, bn) = (ha.y as usize, hb.y as usize);
    let ghost (wa, wb) = (kw(ar0.v@, a as nat, an as nat), kw(ar0.v@, b as nat, bn as nat));
    let from = scratch.len();
    let ghost s0 = scratch@;
    proof { cmerge_start(ar0, x, y, wa, wb); assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= Seq::empty()); }
    let (mut j, mut k, mut bnd) = (0usize, 0usize, 0u32);
    let ghost mut f: nat = 0;
    while j < an || k < bn
        invariant
            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_choice(a), ar0.has_choice(b), x == ar0.choice(a), y == ar0.choice(b), cells == ar0.cells@, m == cmerge(x, y), m.kids.len() == 32,
            ar0 == *old(ar), cwf(x, cells), cwf(y, cells), x.kids.len() == 32, y.kids.len() == 32, cbound(x) + cbound(y) <= LIMIT,
            wa == kw(ar0.v@, a as nat, an as nat), wb == kw(ar0.v@, b as nat, bn as nat), wa.len() == an, wb.len() == bn, a + 1 + an <= ar0.v@.len(), b + 1 + bn <= ar0.v@.len(),
            lists(wa, ar0.sums@, x.kids), lists(wb, ar0.sums@, y.kids), split(wa, j as int, f), split(wb, k as int, f), j <= an <= 32, k <= bn <= 32, f <= 32,
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists_to(scratch@.skip(from as int), ar.sums@, m.kids, f),
            bnd == cbound_upto(m, f),
        decreases an - j + bn - k
    {
        let ghost ar1 = *ar;
        let ghost s1 = scratch@;
        let ghost t = min_tag(wa, j as int, wb, k as int, 32);
        proof { reveal(grows); reveal(split); next_tag(wa, x.kids, j as int, wb, y.kids, k as int, f, ar0.sums@); cmerge_kids(x, y, f, t, cells); reveal(lists_to); }
        let wj = if j < an { ar.v[a as usize + 1 + j] } else { W { x: 0, y: 64 } };
        let wk = if k < bn { ar.v[b as usize + 1 + k] } else { W { x: 0, y: 64 } };
        assert(j < an ==> wj == wa[j as int]);
        assert(k < bn ==> wk == wb[k as int]);
        let w = if wj.y < wk.y {
            j += 1;
            wj
        } else if wk.y < wj.y {
            k += 1;
            wk
        } else {
            assert(x.kids[t as int] == Some(ar0.sum(wj.x)));
            let e = merge_sums(ar, scratch, wj.x, wk.x)?;
            proof { grows_trans(ar0, ar1, *ar); }
            j += 1;
            k += 1;
            W { x: e, y: wj.y }
        };
        assert(ar.has_sum(w.x) && m.kids[t as int] == Some(ar.sum(w.x)));
        proof { sum_facts(*ar, w.x); }
        let kb = ar.v[w.x as usize].x;
        proof { cbound_next(m, t); }
        if kb > bnd { bnd = kb; }
        scratch.push(w);
        proof {
            scratch_push(s0, s1, w, from as int);
            lists_grow(s1.skip(from as int), ar1.sums@, ar.sums@, m.kids, f);
            lists_push(s1.skip(from as int), ar.sums@, m.kids, f, w);
            f = t + 1;
        }
    }
    proof {
        reveal(split);
        none_before(wa, ar0.sums@, x.kids, j as int, f, 32);
        none_before(wb, ar0.sums@, y.kids, k as int, f, 32);
        cmerge_kids(x, y, f, 32, cells);
        lists_end(scratch@.skip(from as int), ar.sums@, m.kids, f);
        cmerge_end(x, y, cells);
        reveal(grows);
    }
    let ghost ar2 = *ar;
    let r = add_choice(ar, scratch, from, bnd, Ghost(m))?;
    proof { grows_trans(ar0, ar2, *ar); }
    Some(r)
}
proof fn cmerge_start(ar: Arena, x: Choice, y: Choice, wa: Seq<W>, wb: Seq<W>)
    requires x.kids.len() == 32, y.kids.len() == 32
    ensures split(wa, 0, 0), split(wb, 0, 0), cmerge(x, y).kids.len() == 32, cbound_upto(cmerge(x, y), 0) == 0, grows(ar, ar), lists_to(Seq::<W>::empty(), ar.sums@, cmerge(x, y).kids, 0)
{}
proof fn cmerge_end(x: Choice, y: Choice, cells: nat)
    requires cwf(x, cells), cwf(y, cells), x.kids.len() == 32, y.kids.len() == 32
    ensures cwf(cmerge(x, y), cells), cbound_upto(cmerge(x, y), 32) == cbound(cmerge(x, y)), cbound(cmerge(x, y)) <= cbound(x) + cbound(y)
{ cmerge_wf(x, y, cells); cmerge_bound(x, y, cells); }

// The node without its choice on one cell.
fn drop_cell(ar: &mut Arena, scratch: &mut Vec<W>, s: u32, cell: u32, top: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(s), cell < old(ar).cells@, old(ar).has_choice(top), old(ar).sum(s).kids[cell as int] == Some(old(ar).choice(top))
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == without(old(ar).sum(s), cell as int) && final(scratch)@ == old(scratch)@
        && bound(final(ar).sum(r->0)) + cbound(old(ar).choice(top)) == bound(old(ar).sum(s))
{
    hide(wf); hide(cwf); hide(bound); hide(cbound); hide(lists_to); hide(split); hide(grows);
    let ghost (ar0, x, cells) = (*ar, ar.sum(s), ar.cells@);
    let ghost m = without(x, cell as int);
    proof { sum_facts(ar0, s); choice_facts(ar0, top); without_wf(x, cell as int, cells); without_facts(x, cell as int); reveal(split); reveal(lists_to); }
    let h = ar.v[s as usize];
    let n = (h.y % 64) as usize;
    let ghost ws = kw(ar0.v@, s as nat, n as nat);
    let from = scratch.len();
    let ghost s0 = scratch@;
    proof { assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= Seq::empty()); }
    let mut j = 0;
    let ghost mut f: nat = 0;
    while j < n
        invariant
            ar0 == *ar, ar0.ok(), m == without(x, cell as int), x.kids.len() == cells, m.kids.len() == cells, cell < cells, s + 1 + n <= ar0.v@.len(),
            ws == kw(ar0.v@, s as nat, n as nat), ws.len() == n, lists(ws, ar0.choices@, x.kids), split(ws, j as int, f), j <= n <= 32, f <= cells,
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists_to(scratch@.skip(from as int), ar0.choices@, m.kids, f),
        decreases n - j
    {
        let w = ar.v[s as usize + 1 + j];
        assert(w == ws[j as int]);
        let ghost s1 = scratch@;
        proof { reveal(lists_to); assert(ws[j as int].y < cells); assert(ws[j as int].y >= f) by { reveal(split); } none_before(ws, ar0.choices@, x.kids, j as int, f, w.y as nat); split_next(ws, j as int, f, w.y as nat); }
        assert(forall|c: int| f <= c < w.y ==> #[trigger] m.kids[c] is None) by { assert forall|c: int| f <= c < w.y implies #[trigger] m.kids[c] is None by { assert(x.kids[c] is None); } }
        if w.y != cell {
            scratch.push(w);
            proof { scratch_push(s0, s1, w, from as int); lists_push(s1.skip(from as int), ar0.choices@, m.kids, f, w); }
        } else {
            proof { assert(m.kids[cell as int] is None); }
        }
        proof { f = (w.y + 1) as nat; }
        j += 1;
    }
    proof {
        none_before(ws, ar0.choices@, x.kids, j as int, f, cells);
        assert forall|c: int| f <= c < cells implies #[trigger] m.kids[c] is None by { assert(x.kids[c] is None); }
        lists_end(scratch@.skip(from as int), ar0.choices@, m.kids, f);
    }
    let tb = ar.v[top as usize].x;
    let r = add_sum(ar, scratch, from, h.y / 64, h.x - tb, Ghost(m));
    r
}
proof fn without_facts(s: Sum, cell: int)
    requires 0 <= cell < s.kids.len(), s.kids[cell] is Some
    ensures bound(without(s, cell)) + cbound(s.kids[cell]->0) == bound(s)
{ without_bound(s, cell, s.kids.len()); }
// OrderlyForceCell: the tree for the boards with letter l on this cell.
pub fn force_node(ar: &mut Arena, scratch: &mut Vec<W>, s: u32, cell: u32, l: u32) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(s), cell < old(ar).cells@
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(ar).sum(r->0) == force(old(ar).sum(s), cell as int, l as int) && final(scratch)@ == old(scratch)@
{
    hide(merge); hide(wf); hide(cwf); hide(bound); hide(cbound);
    let ghost ar0 = *ar;
    let ghost x = ar.sum(s);
    proof { sum_facts(ar0, s); }
    let n = (ar.v[s as usize].y % 64) as usize;
    match find(&ar.v, s as usize + 1, n, cell) {
        None => { assert(x.kids[cell as int] is None); Some(s) },
        Some(top) => {
            proof { choice_facts(ar0, top); }
            let w = drop_cell(ar, scratch, s, cell, top)?;
            assert(ar.choice(top) == ar0.choice(top));
            match kid_of(ar, top, l) {
                None => Some(w),
                Some(k) => {
                    let ghost ar1 = *ar;
                    proof { cbound_covers(ar.choice(top), l as nat, 32); assert(cbound(ar.choice(top)) == cbound_upto(ar.choice(top), 32)) by { reveal(cbound); } }
                    let r = merge_sums(ar, scratch, k, w)?;
                    proof { grows_trans(ar0, ar1, *ar); }
                    Some(r)
                }
            }
        }
    }
}
}
