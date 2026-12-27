use crate::arena::*;
use crate::breaker::break_tree;
use crate::dedup::{build_index, covers, has_word, keeps_words, Index};
use crate::build::{boggle_path, boggle_score, boggle_score_upto, cares, cells_of, choice_at, class_ok, dead_scores_nothing, found, found_counts, fresh_cell, from_path, gain, game_ok, entry_ok, letters, look, multi_from, multi_nbrs, multi_score, multi_upto, next_nbr, nv, on_board, on_board_any_order, on_board_push, partial, path_in, picks, positions, push_partial, put, put_bound, same_pairs, sizes, sorted_path, spell, spell_on_board, supported, trie_child, trie_ok, update_bound, update_score, value, value_mono, value_upto, word_of, Cells, Dict, Path, TrieN, Word};
use crate::trees::{bound, bv, cbound, cbound_upto, corderly, cscore, cwf, in_class, is_order, listed, max, orderly, score, score_upto, wf, Choice, Found, Sum};
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------------------
// Building a tree the way the C++ does: list every path, sort the list, drop repeats, then
// write each node once.

// A path packed into 16 bytes, first cell in the top byte. Each byte is 0 for the end of the
// path, or 1 + an index into `codes`, which has every (cell, letter) pair in the class.
#[derive(Clone, Copy)]
pub struct Rec { pub key: u128, pub id: u32, pub points: u32 }
pub type Codes = Seq<(u8, u8)>;

pub open spec fn digit(key: u128, i: int) -> nat { if 0 <= i < 16 { ((key >> ((120 - 8 * i) as u128)) & 0xff) as nat } else { 0 } }
pub open spec fn pair(codes: Codes, d: nat) -> (nat, nat) { (codes[d - 1].0 as nat, codes[d - 1].1 as nat) }
// The path from byte i on.
pub open spec fn path_from(key: u128, i: nat, codes: Codes) -> Path decreases 16 - i {
    if i >= 16 || digit(key, i as int) == 0 { seq![] } else { seq![pair(codes, digit(key, i as int))] + path_from(key, i + 1, codes) }
}
#[inline(always)]
pub fn byte(key: u128, i: usize) -> (r: usize)
    requires i <= 16
    ensures r == digit(key, i as int), r < 256
{
    if i == 16 { return 0; }
    let s = (120 - 8 * i) as u128;
    let d = (key >> s) & 0xff;
    assert((key >> s) & 0xff < 256) by (bit_vector);
    d as usize
}
proof fn set_byte(key: u128, d: u128, s: u128, t: u128)
    requires d < 256, s <= 120, t <= 120, s % 8 == 0, t % 8 == 0, (key >> s) & 0xff == 0
    ensures ((key | (d << s)) >> t) & 0xff == (if s == t { d } else { (key >> t) & 0xff })
{
    assert(((key | (d << s)) >> t) & 0xff == (if s == t { d } else { (key >> t) & 0xff })) by (bit_vector)
        requires d < 256, s <= 120, t <= 120, s % 8 == 0, t % 8 == 0, (key >> s) & 0xff == 0;
}
// The key's bytes spell out q.
pub open spec fn encodes(key: u128, q: Path, codes: Codes) -> bool {
    q.len() <= 16 && (forall|j: int| 0 <= j < q.len() ==> #[trigger] digit(key, j) != 0 && pair(codes, digit(key, j)) == q[j]) && forall|j: int| q.len() <= j < 16 ==> #[trigger] digit(key, j) == 0
}
proof fn encoded_path(key: u128, q: Path, codes: Codes, i: nat)
    requires encodes(key, q, codes), i <= q.len()
    ensures path_from(key, i, codes) == q.skip(i as int)
    decreases 16 - i
{
    if i < q.len() {
        assert(digit(key, i as int) != 0);
        encoded_path(key, q, codes, i + 1);
        assert(path_from(key, i, codes) =~= q.skip(i as int)) by { assert(q.skip(i as int) =~= seq![q[i as int]] + q.skip(i as int + 1)); }
    } else {
        if i < 16 { assert(digit(key, i as int) == 0); }
        assert(q.skip(i as int) =~= seq![]);
    }
}
proof fn encode_push(key: u128, d: u8, q: Path, codes: Codes)
    requires encodes(key, q, codes), q.len() < 16, d != 0
    ensures encodes(key | ((d as u128) << ((120 - 8 * q.len()) as u128)), q.push(pair(codes, d as nat)), codes)
{
    let n = q.len() as int;
    let s = (120 - 8 * n) as u128;
    let k2 = key | ((d as u128) << s);
    assert(digit(key, n) == 0);
    assert forall|j: int| 0 <= j < 16 implies #[trigger] digit(k2, j) == (if j == n { d as nat } else { digit(key, j) }) by { set_byte(key, d as u128, s, (120 - 8 * j) as u128); }
    let q2 = q.push(pair(codes, d as nat));
    assert forall|j: int| 0 <= j < q2.len() implies #[trigger] digit(k2, j) != 0 && pair(codes, digit(k2, j)) == q2[j] by { if j < n { assert(digit(key, j) != 0); assert(q2[j] == q[j]); } }
    assert forall|j: int| q2.len() <= j < 16 implies #[trigger] digit(k2, j) == 0 by { assert(digit(key, j) == 0); }
}

// ---------------------------------------------------------------------------
// Adding something up over a list.
pub open spec fn tot(rs: Seq<Rec>, g: spec_fn(Rec) -> nat) -> nat decreases rs.len() { if rs.len() == 0 { 0 } else { tot(rs.drop_last(), g) + g(rs.last()) } }
proof fn tot_update(rs: Seq<Rec>, i: int, x: Rec, g: spec_fn(Rec) -> nat)
    requires 0 <= i < rs.len()
    ensures tot(rs.update(i, x), g) + g(rs[i]) == tot(rs, g) + g(x)
    decreases rs.len()
{
    let u = rs.update(i, x);
    if i == rs.len() - 1 { assert(u.drop_last() =~= rs.drop_last()); } else { assert(u.drop_last() =~= rs.drop_last().update(i, x)); tot_update(rs.drop_last(), i, x, g); }
}
pub proof fn tot_has(rs: Seq<Rec>, i: int, g: spec_fn(Rec) -> nat)
    requires 0 <= i < rs.len()
    ensures tot(rs, g) >= g(rs[i])
    decreases rs.len()
{ if i < rs.len() - 1 { assert(rs.drop_last()[i] == rs[i]); tot_has(rs.drop_last(), i, g); } }
pub proof fn tot_finds(rs: Seq<Rec>, g: spec_fn(Rec) -> nat) -> (i: int)
    requires tot(rs, g) > 0
    ensures 0 <= i < rs.len(), g(rs[i]) > 0
    decreases rs.len()
{ if g(rs.last()) > 0 { rs.len() - 1 } else { let i = tot_finds(rs.drop_last(), g); assert(rs.drop_last()[i] == rs[i]); i } }
pub proof fn tot_concat(a: Seq<Rec>, b: Seq<Rec>, g: spec_fn(Rec) -> nat)
    ensures tot(a + b, g) == tot(a, g) + tot(b, g)
    decreases b.len()
{ if b.len() == 0 { assert(a + b =~= a); } else { assert((a + b).drop_last() =~= a + b.drop_last()); tot_concat(a, b.drop_last(), g); } }
pub proof fn tot_split(rs: Seq<Rec>, a: int, b: int, c: int, g: spec_fn(Rec) -> nat)
    requires 0 <= a <= b <= c <= rs.len()
    ensures tot(rs.subrange(a, c), g) == tot(rs.subrange(a, b), g) + tot(rs.subrange(b, c), g)
{ assert(rs.subrange(a, c) =~= rs.subrange(a, b) + rs.subrange(b, c)); tot_concat(rs.subrange(a, b), rs.subrange(b, c), g); }
proof fn tot_adds(rs: Seq<Rec>, g: spec_fn(Rec) -> nat, h: spec_fn(Rec) -> nat, sum: spec_fn(Rec) -> nat)
    requires forall|i: int| 0 <= i < rs.len() ==> sum(#[trigger] rs[i]) == g(rs[i]) + h(rs[i])
    ensures tot(rs, sum) == tot(rs, g) + tot(rs, h)
    decreases rs.len()
{
    if rs.len() > 0 {
        assert(rs[rs.len() - 1] == rs.last());
        assert forall|i: int| 0 <= i < rs.drop_last().len() implies sum(#[trigger] rs.drop_last()[i]) == g(rs.drop_last()[i]) + h(rs.drop_last()[i]) by { assert(rs.drop_last()[i] == rs[i]); }
        tot_adds(rs.drop_last(), g, h, sum);
    }
}
pub proof fn tot_same(rs: Seq<Rec>, g: spec_fn(Rec) -> nat, h: spec_fn(Rec) -> nat)
    requires forall|i: int| 0 <= i < rs.len() ==> g(#[trigger] rs[i]) == h(rs[i])
    ensures tot(rs, g) == tot(rs, h)
{ tot_adds(rs, h, |r: Rec| 0nat, g); tot_zero(rs, |r: Rec| 0nat); }
pub proof fn tot_zero(rs: Seq<Rec>, g: spec_fn(Rec) -> nat)
    requires forall|i: int| 0 <= i < rs.len() ==> g(#[trigger] rs[i]) == 0
    ensures tot(rs, g) == 0
{ if tot(rs, g) > 0 { let i = tot_finds(rs, g); } }

// ---------------------------------------------------------------------------
// Sorting. What's proved is that nothing is lost, added or changed: every total is the same.
// Nothing here says that the list ends up in order. The builder checks that as it goes, and
// gives up if it isn't.
pub open spec fn same_totals(a: Seq<Rec>, b: Seq<Rec>) -> bool { a.len() == b.len() && forall|g: spec_fn(Rec) -> nat| #[trigger] tot(a, g) == tot(b, g) }

#[inline(always)]
fn swap(v: &mut Vec<Rec>, i: usize, j: usize)
    requires i < old(v)@.len(), j < old(v)@.len()
    ensures same_totals(final(v)@, old(v)@)
{
    let ghost v0 = v@;
    let (x, y) = (v[i], v[j]);
    v[i] = y;
    let ghost v1 = v@;
    v[j] = x;
    proof {
        assert forall|g: spec_fn(Rec) -> nat| #[trigger] tot(v@, g) == tot(v0, g) by { tot_update(v0, i as int, y, g); tot_update(v1, j as int, x, g); if i == j { assert(v@ =~= v0); } }
    }
}
#[inline(always)]
fn less(a: &Rec, b: &Rec) -> bool { a.key < b.key || (a.key == b.key && a.id < b.id) }
// Quicksort for v[lo..hi].
pub fn sort(v: &mut Vec<Rec>, lo: usize, hi: usize)
    requires lo <= hi <= old(v)@.len()
    ensures same_totals(final(v)@, old(v)@)
    decreases hi - lo
{
    let ghost v0 = v@;
    if hi - lo <= 16 {
        let mut i = lo;
        while i < hi
            invariant lo <= i <= hi <= v@.len(), same_totals(v@, v0),
            decreases hi - i
        {
            let mut j = i;
            while j > lo && less(&v[j], &v[j - 1])
                invariant lo <= j <= i < hi <= v@.len(), same_totals(v@, v0),
                decreases j
            { swap(v, j, j - 1); j -= 1; }
            i += 1;
        }
        return;
    }
    let mid = lo + (hi - lo) / 2;
    if less(&v[mid], &v[lo]) { swap(v, mid, lo); }
    if less(&v[hi - 1], &v[mid]) { swap(v, hi - 1, mid); if less(&v[mid], &v[lo]) { swap(v, mid, lo); } }
    let p = v[mid];
    let mut i = lo;
    let mut j = hi;
    // v[lo..i] is at most p, and v[j..hi] is at least p.
    while i < j
        invariant lo <= i <= hi, lo <= j <= hi, hi <= v@.len(), same_totals(v@, v0),
        decreases j - i
    {
        if less(&v[i], &p) { i += 1; } else if less(&p, &v[j - 1]) { j -= 1; } else {
            if i + 1 >= j { break; }
            swap(v, i, j - 1);
            i += 1;
            j -= 1;
        }
    }
    let m = if i > lo { i } else { lo + 1 };
    if m >= hi { return; }
    sort(v, lo, m);
    sort(v, m, hi);
}
fn same_rec(a: &Rec, b: &Rec) -> (r: bool)
    ensures r == (*a == *b)
{ a.key == b.key && a.id == b.id && a.points == b.points }
// Of each run of equal records, keep one.
fn drop_runs(v: &mut Vec<Rec>)
    ensures forall|g: spec_fn(Rec) -> nat| #[trigger] tot(final(v)@, g) <= tot(old(v)@, g) && (tot(old(v)@, g) > 0 ==> tot(final(v)@, g) > 0)
{
    let n = v.len();
    if n == 0 { return; }
    let ghost v0 = v@;
    let mut w: usize = 1;
    let mut r: usize = 1;
    proof { assert(v@.take(1) =~= v0.take(1)); }
    while r < n
        invariant 1 <= w <= r <= n, n == v@.len(), n == v0.len(), forall|k: int| r <= k < n ==> #[trigger] v@[k] == v0[k],
            forall|g: spec_fn(Rec) -> nat| #[trigger] tot(v@.take(w as int), g) <= tot(v0.take(r as int), g), forall|g: spec_fn(Rec) -> nat| #[trigger] tot(v0.take(r as int), g) > 0 ==> tot(v@.take(w as int), g) > 0,
        decreases n - r
    {
        let ghost v1 = v@;
        let ghost w0 = w;
        let x = v[r];
        assert(x == v0[r as int]);
        let ghost last = v@[w - 1];
        if !same_rec(&x, &v[w - 1]) {
            v[w] = x;
            w += 1;
        }
        proof {
            let (a, b) = (v0.take(r + 1), v0.take(r as int));
            assert(a.drop_last() =~= b && a.last() == x);
            let (c, d) = (v@.take(w as int), v1.take(w0 as int));
            assert(d[w0 - 1] == last);
            if w > w0 { assert(c.drop_last() =~= d && c.last() == x); } else { assert(c =~= d); }
            assert forall|g: spec_fn(Rec) -> nat| #[trigger] tot(c, g) <= tot(a, g) by { assert(tot(d, g) <= tot(b, g)); }
            assert forall|g: spec_fn(Rec) -> nat| #[trigger] tot(a, g) > 0 implies tot(c, g) > 0 by { assert(tot(b, g) > 0 ==> tot(d, g) > 0); if w == w0 { tot_has(d, w0 - 1, g); } }
        }
        r += 1;
    }
    v.truncate(w);
    proof {
        assert(v0.take(r as int) =~= v0);
        assert forall|g: spec_fn(Rec) -> nat| #[trigger] tot(v@, g) <= tot(v0, g) && (tot(v0, g) > 0 ==> tot(v@, g) > 0) by { assert(tot(v0.take(r as int), g) == tot(v0, g)); }
    }
}

// ---------------------------------------------------------------------------
// The tree for a sorted list. byte i says which cell and letter comes next, so a node at depth i
// is a run of records, and its children are the runs where that byte is the same.

// What a record is worth on board b, if only byte i on matters.
pub open spec fn worth(b: Seq<nat>, i: nat, codes: Codes) -> spec_fn(Rec) -> nat { |r: Rec| gain(on_board(path_from(r.key, i, codes), b), r.points as nat) }
pub open spec fn fits(p: Path, pos: Seq<nat>, d: nat, cells: nat) -> bool { path_in(p, cells) && (forall|j: int| 0 <= j < p.len() ==> (#[trigger] p[j]).1 < 32) && sorted_path(p, pos, d) }
pub open spec fn all_fit(rs: Seq<Rec>, i: nat, codes: Codes, pos: Seq<nat>, d: nat, cells: nat) -> bool { forall|q: int| 0 <= q < rs.len() ==> fits(path_from((#[trigger] rs[q]).key, i, codes), pos, d, cells) }
pub open spec fn starts(r: Rec, i: nat, codes: Codes, cell: nat) -> bool { 0 < digit(r.key, i as int) <= codes.len() && pair(codes, digit(r.key, i as int)).0 == cell }

pub proof fn step_down(r: Rec, i: nat, codes: Codes, pos: Seq<nat>, d: nat, cells: nat)
    requires digit(r.key, i as int) != 0, fits(path_from(r.key, i, codes), pos, d, cells)
    ensures ({
        let (c, l) = pair(codes, digit(r.key, i as int));
        i < 16 && c < cells && l < 32 && pos[c as int] >= d && fits(path_from(r.key, i + 1, codes), pos, pos[c as int] + 1, cells)
            && forall|b: Seq<nat>| #[trigger] worth(b, i, codes)(r) == (if b[c as int] == l { worth(b, i + 1, codes)(r) } else { 0 })
    })
{
    let x = pair(codes, digit(r.key, i as int));
    let p = path_from(r.key, i, codes);
    let q = path_from(r.key, i + 1, codes);
    assert(p == seq![x] + q);
    assert(p[0] == x);
    assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).0 < cells && q[j].1 < 32 && pos[q[j].0 as int] >= pos[x.0 as int] + 1 by { assert(p[j + 1] == q[j]); assert(pos[p[0].0 as int] < pos[p[j + 1].0 as int]); }
    assert forall|j: int, k: int| 0 <= j < k < q.len() implies pos[(#[trigger] q[j]).0 as int] < pos[(#[trigger] q[k]).0 as int] by { assert(p[j + 1] == q[j] && p[k + 1] == q[k]); }
    assert forall|b: Seq<nat>| #[trigger] worth(b, i, codes)(r) == (if b[x.0 as int] == x.1 { worth(b, i + 1, codes)(r) } else { 0 }) by {
        if on_board(p, b) { assert(b[p[0].0 as int] == p[0].1); assert forall|j: int| 0 <= j < q.len() implies b[(#[trigger] q[j]).0 as int] == q[j].1 by { assert(p[j + 1] == q[j]); } }
        if b[x.0 as int] == x.1 && on_board(q, b) { assert forall|j: int| 0 <= j < p.len() implies b[(#[trigger] p[j]).0 as int] == p[j].1 by { if j > 0 { assert(p[j] == q[j - 1]); } } }
    }
}
// Giving a node a child that it didn't have.
pub open spec fn with_kid(s: Sum, cell: int, c: Choice) -> Sum { Sum { points: s.points, kids: s.kids.update(cell, Some(c)) } }
pub proof fn with_kid_facts(s: Sum, cell: int, c: Choice, cells: nat, pos: Seq<nat>, d: nat)
    requires wf(s, cells), 0 <= cell < cells, s.kids[cell] is None, cwf(c, cells), orderly(s, pos, d), pos[cell] >= d, corderly(c, pos, pos[cell])
    ensures wf(with_kid(s, cell, c), cells), orderly(with_kid(s, cell, c), pos, d), bound(with_kid(s, cell, c)) == bound(s) + cbound(c),
        forall|b: Seq<nat>| #[trigger] score(with_kid(s, cell, c), b) == score(s, b) + cscore(c, cell as nat, b),
{
    let t = with_kid(s, cell, c);
    assert forall|i: int| 0 <= i < t.kids.len() implies (match #[trigger] t.kids[i] { None => true, Some(k) => cwf(k, cells) && pos[i] >= d && corderly(k, pos, pos[i]) }) by { if i != cell { assert(t.kids[i] == s.kids[i]); } }
    update_bound(s, t, cell, cells);
    assert(choice_at(t, cell) == c);
    assert forall|b: Seq<nat>| #[trigger] score(t, b) == score(s, b) + cscore(c, cell as nat, b) by { update_score(s, t, cell, b, cells); }
}
pub open spec fn with_letter(c: Choice, l: int, s: Sum) -> Choice { Choice { kids: c.kids.update(l, Some(s)) } }
pub proof fn with_letter_facts(c: Choice, l: int, s: Sum, cells: nat, pos: Seq<nat>, p: nat)
    requires cwf(c, cells), c.kids.len() == 32, 0 <= l < 32, c.kids[l] is None, wf(s, cells), corderly(c, pos, p), orderly(s, pos, p + 1)
    ensures cwf(with_letter(c, l, s), cells), corderly(with_letter(c, l, s), pos, p), cbound(with_letter(c, l, s)) == max(cbound(c), bound(s)),
        forall|cell: nat, b: Seq<nat>| #[trigger] cscore(with_letter(c, l, s), cell, b) == cscore(c, cell, b) + (if b[cell as int] == l { score(s, b) } else { 0 }),
{
    let e = with_letter(c, l, s);
    assert forall|i: int| 0 <= i < e.kids.len() implies (match #[trigger] e.kids[i] { None => true, Some(k) => wf(k, cells) && orderly(k, pos, p + 1) }) by { if i != l { assert(e.kids[i] == c.kids[i]); } }
    assert(put(c, l as nat, s).kids =~= e.kids);
    put_bound(c, l as nat, s, 32);
}
pub open spec fn no_letters() -> Choice { Choice { kids: Seq::new(32, |i: int| None) } }
proof fn no_letters_bound(n: nat) requires n <= 32 ensures cbound_upto(no_letters(), n) == 0 decreases n { if n > 0 { no_letters_bound((n - 1) as nat); } }
pub proof fn leaf_score(p: nat, cells: nat, n: nat, b: Seq<nat>) requires n <= cells ensures score_upto(leaf(p, cells), b, n) == 0 decreases n { if n > 0 { leaf_score(p, cells, (n - 1) as nat, b); } }

pub proof fn one_bit_shift() ensures 0 < 1u64 << 0u64 { assert(0 < 1u64 << 0u64) by (bit_vector); }
fn build_sum(ar: &mut Arena, scratch: &mut Vec<u32>, recs: &Vec<Rec>, a: usize, b: usize, i: usize, codes: &Vec<(u8, u8)>, Ghost(pos): Ghost<Seq<nat>>, Ghost(d): Ghost<nat>) -> (r: Option<u32>)
    requires old(ar).ok(), a <= b <= recs@.len(), i <= 16, all_fit(recs@.subrange(a as int, b as int), i as nat, codes@, pos, d, old(ar).cells@)
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(scratch)@ == old(scratch)@ && orderly(final(ar).sum(r->0), pos, d)
        && forall|x: Seq<nat>| #[trigger] score(final(ar).sum(r->0), x) == tot(recs@.subrange(a as int, b as int), worth(x, i as nat, codes@)),
    decreases 16 - i, 1nat
{
    hide(wf); hide(cwf); hide(orderly); hide(corderly); hide(bound); hide(score); hide(lists_to); hide(fits); hide(worth);
    let ghost (ar0, s0, cells) = (*ar, scratch@, ar.cells@);
    let ghost (rs, cs, m) = (recs@, codes@, i as nat);
    let mut p = a;
    let mut points: u32 = 0;
    proof { assert(rs.subrange(a as int, a as int) =~= seq![]); }
    while p < b && byte(recs[p].key, i) == 0
        invariant a <= p <= b <= recs@.len(), rs == recs@, i <= 16, m == i, points <= LIMIT, forall|x: Seq<nat>| #[trigger] tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == points,
        decreases b - p
    {
        let here = recs[p].points;
        if here > LIMIT - points { return None; }
        proof {
            assert forall|x: Seq<nat>| #[trigger] tot(rs.subrange(a as int, p + 1), worth(x, m, cs)) == points + here by {
                let t = rs.subrange(a as int, p + 1);
                assert(t.drop_last() =~= rs.subrange(a as int, p as int));
                assert(t.last() == rs[p as int]);
                assert(tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == points);
                assert(path_from(rs[p as int].key, m, cs) =~= seq![]);
                assert(on_board(seq![], x));
                reveal(worth);
            }
        }
        points += here;
        p += 1;
    }
    let ghost mut s = leaf(points as nat, cells);
    proof {
        reveal(grows);
        leaf_facts(points as nat, cells, cells);
        assert(orderly(s, pos, d)) by { reveal(orderly); }
        assert forall|x: Seq<nat>| #[trigger] score(s, x) == points by { reveal(score); leaf_score(points as nat, cells, cells, x); }
        assert(cells <= 32 && (points <= LEAVES ==> ar.sums@.contains_key(2 * points as nat) && ar.sums@[2 * points as nat] == s)) by { reveal(arena_ok); if points <= LEAVES { assert(leaf_at(ar.sums@, points as nat, cells)); } }
    }
    if p == b && points <= LEAVES { return Some(points * 2); }
    let from = scratch.len();
    let mut bnd = points;
    let mut next: u32 = 0;
    let mut mask: u32 = 0;
    proof { no_bits(); one_bit_shift(); rank_all(0); assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= seq![]); reveal(lists_to); assert(s.kids.len() == cells); }
    while p < b
        invariant a <= p <= b <= recs@.len(), rs == recs@, cs == codes@, i <= 16, m == i, ar.ok(), grows(ar0, *ar), ar.cells@ == cells, cells <= 32, ar0 == *old(ar), all_fit(rs.subrange(a as int, b as int), m, cs, pos, d, cells),
            wf(s, cells), s.kids.len() == cells, s.points == points, bnd == bound(s), bnd <= LIMIT, orderly(s, pos, d), forall|x: Seq<nat>| #[trigger] score(s, x) == tot(rs.subrange(a as int, p as int), worth(x, m, cs)),
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists(scratch@.skip(from as int), ar.choices@, s.kids, mask), forall|c: int| next <= c < cells ==> #[trigger] s.kids[c] is None,
            has(mask, s.kids), (mask as u64) < (1u64 << (next as u64)),
        decreases b - p
    {
        let t = byte(recs[p].key, i);
        // The list isn't sorted. This doesn't happen, but nothing proves that.
        if t == 0 || t > codes.len() { return None; }
        let cell = codes[t - 1].0;
        if (cell as u32) < next { return None; }
        let mut e = p + 1;
        while e < b && { let u = byte(recs[e].key, i); u == t || (u != 0 && u <= codes.len() && codes[u - 1].0 == cell) }
            invariant a <= p < e <= b <= recs@.len(), rs == recs@, cs == codes@, i <= 16, m == i, 0 < t <= cs.len(), cell == cs[t - 1].0, forall|q: int| p <= q < e ==> starts(#[trigger] rs[q], m, cs, cell as nat),
            decreases b - e
        { e += 1; }
        let ghost (ar1, s1, sub) = (*ar, scratch@, rs.subrange(p as int, e as int));
        proof {
            assert(rs.subrange(a as int, b as int)[p - a] == rs[p as int]);
            assert(starts(rs[p as int], m, cs, cell as nat));
            step_down(rs[p as int], m, cs, pos, d, cells);
            assert forall|q: int| 0 <= q < sub.len() implies fits(path_from((#[trigger] sub[q]).key, m, cs), pos, d, cells) && starts(sub[q], m, cs, cell as nat) by { assert(sub[q] == rs[p + q]); assert(rs.subrange(a as int, b as int)[p + q - a] == rs[p + q]); }
        }
        let c = build_choice(ar, scratch, recs, p, e, i, cell, codes, Ghost(pos), Ghost(d))?;
        let ghost cc = ar.choice(c);
        proof { choice_facts(*ar, c); with_kid_facts(s, cell as int, cc, cells, pos, d); grows_trans(ar0, ar1, *ar); }
        let cb = ar.v[c as usize];
        if cb > LIMIT - bnd { return None; }
        bnd += cb;
        let w = c;
        scratch.push(w);
        let ghost m0 = mask;
        proof { bit_on(mask, next, cell as u32); }
        mask = mask | (1u32 << (cell as u32));
        next = cell as u32 + 1;
        proof {
            let ghost before = s;
            scratch_push(s0, s1, w, from as int);
            lists_grow(s1.skip(from as int), ar1.choices@, ar.choices@, s.kids, m0, 32);
            assert(before.kids[cell as int] is None);
            assert forall|i: nat| i >= cell implies !#[trigger] bit(m0, i) by { assert(bit(m0, i) == (i < s.kids.len() && s.kids[i as int] is Some)); }
            lists_add(s1.skip(from as int), ar.choices@, s.kids, m0, mask, cell as nat, w);
            s = with_kid(s, cell as int, cc);
            assert forall|x: Seq<nat>| #[trigger] score(s, x) == tot(rs.subrange(a as int, e as int), worth(x, m, cs)) by {
                tot_split(rs, a as int, p as int, e as int, worth(x, m, cs));
                assert(score(before, x) == tot(rs.subrange(a as int, p as int), worth(x, m, cs)));
                assert(cscore(cc, cell as nat, x) == tot(sub, worth(x, m, cs)));
            }
        }
        p = e;
    }
    let ghost ar2 = *ar;
    let r = add_sum(ar, scratch, from, points, mask, bnd, Ghost(s))?;
    proof { grows_trans(ar0, ar2, *ar); }
    Some(r)
}
fn build_choice(ar: &mut Arena, scratch: &mut Vec<u32>, recs: &Vec<Rec>, a: usize, b: usize, i: usize, cell: u8, codes: &Vec<(u8, u8)>, Ghost(pos): Ghost<Seq<nat>>, Ghost(d): Ghost<nat>) -> (r: Option<u32>)
    requires old(ar).ok(), a <= b <= recs@.len(), i < 16, all_fit(recs@.subrange(a as int, b as int), i as nat, codes@, pos, d, old(ar).cells@),
        forall|q: int| 0 <= q < b - a ==> starts(#[trigger] recs@.subrange(a as int, b as int)[q], i as nat, codes@, cell as nat),
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_choice(r->0) && final(scratch)@ == old(scratch)@ && corderly(final(ar).choice(r->0), pos, pos[cell as int])
        && forall|x: Seq<nat>| #[trigger] cscore(final(ar).choice(r->0), cell as nat, x) == tot(recs@.subrange(a as int, b as int), worth(x, i as nat, codes@)),
    decreases 16 - i, 0nat
{
    hide(wf); hide(cwf); hide(orderly); hide(corderly); hide(bound); hide(cbound); hide(score); hide(cscore); hide(lists_to); hide(fits); hide(worth);
    let ghost (ar0, s0, cells) = (*ar, scratch@, ar.cells@);
    let ghost (rs, cs, m, whole) = (recs@, codes@, i as nat, recs@.subrange(a as int, b as int));
    let ghost mut s = no_letters();
    let from = scratch.len();
    let mut p = a;
    let mut bnd: u32 = 0;
    let mut next: u32 = 0;
    let mut mask: u32 = 0;
    proof {
        no_bits(); one_bit_shift(); rank_all(0);
        reveal(grows); reveal(lists_to);
        assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= seq![]); assert(rs.subrange(a as int, a as int) =~= seq![]);
        no_letters_facts(cells, pos, pos[cell as int]);
    }
    while p < b
        invariant a <= p <= b <= recs@.len(), rs == recs@, cs == codes@, i < 16, m == i, ar.ok(), grows(ar0, *ar), ar.cells@ == cells, ar0 == *old(ar), whole == rs.subrange(a as int, b as int), all_fit(whole, m, cs, pos, d, cells),
            forall|q: int| 0 <= q < b - a ==> starts(#[trigger] whole[q], m, cs, cell as nat),
            cwf(s, cells), s.kids.len() == 32, bnd == cbound(s), bnd <= LIMIT, corderly(s, pos, pos[cell as int]), forall|x: Seq<nat>| #[trigger] cscore(s, cell as nat, x) == tot(rs.subrange(a as int, p as int), worth(x, m, cs)),
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists(scratch@.skip(from as int), ar.sums@, s.kids, mask), forall|c: int| next <= c < 32 ==> #[trigger] s.kids[c] is None,
            has(mask, s.kids), (mask as u64) < (1u64 << (next as u64)),
        decreases b - p
    {
        let t = byte(recs[p].key, i);
        proof { assert(whole[p - a] == rs[p as int]); step_down(rs[p as int], m, cs, pos, d, cells); }
        let l = codes[t - 1].1;
        if (l as u32) < next { return None; }
        let mut e = p + 1;
        while e < b && byte(recs[e].key, i) == t
            invariant a <= p < e <= b <= recs@.len(), rs == recs@, i < 16, m == i, forall|q: int| p <= q < e ==> digit((#[trigger] rs[q]).key, m as int) == t,
            decreases b - e
        { e += 1; }
        let ghost (ar1, s1, sub) = (*ar, scratch@, rs.subrange(p as int, e as int));
        let ghost pc = pos[cell as int];
        proof {
            assert forall|q: int| 0 <= q < sub.len() implies fits(path_from((#[trigger] sub[q]).key, m + 1, cs), pos, pc + 1, cells)
                && forall|x: Seq<nat>| #[trigger] worth(x, m, cs)(sub[q]) == (if x[cell as int] == l { worth(x, m + 1, cs)(sub[q]) } else { 0 }) by { assert(sub[q] == whole[p + q - a]); step_down(sub[q], m, cs, pos, d, cells); }
        }
        let k = build_sum(ar, scratch, recs, p, e, i + 1, codes, Ghost(pos), Ghost((pc + 1) as nat))?;
        let ghost kk = ar.sum(k);
        proof { sum_facts(*ar, k); with_letter_facts(s, l as int, kk, cells, pos, pc); grows_trans(ar0, ar1, *ar); }
        let kb = ar.v[k as usize];
        if kb > bnd { bnd = kb; }
        let w = k;
        scratch.push(w);
        let ghost m0 = mask;
        proof { bit_on(mask, next, l as u32); }
        mask = mask | (1u32 << (l as u32));
        next = l as u32 + 1;
        proof {
            let ghost before = s;
            scratch_push(s0, s1, w, from as int);
            lists_grow(s1.skip(from as int), ar1.sums@, ar.sums@, s.kids, m0, 32);
            assert forall|i: nat| i >= l implies !#[trigger] bit(m0, i) by { assert(bit(m0, i) == (i < s.kids.len() && s.kids[i as int] is Some)); }
            lists_add(s1.skip(from as int), ar.sums@, s.kids, m0, mask, l as nat, w);
            s = with_letter(s, l as int, kk);
            assert forall|x: Seq<nat>| #[trigger] cscore(s, cell as nat, x) == tot(rs.subrange(a as int, e as int), worth(x, m, cs)) by {
                tot_split(rs, a as int, p as int, e as int, worth(x, m, cs));
                assert(cscore(before, cell as nat, x) == tot(rs.subrange(a as int, p as int), worth(x, m, cs)));
                assert(score(kk, x) == tot(sub, worth(x, m + 1, cs)));
                if x[cell as int] == l { tot_same(sub, worth(x, m, cs), worth(x, m + 1, cs)); } else { tot_zero(sub, worth(x, m, cs)); }
            }
        }
        p = e;
    }
    let ghost ar2 = *ar;
    let r = add_choice(ar, scratch, from, mask, bnd, Ghost(s))?;
    proof { grows_trans(ar0, ar2, *ar); }
    Some(r)
}
pub proof fn no_letters_facts(cells: nat, pos: Seq<nat>, p: nat)
    ensures cwf(no_letters(), cells), corderly(no_letters(), pos, p), cbound(no_letters()) == 0, forall|c: nat, b: Seq<nat>| #[trigger] cscore(no_letters(), c, b) == 0
{ no_letters_bound(32); }

// ---------------------------------------------------------------------------
// Finding the paths. The proof is the same as for build.rs's find_paths. What's different is
// that `at` has the path so far in split order, so nothing needs to be sorted or allocated to
// record a word: at[o] is the code for the oth cell in the order, or 0 if it's not used.
pub struct Class<'a> { pub nbrs: &'a Vec<Vec<usize>>, pub cls: &'a Vec<Vec<usize>>, pub pos: &'a Vec<usize>, pub base: Vec<usize>, pub codes: Vec<(u8, u8)>, pub spots: Vec<Spot> }
// All that the search needs to know about a cell, in one place: its place in the split order, its
// base, its neighbors and its letters.
pub struct Spot { pub pos: u8, pub base: u8, pub nears: u8, pub lets: u8, pub near: [u8; 8], pub letter: [u8; 32] }
pub open spec fn spot_ok(s: Spot, near: Seq<usize>, cls: Seq<usize>, pos: usize, base: usize) -> bool {
    s.pos == pos && s.base == base && s.nears == near.len() <= 8 && s.lets == cls.len() <= 32
        && (forall|k: int| 0 <= k < near.len() ==> #[trigger] s.near@[k] == near[k]) && forall|j: int| 0 <= j < cls.len() ==> #[trigger] s.letter@[j] == cls[j]
}
// used has a bit for each cell on the path.
pub open spec fn used_ok(used: u32, p: Path) -> bool { forall|c: nat| #[trigger] bit(used, c) == cells_of(p).contains(c) }

impl<'a> Class<'a> {
    pub open spec fn ok(self) -> bool {
        &&& class_ok(self.nbrs@, self.cls@, self.pos@) && self.cls@.len() <= 16 && self.base@.len() == self.cls@.len() && self.codes@.len() <= 255 && self.spots@.len() == self.cls@.len()
        &&& forall|c: int| 0 <= c < self.cls@.len() ==> spot_ok(#[trigger] self.spots@[c], self.nbrs@[c]@, self.cls@[c]@, self.pos@[c], self.base@[c])
        &&& forall|c: int| 0 <= c < self.pos@.len() ==> #[trigger] self.pos@[c] < self.pos@.len()
        &&& forall|c: int, l: int| 0 <= c < self.cls@.len() && 0 <= l < self.cls@[c]@.len() ==> #[trigger] numbered(self.base@, self.codes@, c, l)
    }
}
// Cell c's letter l has code base[c] + l + 1.
pub open spec fn numbered(base: Seq<usize>, codes: Codes, c: int, l: int) -> bool { base[c] + l < codes.len() && pair(codes, (base[c] + l + 1) as nat) == (c as nat, l as nat) }
pub open spec fn at_ok(at: Seq<u8>, p: Path, codes: Codes, pos: Seq<usize>) -> bool {
    &&& at.len() == 16
    &&& forall|o: int| 0 <= o < 16 && #[trigger] at[o] != 0 ==> o < pos.len() && p.contains(pair(codes, at[o] as nat)) && pos[pair(codes, at[o] as nat).0 as int] == o
    &&& forall|j: int| 0 <= j < p.len() ==> (#[trigger] p[j]).0 < pos.len() && pos[p[j].0 as int] < 16 && at[pos[p[j].0 as int] as int] != 0 && pair(codes, at[pos[p[j].0 as int] as int] as nat) == p[j]
}
pub open spec fn rec_ok(r: Rec, dict: Dict, codes: Codes, pos: Seq<usize>) -> bool { fits(path_from(r.key, 0, codes), bv(pos), 0, pos.len()) && r.id < dict.len() && r.points == value(dict)(dict[r.id as int].0) }
pub open spec fn recs_ok(rs: Seq<Rec>, dict: Dict, codes: Codes, pos: Seq<usize>) -> bool { forall|i: int| 0 <= i < rs.len() ==> rec_ok(#[trigger] rs[i], dict, codes, pos) }
// What a record adds on board b, if each word w is worth v(w).
pub open spec fn mark(v: spec_fn(Word) -> nat, dict: Dict, codes: Codes, b: Seq<nat>) -> spec_fn(Rec) -> nat { |r: Rec| gain(on_board(path_from(r.key, 0, codes), b), v(dict[r.id as int].0)) }

fn encode(at: &[u8; 16], n: usize, Ghost(p): Ghost<Path>, Ghost(codes): Ghost<Codes>, Ghost(pos): Ghost<Seq<usize>>) -> (key: u128)
    requires n == pos.len() <= 16, at_ok(at@, p, codes, pos)
    ensures same_pairs(path_from(key, 0, codes), p), sorted_path(path_from(key, 0, codes), bv(pos), 0)
{
    let mut key: u128 = 0;
    let mut k: usize = 0;
    let mut o: usize = 0;
    let ghost mut q: Path = seq![];
    proof { assert forall|j: int| 0 <= j < 16 implies #[trigger] digit(0u128, j) == 0 by { let s = (120 - 8 * j) as u128; assert((0u128 >> s) & 0xff == 0) by (bit_vector); } }
    while o < n
        invariant k <= o <= n, n == pos.len() <= 16, at_ok(at@, p, codes, pos), encodes(key, q, codes), q.len() == k,
            forall|j: int| 0 <= j < q.len() ==> p.contains(#[trigger] q[j]) && q[j].0 < n && pos[q[j].0 as int] < o,
            forall|i: int, j: int| 0 <= i < j < q.len() ==> pos[(#[trigger] q[i]).0 as int] < pos[(#[trigger] q[j]).0 as int],
            forall|x: int| 0 <= x < o && #[trigger] at@[x] != 0 ==> q.contains(pair(codes, at@[x] as nat)),
        decreases n - o
    {
        let d = at[o];
        if d != 0 {
            let ghost q0 = q;
            let ghost y = pair(codes, d as nat);
            proof {
                encode_push(key, d, q, codes);
                q = q.push(y);
                let j = choose|j: int| 0 <= j < p.len() && p[j] == y;
                assert(p[j].0 < pos.len());
                assert forall|x: int| 0 <= x < o + 1 && #[trigger] at@[x] != 0 implies q.contains(pair(codes, at@[x] as nat)) by {
                    if x < o { let z = pair(codes, at@[x] as nat); let m = choose|m: int| 0 <= m < q0.len() && q0[m] == z; assert(q[m] == z); } else { assert(q[k as int] == y); }
                }
            }
            key = key | ((d as u128) << ((120 - 8 * k) as u128));
            k += 1;
        }
        o += 1;
    }
    proof {
        encoded_path(key, q, codes, 0);
        assert(q.skip(0) =~= q);
        assert forall|x: (nat, nat)| q.contains(x) <==> #[trigger] p.contains(x) by {
            if q.contains(x) { let j = choose|j: int| 0 <= j < q.len() && q[j] == x; assert(p.contains(q[j])); }
            if p.contains(x) { let j = choose|j: int| 0 <= j < p.len() && p[j] == x; let o = pos[p[j].0 as int] as int; assert(at@[o] != 0); }
        }
    }
    key
}
// The word at this trie node, if there is one.
fn record(cx: &Class, t: &TrieN, at: &[u8; 16], recs: &mut Vec<Rec>, Ghost(p): Ghost<Path>, Ghost(dict): Ghost<Dict>)
    requires cx.ok(), dict.len() <= u32::MAX, partial(p, cx.cls@), at_ok(at@, p, cx.codes@, cx.pos@), trie_ok(*t, dict, word_of(p, cx.cls@)), recs_ok(old(recs)@, dict, cx.codes@, cx.pos@)
    ensures recs_ok(final(recs)@, dict, cx.codes@, cx.pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cx.cls@) ==> #[trigger] tot(final(recs)@, mark(v, dict, cx.codes@, b)) == tot(old(recs)@, mark(v, dict, cx.codes@, b))
            + gain(on_board(p, b), v(spell(cells_of(p), letters(cx.cls@, b)))),
{
    let ghost (cls, codes, pos) = (cx.cls@, cx.codes@, cx.pos@);
    let ghost w = word_of(p, cls);
    let ghost r0 = recs@;
    proof {
        assert(w + Seq::<nat>::empty() =~= w);
        assert(entry_ok(look(*t, Seq::empty()), dict, w + Seq::<nat>::empty()));
    }
    if t.points > 0 {
        let key = encode(at, cx.pos.len(), Ghost(p), Ghost(codes), Ghost(pos));
        let ghost q = path_from(key, 0, codes);
        let rec = Rec { key, id: t.id as u32, points: t.points };
        proof {
            assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).0 < pos.len() && q[j].1 < 32 by {
                assert(q.contains(q[j])); assert(p.contains(q[j]));
                let m = choose|m: int| 0 <= m < p.len() && p[m] == q[j];
                assert(p[m].1 < cls[p[m].0 as int]@.len() <= 32);
            }
        }
        recs.push(rec);
        proof {
            assert(recs@.drop_last() =~= r0);
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b)) + gain(on_board(p, b), v(spell(cells_of(p), letters(cls, b)))) by {
                on_board_any_order(q, p, b);
                if on_board(p, b) { spell_on_board(p, cls, b); }
            }
        }
    } else {
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b)) + gain(on_board(p, b), v(spell(cells_of(p), letters(cls, b)))) by {
                if on_board(p, b) { spell_on_board(p, cls, b); assert(v(w) == 0); }
            }
        }
    }
}
// Is this cell on the path already?
proof fn used_cell(at: Seq<u8>, p: Path, codes: Codes, pos: Seq<usize>, c: nat)
    requires at_ok(at, p, codes, pos), c < pos.len() <= 16, forall|c: int| 0 <= c < pos.len() ==> #[trigger] pos[c] < pos.len(), forall|c: int, d: int| 0 <= c < pos.len() && 0 <= d < pos.len() && c != d ==> #[trigger] pos[c] != #[trigger] pos[d]
    ensures (at[pos[c as int] as int] != 0) == cells_of(p).contains(c)
{
    let o = pos[c as int] as int;
    if at[o] != 0 { let x = pair(codes, at[o] as nat); let j = choose|j: int| 0 <= j < p.len() && p[j] == x; assert(p[j].0 < pos.len()); assert(x.0 == c); assert(cells_of(p)[j] == c); }
    if cells_of(p).contains(c) { let j = choose|j: int| 0 <= j < p.len() && cells_of(p)[j] == c; assert(p[j].0 == c); }
}
proof fn at_push(at: Seq<u8>, p: Path, codes: Codes, pos: Seq<usize>, x: (nat, nat), d: u8)
    requires at_ok(at, p, codes, pos), x.0 < pos.len() <= 16, !cells_of(p).contains(x.0), d != 0, pair(codes, d as nat) == x, forall|c: int| 0 <= c < pos.len() ==> #[trigger] pos[c] < pos.len(), forall|c: int, d: int| 0 <= c < pos.len() && 0 <= d < pos.len() && c != d ==> #[trigger] pos[c] != #[trigger] pos[d]
    ensures at_ok(at.update(pos[x.0 as int] as int, d), p.push(x), codes, pos)
{
    let o0 = pos[x.0 as int] as int;
    let (a2, q) = (at.update(o0, d), p.push(x));
    assert forall|o: int| 0 <= o < 16 && #[trigger] a2[o] != 0 implies o < pos.len() && q.contains(pair(codes, a2[o] as nat)) && pos[pair(codes, a2[o] as nat).0 as int] == o by {
        if o == o0 { assert(q[p.len() as int] == x); } else { assert(at[o] != 0); let z = pair(codes, at[o] as nat); let j = choose|j: int| 0 <= j < p.len() && p[j] == z; assert(q[j] == z); }
    }
    assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).0 < pos.len() && pos[q[j].0 as int] < 16 && a2[pos[q[j].0 as int] as int] != 0 && pair(codes, a2[pos[q[j].0 as int] as int] as nat) == q[j] by {
        if j < p.len() { assert(q[j] == p[j]); assert(cells_of(p)[j] == p[j].0); assert(p[j].0 != x.0); assert(pos[p[j].0 as int] != pos[x.0 as int]); }
    }
}
// sum_step: record the word here, then move to each neighbor.
fn sum_step(cx: &Class, idx: usize, t: &TrieN, used: u32, at: &mut [u8; 16], recs: &mut Vec<Rec>, Ghost(p): Ghost<Path>, Ghost(dict): Ghost<Dict>)
    requires cx.ok(), dict.len() <= u32::MAX, partial(p, cx.cls@), p.len() > 0, p.last().0 == idx, p.len() <= cx.cls@.len(), at_ok(old(at)@, p, cx.codes@, cx.pos@), used_ok(used, p),
        trie_ok(*t, dict, word_of(p, cx.cls@)), recs_ok(old(recs)@, dict, cx.codes@, cx.pos@)
    ensures final(at)@ == old(at)@, recs_ok(final(recs)@, dict, cx.codes@, cx.pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cx.cls@) ==> #[trigger] tot(final(recs)@, mark(v, dict, cx.codes@, b)) == tot(old(recs)@, mark(v, dict, cx.codes@, b))
            + gain(on_board(p, b), from_path(cx.nbrs@, cx.cls@, v, b, cells_of(p))),
    decreases cx.cls@.len() - p.len(), 1nat
{
    hide(multi_from); hide(trie_ok); hide(on_board); hide(tot); hide(at_ok); hide(mark); hide(rec_ok);
    let ghost (cls, codes, cs, r0, g) = (cx.cls@, cx.codes@, cells_of(p), recs@, nv(cx.nbrs@));
    let ghost at0 = at@;
    record(cx, t, at, recs, Ghost(p), Ghost(dict));
    assert(p[p.len() - 1].0 == idx && idx < cls.len());
    assert(cs.last() == idx);
    let spot = &cx.spots[idx];
    let ghost near = cx.nbrs@[idx as int];
    let n = spot.nears as usize;
    let mut k = 0;
    while k < n
        invariant cx.ok(), dict.len() <= u32::MAX, cls == cx.cls@, codes == cx.codes@, k <= n == near@.len(), near == cx.nbrs@[idx as int], idx < cx.nbrs@.len(), spot_ok(*spot, near@, cls[idx as int]@, cx.pos@[idx as int], cx.base@[idx as int]), used_ok(used, p), at@ == at0, at0 == old(at)@, at_ok(at0, p, codes, cx.pos@), cs == cells_of(p), cs.last() == idx,
            partial(p, cls), 0 < p.len() <= cls.len(), trie_ok(*t, dict, word_of(p, cls)), recs_ok(recs@, dict, codes, cx.pos@), g == nv(cx.nbrs@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) ==> #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b))
                + gain(on_board(p, b), v(spell(cs, letters(cls, b))) + multi_nbrs(g, v, letters(cls, b), cs, k as nat)),
        decreases near@.len() - k
    {
        let c = spot.near[k] as usize;
        assert(c == near@[k as int]);
        let ghost r1 = recs@;
        assert(cx.nbrs@[idx as int]@[k as int] < cx.nbrs@.len());
        assert(g[idx as int][k as int] == c);
        proof { assert(bit(used, c as nat) == cs.contains(c as nat)); no_or_one(used, c as u32); }
        if (used >> (c as u32)) & 1 == 0 {
            proof {
                assert forall|i: int| 0 <= i < cs.len() implies #[trigger] cs[i] < g.len() by { assert(p[i].0 < cls.len()); }
                fresh_cell(g, cs, c as nat);
            }
            choice_step(cx, c, t, used, at, recs, Ghost(p), Ghost(dict));
        }
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b))
                + gain(on_board(p, b), v(spell(cs, letters(cls, b))) + multi_nbrs(g, v, letters(cls, b), cs, (k + 1) as nat)) by {
                next_nbr(g, v, letters(cls, b), cs, k as nat, c as nat);
                assert(tot(r1, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b)) + gain(on_board(p, b), v(spell(cs, letters(cls, b))) + multi_nbrs(g, v, letters(cls, b), cs, k as nat)));
            }
        }
        k += 1;
    }
    proof {
        assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b)) + gain(on_board(p, b), from_path(cx.nbrs@, cls, v, b, cs)) by { reveal(multi_from); }
    }
}
// choice_step: try each of the cell's letters. On any one board, only that board's letter counts.
fn choice_step(cx: &Class, idx: usize, t: &TrieN, used: u32, at: &mut [u8; 16], recs: &mut Vec<Rec>, Ghost(p): Ghost<Path>, Ghost(dict): Ghost<Dict>)
    requires cx.ok(), dict.len() <= u32::MAX, partial(p, cx.cls@), idx < cx.cls@.len(), !cells_of(p).contains(idx as nat), p.len() < cx.cls@.len(), at_ok(old(at)@, p, cx.codes@, cx.pos@), used_ok(used, p),
        trie_ok(*t, dict, word_of(p, cx.cls@)), recs_ok(old(recs)@, dict, cx.codes@, cx.pos@)
    ensures final(at)@ == old(at)@, recs_ok(final(recs)@, dict, cx.codes@, cx.pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cx.cls@) ==> #[trigger] tot(final(recs)@, mark(v, dict, cx.codes@, b)) == tot(old(recs)@, mark(v, dict, cx.codes@, b))
            + gain(on_board(p, b), from_path(cx.nbrs@, cx.cls@, v, b, cells_of(p).push(idx as nat))),
    decreases cx.cls@.len() - p.len(), 0nat
{
    hide(multi_from); hide(on_board); hide(tot); hide(at_ok); hide(mark); hide(rec_ok);
    let ghost (cls, codes, cs, r0) = (cx.cls@, cx.codes@, cells_of(p), recs@);
    let ghost at0 = at@;
    let spot = &cx.spots[idx];
    let ghost here = cls[idx as int];
    assert(cx.pos@[idx as int] < cx.pos@.len());
    let o = spot.pos as usize;
    let base = spot.base as usize;
    let ghost used0 = used;
    let used = used | (1u32 << (idx as u32));
    proof { used_cell(at0, p, codes, cx.pos@, idx as nat); bit_set(used0, idx as u32); }
    let n = spot.lets as usize;
    let mut j = 0;
    while j < n
        invariant cx.ok(), dict.len() <= u32::MAX, cls == cx.cls@, codes == cx.codes@, j <= n == here@.len(), here == cls[idx as int], idx < cls.len(), spot_ok(*spot, cx.nbrs@[idx as int]@, here@, cx.pos@[idx as int], cx.base@[idx as int]), forall|c: nat| #[trigger] bit(used, c) == (cs.contains(c) || c == idx), o == cx.pos@[idx as int], o < 16, base == cx.base@[idx as int], at@ == at0, at0 == old(at)@, at_ok(at0, p, codes, cx.pos@), at0[o as int] == 0,
            cs == cells_of(p), !cs.contains(idx as nat), partial(p, cls), p.len() < cls.len(), trie_ok(*t, dict, word_of(p, cls)), recs_ok(recs@, dict, codes, cx.pos@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) ==> #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b))
                + gain(on_board(p, b) && b[idx as int] < j, from_path(cx.nbrs@, cls, v, b, cs.push(idx as nat))),
        decreases here@.len() - j
    {
        let l = spot.letter[j] as usize;
        assert(l == here@[j as int]);
        let ghost r1 = recs@;
        let ghost x = (idx as nat, j as nat);
        let ghost q = p.push(x);
        let ghost w = word_of(p, cls);
        proof {
            assert(cells_of(q) =~= cs.push(idx as nat));
            assert(word_of(q, cls) =~= w.push(l as nat));
            push_partial(p, x, cls);
        }
        match trie_child(t, l) {
            None => {
                proof {
                    assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) && on_board(p, b) && b[idx as int] == j implies #[trigger] from_path(cx.nbrs@, cls, v, b, cs.push(idx as nat)) == 0 by {
                        on_board_push(p, x, b);
                        spell_on_board(q, cls, b);
                        assert forall|y: Word| #[trigger] v(word_of(q, cls) + y) == 0 by {
                            assert(word_of(q, cls) + y =~= w + (seq![l as nat] + y));
                            assert(entry_ok(look(*t, seq![l as nat] + y), dict, w + (seq![l as nat] + y)));
                        }
                        dead_scores_nothing(nv(cx.nbrs@), v, letters(cls, b), cells_of(q));
                    }
                }
            }
            Some(kid) => {
                proof {
                    assert forall|y: Word| entry_ok(#[trigger] look(*kid, y), dict, word_of(q, cls) + y) by {
                        assert(word_of(q, cls) + y =~= w + (seq![l as nat] + y));
                        assert(entry_ok(look(*t, seq![l as nat] + y), dict, w + (seq![l as nat] + y)));
                    }
                    assert(numbered(cx.base@, codes, idx as int, j as int));
                    assert(base + j < codes.len());
                    at_push(at0, p, codes, cx.pos@, x, (base + j + 1) as u8);
                }
                proof { assert(used_ok(used, q)) by { assert forall|c: nat| #[trigger] bit(used, c) == cells_of(q).contains(c) by { let r = cells_of(q); assert(r[cs.len() as int] == idx); if cs.contains(c) { let i = choose|i: int| 0 <= i < cs.len() && cs[i] == c; assert(r[i] == c); } } } }
                at[o] = (base + j + 1) as u8;
                sum_step(cx, idx, kid, used, at, recs, Ghost(q), Ghost(dict));
                at[o] = 0;
                assert(at@ =~= at0);
            }
        }
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b))
                + gain(on_board(p, b) && b[idx as int] < j + 1, from_path(cx.nbrs@, cls, v, b, cs.push(idx as nat))) by {
                on_board_push(p, x, b);
                assert(tot(r1, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b)) + gain(on_board(p, b) && b[idx as int] < j, from_path(cx.nbrs@, cls, v, b, cs.push(idx as nat))));
            }
        }
        j += 1;
    }
    proof {
        assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == tot(r0, mark(v, dict, codes, b))
            + gain(on_board(p, b), from_path(cx.nbrs@, cls, v, b, cs.push(idx as nat))) by { assert(b[idx as int] < cls[idx as int]@.len()); }
    }
}
proof fn no_or_one(m: u32, c: u32) requires c < 32 ensures (m >> c) & 1 == 0 || (m >> c) & 1 == 1 { assert((m >> c) & 1 == 0 || (m >> c) & 1 == 1) by (bit_vector); }
// Every way of tracing out a word on some board in the class.
fn find_paths(cx: &Class, t: &TrieN, Ghost(dict): Ghost<Dict>) -> (recs: Vec<Rec>)
    requires cx.ok(), dict.len() <= u32::MAX, trie_ok(*t, dict, seq![])
    ensures recs_ok(recs@, dict, cx.codes@, cx.pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cx.cls@) ==> #[trigger] tot(recs@, mark(v, dict, cx.codes@, b)) == multi_upto(nv(cx.nbrs@), v, letters(cx.cls@, b), cx.cls@.len()),
{
    let mut recs: Vec<Rec> = Vec::new();
    let mut at = [0u8; 16];
    let ghost (p, cls, codes): (Path, Cells, Codes) = (seq![], cx.cls@, cx.codes@);
    let ghost at0 = at@;
    let mut i = 0;
    proof { assert(word_of(p, cls) =~= seq![]); }
    while i < cx.cls.len()
        invariant cx.ok(), dict.len() <= u32::MAX, cls == cx.cls@, codes == cx.codes@, i <= cls.len(), at@ == at0, at_ok(at0, p, codes, cx.pos@), p.len() == 0, word_of(p, cls) == Seq::<nat>::empty(), trie_ok(*t, dict, seq![]), recs_ok(recs@, dict, codes, cx.pos@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) ==> #[trigger] tot(recs@, mark(v, dict, codes, b)) == multi_upto(nv(cx.nbrs@), v, letters(cls, b), i as nat),
        decreases cls.len() - i
    {
        let ghost r1 = recs@;
        proof { no_bits(); }
        choice_step(cx, i, t, 0, &mut at, &mut recs, Ghost(p), Ghost(dict));
        proof {
            assert(cells_of(p).push(i as nat) =~= seq![i as nat]);
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls) implies #[trigger] tot(recs@, mark(v, dict, codes, b)) == multi_upto(nv(cx.nbrs@), v, letters(cls, b), i as nat + 1) by {
                assert(tot(r1, mark(v, dict, codes, b)) == multi_upto(nv(cx.nbrs@), v, letters(cls, b), i as nat));
                assert(on_board(p, b));
            }
        }
        i += 1;
    }
    recs
}
// Number the (cell, letter) pairs. Paths have to fit in 16 bytes, so this gives up on classes
// with more than 16 cells or 255 pairs. It also wants at most 8 neighbors and 256 letters.
fn number_letters<'a>(nbrs: &'a Vec<Vec<usize>>, cls: &'a Vec<Vec<usize>>, pos: &'a Vec<usize>) -> (r: Option<Class<'a>>)
    requires class_ok(nbrs@, cls@, pos@), forall|c: int| 0 <= c < pos@.len() ==> #[trigger] pos@[c] < pos@.len()
    ensures r is Some ==> r->0.ok() && r->0.nbrs == nbrs && r->0.cls == cls && r->0.pos == pos
{
    if cls.len() > 16 { return None; }
    let mut base: Vec<usize> = Vec::new();
    let mut codes: Vec<(u8, u8)> = Vec::new();
    let mut c = 0;
    while c < cls.len()
        invariant c <= cls@.len() <= 16, base@.len() == c, codes@.len() <= 255, class_ok(nbrs@, cls@, pos@),
            forall|x: int, l: int| 0 <= x < c && 0 <= l < cls@[x]@.len() ==> #[trigger] numbered(base@, codes@, x, l),
        decreases cls@.len() - c
    {
        let n = cls[c].len();
        assert(cls@[c as int]@.len() <= 32);
        if codes.len() + n > 255 { return None; }
        let ghost (b0, c0) = (base@, codes@);
        let start = codes.len();
        base.push(start);
        let mut j = 0;
        while j < n
            invariant j <= n <= 32, c < 16, start == c0.len(), codes@.len() == start + j, start + n <= 255, forall|k: int| 0 <= k < start ==> #[trigger] codes@[k] == c0[k], forall|k: int| start <= k < start + j ==> #[trigger] codes@[k] == (c as u8, (k - start) as u8),
            decreases n - j
        { codes.push((c as u8, j as u8)); j += 1; }
        proof {
            assert forall|x: int, l: int| 0 <= x < c + 1 && 0 <= l < cls@[x]@.len() implies #[trigger] numbered(base@, codes@, x, l) by {
                if x < c { assert(base@[x] == b0[x]); assert(numbered(b0, c0, x, l)); assert(codes@[b0[x] + l] == c0[b0[x] + l]); } else { assert(codes@[start + l] == (c as u8, l as u8)); }
            }
        }
        c += 1;
    }
    let mut spots: Vec<Spot> = Vec::new();
    c = 0;
    while c < cls.len()
        invariant c <= cls@.len() <= 16, base@.len() == cls@.len(), codes@.len() <= 255, class_ok(nbrs@, cls@, pos@), spots@.len() == c,
            forall|x: int| 0 <= x < c ==> spot_ok(#[trigger] spots@[x], nbrs@[x]@, cls@[x]@, pos@[x], base@[x]),
        decreases cls@.len() - c
    {
        assert(cls@[c as int]@.len() <= 32);
        let spot = make_spot(&nbrs[c], &cls[c], pos[c], base[c])?;
        spots.push(spot);
        c += 1;
    }
    Some(Class { nbrs, cls, pos, base, codes, spots })
}
fn make_spot(near: &Vec<usize>, cls: &Vec<usize>, pos: usize, base: usize) -> (r: Option<Spot>)
    requires cls@.len() <= 32
    ensures r is Some ==> spot_ok(r->0, near@, cls@, pos, base)
{
    if near.len() > 8 || pos > 255 || base > 255 { return None; }
    let mut s = Spot { pos: pos as u8, base: base as u8, nears: near.len() as u8, lets: cls.len() as u8, near: [0; 8], letter: [0; 32] };
    let mut k = 0;
    while k < near.len()
        invariant k <= near@.len() <= 8, cls@.len() <= 32, s.pos == pos, s.base == base, s.nears == near@.len(), s.lets == cls@.len(), forall|i: int| 0 <= i < k ==> #[trigger] s.near@[i] == near@[i],
        decreases near@.len() - k
    { if near[k] > 255 { return None; } s.near[k] = near[k] as u8; k += 1; }
    k = 0;
    while k < cls.len()
        invariant k <= cls@.len() <= 32, near@.len() <= 8, s.pos == pos, s.base == base, s.nears == near@.len(), s.lets == cls@.len(), forall|i: int| 0 <= i < near@.len() ==> #[trigger] s.near@[i] == near@[i], forall|i: int| 0 <= i < k ==> #[trigger] s.letter@[i] == cls@[i],
        decreases cls@.len() - k
    { if cls[k] > 255 { return None; } s.letter[k] = cls[k] as u8; k += 1; }
    Some(s)
}

// ---------------------------------------------------------------------------
// If a list's totals are no more than another's, everything in it is in the other one.
proof fn still_ok(a: Seq<Rec>, b: Seq<Rec>, dict: Dict, codes: Codes, pos: Seq<usize>)
    requires recs_ok(b, dict, codes, pos), forall|g: spec_fn(Rec) -> nat| #[trigger] tot(a, g) <= tot(b, g)
    ensures recs_ok(a, dict, codes, pos)
{
    assert forall|i: int| 0 <= i < a.len() implies rec_ok(#[trigger] a[i], dict, codes, pos) by {
        let g = |r: Rec| if r == a[i] { 1nat } else { 0 };
        tot_has(a, i, g);
        assert(tot(a, g) <= tot(b, g));
        let j = tot_finds(b, g);
        assert(rec_ok(b[j], dict, codes, pos));
    }
}
pub open spec fn only(w: Word) -> spec_fn(Word) -> nat { |x: Word| if x == w { 1 } else { 0 } }
// If every word on the board has a path in the list, the list is worth at least S(B).
pub proof fn listed_words_count(rs: Seq<Rec>, codes: Codes, nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, b: Seq<nat>, n: nat)
    requires n <= dict.len(), forall|w: Word| found(nbrs, w, bd) && #[trigger] value(dict)(w) > 0 ==> tot(rs, mark(only(w), dict, codes, b)) > 0
    ensures boggle_score_upto(nbrs, dict, bd, n) <= tot(rs, mark(|w: Word| value_upto(dict, n, w), dict, codes, b))
    decreases n
{
    if n > 0 {
        let (w, pts) = dict[n - 1];
        let u = |x: Word| value_upto(dict, (n - 1) as nat, x);
        let v = |x: Word| if x == w { pts } else { 0nat };
        listed_words_count(rs, codes, nbrs, dict, bd, b, (n - 1) as nat);
        tot_adds(rs, mark(u, dict, codes, b), mark(v, dict, codes, b), mark(|x: Word| value_upto(dict, n, x), dict, codes, b));
        if pts > 0 && found(nbrs, w, bd) {
            value_mono(dict, w, n, dict.len());
            assert(value(dict)(w) > 0);
            let j = tot_finds(rs, mark(only(w), dict, codes, b));
            tot_has(rs, j, mark(v, dict, codes, b));
        }
    }
}
// c0 and c1 are the first two cells in the split order.
pub open spec fn first_two(c0: usize, c1: usize, pos: Seq<nat>, cells: nat) -> bool {
    c0 < cells && c1 < cells && pos[c0 as int] == 0 && pos[c1 as int] == 1 && (forall|x: int| 0 <= x < cells && x != c0 ==> #[trigger] pos[x] != 0) && forall|x: int| 0 <= x < cells && x != c1 ==> #[trigger] pos[x] != 1
}
proof fn keeps_itself(kept: Seq<Rec>, codes: Codes, b: Seq<nat>)
    ensures keeps_words(kept, kept, codes, b)
{ assert forall|i: int| 0 <= i < kept.len() && #[trigger] on_board(path_from(kept[i].key, 0, codes), b) implies has_word(kept, kept[i].id, codes, b) by { assert(kept[i].id == kept[i].id); } }
// Part of a list that still has every word on the board is still worth at least S(B).
proof fn enough_paths(rs: Seq<Rec>, kept: Seq<Rec>, codes: Codes, nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, b: Seq<nat>, pos: Seq<usize>)
    requires keeps_words(rs, kept, codes, b), recs_ok(kept, dict, codes, pos), forall|w: Word| found(nbrs, w, bd) && #[trigger] value(dict)(w) > 0 ==> tot(kept, mark(only(w), dict, codes, b)) > 0
    ensures boggle_score(nbrs, dict, bd) <= tot(rs, worth(b, 0, codes))
{
    let v = value(dict);
    assert forall|w: Word| found(nbrs, w, bd) && #[trigger] value(dict)(w) > 0 implies tot(rs, mark(only(w), dict, codes, b)) > 0 by {
        let g = mark(only(w), dict, codes, b);
        let i = tot_finds(kept, g);
        assert(on_board(path_from(kept[i].key, 0, codes), b));
        let m = choose|m: int| 0 <= m < rs.len() && (#[trigger] rs[m]).id == kept[i].id && on_board(path_from(rs[m].key, 0, codes), b);
        tot_has(rs, m, g);
    }
    listed_words_count(rs, codes, nbrs, dict, bd, b, dict.len());
    assert(v =~= |w: Word| value_upto(dict, dict.len(), w));
    assert forall|m: int| 0 <= m < rs.len() implies worth(b, 0, codes)(#[trigger] rs[m]) == mark(v, dict, codes, b)(rs[m]) by { let i = choose|i: int| 0 <= i < kept.len() && kept[i] == rs[m]; assert(rec_ok(kept[i], dict, codes, pos)); }
    tot_same(rs, worth(b, 0, codes), mark(v, dict, codes, b));
}
// With `index`, which is the first two cells in the split order and a number of paths, this also
// makes an index for classes with at least that many paths.
// The theorem is the same as build.rs's: the tree is orderly, and on every board in the class its
// score is M(B), or with dedup, something from S(B) to M(B).
pub fn build_arena(t: &TrieN, words: usize, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, pos: &Vec<usize>, dedup: bool, index: Option<(usize, usize, usize)>, Ghost(dict): Ghost<Dict>) -> (r: Option<(Arena, u32, Option<Index>)>)
    requires class_ok(nbrs@, cls@, pos@), forall|c: int| 0 <= c < pos@.len() ==> #[trigger] pos@[c] < pos@.len(), trie_ok(*t, dict, seq![]), words == dict.len(),
        index is Some ==> dedup && first_two((index->0).0, (index->0).1, bv(pos@), cls@.len()),
    ensures r is Some ==> ({
        let (ar, root, idx) = r->0;
        let s = ar.sum(root);
        ar.ok() && ar.cells@ == cls@.len() && ar.has_sum(root) && orderly(s, bv(pos@), 0) && (idx is Some ==> index is Some && idx->0.ok(bv(pos@), cls@.len()) && idx->0.c0 == (index->0).0 && idx->0.c1 == (index->0).1)
            && forall|b: Seq<nat>| #[trigger] picks(b, cls@) ==> ({
            let bd = letters(cls@, b);
            boggle_score(nv(nbrs@), dict, bd) <= score(s, b) <= multi_score(nv(nbrs@), dict, bd) && (!dedup ==> score(s, b) == multi_score(nv(nbrs@), dict, bd))
                && (idx is Some ==> score(s, b) == tot(idx->0.kept@, worth(b, 0, idx->0.codes@)) && covers(idx->0.kept@, idx->0.codes@, boggle_score(nv(nbrs@), dict, bd), b))
        })
    })
{
    if words > u32::MAX as usize { return None; }
    let cx = number_letters(nbrs, cls, pos)?;
    let ghost codes = cx.codes@;
    let mut recs = find_paths(&cx, t, Ghost(dict));
    let ghost all = recs@;
    let n = recs.len();
    sort(&mut recs, 0, n);
    let ghost sorted = recs@;
    if dedup { drop_runs(&mut recs); }
    let ghost kept = recs@;
    proof {
        assert forall|g: spec_fn(Rec) -> nat| #[trigger] tot(kept, g) <= tot(all, g) && (tot(all, g) > 0 ==> tot(kept, g) > 0) && (!dedup ==> tot(kept, g) == tot(all, g)) by { assert(tot(sorted, g) == tot(all, g)); }
        still_ok(kept, all, dict, codes, pos@);
        assert(kept.subrange(0, kept.len() as int) =~= kept);
        assert forall|q: int| 0 <= q < kept.len() implies fits(path_from((#[trigger] kept[q]).key, 0, codes), bv(pos@), 0, cls@.len()) by { assert(rec_ok(kept[q], dict, codes, pos@)); }
    }
    let idx = match index {
        Some((c0, c1, min)) if recs.len() >= min => Some(build_index(&recs, &cx.codes, words, c0, c1, cx.base[c0], cx.base[c1], Ghost(bv(pos@)), Ghost(cls@.len()))?),
        _ => None,
    };
    let mut ar = new_arena(cls.len());
    let mut scratch: Vec<u32> = Vec::new();
    let root = build_sum(&mut ar, &mut scratch, &recs, 0, recs.len(), 0, &cx.codes, Ghost(bv(pos@)), Ghost(0))?;
    proof {
        let g = nv(nbrs@);
        let v = value(dict);
        let s = ar.sum(root);
        assert forall|b: Seq<nat>| #[trigger] picks(b, cls@) implies ({
            let bd = letters(cls@, b);
            boggle_score(g, dict, bd) <= score(s, b) <= multi_score(g, dict, bd) && (!dedup ==> score(s, b) == multi_score(g, dict, bd))
                && (idx is Some ==> score(s, b) == tot(idx->0.kept@, worth(b, 0, idx->0.codes@)) && covers(idx->0.kept@, idx->0.codes@, boggle_score(g, dict, bd), b))
        }) by {
            let bd = letters(cls@, b);
            assert(cares(v, dict, b, cls@));
            assert(tot(all, mark(v, dict, codes, b)) == multi_score(g, dict, bd));
            assert(score(s, b) == tot(kept, worth(b, 0, codes)));
            tot_same(kept, worth(b, 0, codes), mark(v, dict, codes, b));
            assert(tot(kept, mark(v, dict, codes, b)) <= tot(all, mark(v, dict, codes, b)));
            assert forall|w: Word| found(g, w, bd) && #[trigger] value(dict)(w) > 0 implies tot(kept, mark(only(w), dict, codes, b)) > 0 by {
                assert(cares(only(w), dict, b, cls@));
                found_counts(g, only(w), bd, w, cls@.len());
                assert(tot(all, mark(only(w), dict, codes, b)) == multi_upto(g, only(w), bd, cls@.len()));
            }
            assert(value(dict) =~= |w: Word| value_upto(dict, dict.len(), w));
            assert(covers(kept, codes, boggle_score(g, dict, bd), b)) by {
                assert forall|rs: Seq<Rec>| #[trigger] keeps_words(rs, kept, codes, b) implies boggle_score(g, dict, bd) <= tot(rs, worth(b, 0, codes)) by { enough_paths(rs, kept, codes, g, dict, bd, b, pos@); }
            }
            keeps_itself(kept, codes, b);
        }
    }
    Some((ar, root, idx))
}
// build.rs's break_class, with the same theorem. With dedup, classes with at least index_min paths
// get an index of paths to drop once the first two cells have letters.
pub fn break_class_fast(t: &TrieN, words: usize, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, order: &Vec<usize>, cutoff: u32, switchover: u32, dedup: bool, index_min: usize, Ghost(dict): Ghost<Dict>, Ghost(ps): Ghost<Seq<nat>>) -> (r: Option<Vec<Found>>)
    requires game_ok(nbrs@, cls@), order@.len() == cls@.len(), is_order(order@, ps), trie_ok(*t, dict, seq![]), words == dict.len()
    ensures r is Some ==> ({
        let out = r->0@;
        &&& forall|b: Seq<nat>| picks(b, cls@) && boggle_score(nv(nbrs@), dict, letters(cls@, b)) >= cutoff ==> #[trigger] listed(out, 0, b)
        &&& forall|i: int| 0 <= i < out.len() ==> ({
            let b = bv((#[trigger] out[i]).board@);
            let bd = letters(cls@, b);
            picks(b, cls@) && out[i].bound >= cutoff && boggle_score(nv(nbrs@), dict, bd) <= out[i].bound <= multi_score(nv(nbrs@), dict, bd)
                && (!dedup ==> out[i].bound == multi_score(nv(nbrs@), dict, bd))
        })
    })
{
    let pos = positions(order, Ghost(ps));
    proof {
        assert forall|c: int| 0 <= c < pos@.len() implies #[trigger] pos@[c] < pos@.len() by { assert(bv(pos@)[c] == ps[c]); }
        assert forall|c: int, d: int| 0 <= c < pos@.len() && 0 <= d < pos@.len() && c != d implies #[trigger] pos@[c] != #[trigger] pos@[d] by {
            assert(bv(pos@)[c] == ps[c] && bv(pos@)[d] == ps[d]);
            assert(order@[ps[c] as int] == c && order@[ps[d] as int] == d);
        }
    }
    let class = sizes(cls);
    let index = if dedup && order.len() >= 2 { Some((order[0], order[1], index_min)) } else { None };
    proof {
        if index is Some {
            let (c0, c1) = (order@[0], order@[1]);
            assert(ps[c0 as int] == 0 && ps[c1 as int] == 1);
            assert forall|x: int| 0 <= x < cls@.len() && x != c0 implies #[trigger] ps[x] != 0 by { assert(order@[ps[x] as int] == x); }
            assert forall|x: int| 0 <= x < cls@.len() && x != c1 implies #[trigger] ps[x] != 1 by { assert(order@[ps[x] as int] == x); }
        }
    }
    let (mut ar, tree, idx) = build_arena(t, words, nbrs, cls, &pos, dedup, index, Ghost(dict))?;
    let ghost s = ar.sum(tree);
    let ghost low = |b: Seq<nat>| if dedup { boggle_score(nv(nbrs@), dict, letters(cls@, b)) } else { score(s, b) };
    proof {
        assert forall|b: Seq<nat>| #[trigger] in_class(b, class@) implies picks(b, cls@) by { assert forall|c: int| 0 <= c < cls@.len() implies #[trigger] b[c] < cls@[c]@.len() by { assert(b[c] < class@[c]); } }
    }
    let ix = match &idx { None => None, Some(x) => Some(x) };
    proof {
        assert forall|b: Seq<nat>| ix is Some && #[trigger] in_class(b, class@) implies score(s, b) == tot(ix->0.kept@, worth(b, 0, ix->0.codes@)) && covers(ix->0.kept@, ix->0.codes@, low(b), b) by { assert(picks(b, cls@)); }
        assert(bv(pos@) == ps);
    }
    let out = break_tree(&mut ar, tree, order, &class, cutoff, switchover, ix, Ghost(ps), Ghost(low))?;
    proof {
        assert forall|b: Seq<nat>| #[trigger] in_class(b, class@) == picks(b, cls@) by {
            if in_class(b, class@) { assert forall|c: int| 0 <= c < cls@.len() implies #[trigger] b[c] < cls@[c]@.len() by { assert(b[c] < class@[c]); } }
            if picks(b, cls@) { assert forall|c: int| 0 <= c < class@.len() implies #[trigger] b[c] < class@[c] by { assert(b[c] < cls@[c]@.len()); } }
        }
        assert forall|b: Seq<nat>| picks(b, cls@) && boggle_score(nv(nbrs@), dict, letters(cls@, b)) >= cutoff implies #[trigger] listed(out@, 0, b) by {
            assert(in_class(b, class@)); assert(score(s, b) >= cutoff);
        }
        assert forall|i: int| 0 <= i < out@.len() implies ({
            let b = bv((#[trigger] out@[i]).board@);
            let bd = letters(cls@, b);
            picks(b, cls@) && out@[i].bound >= cutoff && boggle_score(nv(nbrs@), dict, bd) <= out@[i].bound <= multi_score(nv(nbrs@), dict, bd)
                && (!dedup ==> out@[i].bound == multi_score(nv(nbrs@), dict, bd))
        }) by { let b = bv(out@[i].board@); assert(in_class(b, class@)); assert(picks(b, cls@)); }
    }
    Some(out)
}
}
