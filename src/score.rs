use crate::build::*;
use crate::trees::*;
use vstd::prelude::*;
verus! {

// The final check: a board's real Boggle score.
pub open spec fn distinct_words(dict: Dict) -> bool { forall|i: int, j: int| 0 <= i < dict.len() && 0 <= j < dict.len() && (#[trigger] dict[i]).0 == (#[trigger] dict[j]).0 ==> i == j }
pub open spec fn one(w: Word, pts: nat) -> spec_fn(Word) -> nat { |x: Word| if x == w { pts } else { 0 } }

// If a word counts towards M(B), there's a path that spells it.
proof fn counted_is_found(nbrs: Seq<Seq<nat>>, w: Word, bd: Seq<nat>, cs: Seq<nat>)
    requires boggle_path(nbrs, cs), multi_from(nbrs, one(w, 1), bd, cs) > 0, forall|c: int, k: int| 0 <= c < nbrs.len() && 0 <= k < nbrs[c].len() ==> #[trigger] nbrs[c][k] < nbrs.len()
    ensures found(nbrs, w, bd)
    decreases nbrs.len() - cs.len(), 1nat, 0nat
{
    if spell(cs, bd) != w { counted_from_nbr(nbrs, w, bd, cs, nbrs[cs.last() as int].len()); }
}
proof fn counted_from_nbr(nbrs: Seq<Seq<nat>>, w: Word, bd: Seq<nat>, cs: Seq<nat>, k: nat)
    requires boggle_path(nbrs, cs), multi_nbrs(nbrs, one(w, 1), bd, cs, k) > 0, k <= nbrs[cs.last() as int].len(), forall|c: int, k: int| 0 <= c < nbrs.len() && 0 <= k < nbrs[c].len() ==> #[trigger] nbrs[c][k] < nbrs.len()
    ensures found(nbrs, w, bd)
    decreases nbrs.len() - cs.len(), 0nat, k
{
    if multi_nbrs(nbrs, one(w, 1), bd, cs, (k - 1) as nat) > 0 { counted_from_nbr(nbrs, w, bd, cs, (k - 1) as nat); } else {
        let last = cs.last() as int;
        let c = nbrs[last][k - 1];
        assert(cs[cs.len() - 1] < nbrs.len());
        fresh_cell(nbrs, cs, c);
        let q = cs.push(c);
        assert(boggle_path(nbrs, q)) by {
            assert forall|i: int| 0 <= i < q.len() implies #[trigger] q[i] < nbrs.len() by { if i < cs.len() { assert(q[i] == cs[i]); } }
            assert forall|i: int| 0 < i < q.len() implies nbrs[q[i - 1] as int].contains(#[trigger] q[i]) by { if i < cs.len() { assert(q[i] == cs[i]); assert(q[i - 1] == cs[i - 1]); } else { assert(nbrs[last][k - 1] == q[i]); } }
        }
        counted_is_found(nbrs, w, bd, q);
    }
}
proof fn counted_somewhere(nbrs: Seq<Seq<nat>>, w: Word, bd: Seq<nat>, n: nat)
    requires multi_upto(nbrs, one(w, 1), bd, n) > 0, n <= nbrs.len(), forall|c: int, k: int| 0 <= c < nbrs.len() && 0 <= k < nbrs[c].len() ==> #[trigger] nbrs[c][k] < nbrs.len()
    ensures found(nbrs, w, bd)
    decreases n
{
    if multi_upto(nbrs, one(w, 1), bd, (n - 1) as nat) > 0 { counted_somewhere(nbrs, w, bd, (n - 1) as nat); } else { counted_is_found(nbrs, w, bd, seq![(n - 1) as nat]); }
}

// A list with at most one path for each word, all of them on the board.
pub open spec fn one_each(rs: Seq<Rec>, dict: Dict, b: Seq<nat>) -> bool {
    (forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).id < dict.len() && on_board(pv(rs[i].path@), b)) && forall|i: int, j: int| 0 <= i < j < rs.len() ==> (#[trigger] rs[i]).id != (#[trigger] rs[j]).id
}
proof fn word_counts_once(rs: Seq<Rec>, dict: Dict, w: Word, pts: nat, b: Seq<nat>)
    requires one_each(rs, dict, b), distinct_words(dict)
    ensures rsum(rs, dict, one(w, pts), b) == gain(has(rs, dict, w, b), pts)
    decreases rs.len()
{
    if rs.len() > 0 {
        let t = rs.drop_last();
        let r = rs.last();
        assert(rs[rs.len() - 1] == r);
        assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).id < dict.len() && on_board(pv(t[i].path@), b) by { assert(t[i] == rs[i]); }
        assert(one_each(t, dict, b)) by { assert forall|i: int, j: int| 0 <= i < j < t.len() implies (#[trigger] t[i]).id != (#[trigger] t[j]).id by { assert(t[i] == rs[i] && t[j] == rs[j]); } }
        word_counts_once(t, dict, w, pts, b);
        if has(t, dict, w, b) {
            let j = choose|j: int| 0 <= j < t.len() && dict[(#[trigger] t[j]).id as int].0 == w && on_board(pv(t[j].path@), b);
            assert(rs[j] == t[j]);
            assert(rs[j].id != rs[rs.len() - 1].id);
            assert(dict[r.id as int].0 != w) by { if dict[r.id as int].0 == w { assert(dict[t[j].id as int].0 == dict[r.id as int].0); } }
        } else if has(rs, dict, w, b) {
            let j = choose|j: int| 0 <= j < rs.len() && dict[(#[trigger] rs[j]).id as int].0 == w && on_board(pv(rs[j].path@), b);
            if j < t.len() { assert(t[j] == rs[j]); }
        }
    }
}
// So its total is the points for the words on it.
pub open spec fn has_total(rs: Seq<Rec>, dict: Dict, b: Seq<nat>, n: nat) -> nat decreases n { if n == 0 { 0 } else { has_total(rs, dict, b, (n - 1) as nat) + gain(has(rs, dict, dict[n - 1].0, b), dict[n - 1].1) } }
proof fn total_of_words(rs: Seq<Rec>, dict: Dict, b: Seq<nat>, n: nat)
    requires one_each(rs, dict, b), distinct_words(dict), n <= dict.len()
    ensures rsum(rs, dict, |w: Word| value_upto(dict, n, w), b) == has_total(rs, dict, b, n) <= total_upto(dict, n)
    decreases n
{
    let sum = |w: Word| value_upto(dict, n, w);
    if n > 0 {
        let (w, pts) = dict[n - 1];
        total_of_words(rs, dict, b, (n - 1) as nat);
        word_counts_once(rs, dict, w, pts, b);
        rsum_adds(rs, dict, |x: Word| value_upto(dict, (n - 1) as nat, x), one(w, pts), sum, b);
    } else { rsum_adds(rs, dict, sum, sum, sum, b); }
}
proof fn has_is_found(rs: Seq<Rec>, nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, b: Seq<nat>, n: nat)
    requires n <= dict.len(), forall|w: Word| #[trigger] value(dict)(w) > 0 ==> (found(nbrs, w, bd) == has(rs, dict, w, b))
    ensures has_total(rs, dict, b, n) == boggle_score_upto(nbrs, dict, bd, n)
    decreases n
{
    if n > 0 {
        let (w, pts) = dict[n - 1];
        has_is_found(rs, nbrs, dict, bd, b, (n - 1) as nat);
        if pts > 0 { value_mono(dict, w, n, dict.len()); assert(value(dict)(w) > 0); }
    }
}

// Each cell of the board as a class with one letter.
fn singles(bd: &Vec<usize>) -> (r: Vec<Vec<usize>>)
    ensures r@.len() == bd@.len(), forall|c: int| 0 <= c < bd@.len() ==> (#[trigger] r@[c])@ == seq![bd@[c]]
{
    let mut r: Vec<Vec<usize>> = Vec::new();
    let mut i = 0;
    while i < bd.len()
        invariant i <= bd@.len(), r@.len() == i, forall|c: int| 0 <= c < i ==> (#[trigger] r@[c])@ == seq![bd@[c]],
        decreases bd@.len() - i
    {
        let mut v: Vec<usize> = Vec::new();
        v.push(bd[i]);
        assert(v@ =~= seq![bd@[i as int]]);
        r.push(v);
        i += 1;
    }
    r
}
fn count_up(n: usize) -> (r: Vec<usize>)
    ensures r@.len() == n, forall|c: int| 0 <= c < n ==> #[trigger] r@[c] == c
{
    let mut r: Vec<usize> = Vec::new();
    while r.len() < n
        invariant r@.len() <= n, forall|c: int| 0 <= c < r@.len() ==> #[trigger] r@[c] == c,
        decreases n - r@.len()
    { let i = r.len(); r.push(i); }
    r
}
proof fn keep_one_more(kept: Seq<Rec>, r: Rec, dict: Dict, b: Seq<nat>)
    requires one_each(kept, dict, b), distinct_words(dict), r.id < dict.len(), on_board(pv(r.path@), b), forall|k: int| 0 <= k < kept.len() ==> (#[trigger] kept[k]).id != r.id
    ensures one_each(kept.push(r), dict, b), rsum(kept.push(r), dict, value(dict), b) == rsum(kept, dict, value(dict), b) + value(dict)(dict[r.id as int].0) <= total_upto(dict, dict.len())
{
    let next = kept.push(r);
    assert(next.drop_last() =~= kept);
    assert forall|k: int| 0 <= k < next.len() implies (#[trigger] next[k]).id < dict.len() && on_board(pv(next[k].path@), b) by { if k < kept.len() { assert(next[k] == kept[k]); } }
    assert forall|j: int, k: int| 0 <= j < k < next.len() implies (#[trigger] next[j]).id != (#[trigger] next[k]).id by { assert(next[j] == kept[j]); if k < kept.len() { assert(next[k] == kept[k]); } }
    total_of_words(next, dict, b, dict.len());
    assert(value(dict) =~= |w: Word| value_upto(dict, dict.len(), w));
}
fn first_letters(p: &Vec<(usize, usize)>, Ghost(b): Ghost<Seq<nat>>) -> (r: bool)
    requires forall|c: int| 0 <= c < b.len() ==> b[c] == 0, path_in(pv(p@), b.len())
    ensures r == on_board(pv(p@), b)
{
    let ghost q = pv(p@);
    let mut i = 0;
    while i < p.len()
        invariant i <= p@.len(), q == pv(p@), path_in(q, b.len()), forall|c: int| 0 <= c < b.len() ==> b[c] == 0, forall|j: int| 0 <= j < i ==> b[(#[trigger] q[j]).0 as int] == q[j].1,
        decreases p@.len() - i
    {
        assert(q[i as int].0 < b.len());
        if p[i].1 != 0 { assert(b[q[i as int].0 as int] != q[i as int].1); return false; }
        i += 1;
    }
    true
}
pub open spec fn nbrs_ok(nbrs: Cells) -> bool { forall|c: int, k: int| 0 <= c < nbrs.len() && 0 <= k < nbrs[c]@.len() ==> #[trigger] nbrs[c]@[k] < nbrs.len() }
pub fn score_board(t: &TrieN, words: usize, nbrs: &Vec<Vec<usize>>, bd: &Vec<usize>, Ghost(dict): Ghost<Dict>) -> (total: u32)
    requires nbrs@.len() == bd@.len(), nbrs_ok(nbrs@), trie_ok(*t, dict, seq![]), words == dict.len(), distinct_words(dict), total_upto(dict, dict.len()) <= u32::MAX
    ensures total == boggle_score(nv(nbrs@), dict, bv(bd@))
{
    let cls = singles(bd);
    let pos = count_up(bd.len());
    let ghost b: Seq<nat> = Seq::new(bd@.len(), |c: int| 0);
    let ghost g = nv(nbrs@);
    proof {
        assert(class_ok(nbrs@, cls@, pos@));
        assert(picks(b, cls@));
        assert(letters(cls@, b) =~= bv(bd@));
    }
    let recs = find_paths(t, nbrs, &cls, &pos, Ghost(dict));
    let mut seen: Vec<bool> = vec![false; words];
    let mut total: u32 = 0;
    let ghost mut kept: Seq<Rec> = seq![];
    let mut i = 0;
    let ghost v = value(dict);
    while i < recs.len()
        invariant recs_ok(recs@, dict, pos@), i <= recs@.len(), seen@.len() == words, words == dict.len(), pos@.len() == b.len(), forall|c: int| 0 <= c < b.len() ==> b[c] == 0, distinct_words(dict), total_upto(dict, dict.len()) <= u32::MAX,
            v == value(dict), one_each(kept, dict, b), total == rsum(kept, dict, v, b),
            forall|k: int| 0 <= k < kept.len() ==> recs@.contains(#[trigger] kept[k]) && seen@[kept[k].id as int],
            forall|e: int| 0 <= e < words && #[trigger] seen@[e] ==> exists|k: int| 0 <= k < kept.len() && (#[trigger] kept[k]).id == e,
            forall|j: int| 0 <= j < i && on_board(pv((#[trigger] recs@[j]).path@), b) ==> seen@[recs@[j].id as int],
        decreases recs@.len() - i
    {
        let r = &recs[i];
        assert(rec_ok(recs@[i as int], dict, pos@));
        if first_letters(&r.path, Ghost(b)) && !seen[r.id] {
            let ghost next = kept.push(*r);
            let ghost seen0 = seen@;
            proof {
                assert forall|k: int| 0 <= k < kept.len() implies (#[trigger] kept[k]).id != r.id by { assert(seen@[kept[k].id as int]); }
                keep_one_more(kept, *r, dict, b);
            }
            total += r.points;
            seen.set(r.id, true);
            proof {
                assert forall|e: int| 0 <= e < words && #[trigger] seen@[e] implies exists|k: int| 0 <= k < next.len() && (#[trigger] next[k]).id == e by {
                    if e == r.id { assert(next[kept.len() as int].id == e); } else { assert(seen0[e]); let k = choose|k: int| 0 <= k < kept.len() && (#[trigger] kept[k]).id == e; assert(next[k].id == e); }
                }
                assert forall|k: int| 0 <= k < next.len() implies recs@.contains(#[trigger] next[k]) && seen@[next[k].id as int] by { if k < kept.len() { assert(next[k] == kept[k]); } else { assert(recs@[i as int] == next[k]); } }
                kept = next;
            }
        }
        i += 1;
    }
    proof {
        let bd = bv(bd@);
        assert forall|w: Word| #[trigger] value(dict)(w) > 0 implies (found(g, w, bd) == has(kept, dict, w, b)) by {
            let o = one(w, 1);
            assert(cares(o, dict, b, cls@));
            assert(rsum(recs@, dict, o, b) == multi_upto(g, o, bd, cls@.len()));
            if found(g, w, bd) {
                found_counts(g, o, bd, w, cls@.len());
                counts_has(recs@, dict, o, w, b);
                let j = choose|j: int| 0 <= j < recs@.len() && dict[(#[trigger] recs@[j]).id as int].0 == w && on_board(pv(recs@[j].path@), b);
                assert(rec_ok(recs@[j], dict, pos@));
                assert(seen@[recs@[j].id as int]);
                let k = choose|k: int| 0 <= k < kept.len() && (#[trigger] kept[k]).id == recs@[j].id;
                assert(dict[kept[k].id as int].0 == w);
            }
            if has(kept, dict, w, b) {
                let k = choose|k: int| 0 <= k < kept.len() && dict[(#[trigger] kept[k]).id as int].0 == w && on_board(pv(kept[k].path@), b);
                assert(recs@.contains(kept[k]));
                let j = choose|j: int| 0 <= j < recs@.len() && recs@[j] == kept[k];
                assert(has(recs@, dict, w, b));
                has_counts(recs@, dict, o, w, b);
                assert forall|c: int, k: int| 0 <= c < g.len() && 0 <= k < g[c].len() implies #[trigger] g[c][k] < g.len() by { assert(nbrs@[c]@[k] < nbrs@.len()); }
                counted_somewhere(g, w, bd, cls@.len());
            }
        }
        total_of_words(kept, dict, b, dict.len());
        assert(v =~= |w: Word| value_upto(dict, dict.len(), w));
        has_is_found(kept, g, dict, bd, b, dict.len());
    }
    total
}
}
