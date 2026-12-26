use crate::trees::*;
use std::rc::Rc;
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------------------
// The rules of Boggle. Nothing here mentions a trie, a tree or a search.
pub type Path = Seq<(nat, nat)>;
pub type Word = Seq<nat>;
pub type Dict = Seq<(Word, nat)>;

// A way to trace out a word: neighboring cells, none used twice.
pub open spec fn boggle_path(nbrs: Seq<Seq<nat>>, cs: Seq<nat>) -> bool {
    cs.len() > 0 && cs.no_duplicates() && (forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] < nbrs.len())
        && forall|i: int| 0 < i < cs.len() ==> nbrs[cs[i - 1] as int].contains(#[trigger] cs[i])
}
pub open spec fn spell(cs: Seq<nat>, bd: Seq<nat>) -> Word { Seq::new(cs.len(), |i: int| bd[cs[i] as int]) }
pub open spec fn found(nbrs: Seq<Seq<nat>>, w: Word, bd: Seq<nat>) -> bool { exists|cs: Seq<nat>| boggle_path(nbrs, cs) && #[trigger] spell(cs, bd) == w }
// S(B): the points for each word in the dictionary that can be found, however many times.
pub open spec fn boggle_score(nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>) -> nat { boggle_score_upto(nbrs, dict, bd, dict.len()) }
pub open spec fn boggle_score_upto(nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, n: nat) -> nat decreases n {
    if n == 0 { 0 } else { boggle_score_upto(nbrs, dict, bd, (n - 1) as nat) + if found(nbrs, dict[n - 1].0, bd) { dict[n - 1].1 } else { 0 } }
}

// ---------------------------------------------------------------------------
// M(B): the same search as the paper's score(), but without the check for whether a word has
// been found before. v is what each string of letters is worth.
pub open spec fn value_upto(dict: Dict, n: nat, w: Word) -> nat decreases n {
    if n == 0 { 0 } else { value_upto(dict, (n - 1) as nat, w) + if dict[n - 1].0 == w { dict[n - 1].1 } else { 0 } }
}
pub open spec fn value(dict: Dict) -> spec_fn(Word) -> nat { |w: Word| value_upto(dict, dict.len(), w) }
pub open spec fn multi_from(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>) -> nat decreases nbrs.len() - cs.len(), 1nat, 0nat {
    v(spell(cs, bd)) + multi_nbrs(nbrs, v, bd, cs, nbrs[cs.last() as int].len())
}
// The first k neighbors of the last cell. fresh_cell shows that the length check never matters.
pub open spec fn multi_nbrs(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>, k: nat) -> nat decreases nbrs.len() - cs.len(), 0nat, k {
    if k == 0 { 0 } else {
        let c = nbrs[cs.last() as int][k - 1];
        multi_nbrs(nbrs, v, bd, cs, (k - 1) as nat) + if cs.contains(c) || cs.len() >= nbrs.len() { 0 } else { multi_from(nbrs, v, bd, cs.push(c)) }
    }
}
pub open spec fn multi_upto(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, n: nat) -> nat decreases n {
    if n == 0 { 0 } else { multi_upto(nbrs, v, bd, (n - 1) as nat) + multi_from(nbrs, v, bd, seq![(n - 1) as nat]) }
}
pub open spec fn multi_score(nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>) -> nat { multi_upto(nbrs, value(dict), bd, nbrs.len()) }

// ---------------------------------------------------------------------------
// P in B: the path is compatible with the board.
pub open spec fn on_board(p: Path, b: Seq<nat>) -> bool { forall|i: int| 0 <= i < p.len() ==> b[(#[trigger] p[i]).0 as int] == p[i].1 }
pub open spec fn same_pairs(p: Path, q: Path) -> bool { forall|x: (nat, nat)| p.contains(x) <==> #[trigger] q.contains(x) }
// The paper's lemma: P in B doesn't depend on the order of P.
pub proof fn on_board_any_order(p: Path, q: Path, b: Seq<nat>)
    requires same_pairs(p, q)
    ensures on_board(p, b) == on_board(q, b)
{
    if on_board(p, b) { assert forall|i: int| 0 <= i < q.len() implies b[(#[trigger] q[i]).0 as int] == q[i].1 by { assert(q.contains(q[i])); let j = choose|j: int| 0 <= j < p.len() && p[j] == q[i]; assert(b[p[j].0 as int] == p[j].1); } }
    if on_board(q, b) { assert forall|i: int| 0 <= i < p.len() implies b[(#[trigger] p[i]).0 as int] == p[i].1 by { assert(p.contains(p[i])); assert(q.contains(p[i])); let j = choose|j: int| 0 <= j < q.len() && q[j] == p[i]; assert(b[q[j].0 as int] == q[j].1); } }
}

// add_word, the paper's Listing 3.
pub open spec fn empty_sum(cells: nat) -> Sum { Sum { points: 0, kids: Seq::new(cells, |i: int| None) } }
pub open spec fn choice_at(s: Sum, cell: int) -> Choice { match s.kids[cell] { None => Choice { kids: Seq::empty() }, Some(c) => c } }
pub open spec fn child_at(c: Choice, l: nat, cells: nat) -> Sum { match kid(c, l) { None => empty_sum(cells), Some(k) => k } }
pub open spec fn put(c: Choice, l: nat, s: Sum) -> Choice {
    Choice { kids: Seq::new(max(c.kids.len(), l + 1), |i: int| if i == l { Some(s) } else if 0 <= i < c.kids.len() { c.kids[i] } else { None }) }
}
pub open spec fn add_word(s: Sum, p: Path, pts: nat) -> Sum decreases p.len() {
    if p.len() == 0 { Sum { points: s.points + pts, kids: s.kids } } else {
        let (cell, l) = p[0];
        let c = choice_at(s, cell as int);
        Sum { points: s.points, kids: s.kids.update(cell as int, Some(put(c, l, add_word(child_at(c, l, s.kids.len()), p.skip(1), pts)))) }
    }
}
pub open spec fn path_in(p: Path, cells: nat) -> bool { forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).0 < cells }
pub open spec fn gain(yes: bool, pts: nat) -> nat { if yes { pts } else { 0 } }

pub proof fn empty_sum_facts(cells: nat, b: Seq<nat>, pos: Seq<nat>, d: nat, n: nat)
    requires n <= cells
    ensures score_upto(empty_sum(cells), b, n) == 0, bound_upto(empty_sum(cells), n) == 0, wf(empty_sum(cells), cells), orderly(empty_sum(cells), pos, d)
    decreases n
{ if n > 0 { empty_sum_facts(cells, b, pos, d, (n - 1) as nat); } }
pub proof fn update_score(s: Sum, t: Sum, cell: int, b: Seq<nat>, n: nat)
    requires 0 <= cell < s.kids.len(), t.kids == s.kids.update(cell, t.kids[cell]), n <= s.kids.len()
    ensures score_upto(t, b, n) + (if cell < n { cscore(choice_at(s, cell), cell as nat, b) } else { 0 }) == score_upto(s, b, n) + (if cell < n { cscore(choice_at(t, cell), cell as nat, b) } else { 0 })
    decreases n
{ if n > 0 { update_score(s, t, cell, b, (n - 1) as nat); if n - 1 != cell { assert(t.kids[n - 1] == s.kids[n - 1]); } } }
pub proof fn update_bound(s: Sum, t: Sum, cell: int, n: nat)
    requires 0 <= cell < s.kids.len(), t.kids == s.kids.update(cell, t.kids[cell]), n <= s.kids.len()
    ensures bound_upto(t, n) + (if cell < n { cbound(choice_at(s, cell)) } else { 0 }) == bound_upto(s, n) + (if cell < n { cbound(choice_at(t, cell)) } else { 0 })
    decreases n
{ if n > 0 { update_bound(s, t, cell, (n - 1) as nat); if n - 1 != cell { assert(t.kids[n - 1] == s.kids[n - 1]); } } }
pub proof fn put_bound(c: Choice, l: nat, s: Sum, n: nat)
    requires n <= put(c, l, s).kids.len(), kid(c, l) is Some ==> bound(kid(c, l)->0) <= bound(s)
    ensures cbound_upto(put(c, l, s), n) == max(cbound_upto(c, if n <= c.kids.len() { n } else { c.kids.len() }), if l < n { bound(s) } else { 0 })
    decreases n
{ if n > 0 { put_bound(c, l, s, (n - 1) as nat); } }

pub proof fn same_kids(s: Sum, t: Sum, b: Seq<nat>, n: nat)
    requires s.kids == t.kids, n <= s.kids.len()
    ensures score_upto(s, b, n) == score_upto(t, b, n), bound_upto(s, n) == bound_upto(t, n)
    decreases n
{ if n > 0 { same_kids(s, t, b, (n - 1) as nat); } }

// The paper's lemma: F(add_word(T, P, points), B) = F(T, B) + (points if P in B else 0).
pub proof fn add_word_score(s: Sum, p: Path, pts: nat, b: Seq<nat>, cells: nat)
    requires wf(s, cells), path_in(p, cells)
    ensures score(add_word(s, p, pts), b) == score(s, b) + gain(on_board(p, b), pts)
    decreases p.len()
{
    if p.len() > 0 {
        let (cell, l) = p[0];
        let c = choice_at(s, cell as int);
        let k = child_at(c, l, cells);
        let q = p.skip(1);
        let t = add_word(s, p, pts);
        child_wf(s, cell as int, l, cells);
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 < cells by { assert(q[i] == p[i + 1]); }
        add_word_score(k, q, pts, b, cells);
        empty_sum_facts(cells, b, seq![], 0, cells);
        update_score(s, t, cell as int, b, cells);
        assert(on_board(p, b) == (b[cell as int] == l && on_board(q, b))) by {
            if on_board(p, b) { assert(b[p[0].0 as int] == p[0].1); assert forall|i: int| 0 <= i < q.len() implies b[(#[trigger] q[i]).0 as int] == q[i].1 by { assert(q[i] == p[i + 1]); } }
            if b[cell as int] == l && on_board(q, b) { assert forall|i: int| 0 <= i < p.len() implies b[(#[trigger] p[i]).0 as int] == p[i].1 by { if i > 0 { assert(q[i - 1] == p[i]); } } }
        }
        let e = put(c, l, add_word(k, q, pts));
        assert(choice_at(t, cell as int) == e);
        assert(cscore(e, cell, b) == cscore(c, cell, b) + gain(on_board(p, b), pts));
    } else { same_kids(s, add_word(s, p, pts), b, cells); }
}
pub proof fn child_wf(s: Sum, cell: int, l: nat, cells: nat)
    requires wf(s, cells), 0 <= cell < cells
    ensures cwf(choice_at(s, cell), cells), wf(child_at(choice_at(s, cell), l, cells), cells)
{
    empty_sum_facts(cells, seq![], seq![], 0, 0);
    assert(match s.kids[cell] { None => true, Some(c) => cwf(c, cells) });
}
pub proof fn add_word_wf(s: Sum, p: Path, pts: nat, cells: nat)
    requires wf(s, cells), path_in(p, cells)
    ensures wf(add_word(s, p, pts), cells)
    decreases p.len()
{
    let t = add_word(s, p, pts);
    if p.len() > 0 {
        let (cell, l) = p[0];
        let c = choice_at(s, cell as int);
        let q = p.skip(1);
        child_wf(s, cell as int, l, cells);
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 < cells by { assert(q[i] == p[i + 1]); }
        add_word_wf(child_at(c, l, cells), q, pts, cells);
        let e = choice_at(t, cell as int);
        assert(cwf(e, cells)) by { assert forall|i: int| 0 <= i < e.kids.len() implies (match #[trigger] e.kids[i] { None => true, Some(s) => wf(s, cells) }) by { if i != l && i < c.kids.len() { assert(e.kids[i] == c.kids[i]); } } }
        assert forall|i: int| 0 <= i < t.kids.len() implies (match #[trigger] t.kids[i] { None => true, Some(c) => cwf(c, cells) }) by { if i != cell { assert(t.kids[i] == s.kids[i]); } }
    } else {
        assert forall|i: int| 0 <= i < t.kids.len() implies (match #[trigger] t.kids[i] { None => true, Some(c) => cwf(c, cells) }) by { assert(t.kids[i] == s.kids[i]); }
    }
}
// Adding a word raises the bound by at most its points.
pub proof fn add_word_bound(s: Sum, p: Path, pts: nat, cells: nat)
    requires wf(s, cells), path_in(p, cells)
    ensures bound(s) <= bound(add_word(s, p, pts)) <= bound(s) + pts
    decreases p.len()
{
    if p.len() > 0 {
        let (cell, l) = p[0];
        let c = choice_at(s, cell as int);
        let k = child_at(c, l, cells);
        let q = p.skip(1);
        let t = add_word(s, p, pts);
        child_wf(s, cell as int, l, cells);
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 < cells by { assert(q[i] == p[i + 1]); }
        add_word_bound(k, q, pts, cells);
        empty_sum_facts(cells, seq![], seq![], 0, cells);
        update_bound(s, t, cell as int, cells);
        put_bound(c, l, add_word(k, q, pts), put(c, l, add_word(k, q, pts)).kids.len());
        if kid(c, l) is Some { cbound_covers(c, l, c.kids.len()); }
        assert(choice_at(t, cell as int) == put(c, l, add_word(k, q, pts)));
    } else { same_kids(s, add_word(s, p, pts), seq![], cells); }
}
// The path's cells are in split order, starting no earlier than place d.
pub open spec fn sorted_path(p: Path, pos: Seq<nat>, d: nat) -> bool {
    (forall|i: int| 0 <= i < p.len() ==> pos[(#[trigger] p[i]).0 as int] >= d) && forall|i: int, j: int| 0 <= i < j < p.len() ==> pos[(#[trigger] p[i]).0 as int] < pos[(#[trigger] p[j]).0 as int]
}
// Adding sorted paths keeps a tree orderly.
pub proof fn add_word_orderly(s: Sum, p: Path, pts: nat, cells: nat, pos: Seq<nat>, d: nat)
    requires wf(s, cells), path_in(p, cells), orderly(s, pos, d), sorted_path(p, pos, d)
    ensures orderly(add_word(s, p, pts), pos, d)
    decreases p.len()
{
    let t = add_word(s, p, pts);
    if p.len() > 0 {
        let (cell, l) = p[0];
        let c = choice_at(s, cell as int);
        let k = child_at(c, l, cells);
        let q = p.skip(1);
        let pc = pos[cell as int];
        child_wf(s, cell as int, l, cells);
        assert(match s.kids[cell as int] { None => true, Some(k) => pos[cell as int] >= d && corderly(k, pos, pos[cell as int]) });
        assert(corderly(c, pos, pc));
        empty_sum_facts(cells, seq![], pos, pc + 1, 0);
        assert(orderly(k, pos, pc + 1));
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 < cells && pos[q[i].0 as int] >= pc + 1 by { assert(q[i] == p[i + 1]); assert(pos[p[0].0 as int] < pos[p[i + 1].0 as int]); }
        assert(sorted_path(q, pos, pc + 1)) by {
            assert forall|i: int, j: int| 0 <= i < j < q.len() implies pos[(#[trigger] q[i]).0 as int] < pos[(#[trigger] q[j]).0 as int] by { assert(q[i] == p[i + 1] && q[j] == p[j + 1]); }
        }
        add_word_orderly(k, q, pts, cells, pos, pc + 1);
        let e = choice_at(t, cell as int);
        assert(corderly(e, pos, pc)) by { assert forall|i: int| 0 <= i < e.kids.len() implies (match #[trigger] e.kids[i] { None => true, Some(s) => orderly(s, pos, pc + 1) }) by { if i != l && i < c.kids.len() { assert(e.kids[i] == c.kids[i]); } } }
        assert(pos[p[0].0 as int] >= d);
        assert forall|i: int| 0 <= i < t.kids.len() implies (match #[trigger] t.kids[i] { None => true, Some(k) => pos[i] >= d && corderly(k, pos, pos[i]) }) by { if i != cell { assert(t.kids[i] == s.kids[i]); } }
    } else {
        assert forall|i: int| 0 <= i < t.kids.len() implies (match #[trigger] t.kids[i] { None => true, Some(k) => pos[i] >= d && corderly(k, pos, pos[i]) }) by { assert(t.kids[i] == s.kids[i]); }
    }
}

// ---------------------------------------------------------------------------
// A path never runs out of room: if it can grow, it's shorter than the board.
pub proof fn fresh_cell(nbrs: Seq<Seq<nat>>, cs: Seq<nat>, c: nat)
    requires cs.no_duplicates(), !cs.contains(c), c < nbrs.len(), forall|i: int| 0 <= i < cs.len() ==> #[trigger] cs[i] < nbrs.len()
    ensures cs.len() < nbrs.len(), cs.push(c).no_duplicates()
{
    let q = cs.push(c);
    assert(q.no_duplicates()) by { assert forall|i: int, j: int| 0 <= i < q.len() && 0 <= j < q.len() && i != j implies q[i] != q[j] by { if i < cs.len() { assert(cs.contains(cs[i])); } if j < cs.len() { assert(cs.contains(cs[j])); } } }
    let r = Seq::new(q.len(), |i: int| q[i] as int);
    assert(r.no_duplicates());
    r.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, nbrs.len() as int);
    vstd::set_lib::lemma_int_range(0, nbrs.len() as int);
    assert(r.to_set().subset_of(all)) by { assert forall|x: int| r.to_set().contains(x) implies all.contains(x) by { let i = choose|i: int| 0 <= i < r.len() && r[i] == x; if i < cs.len() { assert(cs[i] < nbrs.len()); } } }
    vstd::set_lib::lemma_len_subset(r.to_set(), all);
}
// M(B) counts every way of tracing out a word.
pub proof fn multi_covers(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>, p: Seq<nat>)
    requires boggle_path(nbrs, p), 0 < cs.len() <= p.len(), cs == p.take(cs.len() as int)
    ensures multi_from(nbrs, v, bd, cs) >= v(spell(p, bd))
    decreases p.len() - cs.len()
{
    if cs.len() == p.len() { assert(cs =~= p); } else {
        let n = cs.len() as int;
        let c = p[n];
        assert(cs.last() == p[n - 1]);
        assert(nbrs[p[n - 1] as int].contains(p[n]));
        let nb = nbrs[cs.last() as int];
        let k = choose|k: int| 0 <= k < nb.len() && nb[k] == c;
        assert(cs.push(c) =~= p.take(n + 1));
        multi_covers(nbrs, v, bd, cs.push(c), p);
        assert(!cs.contains(c)) by { if cs.contains(c) { let i = choose|i: int| 0 <= i < cs.len() && cs[i] == c; assert(p[i] == p[n]); } }
        assert(cs.no_duplicates()) by { assert forall|i: int, j: int| 0 <= i < cs.len() && 0 <= j < cs.len() && i != j implies cs[i] != cs[j] by { assert(p[i] != p[j]); } }
        assert forall|i: int| 0 <= i < cs.len() implies #[trigger] cs[i] < nbrs.len() by { assert(cs[i] == p[i]); }
        fresh_cell(nbrs, cs, c);
        nbr_covers(nbrs, v, bd, cs, (k + 1) as nat, nb.len());
    }
}
pub proof fn nbr_covers(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>, k: nat, n: nat)
    requires k <= n
    ensures multi_nbrs(nbrs, v, bd, cs, k) <= multi_nbrs(nbrs, v, bd, cs, n)
    decreases n
{ if k < n { nbr_covers(nbrs, v, bd, cs, k, (n - 1) as nat); } }
pub proof fn found_counts(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, w: Word, n: nat)
    requires found(nbrs, w, bd), n == nbrs.len()
    ensures multi_upto(nbrs, v, bd, n) >= v(w)
{
    let p = choose|p: Seq<nat>| boggle_path(nbrs, p) && #[trigger] spell(p, bd) == w;
    assert(p.take(1) =~= seq![p[0]]);
    multi_covers(nbrs, v, bd, seq![p[0]], p);
    start_counts(nbrs, v, bd, p[0], n);
}
pub proof fn start_counts(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, c: nat, n: nat)
    requires c < n
    ensures multi_upto(nbrs, v, bd, n) >= multi_from(nbrs, v, bd, seq![c])
    decreases n
{ if c < n - 1 { start_counts(nbrs, v, bd, c, (n - 1) as nat); } }
// A dead end in the trie: nothing that starts this way is a word.
pub open spec fn dead(v: spec_fn(Word) -> nat, w: Word) -> bool { forall|x: Word| #[trigger] v(w + x) == 0 }
pub proof fn dead_scores_nothing(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>)
    requires dead(v, spell(cs, bd))
    ensures multi_from(nbrs, v, bd, cs) == 0
    decreases nbrs.len() - cs.len(), 1nat, 0nat
{
    let w = spell(cs, bd);
    assert(w + Seq::<nat>::empty() =~= w);
    dead_nbrs(nbrs, v, bd, cs, nbrs[cs.last() as int].len());
}
pub proof fn dead_nbrs(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>, k: nat)
    requires dead(v, spell(cs, bd))
    ensures multi_nbrs(nbrs, v, bd, cs, k) == 0
    decreases nbrs.len() - cs.len(), 0nat, k
{
    if k > 0 {
        dead_nbrs(nbrs, v, bd, cs, (k - 1) as nat);
        let c = nbrs[cs.last() as int][k - 1];
        if !cs.contains(c) && cs.len() < nbrs.len() {
            let w = spell(cs, bd);
            assert(spell(cs.push(c), bd) =~= w.push(bd[c as int]));
            assert forall|x: Word| #[trigger] v(w.push(bd[c as int]) + x) == 0 by { assert(w.push(bd[c as int]) + x =~= w + (seq![bd[c as int]] + x)); assert(v(w + (seq![bd[c as int]] + x)) == 0); }
            dead_scores_nothing(nbrs, v, bd, cs.push(c));
        }
    }
}

// ---------------------------------------------------------------------------
// The dictionary as a trie. Each node has its word's points and its index in the dictionary.
pub struct TrieN { pub points: u32, pub id: usize, pub kids: Vec<Option<Box<TrieN>>> }

pub open spec fn look(t: TrieN, w: Word) -> (nat, nat) decreases w.len() {
    if w.len() == 0 { (t.points as nat, t.id as nat) } else if w[0] < t.kids@.len() {
        match t.kids@[w[0] as int] { None => (0, 0), Some(k) => look(*k, w.skip(1)) }
    } else { (0, 0) }
}
pub open spec fn wv(w: Seq<usize>) -> Word { Seq::new(w.len(), |i: int| w[i] as nat) }
pub open spec fn dv(d: Seq<(Vec<usize>, u32)>) -> Dict { Seq::new(d.len(), |i: int| (wv(d[i].0@), d[i].1 as nat)) }
// What the trie says about w is right.
pub open spec fn entry_ok(e: (nat, nat), dict: Dict, w: Word) -> bool { e.0 == value(dict)(w) && (e.0 > 0 ==> e.1 < dict.len() && dict[e.1 as int].0 == w) }
// t is the node for everything that starts with `prefix`.
pub open spec fn trie_ok(t: TrieN, dict: Dict, prefix: Word) -> bool { forall|w: Word| entry_ok(#[trigger] look(t, w), dict, prefix + w) }

fn empty_trie() -> (r: TrieN)
    ensures forall|w: Word| (#[trigger] look(r, w)).0 == 0
{ TrieN { points: 0, id: 0, kids: Vec::new() } }
fn trie_add(t: TrieN, w: &Vec<usize>, i: usize, points: u32, id: usize) -> (r: TrieN)
    requires i <= w@.len(), look(t, wv(w@).skip(i as int)).0 + points <= u32::MAX, forall|j: int| 0 <= j < w@.len() ==> #[trigger] w@[j] < 1000
    ensures forall|x: Word| #[trigger] look(r, x) == (if x == wv(w@).skip(i as int) { (look(t, x).0 + points as nat, id as nat) } else { look(t, x) })
        || (x != wv(w@).skip(i as int) && look(r, x).0 == 0 && look(t, x).0 == 0)
    decreases w@.len() - i
{
    let ghost z = wv(w@).skip(i as int);
    if i == w.len() {
        let r = TrieN { points: t.points + points, id, kids: t.kids };
        proof { assert(z =~= Seq::empty()); assert forall|x: Word| x.len() == 0 implies x == z by { assert(x =~= z); } }
        return r;
    }
    let l = w[i];
    let mut kids = t.kids;
    while kids.len() <= l
        invariant l < 1000, kids@.len() >= t.kids@.len(), forall|j: int| 0 <= j < t.kids@.len() ==> kids@[j] == t.kids@[j], forall|j: int| t.kids@.len() <= j < kids@.len() ==> kids@[j] is None,
        decreases 1000 - kids@.len()
    { kids.push(None); }
    let ghost k0 = kids@;
    let child = match kids[l].take() { None => empty_trie(), Some(k) => *k };
    let ghost z1 = wv(w@).skip(i + 1);
    proof {
        assert(z.skip(1) =~= z1);
        assert(z[0] == l);
        assert(look(child, z1).0 == look(t, z).0);
    }
    let new = trie_add(child, w, i + 1, points, id);
    kids.set(l, Some(Box::new(new)));
    let r = TrieN { points: t.points, id: t.id, kids };
    proof {
        assert forall|x: Word| #[trigger] look(r, x) == (if x == z { (look(t, x).0 + points as nat, id as nat) } else { look(t, x) }) || (x != z && look(r, x).0 == 0 && look(t, x).0 == 0) by {
            if x.len() > 0 {
                if x[0] == l {
                    let y = x.skip(1);
                    assert(x == z <==> y == z1) by { if y == z1 { assert(x =~= z) by { assert forall|j: int| 0 <= j < x.len() implies x[j] == z[j] by { if j > 0 { assert(y[j - 1] == z1[j - 1]); } } assert(x.len() == z.len()); } } }
                    assert(look(r, x) == look(new, y));
                    if l < t.kids@.len() && t.kids@[l as int] is Some { assert(look(t, x) == look(child, y)); } else { assert(look(t, x).0 == 0 && look(child, y).0 == 0); }
                } else if x[0] < k0.len() { assert(r.kids@[x[0] as int] == k0[x[0] as int]); }
            }
        }
    }
    r
}
pub open spec fn total_upto(dict: Dict, n: nat) -> nat decreases n { if n == 0 { 0 } else { total_upto(dict, (n - 1) as nat) + dict[n - 1].1 } }
pub proof fn value_le_total(dict: Dict, w: Word, n: nat) ensures value_upto(dict, n, w) <= total_upto(dict, n) decreases n { if n > 0 { value_le_total(dict, w, (n - 1) as nat); } }
pub proof fn total_mono(dict: Dict, i: nat, n: nat) requires i <= n ensures total_upto(dict, i) <= total_upto(dict, n) decreases n { if i < n { total_mono(dict, i, (n - 1) as nat); } }

pub open spec fn dict_ok(dict: Seq<(Vec<usize>, u32)>) -> bool {
    total_upto(dv(dict), dict.len()) <= u32::MAX && forall|i: int, j: int| 0 <= i < dict.len() && 0 <= j < dict[i].0@.len() ==> #[trigger] dict[i].0@[j] < 1000
}
pub fn make_trie(dict: &Vec<(Vec<usize>, u32)>) -> (t: TrieN)
    requires dict_ok(dict@)
    ensures trie_ok(t, dv(dict@), seq![])
{
    let mut t = empty_trie();
    let ghost d = dv(dict@);
    let mut i = 0;
    while i < dict.len()
        invariant i <= dict@.len(), d == dv(dict@), dict_ok(dict@),
            forall|w: Word| ({ let e = #[trigger] look(t, w); e.0 == value_upto(d, i as nat, w) && (e.0 > 0 ==> e.1 < i && d[e.1 as int].0 == w) }),
        decreases dict@.len() - i
    {
        let ghost z = wv(dict@[i as int].0@);
        let ghost t0 = t;
        proof {
            assert(z.skip(0) =~= z);
            assert(d[i as int].0 == z);
            value_le_total(d, z, i as nat);
            total_mono(d, i as nat + 1, d.len());
            assert(look(t, z).0 == value_upto(d, i as nat, z));
        }
        let e = &dict[i];
        t = trie_add(t, &e.0, 0, e.1, i);
        proof {
            assert forall|w: Word| ({ let e = #[trigger] look(t, w); e.0 == value_upto(d, i as nat + 1, w) && (e.0 > 0 ==> e.1 < i + 1 && d[e.1 as int].0 == w) }) by {
                assert(look(t0, w).0 == value_upto(d, i as nat, w));
            }
        }
        i += 1;
    }
    proof { assert forall|w: Word| entry_ok(#[trigger] look(t, w), d, seq![] + w) by { assert(Seq::<nat>::empty() + w =~= w); } }
    t
}

// ---------------------------------------------------------------------------
// Executable add_word. It updates the tree in place, unless some of it is shared.
pub open spec fn pv(p: Seq<(usize, usize)>) -> Path { Seq::new(p.len(), |i: int| (p[i].0 as nat, p[i].1 as nat)) }

fn empty_node(cells: usize) -> (r: SumN)
    ensures sv(r) == empty_sum(cells as nat), valid(r)
{
    let mut kids: Vec<Option<Rc<ChoiceN>>> = Vec::new();
    while kids.len() < cells
        invariant kids@.len() <= cells, forall|i: int| 0 <= i < kids@.len() ==> kids@[i] is None,
        decreases cells - kids@.len()
    { kids.push(None); }
    let r = SumN { points: 0, bound: 0, kids };
    proof { assert(sv(r).kids =~= empty_sum(cells as nat).kids); empty_sum_facts(cells as nat, seq![], seq![], 0, cells as nat); }
    r
}
fn own_sum(s: Rc<SumN>) -> (r: SumN)
    requires valid(*s)
    ensures sv(r) == sv(*s), valid(r)
{
    match Rc::try_unwrap(s) {
        Ok(s) => s,
        Err(s) => {
            let mut kids: Vec<Option<Rc<ChoiceN>>> = Vec::new();
            let mut i = 0;
            while i < s.kids.len()
                invariant i <= s.kids@.len(), kids@.len() == i, valid(*s),
                    forall|j: int| 0 <= j < i ==> ocv(#[trigger] kids@[j]) == sv(*s).kids[j] && ocvalid(kids@[j]),
                decreases s.kids@.len() - i
            {
                assert(match s.kids@[i as int] { None => true, Some(c) => cvalid(*c) });
                let k = match &s.kids[i] { Some(c) => Some(c.clone()), None => None };
                kids.push(k);
                i += 1;
            }
            let r = SumN { points: s.points, bound: s.bound, kids };
            proof {
                assert(sv(r).kids =~= sv(*s).kids) by { assert forall|j: int| 0 <= j < kids@.len() implies sv(r).kids[j] == sv(*s).kids[j] by { assert(ocv(kids@[j]) == sv(*s).kids[j]); } }
                assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(c) => cvalid(*c) }) by { assert(ocvalid(kids@[j])); }
            }
            r
        }
    }
}
fn own_choice(c: Rc<ChoiceN>) -> (r: ChoiceN)
    requires cvalid(*c)
    ensures cv(r) == cv(*c), cvalid(r)
{
    match Rc::try_unwrap(c) {
        Ok(c) => c,
        Err(c) => {
            let mut kids: Vec<Option<Rc<SumN>>> = Vec::new();
            let mut i = 0;
            while i < c.kids.len()
                invariant i <= c.kids@.len(), kids@.len() == i, cvalid(*c),
                    forall|j: int| 0 <= j < i ==> osv(#[trigger] kids@[j]) == cv(*c).kids[j] && ovalid(kids@[j]),
                decreases c.kids@.len() - i
            {
                assert(match c.kids@[i as int] { None => true, Some(s) => valid(*s) });
                let k = match &c.kids[i] { Some(s) => Some(s.clone()), None => None };
                kids.push(k);
                i += 1;
            }
            let r = ChoiceN { bound: c.bound, kids };
            proof {
                assert(cv(r).kids =~= cv(*c).kids) by { assert forall|j: int| 0 <= j < kids@.len() implies cv(r).kids[j] == cv(*c).kids[j] by { assert(osv(kids@[j]) == cv(*c).kids[j]); } }
                assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(s) => valid(*s) }) by { assert(ovalid(kids@[j])); }
            }
            r
        }
    }
}
// The letter's child, taken out of the choice node.
fn take_child(kids: &mut Vec<Option<Rc<SumN>>>, l: usize, cells: usize, Ghost(c): Ghost<ChoiceN>) -> (r: SumN)
    requires old(kids)@ == c.kids@, cvalid(c), l < 32
    ensures valid(r), sv(r) == child_at(cv(c), l as nat, cells as nat), final(kids)@.len() == max(c.kids@.len(), (l + 1) as nat), final(kids)@.len() <= 32,
        forall|j: int| 0 <= j < final(kids)@.len() && j != l ==> osv(#[trigger] final(kids)@[j]) == (if j < c.kids@.len() { cv(c).kids[j] } else { None }) && ovalid(final(kids)@[j]),
{
    while kids.len() <= l
        invariant l < 32, c.kids@.len() <= 32, c.kids@.len() <= kids@.len() <= max(c.kids@.len(), (l + 1) as nat), forall|j: int| 0 <= j < c.kids@.len() ==> kids@[j] == c.kids@[j], forall|j: int| c.kids@.len() <= j < kids@.len() ==> kids@[j] is None,
        decreases 32 - kids@.len()
    { kids.push(None); }
    let ghost k0 = kids@;
    proof { assert forall|j: int| 0 <= j < k0.len() implies osv(#[trigger] k0[j]) == (if j < c.kids@.len() { cv(c).kids[j] } else { None }) && ovalid(k0[j]) by { if j < c.kids@.len() { assert(match c.kids@[j] { None => true, Some(s) => valid(*s) }); } } }
    let o = kids[l].take();
    assert(o == k0[l as int]);
    match o { None => empty_node(cells), Some(s) => own_sum(s) }
}
// Put the updated child back.
fn with_child(kids: Vec<Option<Rc<SumN>>>, l: usize, k: SumN, before: u32, Ghost(c): Ghost<ChoiceN>) -> (r: ChoiceN)
    requires cvalid(c), valid(k), before == c.bound, l < kids@.len() <= 32, kids@.len() == max(c.kids@.len(), (l + 1) as nat),
        kid(cv(c), l as nat) is Some ==> bound(kid(cv(c), l as nat)->0) <= bound(sv(k)),
        forall|j: int| 0 <= j < kids@.len() && j != l ==> osv(#[trigger] kids@[j]) == (if j < c.kids@.len() { cv(c).kids[j] } else { None }) && ovalid(kids@[j]),
    ensures cvalid(r), cv(r) == put(cv(c), l as nat, sv(k)), r.bound >= before, r.bound == max(before as nat, bound(sv(k)))
{
    let ghost m = put(cv(c), l as nat, sv(k));
    let ghost k0 = kids@;
    let after = if k.bound > before { k.bound } else { before };
    let mut kids = kids;
    let ghost mk = sv(k);
    kids.set(l, Some(Rc::new(k)));
    let r = ChoiceN { bound: after, kids };
    proof {
        assert(cv(r).kids =~= m.kids) by { assert forall|j: int| 0 <= j < m.kids.len() implies cv(r).kids[j] == #[trigger] m.kids[j] by { if j != l { assert(osv(k0[j]) == (if j < c.kids@.len() { cv(c).kids[j] } else { None })); } } }
        put_bound(cv(c), l as nat, mk, m.kids.len());
        assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(s) => valid(*s) }) by { if j != l { assert(ovalid(k0[j])); } }
    }
    r
}
fn with_choice(points: u32, bound: u32, kids: Vec<Option<Rc<ChoiceN>>>, cell: usize, e: ChoiceN, Ghost(s): Ghost<SumN>) -> (r: SumN)
    requires valid(s), cell < s.kids@.len(), kids@ == s.kids@.update(cell as int, None), cvalid(e), points == s.points, bound + cbound(choice_at(sv(s), cell as int)) == s.bound + e.bound
    ensures valid(r), sv(r) == (Sum { points: s.points as nat, kids: sv(s).kids.update(cell as int, Some(cv(e))) }), r.kids@.len() == s.kids@.len()
{
    let ghost m = Sum { points: s.points as nat, kids: sv(s).kids.update(cell as int, Some(cv(e))) };
    let ghost k0 = kids@;
    let ghost me = cv(e);
    let mut kids = kids;
    kids.set(cell, Some(Rc::new(e)));
    let r = SumN { points, bound, kids };
    proof {
        assert(sv(r).kids =~= m.kids) by { assert forall|j: int| 0 <= j < s.kids@.len() implies sv(r).kids[j] == #[trigger] m.kids[j] by { if j != cell { assert(k0[j] == s.kids@[j]); assert(m.kids[j] == sv(s).kids[j]); } } }
        update_bound(sv(s), m, cell as int, s.kids@.len());
        assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(c) => cvalid(*c) }) by { if j != cell { assert(k0[j] == s.kids@[j]); assert(match s.kids@[j] { None => true, Some(c) => cvalid(*c) }); } }
    }
    r
}
// Take a cell's choice node out of the tree, or start a new one.
fn take_choice(kids: &mut Vec<Option<Rc<ChoiceN>>>, cell: usize, Ghost(s): Ghost<SumN>) -> (c: ChoiceN)
    requires valid(s), cell < s.kids@.len(), old(kids)@ == s.kids@
    ensures cvalid(c), cv(c) == choice_at(sv(s), cell as int), final(kids)@ == s.kids@.update(cell as int, None), c.bound <= s.bound
{
    let ghost n = s.kids@.len();
    proof {
        assert(match s.kids@[cell as int] { None => true, Some(c) => cvalid(*c) });
        update_bound(sv(s), Sum { points: 0, kids: sv(s).kids.update(cell as int, None) }, cell as int, n);
    }
    match kids[cell].take() {
        None => {
            let c = ChoiceN { bound: 0, kids: Vec::new() };
            assert(cv(c).kids =~= Seq::empty());
            c
        }
        Some(c) => own_choice(c),
    }
}
pub proof fn add_word_unfold(s: Sum, p: Path, pts: nat)
    requires p.len() > 0
    ensures ({
        let (cell, l) = p[0];
        let c = choice_at(s, cell as int);
        add_word(s, p, pts) == (Sum { points: s.points, kids: s.kids.update(cell as int, Some(put(c, l, add_word(child_at(c, l, s.kids.len()), p.skip(1), pts)))) })
    })
{}
fn add_path(s: SumN, p: &Vec<(usize, usize)>, i: usize, pts: u32) -> (r: SumN)
    requires valid(s), wf(sv(s), s.kids@.len()), i <= p@.len(), path_in(pv(p@), s.kids@.len()), forall|j: int| 0 <= j < p@.len() ==> (#[trigger] p@[j]).1 < 32, s.bound + pts <= u32::MAX
    ensures valid(r), sv(r) == add_word(sv(s), pv(p@).skip(i as int), pts as nat), r.kids@.len() == s.kids@.len()
    decreases p@.len() - i
{
    hide(wf);
    hide(add_word);
    hide(valid);
    hide(cvalid);
    hide(bound);
    hide(cbound);
    let ghost q = pv(p@).skip(i as int);
    let cells = s.kids.len();
    let ghost n = cells as nat;
    let ghost ms = sv(s);
    proof {
        assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).0 < n by { assert(q[j] == pv(p@)[i + j]); }
        reveal(valid);
    }
    if i == p.len() { return add_here(s, pts, Ghost(q)); }
    let (cell, l) = p[i];
    assert(q[0] == (cell as nat, l as nat)) by { assert(q[0] == pv(p@)[i as int]); }
    let mut kids = s.kids;
    let c = take_choice(&mut kids, cell, Ghost(s));
    let ghost c0 = c;
    let ghost mc = cv(c);
    let before = c.bound;
    let mut ck = c.kids;
    let child = take_child(&mut ck, l, cells, Ghost(c0));
    let ghost t = q.skip(1);
    proof {
        child_wf(ms, cell as int, l as nat, n);
        if kid(mc, l as nat) is Some { cbound_covers(mc, l as nat, mc.kids.len()); } else { empty_sum_facts(n, seq![], seq![], 0, n); }
        assert(child.bound <= before) by { reveal(bound); reveal(cbound); reveal(valid); reveal(cvalid); }
        assert(pv(p@).skip(i + 1) =~= t);
        assert(sv(child).kids.len() == n && child.kids@.len() == n) by { reveal(wf); }
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).0 < n by { assert(t[j] == q[j + 1]); }
        add_word_bound(sv(child), t, pts as nat, n);
    }
    let k = add_path(child, p, i + 1, pts);
    let ghost mk = sv(k);
    proof { reveal(valid); reveal(cvalid); }
    let e = with_child(ck, l, k, before, Ghost(c0));
    let r = with_choice(s.points, s.bound - before + e.bound, kids, cell, e, Ghost(s));
    proof { add_word_unfold(ms, q, pts as nat); }
    r
}
fn add_here(s: SumN, pts: u32, Ghost(q): Ghost<Path>) -> (r: SumN)
    requires valid(s), s.bound + pts <= u32::MAX, q.len() == 0
    ensures valid(r), sv(r) == add_word(sv(s), q, pts as nat), r.kids@.len() == s.kids@.len()
{
    let r = SumN { points: s.points + pts, bound: s.bound + pts, kids: s.kids };
    proof {
        assert(sv(r).kids =~= sv(s).kids);
        same_kids(sv(s), sv(r), seq![], s.kids@.len());
        assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(c) => cvalid(*c) }) by { assert(match s.kids@[j] { None => true, Some(c) => cvalid(*c) }); }
    }
    r
}

// ---------------------------------------------------------------------------
// The search. A board b picks an index into each cell's letters; letters(cls, b) is the
// Boggle board that makes.
pub struct Rec { pub path: Vec<(usize, usize)>, pub id: usize, pub points: u32 }
pub type Cells = Seq<Vec<usize>>;

pub open spec fn nv(nbrs: Cells) -> Seq<Seq<nat>> { Seq::new(nbrs.len(), |c: int| wv(nbrs[c]@)) }
pub open spec fn letters(cls: Cells, b: Seq<nat>) -> Seq<nat> { Seq::new(b.len(), |c: int| cls[c]@[b[c] as int] as nat) }
pub open spec fn picks(b: Seq<nat>, cls: Cells) -> bool { b.len() == cls.len() && forall|c: int| 0 <= c < cls.len() ==> #[trigger] b[c] < cls[c]@.len() }
pub open spec fn cells_of(p: Path) -> Seq<nat> { Seq::new(p.len(), |i: int| p[i].0) }
pub open spec fn word_of(p: Path, cls: Cells) -> Word { Seq::new(p.len(), |i: int| cls[p[i].0 as int]@[p[i].1 as int] as nat) }

pub open spec fn class_ok(nbrs: Cells, cls: Cells, pos: Seq<usize>) -> bool {
    nbrs.len() == cls.len() && pos.len() == cls.len()
        && (forall|c: int, k: int| 0 <= c < nbrs.len() && 0 <= k < nbrs[c]@.len() ==> #[trigger] nbrs[c]@[k] < nbrs.len())
        && (forall|c: int| 0 <= c < cls.len() ==> (#[trigger] cls[c])@.len() <= 32)
        && (forall|c: int, d: int| 0 <= c < pos.len() && 0 <= d < pos.len() && c != d ==> #[trigger] pos[c] != #[trigger] pos[d])
}
// The search's path so far: distinct cells, and a letter from the class for each.
pub open spec fn partial(p: Path, cls: Cells) -> bool {
    cells_of(p).no_duplicates() && forall|i: int| 0 <= i < p.len() ==> (#[trigger] p[i]).0 < cls.len() && p[i].1 < cls[p[i].0 as int]@.len()
}
pub open spec fn rec_ok(r: Rec, dict: Dict, pos: Seq<usize>) -> bool {
    path_in(pv(r.path@), pos.len()) && (forall|j: int| 0 <= j < r.path@.len() ==> (#[trigger] r.path@[j]).1 < 32)
        && sorted_path(pv(r.path@), bv(pos), 0) && r.id < dict.len() && r.points == value(dict)(dict[r.id as int].0)
}
pub open spec fn recs_ok(rs: Seq<Rec>, dict: Dict, pos: Seq<usize>) -> bool { forall|i: int| 0 <= i < rs.len() ==> rec_ok(#[trigger] rs[i], dict, pos) }
// What the listed paths that are on board b add up to, if each word w is worth v(w).
pub open spec fn rsum(rs: Seq<Rec>, dict: Dict, v: spec_fn(Word) -> nat, b: Seq<nat>) -> nat decreases rs.len() {
    if rs.len() == 0 { 0 } else { rsum(rs.drop_last(), dict, v, b) + gain(on_board(pv(rs.last().path@), b), v(dict[rs.last().id as int].0)) }
}
pub open spec fn supported(v: spec_fn(Word) -> nat, dict: Dict) -> bool { forall|w: Word| #[trigger] v(w) > 0 ==> value(dict)(w) > 0 }
pub open spec fn cares(v: spec_fn(Word) -> nat, dict: Dict, b: Seq<nat>, cls: Cells) -> bool { supported(v, dict) && picks(b, cls) }

// Is this cell on the path already?
fn used(choices: &Vec<(usize, usize)>, c: usize) -> (r: bool)
    ensures r == cells_of(pv(choices@)).contains(c as nat)
{
    let ghost cs = cells_of(pv(choices@));
    let mut i = 0;
    while i < choices.len()
        invariant i <= choices@.len(), cs == cells_of(pv(choices@)), forall|j: int| 0 <= j < i ==> cs[j] != c,
        decreases choices@.len() - i
    {
        if choices[i].0 == c { assert(cs[i as int] == c); return true; }
        i += 1;
    }
    false
}
pub proof fn insert_sorted(q: Path, y: (nat, nat), i: int, ps: Seq<nat>)
    requires sorted_path(q, ps, 0), 0 <= i <= q.len(), i > 0 ==> ps[q[i - 1].0 as int] < ps[y.0 as int], forall|j: int| i <= j < q.len() ==> ps[(#[trigger] q[j]).0 as int] > ps[y.0 as int]
    ensures sorted_path(q.insert(i, y), ps, 0)
{
    let r = q.insert(i, y);
    assert forall|a: int, c: int| 0 <= a < c < r.len() implies ps[(#[trigger] r[a]).0 as int] < ps[(#[trigger] r[c]).0 as int] by {
        let a1 = if a < i { a } else { a - 1 };
        let c1 = if c < i { c } else { c - 1 };
        if a != i { assert(r[a] == q[a1]); }
        if c != i { assert(r[c] == q[c1]); }
        if a != i && c != i { assert(ps[q[a1].0 as int] < ps[q[c1].0 as int]); }
        if c == i && a < i - 1 { assert(ps[q[a].0 as int] < ps[q[i - 1].0 as int]); }
    }
}
pub proof fn insert_pairs(q: Path, t: Path, y: (nat, nat), i: int)
    requires same_pairs(q, t), 0 <= i <= q.len()
    ensures same_pairs(q.insert(i, y), t.push(y))
{
    let r = q.insert(i, y);
    let t1 = t.push(y);
    assert forall|z: (nat, nat)| r.contains(z) <==> #[trigger] t1.contains(z) by {
        assert(q.contains(z) <==> t.contains(z));
        if r.contains(z) { let j = choose|j: int| 0 <= j < r.len() && r[j] == z; if j == i { assert(t1[t.len() as int] == z); } else { assert(q[if j < i { j } else { j - 1 }] == z); let m = choose|m: int| 0 <= m < t.len() && t[m] == z; assert(t1[m] == z); } }
        if t1.contains(z) { let j = choose|j: int| 0 <= j < t1.len() && t1[j] == z; if j == t.len() { assert(r[i] == z); } else { assert(t[j] == z); let m = choose|m: int| 0 <= m < q.len() && q[m] == z; assert(r[if m < i { m } else { m + 1 }] == z); } }
    }
}
// The path's cells in split order.
fn sort_path(choices: &Vec<(usize, usize)>, pos: &Vec<usize>, Ghost(cls): Ghost<Cells>) -> (r: Vec<(usize, usize)>)
    requires partial(pv(choices@), cls), cls.len() == pos@.len(), forall|c: int, d: int| 0 <= c < pos@.len() && 0 <= d < pos@.len() && c != d ==> #[trigger] pos@[c] != #[trigger] pos@[d]
    ensures same_pairs(pv(r@), pv(choices@)), sorted_path(pv(r@), bv(pos@), 0)
{
    let ghost p = pv(choices@);
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut k = 0;
    assert(p.take(0) =~= pv(out@));
    while k < choices.len()
        invariant k <= choices@.len(), p == pv(choices@), partial(p, cls), cls.len() == pos@.len(), out@.len() == k,
            forall|c: int, d: int| 0 <= c < pos@.len() && 0 <= d < pos@.len() && c != d ==> #[trigger] pos@[c] != #[trigger] pos@[d],
            same_pairs(pv(out@), p.take(k as int)), sorted_path(pv(out@), bv(pos@), 0),
        decreases choices@.len() - k
    {
        let x = choices[k];
        assert(p[k as int] == (x.0 as nat, x.1 as nat));
        let ghost q = pv(out@);
        let ghost ps = bv(pos@);
        proof {
            assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).0 < pos@.len() && q[j].0 != x.0 by {
                assert(q.contains(q[j]));
                assert(p.take(k as int).contains(q[j]));
                let m = choose|m: int| 0 <= m < k && p.take(k as int)[m] == q[j];
                assert(p[m] == q[j]);
                assert(cells_of(p)[m] != cells_of(p)[k as int]);
            }
        }
        let mut i = out.len();
        while i > 0 && pos[{ assert(q[i - 1].0 < pos@.len()); out[i - 1].0 }] > pos[x.0]
            invariant i <= out@.len(), q == pv(out@), ps == bv(pos@), x.0 < pos@.len(), sorted_path(q, ps, 0),
                forall|j: int| 0 <= j < q.len() ==> (#[trigger] q[j]).0 < pos@.len() && q[j].0 != x.0,
                forall|j: int| i <= j < q.len() ==> ps[(#[trigger] q[j]).0 as int] > pos@[x.0 as int],
            decreases i
        { i -= 1; }
        out.insert(i, x);
        proof {
            let y = (x.0 as nat, x.1 as nat);
            assert(pv(out@) =~= q.insert(i as int, y));
            if i > 0 { assert(q[i - 1].0 != x.0); assert(pos@[q[i - 1].0 as int] != pos@[x.0 as int]); }
            insert_sorted(q, y, i as int, ps);
            assert(p.take(k + 1) =~= p.take(k as int).push(y));
            insert_pairs(q, p.take(k as int), y, i as int);
        }
        k += 1;
    }
    assert(p.take(k as int) =~= p);
    out
}
pub fn trie_child<'a>(t: &'a TrieN, l: usize) -> (r: Option<&'a TrieN>)
    ensures match r { None => forall|x: Word| (#[trigger] look(*t, seq![l as nat] + x)).0 == 0, Some(k) => forall|x: Word| #[trigger] look(*k, x) == look(*t, seq![l as nat] + x) }
{
    proof { assert forall|x: Word| (#[trigger] (seq![l as nat] + x)).skip(1) == x && (seq![l as nat] + x)[0] == l by { assert((seq![l as nat] + x).skip(1) =~= x); } }
    if l < t.kids.len() { match &t.kids[l] { None => None, Some(k) => Some(&**k) } } else { None }
}
// If the path is on the board, its letters are the board's letters.
pub proof fn spell_on_board(p: Path, cls: Cells, b: Seq<nat>)
    requires partial(p, cls), picks(b, cls), on_board(p, b)
    ensures spell(cells_of(p), letters(cls, b)) == word_of(p, cls)
{ assert(spell(cells_of(p), letters(cls, b)) =~= word_of(p, cls)) by { assert forall|i: int| 0 <= i < p.len() implies #[trigger] spell(cells_of(p), letters(cls, b))[i] == word_of(p, cls)[i] by { assert(b[p[i].0 as int] == p[i].1); } } }
pub proof fn on_board_push(p: Path, x: (nat, nat), b: Seq<nat>)
    ensures on_board(p.push(x), b) == (on_board(p, b) && b[x.0 as int] == x.1)
{
    let q = p.push(x);
    if on_board(q, b) { assert(q[p.len() as int] == x); assert forall|i: int| 0 <= i < p.len() implies b[(#[trigger] p[i]).0 as int] == p[i].1 by { assert(q[i] == p[i]); } }
    if on_board(p, b) && b[x.0 as int] == x.1 { assert forall|i: int| 0 <= i < q.len() implies b[(#[trigger] q[i]).0 as int] == q[i].1 by { if i < p.len() { assert(q[i] == p[i]); } } }
}
pub open spec fn from_path(nbrs: Cells, cls: Cells, v: spec_fn(Word) -> nat, b: Seq<nat>, cs: Seq<nat>) -> nat { multi_from(nv(nbrs), v, letters(cls, b), cs) }

// The word at this trie node, if there is one.
fn record(t: &TrieN, choices: &Vec<(usize, usize)>, recs: &mut Vec<Rec>, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, pos: &Vec<usize>, Ghost(dict): Ghost<Dict>)
    requires class_ok(nbrs@, cls@, pos@), partial(pv(choices@), cls@), trie_ok(*t, dict, word_of(pv(choices@), cls@)), recs_ok(old(recs)@, dict, pos@)
    ensures recs_ok(final(recs)@, dict, pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(final(recs)@, dict, v, b) == rsum(old(recs)@, dict, v, b)
            + gain(on_board(pv(choices@), b), v(spell(cells_of(pv(choices@)), letters(cls@, b)))),
{
    let ghost p = pv(choices@);
    let ghost w = word_of(p, cls@);
    let ghost r0 = recs@;
    proof {
        assert(w + Seq::<nat>::empty() =~= w);
        assert(entry_ok(look(*t, Seq::empty()), dict, w + Seq::<nat>::empty()));
    }
    if t.points > 0 {
        let path = sort_path(choices, pos, Ghost(cls@));
        let ghost q = pv(path@);
        proof {
            assert forall|j: int| 0 <= j < q.len() implies (#[trigger] q[j]).0 < pos@.len() && q[j].1 < 32 by {
                assert(q.contains(q[j])); assert(p.contains(q[j]));
                let m = choose|m: int| 0 <= m < p.len() && p[m] == q[j];
                assert(p[m].1 < cls@[p[m].0 as int]@.len() <= 32);
            }
            assert forall|j: int| 0 <= j < path@.len() implies (#[trigger] path@[j]).1 < 32 by { assert(q[j].1 < 32); }
        }
        let rec = Rec { path, id: t.id, points: t.points };
        assert(rec_ok(rec, dict, pos@));
        recs.push(rec);
        proof {
            assert(recs@.drop_last() =~= r0);
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b) + gain(on_board(p, b), v(spell(cells_of(p), letters(cls@, b)))) by {
                on_board_any_order(q, p, b);
                if on_board(p, b) { spell_on_board(p, cls@, b); }
            }
        }
    } else {
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b) + gain(on_board(p, b), v(spell(cells_of(p), letters(cls@, b)))) by {
                if on_board(p, b) { spell_on_board(p, cls@, b); assert(v(w) == 0); }
            }
        }
    }
}
pub proof fn next_nbr(nbrs: Seq<Seq<nat>>, v: spec_fn(Word) -> nat, bd: Seq<nat>, cs: Seq<nat>, k: nat, c: nat)
    requires c == nbrs[cs.last() as int][k as int], cs.contains(c) || cs.len() < nbrs.len()
    ensures multi_nbrs(nbrs, v, bd, cs, k + 1) == multi_nbrs(nbrs, v, bd, cs, k) + if cs.contains(c) { 0 } else { multi_from(nbrs, v, bd, cs.push(c)) }
{}
// sum_step: record the word here, then move to each neighbor.
fn sum_step(idx: usize, t: &TrieN, choices: &mut Vec<(usize, usize)>, recs: &mut Vec<Rec>, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, pos: &Vec<usize>, Ghost(dict): Ghost<Dict>)
    requires class_ok(nbrs@, cls@, pos@), partial(pv(old(choices)@), cls@), old(choices)@.len() > 0, old(choices)@.last().0 == idx, old(choices)@.len() <= cls@.len(),
        trie_ok(*t, dict, word_of(pv(old(choices)@), cls@)), recs_ok(old(recs)@, dict, pos@)
    ensures final(choices)@ == old(choices)@, recs_ok(final(recs)@, dict, pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(final(recs)@, dict, v, b) == rsum(old(recs)@, dict, v, b)
            + gain(on_board(pv(old(choices)@), b), from_path(nbrs@, cls@, v, b, cells_of(pv(old(choices)@)))),
    decreases cls@.len() - old(choices)@.len(), 1nat
{
    hide(multi_from);
    hide(trie_ok);
    hide(on_board);
    hide(rsum);
    let ghost ch = choices@;
    let ghost p = pv(ch);
    let ghost cs = cells_of(p);
    let ghost r0 = recs@;
    let ghost g = nv(nbrs@);
    record(t, choices, recs, nbrs, cls, pos, Ghost(dict));
    assert(p[ch.len() - 1].0 == idx && idx < cls@.len());
    assert(cs.last() == idx);
    let near = &nbrs[idx];
    let mut k = 0;
    while k < near.len()
        invariant class_ok(nbrs@, cls@, pos@), k <= near@.len(), *near == nbrs@[idx as int], idx < nbrs@.len(), choices@ == ch, ch == old(choices)@, p == pv(ch), cs == cells_of(p), cs.last() == idx,
            partial(p, cls@), 0 < ch.len() <= cls@.len(), trie_ok(*t, dict, word_of(p, cls@)), recs_ok(recs@, dict, pos@), g == nv(nbrs@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b)
                + gain(on_board(p, b), v(spell(cs, letters(cls@, b))) + multi_nbrs(g, v, letters(cls@, b), cs, k as nat)),
        decreases near@.len() - k
    {
        let c = near[k];
        let ghost r1 = recs@;
        assert(nbrs@[idx as int]@[k as int] < nbrs@.len());
        assert(g[idx as int][k as int] == c);
        if !used(choices, c) {
            proof {
                assert forall|i: int| 0 <= i < cs.len() implies #[trigger] cs[i] < g.len() by { assert(p[i].0 < cls@.len()); }
                fresh_cell(g, cs, c as nat);
            }
            choice_step(c, t, choices, recs, nbrs, cls, pos, Ghost(dict));
        }
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b)
                + gain(on_board(p, b), v(spell(cs, letters(cls@, b))) + multi_nbrs(g, v, letters(cls@, b), cs, (k + 1) as nat)) by {
                next_nbr(g, v, letters(cls@, b), cs, k as nat, c as nat);
                assert(rsum(r1, dict, v, b) == rsum(r0, dict, v, b) + gain(on_board(p, b), v(spell(cs, letters(cls@, b))) + multi_nbrs(g, v, letters(cls@, b), cs, k as nat)));
            }
        }
        k += 1;
    }
    proof {
        assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b) + gain(on_board(p, b), from_path(nbrs@, cls@, v, b, cs)) by { reveal(multi_from); }
    }
}
// choice_step: try each of the cell's letters. On any one board, only that board's letter counts.
fn choice_step(idx: usize, t: &TrieN, choices: &mut Vec<(usize, usize)>, recs: &mut Vec<Rec>, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, pos: &Vec<usize>, Ghost(dict): Ghost<Dict>)
    requires class_ok(nbrs@, cls@, pos@), partial(pv(old(choices)@), cls@), idx < cls@.len(), !cells_of(pv(old(choices)@)).contains(idx as nat), old(choices)@.len() < cls@.len(),
        trie_ok(*t, dict, word_of(pv(old(choices)@), cls@)), recs_ok(old(recs)@, dict, pos@)
    ensures final(choices)@ == old(choices)@, recs_ok(final(recs)@, dict, pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(final(recs)@, dict, v, b) == rsum(old(recs)@, dict, v, b)
            + gain(on_board(pv(old(choices)@), b), from_path(nbrs@, cls@, v, b, cells_of(pv(old(choices)@)).push(idx as nat))),
    decreases cls@.len() - old(choices)@.len(), 0nat
{
    hide(multi_from);
    hide(on_board);
    hide(rsum);
    let ghost ch = choices@;
    let ghost p = pv(ch);
    let ghost cs = cells_of(p);
    let ghost r0 = recs@;
    let here = &cls[idx];
    let mut j = 0;
    while j < here.len()
        invariant class_ok(nbrs@, cls@, pos@), j <= here@.len(), *here == cls@[idx as int], idx < cls@.len(), choices@ == ch, ch == old(choices)@, p == pv(ch), cs == cells_of(p), !cs.contains(idx as nat),
            partial(p, cls@), ch.len() < cls@.len(), trie_ok(*t, dict, word_of(p, cls@)), recs_ok(recs@, dict, pos@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b)
                + gain(on_board(p, b) && b[idx as int] < j, from_path(nbrs@, cls@, v, b, cs.push(idx as nat))),
        decreases here@.len() - j
    {
        let l = here[j];
        let ghost r1 = recs@;
        let ghost x = (idx as nat, j as nat);
        let ghost q = p.push(x);
        let ghost w = word_of(p, cls@);
        proof {
            assert(cells_of(q) =~= cs.push(idx as nat));
            assert(word_of(q, cls@) =~= w.push(l as nat));
            push_partial(p, x, cls@);
        }
        match trie_child(t, l) {
            None => {
                proof {
                    assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) && on_board(p, b) && b[idx as int] == j implies #[trigger] from_path(nbrs@, cls@, v, b, cs.push(idx as nat)) == 0 by {
                        on_board_push(p, x, b);
                        spell_on_board(q, cls@, b);
                        assert forall|y: Word| #[trigger] v(word_of(q, cls@) + y) == 0 by {
                            assert(word_of(q, cls@) + y =~= w + (seq![l as nat] + y));
                            assert(entry_ok(look(*t, seq![l as nat] + y), dict, w + (seq![l as nat] + y)));
                        }
                        dead_scores_nothing(nv(nbrs@), v, letters(cls@, b), cells_of(q));
                    }
                }
            }
            Some(kid) => {
                proof {
                    assert forall|y: Word| entry_ok(#[trigger] look(*kid, y), dict, word_of(q, cls@) + y) by {
                        assert(word_of(q, cls@) + y =~= w + (seq![l as nat] + y));
                        assert(entry_ok(look(*t, seq![l as nat] + y), dict, w + (seq![l as nat] + y)));
                    }
                }
                choices.push((idx, j));
                assert(pv(choices@) =~= q);
                sum_step(idx, kid, choices, recs, nbrs, cls, pos, Ghost(dict));
                choices.pop();
                assert(choices@ =~= ch);
            }
        }
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b)
                + gain(on_board(p, b) && b[idx as int] < j + 1, from_path(nbrs@, cls@, v, b, cs.push(idx as nat))) by {
                on_board_push(p, x, b);
                assert(rsum(r1, dict, v, b) == rsum(r0, dict, v, b) + gain(on_board(p, b) && b[idx as int] < j, from_path(nbrs@, cls@, v, b, cs.push(idx as nat))));
            }
        }
        j += 1;
    }
    proof {
        assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == rsum(r0, dict, v, b)
            + gain(on_board(p, b), from_path(nbrs@, cls@, v, b, cs.push(idx as nat))) by { assert(b[idx as int] < cls@[idx as int]@.len()); }
    }
}
pub proof fn push_partial(p: Path, x: (nat, nat), cls: Cells)
    requires partial(p, cls), !cells_of(p).contains(x.0), x.0 < cls.len(), x.1 < cls[x.0 as int]@.len()
    ensures partial(p.push(x), cls)
{
    let q = p.push(x);
    let (c, d) = (cells_of(p), cells_of(q));
    assert(d =~= c.push(x.0));
    assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i] != d[j] by { if i < c.len() { assert(c.contains(c[i])); } if j < c.len() { assert(c.contains(c[j])); } }
    assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 < cls.len() && q[i].1 < cls[q[i].0 as int]@.len() by { if i < p.len() { assert(q[i] == p[i]); } }
}
// Every way of tracing out a word on some board in the class.
pub fn find_paths(t: &TrieN, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, pos: &Vec<usize>, Ghost(dict): Ghost<Dict>) -> (recs: Vec<Rec>)
    requires class_ok(nbrs@, cls@, pos@), trie_ok(*t, dict, seq![])
    ensures recs_ok(recs@, dict, pos@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(recs@, dict, v, b) == multi_upto(nv(nbrs@), v, letters(cls@, b), cls@.len()),
{
    let mut recs: Vec<Rec> = Vec::new();
    let mut choices: Vec<(usize, usize)> = Vec::new();
    let ghost p = pv(choices@);
    let mut i = 0;
    proof { assert(word_of(p, cls@) =~= seq![]); }
    while i < cls.len()
        invariant class_ok(nbrs@, cls@, pos@), i <= cls@.len(), choices@.len() == 0, p == pv(choices@), p.len() == 0, word_of(p, cls@) == Seq::<nat>::empty(), trie_ok(*t, dict, seq![]), recs_ok(recs@, dict, pos@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) ==> #[trigger] rsum(recs@, dict, v, b) == multi_upto(nv(nbrs@), v, letters(cls@, b), i as nat),
        decreases cls@.len() - i
    {
        let ghost r1 = recs@;
        choice_step(i, t, &mut choices, &mut recs, nbrs, cls, pos, Ghost(dict));
        proof {
            assert(cells_of(p).push(i as nat) =~= seq![i as nat]);
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| cares(v, dict, b, cls@) implies #[trigger] rsum(recs@, dict, v, b) == multi_upto(nv(nbrs@), v, letters(cls@, b), i as nat + 1) by {
                assert(rsum(r1, dict, v, b) == multi_upto(nv(nbrs@), v, letters(cls@, b), i as nat));
                assert(on_board(p, b));
            }
        }
        i += 1;
    }
    recs
}

// ---------------------------------------------------------------------------
// Dropping repeats: a word only needs to count once for each set of cells and letters.
pub open spec fn has(rs: Seq<Rec>, dict: Dict, w: Word, b: Seq<nat>) -> bool { exists|j: int| 0 <= j < rs.len() && dict[(#[trigger] rs[j]).id as int].0 == w && on_board(pv(rs[j].path@), b) }
pub proof fn has_counts(rs: Seq<Rec>, dict: Dict, v: spec_fn(Word) -> nat, w: Word, b: Seq<nat>)
    requires has(rs, dict, w, b)
    ensures rsum(rs, dict, v, b) >= v(w)
    decreases rs.len()
{
    let j = choose|j: int| 0 <= j < rs.len() && dict[(#[trigger] rs[j]).id as int].0 == w && on_board(pv(rs[j].path@), b);
    if j < rs.len() - 1 { assert(rs.drop_last()[j] == rs[j]); has_counts(rs.drop_last(), dict, v, w, b); }
}
pub proof fn counts_has(rs: Seq<Rec>, dict: Dict, v: spec_fn(Word) -> nat, w: Word, b: Seq<nat>)
    requires rsum(rs, dict, v, b) > 0, forall|x: Word| #[trigger] v(x) > 0 ==> x == w
    ensures has(rs, dict, w, b)
    decreases rs.len()
{
    let r = rs.last();
    if on_board(pv(r.path@), b) && dict[r.id as int].0 == w { assert(rs[rs.len() - 1] == r); } else {
        counts_has(rs.drop_last(), dict, v, w, b);
        let j = choose|j: int| 0 <= j < rs.drop_last().len() && dict[(#[trigger] rs.drop_last()[j]).id as int].0 == w && on_board(pv(rs.drop_last()[j].path@), b);
        assert(rs[j] == rs.drop_last()[j]);
    }
}
pub proof fn rsum_adds(rs: Seq<Rec>, dict: Dict, u: spec_fn(Word) -> nat, v: spec_fn(Word) -> nat, sum: spec_fn(Word) -> nat, b: Seq<nat>)
    requires forall|w: Word| #[trigger] sum(w) == u(w) + v(w)
    ensures rsum(rs, dict, sum, b) == rsum(rs, dict, u, b) + rsum(rs, dict, v, b)
    decreases rs.len()
{ if rs.len() > 0 { rsum_adds(rs.drop_last(), dict, u, v, sum, b); } }
// If every word on the board has a path in the list, the list is worth at least S(B).
pub proof fn listed_words_cover(rs: Seq<Rec>, nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, b: Seq<nat>, n: nat)
    requires n <= dict.len(), forall|w: Word| found(nbrs, w, bd) && #[trigger] value(dict)(w) > 0 ==> has(rs, dict, w, b)
    ensures boggle_score_upto(nbrs, dict, bd, n) <= rsum(rs, dict, |w: Word| value_upto(dict, n, w), b)
    decreases n
{
    if n > 0 {
        let (w, pts) = dict[n - 1];
        let u = |x: Word| value_upto(dict, (n - 1) as nat, x);
        let v = |x: Word| if x == w { pts } else { 0nat };
        listed_words_cover(rs, nbrs, dict, bd, b, (n - 1) as nat);
        rsum_adds(rs, dict, u, v, |x: Word| value_upto(dict, n, x), b);
        if pts > 0 && found(nbrs, w, bd) {
            value_mono(dict, w, n, dict.len());
            assert(value(dict)(w) > 0);
            has_counts(rs, dict, v, w, b);
        }
    }
}
pub proof fn value_mono(dict: Dict, w: Word, i: nat, n: nat) requires i <= n ensures value_upto(dict, i, w) <= value_upto(dict, n, w) decreases n { if i < n { value_mono(dict, w, i, (n - 1) as nat); } }

fn same_path(a: &Vec<(usize, usize)>, b: &Vec<(usize, usize)>) -> (r: bool)
    ensures r ==> a@ == b@
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i
    {
        if a[i].0 != b[i].0 || a[i].1 != b[i].1 { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}
pub open spec fn covered(r: Rec, rs: Seq<Rec>) -> bool { exists|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]).id == r.id && rs[j].path@ == r.path@ }
// seen[w] lists where word w's paths are in `out`.
pub open spec fn seen_ok(seen: Seq<Vec<usize>>, out: Seq<Rec>) -> bool { forall|w: int, k: int| 0 <= w < seen.len() && 0 <= k < seen[w]@.len() ==> #[trigger] seen[w]@[k] < out.len() && out[seen[w]@[k] as int].id == w }
fn drop_repeats(recs: Vec<Rec>, words: usize, Ghost(dict): Ghost<Dict>, Ghost(pos): Ghost<Seq<usize>>) -> (out: Vec<Rec>)
    requires recs_ok(recs@, dict, pos), words == dict.len()
    ensures recs_ok(out@, dict, pos), forall|i: int| 0 <= i < recs@.len() ==> covered(#[trigger] recs@[i], out@),
        forall|v: spec_fn(Word) -> nat, b: Seq<nat>| #[trigger] rsum(out@, dict, v, b) <= rsum(recs@, dict, v, b),
{
    let ghost all = recs@;
    let mut recs = recs;
    let mut out: Vec<Rec> = Vec::new();
    let mut seen: Vec<Vec<usize>> = Vec::new();
    while seen.len() < words
        invariant seen@.len() <= words, forall|w: int| 0 <= w < seen@.len() ==> (#[trigger] seen@[w])@.len() == 0,
        decreases words - seen@.len()
    { seen.push(Vec::new()); }
    while recs.len() > 0
        invariant recs_ok(all, dict, pos), recs_ok(out@, dict, pos), words == dict.len(), seen@.len() == words, seen_ok(seen@, out@),
            recs@.len() <= all.len(), recs@ == all.take(recs@.len() as int),
            forall|i: int| recs@.len() <= i < all.len() ==> covered(#[trigger] all[i], out@),
            forall|v: spec_fn(Word) -> nat, b: Seq<nat>| #[trigger] rsum(out@, dict, v, b) + rsum(recs@, dict, v, b) <= rsum(all, dict, v, b),
        decreases recs@.len()
    {
        let ghost rs0 = recs@;
        let ghost out0 = out@;
        let ghost seen0 = seen@;
        let ghost n = recs@.len() - 1;
        let r = recs.pop().unwrap();
        assert(r == all[n]);
        assert(recs@ =~= rs0.drop_last());
        assert(recs@ =~= all.take(n));
        assert(rec_ok(all[n], dict, pos));
        let mine = &seen[r.id];
        let mut repeat = false;
        let mut k = 0;
        while k < mine.len() && !repeat
            invariant k <= mine@.len(), r.id < seen@.len(), *mine == seen@[r.id as int], seen_ok(seen@, out@), repeat ==> covered(r, out@),
            decreases mine@.len() - k + if repeat { 0int } else { 1 }
        {
            assert(seen@[r.id as int]@[k as int] < out@.len());
            let at = mine[k];
            if same_path(&out[at].path, &r.path) { repeat = true; assert(out@[at as int].id == r.id); }
            k += 1;
        }
        if !repeat {
            let id = r.id;
            let ghost r2 = r;
            let spot = out.len();
            out.push(r);
            assert(out@.drop_last() =~= out0);
            push_seen(&mut seen, id, spot, Ghost(out0), Ghost(out@));
            proof {
                assert(out@[spot as int] == r2);
                assert forall|i: int| n <= i < all.len() implies covered(#[trigger] all[i], out@) by {
                    if i > n { assert(covered(all[i], out0)); let j = choose|j: int| 0 <= j < out0.len() && (#[trigger] out0[j]).id == all[i].id && out0[j].path@ == all[i].path@; assert(out@[j] == out0[j]); }
                }
            }
        }
        proof {
            assert forall|v: spec_fn(Word) -> nat, b: Seq<nat>| #[trigger] rsum(out@, dict, v, b) + rsum(recs@, dict, v, b) <= rsum(all, dict, v, b) by {
                assert(rsum(out0, dict, v, b) + rsum(rs0, dict, v, b) <= rsum(all, dict, v, b));
            }
        }
    }
    out
}
fn push_seen(seen: &mut Vec<Vec<usize>>, id: usize, spot: usize, Ghost(out0): Ghost<Seq<Rec>>, Ghost(out): Ghost<Seq<Rec>>)
    requires id < old(seen)@.len(), seen_ok(old(seen)@, out0), out.len() == out0.len() + 1, spot == out0.len(), out[spot as int].id == id, out.drop_last() == out0
    ensures final(seen)@.len() == old(seen)@.len(), seen_ok(final(seen)@, out)
{
    let ghost s0 = seen@;
    seen[id].push(spot);
    proof {
        assert forall|w: int, k: int| 0 <= w < seen@.len() && 0 <= k < seen@[w]@.len() implies #[trigger] seen@[w]@[k] < out.len() && out[seen@[w]@[k] as int].id == w by {
            if w != id || k < s0[w]@.len() { assert(seen@[w]@[k] == s0[w]@[k]); assert(out0[s0[w]@[k] as int] == out[s0[w]@[k] as int]); }
        }
    }
}

// ---------------------------------------------------------------------------
// The whole builder. Without dedup it's the paper's Listing 4. With it, it's what the C++ does.
// It gives up, returning None, if the bound would overflow 32 bits.
fn add_all(recs: &Vec<Rec>, cells: usize, pos: &Vec<usize>, Ghost(dict): Ghost<Dict>) -> (r: Option<SumN>)
    requires recs_ok(recs@, dict, pos@), cells == pos@.len()
    ensures r is Some ==> valid(r->0) && wf(sv(r->0), cells as nat) && orderly(sv(r->0), bv(pos@), 0) && forall|b: Seq<nat>| #[trigger] score(sv(r->0), b) == rsum(recs@, dict, value(dict), b),
{
    let mut root = empty_node(cells);
    let mut i = 0;
    proof { assert forall|b: Seq<nat>| #[trigger] score(sv(root), b) == 0 by { empty_sum_facts(cells as nat, b, bv(pos@), 0, cells as nat); } empty_sum_facts(cells as nat, seq![], bv(pos@), 0, 0); assert(recs@.take(0) =~= seq![]); }
    while i < recs.len()
        invariant recs_ok(recs@, dict, pos@), cells == pos@.len(), i <= recs@.len(), valid(root), wf(sv(root), cells as nat), orderly(sv(root), bv(pos@), 0),
            forall|b: Seq<nat>| #[trigger] score(sv(root), b) == rsum(recs@.take(i as int), dict, value(dict), b),
        decreases recs@.len() - i
    {
        let r = &recs[i];
        assert(rec_ok(recs@[i as int], dict, pos@));
        if r.points > u32::MAX - root.bound { return None; }
        let ghost m0 = sv(root);
        let ghost p = pv(r.path@);
        assert(sv(root).kids.len() == cells);
        root = add_path(root, &r.path, 0, r.points);
        proof {
            assert(p.skip(0) =~= p);
            add_word_wf(m0, p, r.points as nat, cells as nat);
            add_word_orderly(m0, p, r.points as nat, cells as nat, bv(pos@), 0);
            let t = recs@.take(i + 1);
            assert(t.drop_last() =~= recs@.take(i as int));
            assert(t.last() == *r);
            assert forall|b: Seq<nat>| #[trigger] score(sv(root), b) == rsum(t, dict, value(dict), b) by { add_word_score(m0, p, r.points as nat, b, cells as nat); assert(score(m0, b) == rsum(recs@.take(i as int), dict, value(dict), b)); }
        }
        i += 1;
    }
    assert(recs@.take(i as int) =~= recs@);
    Some(root)
}
// The theorem. The tree is orderly, its cached bounds are right, and on every board in the
// class its score is M(B), or with dedup, something from S(B) to M(B). So the root's bound is
// at least S(B), as in the paper: U(T) >= F(T, B) >= S(B).
pub fn build_tree(t: &TrieN, words: usize, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, pos: &Vec<usize>, dedup: bool, Ghost(dict): Ghost<Dict>) -> (r: Option<SumN>)
    requires class_ok(nbrs@, cls@, pos@), trie_ok(*t, dict, seq![]), words == dict.len()
    ensures r is Some ==> ({
        let s = sv(r->0);
        valid(r->0) && wf(s, cls@.len()) && orderly(s, bv(pos@), 0) && forall|b: Seq<nat>| #[trigger] picks(b, cls@) ==> ({
            let bd = letters(cls@, b);
            boggle_score(nv(nbrs@), dict, bd) <= score(s, b) <= multi_score(nv(nbrs@), dict, bd) && (!dedup ==> score(s, b) == multi_score(nv(nbrs@), dict, bd)) && score(s, b) <= r->0.bound
        })
    })
{
    let recs = find_paths(t, nbrs, cls, pos, Ghost(dict));
    let ghost all = recs@;
    let kept = if dedup { drop_repeats(recs, words, Ghost(dict), Ghost(pos@)) } else { recs };
    let r = add_all(&kept, cls.len(), pos, Ghost(dict));
    proof {
        let g = nv(nbrs@);
        let v = value(dict);
        if r is Some {
            assert forall|b: Seq<nat>| #[trigger] picks(b, cls@) implies ({
                let bd = letters(cls@, b);
                boggle_score(g, dict, bd) <= score(sv(r->0), b) <= multi_score(g, dict, bd) && (!dedup ==> score(sv(r->0), b) == multi_score(g, dict, bd)) && score(sv(r->0), b) <= r->0.bound
            }) by {
                bound_is_sound(sv(r->0), b);
                let bd = letters(cls@, b);
                assert(cares(v, dict, b, cls@));
                assert(rsum(all, dict, v, b) == multi_score(g, dict, bd));
                assert forall|w: Word| found(g, w, bd) && #[trigger] value(dict)(w) > 0 implies has(kept@, dict, w, b) by {
                    let one = |x: Word| if x == w { 1nat } else { 0 };
                    assert(cares(one, dict, b, cls@));
                    found_counts(g, one, bd, w, cls@.len());
                    assert(rsum(all, dict, one, b) == multi_upto(g, one, bd, cls@.len()));
                    counts_has(all, dict, one, w, b);
                    let j = choose|j: int| 0 <= j < all.len() && dict[(#[trigger] all[j]).id as int].0 == w && on_board(pv(all[j].path@), b);
                    if dedup { assert(covered(all[j], kept@)); let k = choose|k: int| 0 <= k < kept@.len() && (#[trigger] kept@[k]).id == all[j].id && kept@[k].path@ == all[j].path@; assert(dict[kept@[k].id as int].0 == w); }
                }
                listed_words_cover(kept@, g, dict, bd, b, dict.len());
                assert(value(dict) =~= |w: Word| value_upto(dict, dict.len(), w));
                assert(rsum(kept@, dict, v, b) <= rsum(all, dict, v, b));
            }
        }
    }
    r
}

// pos[c] is cell c's place in the split order.
pub fn positions(order: &Vec<usize>, Ghost(ps): Ghost<Seq<nat>>) -> (pos: Vec<usize>)
    requires is_order(order@, ps)
    ensures bv(pos@) == ps
{
    let n = order.len();
    let mut pos: Vec<usize> = vec![0; n];
    let mut i = 0;
    while i < n
        invariant is_order(order@, ps), n == order@.len(), pos@.len() == n, i <= n, forall|c: int| 0 <= c < n && ps[c] < i ==> #[trigger] pos@[c] == ps[c],
        decreases n - i
    {
        let ghost p0 = pos@;
        assert(order@[i as int] < n && ps[order@[i as int] as int] == i);
        pos.set(order[i], i);
        proof { assert forall|c: int| 0 <= c < n && ps[c] < i + 1 implies #[trigger] pos@[c] == ps[c] by { if c != order@[i as int] { assert(order@[ps[c] as int] == c); assert(pos@[c] == p0[c]); } } }
        i += 1;
    }
    proof { assert(bv(pos@) =~= ps) by { assert forall|c: int| 0 <= c < n implies bv(pos@)[c] == ps[c] by { assert(ps[c] < n); assert(pos@[c] == ps[c]); } } }
    pos
}
pub fn sizes(cls: &Vec<Vec<usize>>) -> (r: Vec<usize>)
    ensures r@.len() == cls@.len(), forall|c: int| 0 <= c < cls@.len() ==> #[trigger] r@[c] == cls@[c]@.len()
{
    let mut r: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < cls.len()
        invariant i <= cls@.len(), r@.len() == i, forall|c: int| 0 <= c < i ==> #[trigger] r@[c] == cls@[c]@.len(),
        decreases cls@.len() - i
    { r.push(cls[i].len()); i += 1; }
    r
}
pub open spec fn game_ok(nbrs: Cells, cls: Cells) -> bool {
    nbrs.len() == cls.len() && (forall|c: int, k: int| 0 <= c < nbrs.len() && 0 <= k < nbrs[c]@.len() ==> #[trigger] nbrs[c]@[k] < nbrs.len())
        && forall|c: int| 0 <= c < cls.len() ==> (#[trigger] cls[c])@.len() <= 32
}
// The theorem for a whole board class: build the tree, then break it. Every board in the class
// that scores at least the cutoff in real Boggle is listed. Every board that's listed is in the
// class, and the score given for it is at least the cutoff and at least its real score.
pub fn break_class(t: &TrieN, words: usize, nbrs: &Vec<Vec<usize>>, cls: &Vec<Vec<usize>>, order: &Vec<usize>, cutoff: u32, switchover: u32, dedup: bool, Ghost(dict): Ghost<Dict>, Ghost(ps): Ghost<Seq<nat>>) -> (r: Option<Vec<Found>>)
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
        assert forall|c: int, d: int| 0 <= c < pos@.len() && 0 <= d < pos@.len() && c != d implies #[trigger] pos@[c] != #[trigger] pos@[d] by {
            assert(bv(pos@)[c] == ps[c] && bv(pos@)[d] == ps[d]);
            assert(order@[ps[c] as int] == c && order@[ps[d] as int] == d);
        }
    }
    let class = sizes(cls);
    match build_tree(t, words, nbrs, cls, &pos, dedup, Ghost(dict)) {
        None => None,
        Some(tree) => {
            let tree = Rc::new(tree);
            let out = break_tree(&tree, order, &class, cutoff, switchover, Ghost(ps));
            proof {
                let s = rsv(&tree);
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
}
}
