use std::rc::Rc;
use vstd::prelude::*;
verus! {

// The mathematical tree. kids are indexed by cell / by letter; None = absent.
pub ghost struct Sum { pub points: nat, pub kids: Seq<Option<Choice>> }
pub ghost struct Choice { pub kids: Seq<Option<Sum>> }

pub open spec fn max(a: nat, b: nat) -> nat { if a >= b { a } else { b } }

// Score of a tree on one board (board[cell] = letter): what the points on that board's paths add up to.
pub open spec fn score(s: Sum, b: Seq<nat>) -> nat decreases s, 1nat { s.points + score_upto(s, b, s.kids.len()) }
pub open spec fn score_upto(s: Sum, b: Seq<nat>, n: nat) -> nat decreases s, 0nat, n when n <= s.kids.len() {
    if n == 0 { 0 } else {
        score_upto(s, b, (n - 1) as nat) + match s.kids[n - 1] { None => 0, Some(c) => cscore(c, (n - 1) as nat, b) }
    }
}
pub open spec fn cscore(c: Choice, cell: nat, b: Seq<nat>) -> nat decreases c, 1nat {
    let l = b[cell as int];
    if l < c.kids.len() { match c.kids[l as int] { None => 0, Some(s) => score(s, b) } } else { 0 }
}

// The bound the solver prunes with.
pub open spec fn bound(s: Sum) -> nat decreases s, 1nat { s.points + bound_upto(s, s.kids.len()) }
pub open spec fn bound_upto(s: Sum, n: nat) -> nat decreases s, 0nat, n when n <= s.kids.len() {
    if n == 0 { 0 } else { bound_upto(s, (n - 1) as nat) + match s.kids[n - 1] { None => 0, Some(c) => cbound(c) } }
}
pub open spec fn cbound(c: Choice) -> nat decreases c, 1nat { cbound_upto(c, c.kids.len()) }
pub open spec fn cbound_upto(c: Choice, n: nat) -> nat decreases c, 0nat, n when n <= c.kids.len() {
    if n == 0 { 0 } else { max(cbound_upto(c, (n - 1) as nat), match c.kids[n - 1] { None => 0, Some(s) => bound(s) }) }
}

// Theorem 1: pruning is safe. No board scores more than the bound.
pub proof fn bound_is_sound(s: Sum, b: Seq<nat>)
    ensures score(s, b) <= bound(s)
    decreases s, 1nat
{ bound_upto_sound(s, b, s.kids.len()); }
pub proof fn bound_upto_sound(s: Sum, b: Seq<nat>, n: nat)
    requires n <= s.kids.len()
    ensures score_upto(s, b, n) <= bound_upto(s, n)
    decreases s, 0nat, n
{
    if n > 0 {
        bound_upto_sound(s, b, (n - 1) as nat);
        if let Some(c) = s.kids[n - 1] {
            let l = b[n - 1];
            if l < c.kids.len() {
                if let Some(k) = c.kids[l as int] { bound_is_sound(k, b); cbound_covers(c, l, c.kids.len()); }
            }
            assert(cscore(c, (n - 1) as nat, b) <= cbound(c));
        }
    }
}
pub proof fn cbound_covers(c: Choice, l: nat, n: nat)
    requires l < n <= c.kids.len(), c.kids[l as int] is Some
    ensures bound(c.kids[l as int]->0) <= cbound_upto(c, n)
    decreases n
{ if l < n - 1 { cbound_covers(c, l, (n - 1) as nat); } }

// merge_orderly_tree / merge_orderly_choice_children.
pub open spec fn merge(x: Sum, y: Sum) -> Sum decreases x, 1nat when x.kids.len() == y.kids.len() {
    Sum { points: x.points + y.points, kids: Seq::new(x.kids.len(), |i: int| if 0 <= i < x.kids.len() {
        match (x.kids[i], y.kids[i]) { (Some(c), Some(d)) => Some(cmerge(c, d)), (Some(c), None) => Some(c), (None, o) => o } } else { None }) }
}
pub open spec fn cmerge(x: Choice, y: Choice) -> Choice decreases x, 1nat {
    let n = max(x.kids.len(), y.kids.len());
    Choice { kids: Seq::new(n, |i: int|
        if 0 <= i < x.kids.len() && x.kids[i] is Some {
            if 0 <= i < y.kids.len() && y.kids[i] is Some { Some(merge(x.kids[i]->0, y.kids[i]->0)) } else { x.kids[i] }
        } else if 0 <= i < y.kids.len() { y.kids[i] } else { None }) }
}
// Every sum node has one slot per cell.
pub open spec fn wf(s: Sum, cells: nat) -> bool decreases s, 1nat {
    s.kids.len() == cells && forall|i: int| 0 <= i < s.kids.len() ==> (match #[trigger] s.kids[i] { None => true, Some(c) => cwf(c, cells) })
}
pub open spec fn cwf(c: Choice, cells: nat) -> bool decreases c, 1nat {
    forall|i: int| 0 <= i < c.kids.len() ==> (match #[trigger] c.kids[i] { None => true, Some(s) => wf(s, cells) })
}

// Theorem 2: merging adds scores exactly, on every board.
pub proof fn merge_adds(x: Sum, y: Sum, b: Seq<nat>, cells: nat)
    requires wf(x, cells), wf(y, cells)
    ensures score(merge(x, y), b) == score(x, b) + score(y, b)
    decreases x, 1nat
{ merge_adds_upto(x, y, b, cells, cells); }
pub proof fn merge_adds_upto(x: Sum, y: Sum, b: Seq<nat>, cells: nat, n: nat)
    requires wf(x, cells), wf(y, cells), n <= cells
    ensures score_upto(merge(x, y), b, n) == score_upto(x, b, n) + score_upto(y, b, n)
    decreases x, 0nat, n
{
    if n > 0 {
        let i = n - 1;
        merge_adds_upto(x, y, b, cells, i as nat);
        let m = merge(x, y);
        assert(m.kids[i] == match (x.kids[i], y.kids[i]) { (Some(c), Some(d)) => Some(cmerge(c, d)), (Some(c), None) => Some(c), (None, o) => o });
        if x.kids[i] is Some && y.kids[i] is Some {
            let (c, d) = (x.kids[i]->0, y.kids[i]->0);
            let l = b[i] as int;
            if l < c.kids.len() && l < d.kids.len() && c.kids[l] is Some && d.kids[l] is Some {
                assert(cwf(c, cells) && cwf(d, cells));
                merge_adds(c.kids[l]->0, d.kids[l]->0, b, cells);
            }
            let e = cmerge(c, d);
            assert(0 <= l < e.kids.len() ==> e.kids[l] == (
                if l < c.kids.len() && c.kids[l] is Some {
                    if l < d.kids.len() && d.kids[l] is Some { Some(merge(c.kids[l]->0, d.kids[l]->0)) } else { c.kids[l] }
                } else if l < d.kids.len() { d.kids[l] } else { None }));
            assert(cscore(e, i as nat, b) == cscore(c, i as nat, b) + cscore(d, i as nat, b));
        }
    }
}

// SumNode::OrderlyForceCell.
pub open spec fn without(s: Sum, cell: int) -> Sum { Sum { points: s.points, kids: s.kids.update(cell, None) } }
pub open spec fn force(s: Sum, cell: int, l: int) -> Sum {
    match s.kids[cell] {
        None => s,
        Some(c) => if 0 <= l < c.kids.len() && c.kids[l] is Some { merge(c.kids[l]->0, without(s, cell)) } else { without(s, cell) },
    }
}
pub proof fn without_score(s: Sum, cell: int, b: Seq<nat>, n: nat)
    requires 0 <= cell < s.kids.len(), n <= s.kids.len()
    ensures score_upto(s, b, n) == score_upto(without(s, cell), b, n)
        + (if cell < n { match s.kids[cell] { None => 0, Some(c) => cscore(c, cell as nat, b) } } else { 0 })
    decreases n
{ if n > 0 { without_score(s, cell, b, (n - 1) as nat); } }

// Theorem 3: forcing keeps the exact score of every board that has that letter there.
pub proof fn force_preserves_score(s: Sum, cell: int, l: nat, b: Seq<nat>, cells: nat)
    requires wf(s, cells), 0 <= cell < cells, b[cell] == l
    ensures score(force(s, cell, l as int), b) == score(s, b)
{
    without_score(s, cell, b, cells);
    if let Some(c) = s.kids[cell] {
        if l < c.kids.len() && c.kids[l as int] is Some {
            assert(cwf(c, cells));
            assert(wf(without(s, cell), cells)) by {
                assert forall|i: int| 0 <= i < cells implies (match #[trigger] without(s, cell).kids[i] { None => true, Some(c) => cwf(c, cells) }) by {
                    if i != cell { assert(without(s, cell).kids[i] == s.kids[i]); }
                }
            }
            merge_adds(c.kids[l as int]->0, without(s, cell), b, cells);
        }
    }
}


pub proof fn merge_wf(x: Sum, y: Sum, cells: nat)
    requires wf(x, cells), wf(y, cells)
    ensures wf(merge(x, y), cells)
    decreases x, 1nat
{
    let m = merge(x, y);
    assert forall|i: int| 0 <= i < cells implies (match #[trigger] m.kids[i] { None => true, Some(c) => cwf(c, cells) }) by {
        assert(match x.kids[i] { None => true, Some(c) => cwf(c, cells) });
        assert(match y.kids[i] { None => true, Some(c) => cwf(c, cells) });
        if x.kids[i] is Some && y.kids[i] is Some { cmerge_wf(x.kids[i]->0, y.kids[i]->0, cells); }
    }
}
pub proof fn cmerge_wf(x: Choice, y: Choice, cells: nat)
    requires cwf(x, cells), cwf(y, cells)
    ensures cwf(cmerge(x, y), cells)
    decreases x, 1nat
{
    let m = cmerge(x, y);
    assert forall|i: int| 0 <= i < m.kids.len() implies (match #[trigger] m.kids[i] { None => true, Some(s) => wf(s, cells) }) by {
        if i < x.kids.len() { assert(match x.kids[i] { None => true, Some(s) => wf(s, cells) }); }
        if i < y.kids.len() { assert(match y.kids[i] { None => true, Some(s) => wf(s, cells) }); }
        if i < x.kids.len() && i < y.kids.len() && x.kids[i] is Some && y.kids[i] is Some { merge_wf(x.kids[i]->0, y.kids[i]->0, cells); }
    }
}
pub proof fn force_wf(s: Sum, cell: int, l: int, cells: nat)
    requires wf(s, cells), 0 <= cell < cells
    ensures wf(force(s, cell, l), cells)
{
    let w = without(s, cell);
    assert forall|i: int| 0 <= i < cells implies (match #[trigger] w.kids[i] { None => true, Some(c) => cwf(c, cells) }) by {
        if i != cell { assert(w.kids[i] == s.kids[i]); }
    }
    if let Some(c) = s.kids[cell] {
        assert(cwf(c, cells));
        if 0 <= l < c.kids.len() && c.kids[l] is Some { merge_wf(c.kids[l]->0, w, cells); }
    }
}

// The driver, seen from one board: does the search reach b, or prune it on the way?
pub open spec fn reached(s: Sum, order: Seq<nat>, cutoff: nat, b: Seq<nat>) -> bool decreases order.len() {
    if bound(s) < cutoff { false } else if order.len() == 0 { true } else {
        reached(force(s, order[0] as int, b[order[0] as int] as int), order.skip(1), cutoff, b)
    }
}
// Theorem 4: the search never misses a board, whatever order the cells are split in.
pub proof fn search_is_complete(s: Sum, order: Seq<nat>, cutoff: nat, b: Seq<nat>, cells: nat)
    requires wf(s, cells), score(s, b) >= cutoff, forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < cells
    ensures reached(s, order, cutoff, b)
    decreases order.len()
{
    bound_is_sound(s, b);
    if order.len() > 0 {
        let c = order[0];
        force_preserves_score(s, c as int, b[c as int], b, cells);
        force_wf(s, c as int, b[c as int] as int, cells);
        search_is_complete(force(s, c as int, b[c as int] as int), order.skip(1), cutoff, b, cells);
    }
}

// Executable code: the packed 64-bit SumNode header, points:16 | bound:23 | cells:25.
pub fn pack(points: u32, bound: u32, cells: u32) -> (h: u64)
    requires points < 0x1_0000, bound < 0x80_0000, cells < 0x200_0000
    ensures h & 0xffff == points, (h >> 16) & 0x7f_ffff == bound, h >> 39 == cells
{
    let (p, b, c) = (points as u64, bound as u64, cells as u64);
    let h = p | (b << 16) | (c << 39);
    assert(h & 0xffff == p && (h >> 16) & 0x7f_ffff == b && h >> 39 == c) by (bit_vector)
        requires h == p | (b << 16) | (c << 39), p < 0x1_0000, b < 0x80_0000, c < 0x200_0000;
    h
}

// ---------------------------------------------------------------------------
// OrderlyBound. One stack of ChoiceNodes per cell.
pub type Stacks = Seq<Seq<Choice>>;

pub open spec fn stack_score(st: Seq<Choice>, cell: nat, b: Seq<nat>) -> nat decreases st.len() {
    if st.len() == 0 { 0 } else { stack_score(st.drop_last(), cell, b) + cscore(st.last(), cell, b) }
}
pub open spec fn stack_bound(st: Seq<Choice>) -> nat decreases st.len() {
    if st.len() == 0 { 0 } else { stack_bound(st.drop_last()) + cbound(st.last()) }
}
// Sums over the first n cells' stacks: the paper's sum of F(n, B), and of U(n), over the stack.
pub open spec fn total_score(ss: Stacks, b: Seq<nat>, n: nat) -> nat decreases n {
    if n == 0 { 0 } else { total_score(ss, b, (n - 1) as nat) + stack_score(ss[n - 1], (n - 1) as nat, b) }
}
pub open spec fn total_bound(ss: Stacks, n: nat) -> nat decreases n {
    if n == 0 { 0 } else { total_bound(ss, (n - 1) as nat) + stack_bound(ss[n - 1]) }
}
pub open spec fn kid(c: Choice, l: nat) -> Option<Sum> { if l < c.kids.len() { c.kids[l as int] } else { None } }
// letter_points[l] and letter_bounds[l].
pub open spec fn letter_points(st: Seq<Choice>, l: nat) -> nat decreases st.len() {
    if st.len() == 0 { 0 } else { letter_points(st.drop_last(), l) + match kid(st.last(), l) { None => 0, Some(s) => s.points } }
}
pub open spec fn letter_bound(st: Seq<Choice>, l: nat) -> nat decreases st.len() {
    if st.len() == 0 { 0 } else { letter_bound(st.drop_last(), l) + match kid(st.last(), l) { None => 0, Some(s) => bound(s) } }
}
// push_children: put each child on its cell's stack.
pub open spec fn push(ss: Stacks, s: Sum) -> Stacks {
    Seq::new(ss.len(), |c: int| if c < s.kids.len() && s.kids[c] is Some { ss[c].push(s.kids[c]->0) } else { ss[c] })
}
pub open spec fn push_opt(ss: Stacks, o: Option<Sum>) -> Stacks { match o { None => ss, Some(s) => push(ss, s) } }
// Pick letter l on every node in st, pushing the children of what's there.
pub open spec fn push_letter(ss: Stacks, st: Seq<Choice>, l: nat) -> Stacks decreases st.len() {
    if st.len() == 0 { ss } else { push_opt(push_letter(ss, st.drop_last(), l), kid(st.last(), l)) }
}
pub open spec fn stacks_wf(ss: Stacks, cells: nat) -> bool {
    ss.len() == cells && forall|c: int, i: int| 0 <= c < cells && 0 <= i < ss[c].len() ==> cwf(#[trigger] ss[c][i], cells)
}

pub proof fn total_bound_covers_score(ss: Stacks, b: Seq<nat>, n: nat)
    ensures total_score(ss, b, n) <= total_bound(ss, n)
    decreases n
{ if n > 0 { total_bound_covers_score(ss, b, (n - 1) as nat); stack_bound_covers(ss[n - 1], (n - 1) as nat, b); } }
pub proof fn stack_bound_covers(st: Seq<Choice>, cell: nat, b: Seq<nat>)
    ensures stack_score(st, cell, b) <= stack_bound(st)
    decreases st.len()
{ if st.len() > 0 { stack_bound_covers(st.drop_last(), cell, b); choice_bound_covers(st.last(), cell, b); } }
pub proof fn choice_bound_covers(c: Choice, cell: nat, b: Seq<nat>)
    ensures cscore(c, cell, b) <= cbound(c)
{
    let l = b[cell as int];
    if l < c.kids.len() { if let Some(k) = c.kids[l as int] { bound_is_sound(k, b); cbound_covers(c, l, c.kids.len()); } }
}
pub proof fn letter_bound_le(st: Seq<Choice>, l: nat)
    ensures letter_points(st, l) <= letter_bound(st, l) <= stack_bound(st)
    decreases st.len()
{
    if st.len() > 0 {
        letter_bound_le(st.drop_last(), l);
        let c = st.last();
        if l < c.kids.len() && c.kids[l as int] is Some { cbound_covers(c, l, c.kids.len()); }
    }
}
pub proof fn push_total(ss: Stacks, s: Sum, b: Seq<nat>, cells: nat, n: nat)
    requires ss.len() == cells, s.kids.len() == cells, n <= cells
    ensures total_score(push(ss, s), b, n) == total_score(ss, b, n) + score_upto(s, b, n),
        total_bound(push(ss, s), n) == total_bound(ss, n) + bound_upto(s, n),
    decreases n
{
    if n > 0 {
        push_total(ss, s, b, cells, (n - 1) as nat);
        if s.kids[n - 1] is Some { assert(ss[n - 1].push(s.kids[n - 1]->0).drop_last() =~= ss[n - 1]); }
    }
}
// What choosing letter l does to both sums.
pub proof fn push_letter_total(ss: Stacks, st: Seq<Choice>, l: nat, cell: nat, b: Seq<nat>, cells: nat)
    requires ss.len() == cells, forall|i: int| 0 <= i < st.len() ==> cwf(#[trigger] st[i], cells)
    ensures push_letter(ss, st, l).len() == cells,
        b[cell as int] == l ==> letter_points(st, l) + total_score(push_letter(ss, st, l), b, cells) == total_score(ss, b, cells) + stack_score(st, cell, b),
        letter_points(st, l) + total_bound(push_letter(ss, st, l), cells) == total_bound(ss, cells) + letter_bound(st, l),
    decreases st.len()
{
    if st.len() > 0 {
        let init = st.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies cwf(#[trigger] init[i], cells) by { assert(init[i] == st[i]); }
        push_letter_total(ss, init, l, cell, b, cells);
        let c = st.last();
        assert(cwf(c, cells)) by { assert(st[st.len() - 1] == c); }
        if let Some(s) = kid(c, l) { assert(wf(c.kids[l as int]->0, cells)); push_total(push_letter(ss, init, l), s, b, cells, cells); }
    }
}
// Popping a cell's stack takes its share out of both sums.
pub proof fn pop_total(ss: Stacks, cell: nat, b: Seq<nat>, n: nat)
    requires cell < ss.len(), n <= ss.len()
    ensures total_score(ss, b, n) == total_score(ss.update(cell as int, Seq::empty()), b, n) + (if cell < n { stack_score(ss[cell as int], cell, b) } else { 0 }),
        total_bound(ss, n) == total_bound(ss.update(cell as int, Seq::empty()), n) + (if cell < n { stack_bound(ss[cell as int]) } else { 0 }),
    decreases n
{ if n > 0 { pop_total(ss, cell, b, (n - 1) as nat); } }

pub open spec fn next_stacks(ss: Stacks, cell: nat, l: nat) -> Stacks { push_letter(ss.update(cell as int, Seq::empty()), ss[cell as int], l) }

// The paper's lemma: each step preserves points + sum(F(n, B) for n in stacks) = M(B).
// The second line says the cached `pending` can be updated without visiting the stacks.
pub proof fn step_preserves_invariant(ss: Stacks, cell: nat, b: Seq<nat>, cells: nat)
    requires stacks_wf(ss, cells), cell < cells
    ensures ({
        let l = b[cell as int]; let st = ss[cell as int]; let next = next_stacks(ss, cell, l);
        &&& letter_points(st, l) + total_score(next, b, cells) == total_score(ss, b, cells)
        &&& total_bound(next, cells) == total_bound(ss, cells) - stack_bound(st) + letter_bound(st, l) - letter_points(st, l)
    })
{
    pop_total(ss, cell, b, cells);
    push_letter_total(ss.update(cell as int, Seq::empty()), ss[cell as int], b[cell as int], cell, b, cells);
}
// Well-formedness and orderliness survive a step.
pub proof fn push_wf(ss: Stacks, s: Sum, cells: nat)
    requires stacks_wf(ss, cells), wf(s, cells)
    ensures stacks_wf(push(ss, s), cells)
{
    let p = push(ss, s);
    assert forall|c: int, i: int| 0 <= c < cells && 0 <= i < p[c].len() implies cwf(#[trigger] p[c][i], cells) by {
        assert(match s.kids[c] { None => true, Some(k) => cwf(k, cells) });
        if i < ss[c].len() { assert(p[c][i] == ss[c][i]); }
    }
}
// Cells below a node come later in the split order. pos[c] is cell c's place in it.
pub open spec fn orderly(s: Sum, pos: Seq<nat>, d: nat) -> bool decreases s, 0nat {
    forall|c: int| 0 <= c < s.kids.len() ==> (match #[trigger] s.kids[c] { None => true, Some(k) => pos[c] >= d && corderly(k, pos, pos[c]) })
}
pub open spec fn corderly(k: Choice, pos: Seq<nat>, p: nat) -> bool decreases k, 0nat {
    forall|l: int| 0 <= l < k.kids.len() ==> (match #[trigger] k.kids[l] { None => true, Some(s) => orderly(s, pos, p + 1) })
}
pub open spec fn node_ok(k: Choice, c: int, pos: Seq<nat>, d: nat) -> bool { pos[c] >= d && corderly(k, pos, pos[c]) }
pub open spec fn stacks_orderly(ss: Stacks, pos: Seq<nat>, d: nat) -> bool {
    forall|c: int, i: int| 0 <= c < ss.len() && 0 <= i < ss[c].len() ==> node_ok(#[trigger] ss[c][i], c, pos, d)
}
pub proof fn push_orderly(ss: Stacks, s: Sum, pos: Seq<nat>, d: nat)
    requires stacks_orderly(ss, pos, d), orderly(s, pos, d)
    ensures stacks_orderly(push(ss, s), pos, d)
{
    let p = push(ss, s);
    assert forall|c: int, i: int| 0 <= c < p.len() && 0 <= i < p[c].len() implies node_ok(#[trigger] p[c][i], c, pos, d) by {
        if c < s.kids.len() { assert(match s.kids[c] { None => true, Some(k) => pos[c] >= d && corderly(k, pos, pos[c]) }); }
        if i < ss[c].len() { assert(p[c][i] == ss[c][i]); }
    }
}
pub proof fn empty_totals(ss: Stacks, b: Seq<nat>, n: nat)
    requires n <= ss.len(), forall|c: int| 0 <= c < n ==> (#[trigger] ss[c]).len() == 0
    ensures total_score(ss, b, n) == 0, total_bound(ss, n) == 0
    decreases n
{ if n > 0 { empty_totals(ss, b, (n - 1) as nat); assert(ss[n - 1].len() == 0); } }
pub proof fn stack_bound_mono(st: Seq<Choice>, k: nat)
    requires k <= st.len()
    ensures stack_bound(st.take(k as int)) <= stack_bound(st)
    decreases st.len()
{
    if k == st.len() { assert(st.take(k as int) =~= st); }
    else { stack_bound_mono(st.drop_last(), k); assert(st.drop_last().take(k as int) =~= st.take(k as int)); }
}
pub proof fn one_stack_le(ss: Stacks, cell: nat, n: nat)
    requires cell < n <= ss.len()
    ensures stack_bound(ss[cell as int]) <= total_bound(ss, n)
    decreases n
{ if cell < n - 1 { one_stack_le(ss, cell, (n - 1) as nat); } }

// ---------------------------------------------------------------------------
// Executable code. Each node caches its bound.
pub struct SumN { pub points: u32, pub bound: u32, pub kids: Vec<Option<Rc<ChoiceN>>> }
pub struct ChoiceN { pub bound: u32, pub kids: Vec<Option<Rc<SumN>>> }

pub open spec fn sv(s: SumN) -> Sum decreases s {
    Sum { points: s.points as nat, kids: Seq::new(s.kids@.len(), |i: int| if 0 <= i < s.kids@.len() { match s.kids@[i] { None => None, Some(c) => Some(cv(*c)) } } else { None }) }
}
pub open spec fn cv(c: ChoiceN) -> Choice decreases c {
    Choice { kids: Seq::new(c.kids@.len(), |i: int| if 0 <= i < c.kids@.len() { match c.kids@[i] { None => None, Some(s) => Some(sv(*s)) } } else { None }) }
}
// Cached bounds are right, and there are at most 32 letters.
pub open spec fn valid(s: SumN) -> bool decreases s {
    s.bound == bound(sv(s)) && forall|i: int| 0 <= i < s.kids@.len() ==> (match #[trigger] s.kids@[i] { None => true, Some(c) => cvalid(*c) })
}
pub open spec fn cvalid(c: ChoiceN) -> bool decreases c {
    c.bound == cbound(cv(c)) && c.kids@.len() <= 32 && forall|i: int| 0 <= i < c.kids@.len() ==> (match #[trigger] c.kids@[i] { None => true, Some(s) => valid(*s) })
}
pub open spec fn stv(st: Seq<&ChoiceN>) -> Seq<Choice> { Seq::new(st.len(), |i: int| cv(*st[i])) }
pub open spec fn ssv(ss: Seq<Vec<&ChoiceN>>) -> Stacks { Seq::new(ss.len(), |c: int| stv(ss[c]@)) }
pub open spec fn st_valid(st: Seq<&ChoiceN>) -> bool { forall|i: int| 0 <= i < st.len() ==> cvalid(*#[trigger] st[i]) }
pub open spec fn ss_valid(ss: Seq<Vec<&ChoiceN>>) -> bool { forall|c: int| 0 <= c < ss.len() ==> st_valid(#[trigger] ss[c]@) }
pub open spec fn same(a: Seq<Vec<&ChoiceN>>, b: Seq<Vec<&ChoiceN>>) -> bool { a.len() == b.len() && forall|c: int| 0 <= c < a.len() ==> (#[trigger] a[c])@ == b[c]@ }
pub open spec fn bv(v: Seq<usize>) -> Seq<nat> { Seq::new(v.len(), |i: int| v[i] as nat) }

fn get_kid<'a>(c: &'a ChoiceN, l: usize) -> (r: Option<&'a SumN>)
    requires cvalid(*c)
    ensures match r { None => kid(cv(*c), l as nat) is None, Some(s) => valid(*s) && kid(cv(*c), l as nat) == Some(sv(*s)) }
{
    if l < c.kids.len() {
        assert(match c.kids@[l as int] { None => true, Some(s) => valid(*s) });
        match &c.kids[l] { Some(s) => Some(&**s), None => None }
    } else { None }
}

// One pass over a stack: each letter's points and bound, and the stack's total bound.
fn letter_sums(st: &Vec<&ChoiceN>) -> (r: (Vec<u32>, Vec<u32>, u32))
    requires st_valid(st@), stack_bound(stv(st@)) <= u32::MAX
    ensures r.0@.len() == 32, r.1@.len() == 32, r.2 == stack_bound(stv(st@)),
        forall|l: int| 0 <= l < 32 ==> #[trigger] r.0@[l] == letter_points(stv(st@), l as nat),
        forall|l: int| 0 <= l < 32 ==> #[trigger] r.1@[l] == letter_bound(stv(st@), l as nat),
{
    let mut lp: Vec<u32> = vec![0; 32];
    let mut lb: Vec<u32> = vec![0; 32];
    let mut total: u32 = 0;
    let ghost all = stv(st@);
    let mut i = 0;
    while i < st.len()
        invariant i <= st@.len(), all == stv(st@), st_valid(st@), stack_bound(all) <= u32::MAX, lp@.len() == 32, lb@.len() == 32,
            total == stack_bound(all.take(i as int)),
            forall|l: int| 0 <= l < 32 ==> #[trigger] lp@[l] == letter_points(all.take(i as int), l as nat),
            forall|l: int| 0 <= l < 32 ==> #[trigger] lb@[l] == letter_bound(all.take(i as int), l as nat),
        decreases st@.len() - i
    {
        let c = st[i];
        let ghost pre = all.take(i as int);
        let ghost cur = all.take(i + 1);
        proof {
            assert(cur.drop_last() =~= pre);
            assert(cur.last() == cv(*c));
            stack_bound_mono(all, (i + 1) as nat);
            assert(cvalid(*st@[i as int]));
        }
        total = total + c.bound;
        let mut j = 0;
        while j < c.kids.len()
            invariant j <= c.kids@.len() <= 32, cvalid(*c), cur.len() > 0, cur.drop_last() == pre, cur.last() == cv(*c), stack_bound(cur) <= u32::MAX,
                lp@.len() == 32, lb@.len() == 32,
                forall|l: int| 0 <= l < 32 ==> #[trigger] lp@[l] == (if l < j { letter_points(cur, l as nat) } else { letter_points(pre, l as nat) }),
                forall|l: int| 0 <= l < 32 ==> #[trigger] lb@[l] == (if l < j { letter_bound(cur, l as nat) } else { letter_bound(pre, l as nat) }),
            decreases c.kids@.len() - j
        {
            proof { letter_bound_le(cur, j as nat); }
            if let Some(s) = get_kid(c, j) {
                let p = lp[j]; let b = lb[j];
                lp.set(j, p + s.points);
                lb.set(j, b + s.bound);
            }
            j += 1;
        }
        i += 1;
    }
    proof { assert(all.take(i as int) =~= all); }
    (lp, lb, total)
}

fn push_children<'a>(s: &'a SumN, stacks: &mut Vec<Vec<&'a ChoiceN>>)
    requires valid(*s), s.kids@.len() == old(stacks)@.len(), ss_valid(old(stacks)@)
    ensures ssv(final(stacks)@) == push(ssv(old(stacks)@), sv(*s)), ss_valid(final(stacks)@), final(stacks)@.len() == old(stacks)@.len(),
        forall|c: int| 0 <= c < old(stacks)@.len() ==> old(stacks)@[c]@.is_prefix_of(#[trigger] final(stacks)@[c]@),
{
    let ghost orig = stacks@;
    let mut c = 0;
    while c < s.kids.len()
        invariant c <= s.kids@.len(), s.kids@.len() == orig.len(), stacks@.len() == orig.len(), valid(*s), ss_valid(stacks@), ss_valid(orig),
            forall|x: int| c <= x < orig.len() ==> #[trigger] stacks@[x] == orig[x],
            forall|x: int| 0 <= x < c ==> (#[trigger] stacks@[x])@ == (match s.kids@[x] { None => orig[x]@, Some(k) => orig[x]@.push(&*k) }),
        decreases s.kids@.len() - c
    {
        if let Some(k) = &s.kids[c] {
            assert(match s.kids@[c as int] { None => true, Some(c) => cvalid(*c) });
            let ghost before = stacks@;
            let mut st: Vec<&'a ChoiceN> = Vec::new();
            stacks.set_and_swap(c, &mut st);
            st.push(&**k);
            stacks.set(c, st);
            assert(st_valid(orig[c as int]@));
            assert(st_valid(stacks@[c as int]@));
            assert(ss_valid(stacks@)) by {
                assert forall|x: int| 0 <= x < stacks@.len() implies st_valid(#[trigger] stacks@[x]@) by { if x != c { assert(stacks@[x] == before[x]); } }
            }
        }
        c += 1;
    }
    proof {
        let want = push(ssv(orig), sv(*s));
        assert forall|x: int| 0 <= x < orig.len() implies #[trigger] ssv(stacks@)[x] == want[x] by {
            assert(stacks@[x]@.len() >= 0);
            assert(ssv(stacks@)[x] =~= want[x]);
        }
        assert(ssv(stacks@) =~= want);
    }
}

pub struct Found { pub bound: u32, pub board: Vec<usize> }

// b picks a letter from every cell of the class.
pub open spec fn in_class(b: Seq<nat>, class: Seq<usize>) -> bool { b.len() == class.len() && forall|c: int| 0 <= c < class.len() ==> #[trigger] b[c] < class[c] }
// b agrees with the letters chosen so far.
pub open spec fn compatible(b: Seq<nat>, choices: Seq<usize>, pos: Seq<nat>, d: nat) -> bool { forall|c: int| 0 <= c < b.len() && pos[c] < d ==> #[trigger] b[c] == choices[c] }
pub open spec fn listed(out: Seq<Found>, from: int, b: Seq<nat>) -> bool { exists|i: int| from <= i < out.len() && bv((#[trigger] out[i]).board@) == b }
pub open spec fn is_order(order: Seq<usize>, pos: Seq<nat>) -> bool {
    order.len() == pos.len() && (forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < order.len() && pos[order[i] as int] == i)
        && (forall|c: int| 0 <= c < pos.len() ==> #[trigger] pos[c] < pos.len() && order[pos[c] as int] == c)
}
pub open spec fn extends(new: Seq<Found>, old: Seq<Found>) -> bool { old.len() <= new.len() && forall|i: int| 0 <= i < old.len() ==> #[trigger] new[i] == old[i] }
// Everything reported from index `from` on is a real board with exactly that score, at or above the cutoff.
pub open spec fn exact(out: Seq<Found>, from: int, points: nat, ss: Stacks, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool {
    forall|i: int| from <= i < out.len() ==> ({
        let b = bv((#[trigger] out[i]).board@);
        in_class(b, class) && compatible(b, choices, pos, d) && out[i].bound >= cutoff && out[i].bound == points + total_score(ss, b, class.len())
    })
}

fn step<'a>(points: u32, pending: u32, d: usize, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32,
    stacks: &mut Vec<Vec<&'a ChoiceN>>, choices: &mut Vec<usize>, out: &mut Vec<Found>, Ghost(pos): Ghost<Seq<nat>>)
    requires
        is_order(order@, pos), class@.len() == order@.len(), d <= order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        ss_valid(old(stacks)@), stacks_wf(ssv(old(stacks)@), order@.len()), stacks_orderly(ssv(old(stacks)@), pos, d as nat),
        old(choices)@.len() == order@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] old(choices)@[c] < class@[c],
        pending == total_bound(ssv(old(stacks)@), order@.len()), cutoff <= points + pending <= u32::MAX,
    ensures
        same(final(stacks)@, old(stacks)@), final(choices)@.len() == old(choices)@.len(),
        forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] final(choices)@[c] == old(choices)@[c],
        extends(final(out)@, old(out)@),
        exact(final(out)@, old(out)@.len() as int, points as nat, ssv(old(stacks)@), old(choices)@, pos, d as nat, class@, cutoff as nat),
        // Nothing is missed.
        forall|b: Seq<nat>| in_class(b, class@) && compatible(b, old(choices)@, pos, d as nat) && points + total_score(ssv(old(stacks)@), b, order@.len()) >= cutoff
            ==> #[trigger] listed(final(out)@, old(out)@.len() as int, b),
    decreases order@.len() - d
{
    let ghost ss0 = ssv(stacks@);
    let ghost n = order@.len();
    let ghost ch0 = choices@;
    let ghost out0 = out@;
    if d == order.len() {
        proof {
            assert forall|c: int| 0 <= c < n implies (#[trigger] ss0[c]).len() == 0 by { assert(pos[c] < n); if ss0[c].len() > 0 { assert(node_ok(ss0[c][0], c, pos, d as nat)); } }
            assert forall|b: Seq<nat>| #[trigger] total_score(ss0, b, n) == 0 by { empty_totals(ss0, b, n); }
            empty_totals(ss0, bv(ch0), n);
        }
        let board = choices.clone();
        assert(board@ =~= ch0);
        out.push(Found { bound: points + pending, board });
        proof {
            assert(out@[out0.len() as int].board@ == ch0);
            assert forall|b: Seq<nat>| in_class(b, class@) && compatible(b, ch0, pos, d as nat) implies #[trigger] listed(out@, out0.len() as int, b) by {
                assert forall|c: int| 0 <= c < b.len() implies b[c] == bv(ch0)[c] by { assert(pos[c] < n); }
                assert(b =~= bv(ch0));
                assert(bv(out@[out0.len() as int].board@) == b);
            }
        }
        return;
    }
    let cell = order[d];
    let ghost stacks0 = stacks@;
    let mut st: Vec<&'a ChoiceN> = Vec::new();
    stacks.set_and_swap(cell, &mut st);
    let ghost popped = stacks@;
    let ghost sst = ss0[cell as int];
    let ghost sp = ss0.update(cell as int, Seq::empty());
    proof {
        assert(st@ == stacks0[cell as int]@);
        assert(stv(st@) == sst);
        assert(ssv(popped) =~= sp) by { assert(stv(popped[cell as int]@) =~= Seq::<Choice>::empty()); }
        assert(st_valid(st@));
        assert(ss_valid(popped)) by { assert forall|x: int| 0 <= x < popped.len() implies st_valid(#[trigger] popped[x]@) by { if x != cell { assert(popped[x] == stacks0[x]); } } }
        one_stack_le(ss0, cell as nat, n);
        pop_total(ss0, cell as nat, bv(ch0), n);
        assert(stacks_wf(sp, n)) by { assert forall|c: int, i: int| 0 <= c < n && 0 <= i < sp[c].len() implies cwf(#[trigger] sp[c][i], n) by { assert(sp[c][i] == ss0[c][i]); } }
        assert(stacks_orderly(sp, pos, (d + 1) as nat)) by {
            assert forall|c: int, i: int| 0 <= c < sp.len() && 0 <= i < sp[c].len() implies node_ok(#[trigger] sp[c][i], c, pos, (d + 1) as nat) by {
                assert(c != cell); assert(sp[c][i] == ss0[c][i]); assert(node_ok(ss0[c][i], c, pos, d as nat));
                if pos[c] == d { assert(order@[pos[c] as int] == c); }
            }
        }
        assert forall|i: int| 0 <= i < sst.len() implies cwf(#[trigger] sst[i], n) && corderly(sst[i], pos, d as nat) by { assert(node_ok(ss0[cell as int][i], cell as int, pos, d as nat)); assert(pos[cell as int] == d); }
    }
    let (lp, lb, cell_bound) = letter_sums(&st);
    let other = pending - cell_bound;
    let mut l: usize = 0;
    while l < class[cell]
        invariant
            is_order(order@, pos), class@.len() == n, n == order@.len(), d < n, cell == order@[d as int], cell < n, l <= class@[cell as int],
            forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
            stv(st@) == sst, st_valid(st@), sst == ss0[cell as int], sp == ss0.update(cell as int, Seq::empty()), ss0.len() == n, stacks_wf(ss0, n), stacks_wf(sp, n),
            stacks_orderly(sp, pos, (d + 1) as nat), forall|i: int| 0 <= i < sst.len() ==> cwf(#[trigger] sst[i], n) && corderly(sst[i], pos, d as nat),
            popped.len() == n, ss_valid(popped), ssv(popped) == sp, same(stacks@, popped),
            pending == total_bound(ss0, n), cell_bound == stack_bound(sst), other == pending - cell_bound, points + pending <= u32::MAX, other == total_bound(sp, n),
            lp@.len() == 32, lb@.len() == 32,
            forall|l: int| 0 <= l < 32 ==> #[trigger] lp@[l] == letter_points(sst, l as nat), forall|l: int| 0 <= l < 32 ==> #[trigger] lb@[l] == letter_bound(sst, l as nat),
            choices@.len() == n, ch0.len() == n, forall|c: int| 0 <= c < n && pos[c] < d ==> #[trigger] choices@[c] == ch0[c], forall|c: int| 0 <= c < n && pos[c] < d ==> #[trigger] ch0[c] < class@[c],
            extends(out@, out0), exact(out@, out0.len() as int, points as nat, ss0, ch0, pos, d as nat, class@, cutoff as nat),
            forall|b: Seq<nat>| in_class(b, class@) && compatible(b, ch0, pos, d as nat) && points + total_score(ss0, b, n) >= cutoff && b[cell as int] < l
                ==> #[trigger] listed(out@, out0.len() as int, b),
        decreases class@[cell as int] - l
    {
        let ghost out1 = out@;
        let ghost next = push_letter(sp, sst, l as nat);
        proof {
            letter_bound_le(sst, l as nat);
            assert forall|b: Seq<nat>| b[cell as int] == l as nat implies #[trigger] total_score(ss0, b, n) == lp@[l as int] + total_score(next, b, n) by { step_preserves_invariant(ss0, cell as nat, b, n); }
            push_letter_total(sp, sst, l as nat, cell as nat, bv(ch0), n);
        }
        if points + other + lb[l] >= cutoff {
            // Save the sizes, push, recurse, truncate.
            let mut sizes: Vec<usize> = Vec::new();
            let mut c = 0;
            while c < stacks.len()
                invariant c <= stacks@.len(), stacks@.len() == n, sizes@.len() == c, forall|x: int| 0 <= x < c ==> #[trigger] sizes@[x] == stacks@[x]@.len(),
                decreases stacks@.len() - c
            { sizes.push(stacks[c].len()); c += 1; }
            assert(ssv(stacks@) =~= sp) by { assert forall|x: int| 0 <= x < n implies ssv(stacks@)[x] == ssv(popped)[x] by { assert(stacks@[x]@ == popped[x]@); } }
            assert(ss_valid(stacks@)) by { assert forall|x: int| 0 <= x < n implies st_valid(#[trigger] stacks@[x]@) by { assert(stacks@[x]@ == popped[x]@); } }
            let mut i = 0;
            assert(sst.take(0) =~= Seq::empty());
            while i < st.len()
                invariant i <= st@.len(), stv(st@) == sst, st_valid(st@), stacks@.len() == n, popped.len() == n, ss_valid(stacks@), d < n, pos.len() == n,
                    forall|i: int| 0 <= i < sst.len() ==> cwf(#[trigger] sst[i], n) && corderly(sst[i], pos, d as nat),
                    ssv(stacks@) == push_letter(sp, sst.take(i as int), l as nat), stacks_wf(ssv(stacks@), n), stacks_orderly(ssv(stacks@), pos, (d + 1) as nat),
                    forall|x: int| 0 <= x < n ==> popped[x]@.is_prefix_of(#[trigger] stacks@[x]@),
                decreases st@.len() - i
            {
                let node = st[i];
                proof {
                    assert(cvalid(*st@[i as int])); assert(sst[i as int] == cv(*node));
                    assert(sst.take(i + 1).drop_last() =~= sst.take(i as int)); assert(sst.take(i + 1).last() == cv(*node));
                }
                if let Some(s) = get_kid(node, l) {
                    let ghost prev = stacks@;
                    proof {
                        assert(wf(cv(*node).kids[l as int]->0, n)); assert(orderly(cv(*node).kids[l as int]->0, pos, (d + 1) as nat));
                        push_wf(ssv(prev), sv(*s), n); push_orderly(ssv(prev), sv(*s), pos, (d + 1) as nat);
                    }
                    push_children(s, stacks);
                    assert forall|x: int| 0 <= x < n implies popped[x]@.is_prefix_of(#[trigger] stacks@[x]@) by { assert(popped[x]@.is_prefix_of(prev[x]@)); assert(prev[x]@.is_prefix_of(stacks@[x]@)); }
                }
                i += 1;
            }
            assert(sst.take(i as int) =~= sst);
            choices.set(cell, l);
            let ghost ch1 = choices@;
            let ghost full = stacks@;
            proof {
                assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] ch1[c] < class@[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } else { assert(ch0[c] < class@[c]); } }
            }
            step(points + lp[l], other + lb[l] - lp[l], d + 1, order, class, cutoff, stacks, choices, out, Ghost(pos));
            let mut c = 0;
            while c < stacks.len()
                invariant c <= stacks@.len(), stacks@.len() == n, sizes@.len() == n, popped.len() == n, full.len() == n,
                    forall|x: int| 0 <= x < n ==> #[trigger] sizes@[x] == popped[x]@.len(), forall|x: int| 0 <= x < n ==> popped[x]@.is_prefix_of(#[trigger] full[x]@),
                    forall|x: int| 0 <= x < c ==> (#[trigger] stacks@[x])@ == popped[x]@, forall|x: int| c <= x < n ==> (#[trigger] stacks@[x])@ == full[x]@,
                decreases stacks@.len() - c
            {
                let mut s: Vec<&'a ChoiceN> = Vec::new();
                stacks.set_and_swap(c, &mut s);
                proof { assert(s@ == full[c as int]@); assert(popped[c as int]@.is_prefix_of(full[c as int]@)); assert(sizes@[c as int] == popped[c as int]@.len()); }
                s.truncate(sizes[c]);
                assert(s@ =~= popped[c as int]@);
                stacks.set(c, s);
                c += 1;
            }
            proof {
                // Results of the call, restated in terms of this level.
                assert forall|b: Seq<nat>| b.len() == n && b[cell as int] == l as nat implies (#[trigger] compatible(b, ch1, pos, (d + 1) as nat) == compatible(b, ch0, pos, d as nat)) by {
                    assert(pos[cell as int] == d);
                    if compatible(b, ch0, pos, d as nat) { assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] b[c] == ch1[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } } }
                    if compatible(b, ch1, pos, (d + 1) as nat) { assert forall|c: int| 0 <= c < n && pos[c] < d implies #[trigger] b[c] == ch0[c] by { assert(b[c] == ch1[c]); } }
                }
                assert forall|i: int| out0.len() <= i < out@.len() implies ({
                    let b = bv((#[trigger] out@[i]).board@);
                    in_class(b, class@) && compatible(b, ch0, pos, d as nat) && out@[i].bound >= cutoff && out@[i].bound == points + total_score(ss0, b, n)
                }) by {
                    if i < out1.len() { assert(out@[i] == out1[i]); } else {
                        let b = bv(out@[i].board@);
                        assert(compatible(b, ch1, pos, (d + 1) as nat));
                        assert(b[cell as int] == ch1[cell as int]) by { assert(pos[cell as int] == d); }
                    }
                }
                assert forall|b: Seq<nat>| in_class(b, class@) && compatible(b, ch0, pos, d as nat) && points + total_score(ss0, b, n) >= cutoff && b[cell as int] < l + 1
                    implies #[trigger] listed(out@, out0.len() as int, b) by {
                    if b[cell as int] == l {
                        assert(compatible(b, ch1, pos, (d + 1) as nat));
                        assert(listed(out@, out1.len() as int, b));
                    } else {
                        assert(listed(out1, out0.len() as int, b));
                        let i = choose|i: int| out0.len() <= i < out1.len() && bv((#[trigger] out1[i]).board@) == b;
                        assert(out@[i] == out1[i]);
                    }
                }
            }
        } else {
            proof {
                // Skipping letter l loses nothing: its bound is under the cutoff.
                assert forall|b: Seq<nat>| in_class(b, class@) && compatible(b, ch0, pos, d as nat) && points + total_score(ss0, b, n) >= cutoff && b[cell as int] < l + 1
                    implies #[trigger] listed(out@, out0.len() as int, b) by {
                    if b[cell as int] == l { total_bound_covers_score(next, b, n); }
                }
            }
        }
        l += 1;
    }
    stacks.set(cell, st);
    assert(same(stacks@, stacks0)) by {
        assert forall|c: int| 0 <= c < n implies (#[trigger] stacks@[c])@ == stacks0[c]@ by { if c != cell { assert(popped[c] == stacks0[c]); } }
    }
}

// ---------------------------------------------------------------------------
// Forcing keeps trees orderly and never loosens the bound.
pub proof fn merge_orderly(x: Sum, y: Sum, pos: Seq<nat>, d: nat, cells: nat)
    requires wf(x, cells), wf(y, cells), orderly(x, pos, d), orderly(y, pos, d)
    ensures orderly(merge(x, y), pos, d)
    decreases x, 1nat
{
    let m = merge(x, y);
    assert forall|c: int| 0 <= c < m.kids.len() implies (match #[trigger] m.kids[c] { None => true, Some(k) => pos[c] >= d && corderly(k, pos, pos[c]) }) by {
        assert(match x.kids[c] { None => true, Some(k) => cwf(k, cells) && pos[c] >= d && corderly(k, pos, pos[c]) });
        assert(match y.kids[c] { None => true, Some(k) => cwf(k, cells) && pos[c] >= d && corderly(k, pos, pos[c]) });
        if x.kids[c] is Some && y.kids[c] is Some { cmerge_orderly(x.kids[c]->0, y.kids[c]->0, pos, pos[c], cells); }
    }
}
pub proof fn cmerge_orderly(x: Choice, y: Choice, pos: Seq<nat>, p: nat, cells: nat)
    requires cwf(x, cells), cwf(y, cells), corderly(x, pos, p), corderly(y, pos, p)
    ensures corderly(cmerge(x, y), pos, p)
    decreases x, 1nat
{
    let m = cmerge(x, y);
    assert forall|l: int| 0 <= l < m.kids.len() implies (match #[trigger] m.kids[l] { None => true, Some(s) => orderly(s, pos, p + 1) }) by {
        if l < x.kids.len() { assert(match x.kids[l] { None => true, Some(s) => wf(s, cells) && orderly(s, pos, p + 1) }); }
        if l < y.kids.len() { assert(match y.kids[l] { None => true, Some(s) => wf(s, cells) && orderly(s, pos, p + 1) }); }
        if l < x.kids.len() && l < y.kids.len() && x.kids[l] is Some && y.kids[l] is Some { merge_orderly(x.kids[l]->0, y.kids[l]->0, pos, p + 1, cells); }
    }
}
// Forcing the next cell in the split order leaves a tree that's orderly from the cell after it.
pub proof fn force_orderly(s: Sum, cell: int, l: int, pos: Seq<nat>, cells: nat)
    requires wf(s, cells), 0 <= cell < cells, orderly(s, pos, pos[cell]),
        forall|c: int| 0 <= c < cells && c != cell ==> #[trigger] pos[c] != pos[cell],
    ensures orderly(force(s, cell, l), pos, pos[cell] + 1)
{
    let w = without(s, cell);
    let d = pos[cell];
    assert forall|c: int| 0 <= c < w.kids.len() implies (match #[trigger] w.kids[c] { None => true, Some(k) => pos[c] >= d + 1 && corderly(k, pos, pos[c]) }) by {
        if c != cell { assert(w.kids[c] == s.kids[c]); assert(pos[c] != pos[cell]); }
    }
    match s.kids[cell] {
        None => { assert(w.kids =~= s.kids); }
        Some(c) => {
            assert(cwf(c, cells) && corderly(c, pos, d));
            if 0 <= l < c.kids.len() && c.kids[l] is Some {
                assert(wf(c.kids[l]->0, cells) && orderly(c.kids[l]->0, pos, d + 1));
                without_wf(s, cell, cells);
                merge_orderly(c.kids[l]->0, w, pos, d + 1, cells);
            }
        }
    }
}
pub proof fn without_wf(s: Sum, cell: int, cells: nat)
    requires wf(s, cells), 0 <= cell < cells
    ensures wf(without(s, cell), cells)
{
    let w = without(s, cell);
    assert forall|i: int| 0 <= i < cells implies (match #[trigger] w.kids[i] { None => true, Some(c) => cwf(c, cells) }) by {
        if i != cell { assert(w.kids[i] == s.kids[i]); }
    }
}

// Merging can only tighten the bound.
pub proof fn merge_bound(x: Sum, y: Sum, cells: nat)
    requires wf(x, cells), wf(y, cells)
    ensures bound(merge(x, y)) <= bound(x) + bound(y)
    decreases x, 1nat
{ merge_bound_upto(x, y, cells, cells); }
pub proof fn merge_bound_upto(x: Sum, y: Sum, cells: nat, n: nat)
    requires wf(x, cells), wf(y, cells), n <= cells
    ensures bound_upto(merge(x, y), n) <= bound_upto(x, n) + bound_upto(y, n)
    decreases x, 0nat, n
{
    if n > 0 {
        let i = n - 1;
        merge_bound_upto(x, y, cells, i as nat);
        assert(match x.kids[i] { None => true, Some(k) => cwf(k, cells) });
        assert(match y.kids[i] { None => true, Some(k) => cwf(k, cells) });
        if x.kids[i] is Some && y.kids[i] is Some { cmerge_bound(x.kids[i]->0, y.kids[i]->0, cells); }
    }
}
pub proof fn cmerge_bound(x: Choice, y: Choice, cells: nat)
    requires cwf(x, cells), cwf(y, cells)
    ensures cbound(cmerge(x, y)) <= cbound(x) + cbound(y)
    decreases x, 1nat
{ cmerge_bound_upto(x, y, cells, cmerge(x, y).kids.len()); }
pub proof fn cmerge_bound_upto(x: Choice, y: Choice, cells: nat, n: nat)
    requires cwf(x, cells), cwf(y, cells), n <= cmerge(x, y).kids.len()
    ensures cbound_upto(cmerge(x, y), n) <= cbound(x) + cbound(y)
    decreases x, 0nat, n
{
    if n > 0 {
        let l = n - 1;
        cmerge_bound_upto(x, y, cells, l as nat);
        let xs = l < x.kids.len() && x.kids[l] is Some;
        let ys = l < y.kids.len() && y.kids[l] is Some;
        if xs { cbound_covers(x, l as nat, x.kids.len()); }
        if ys { cbound_covers(y, l as nat, y.kids.len()); }
        if xs && ys { assert(wf(x.kids[l]->0, cells) && wf(y.kids[l]->0, cells)); merge_bound(x.kids[l]->0, y.kids[l]->0, cells); }
    }
}
pub proof fn without_bound(s: Sum, cell: int, n: nat)
    requires 0 <= cell < s.kids.len(), n <= s.kids.len()
    ensures bound_upto(s, n) == bound_upto(without(s, cell), n) + (if cell < n { match s.kids[cell] { None => 0, Some(c) => cbound(c) } } else { 0 })
    decreases n
{ if n > 0 { without_bound(s, cell, (n - 1) as nat); } }
// So bounds only fall as the search goes deeper.
pub proof fn force_bound(s: Sum, cell: int, l: int, cells: nat)
    requires wf(s, cells), 0 <= cell < cells
    ensures bound(force(s, cell, l)) <= bound(s)
{
    without_bound(s, cell, cells);
    if let Some(c) = s.kids[cell] {
        if 0 <= l < c.kids.len() && c.kids[l] is Some {
            assert(cwf(c, cells)); assert(wf(c.kids[l]->0, cells));
            without_wf(s, cell, cells);
            merge_bound(c.kids[l]->0, without(s, cell), cells);
            cbound_covers(c, l as nat, c.kids.len());
        }
    }
}
// ---------------------------------------------------------------------------
// Executable merge and force. Subtrees that aren't merged are shared, not copied.
// The model of a shared node. These take references so that proof code can use them.
pub open spec fn rsv(s: &Rc<SumN>) -> Sum { sv(**s) }
pub open spec fn rcv(c: &Rc<ChoiceN>) -> Choice { cv(**c) }
pub open spec fn osv(o: Option<Rc<SumN>>) -> Option<Sum> { match o { None => None, Some(s) => Some(sv(*s)) } }
pub open spec fn ocv(o: Option<Rc<ChoiceN>>) -> Option<Choice> { match o { None => None, Some(c) => Some(cv(*c)) } }
pub open spec fn ovalid(o: Option<Rc<SumN>>) -> bool { match o { None => true, Some(s) => valid(*s) } }
pub open spec fn ocvalid(o: Option<Rc<ChoiceN>>) -> bool { match o { None => true, Some(c) => cvalid(*c) } }

fn kid_at(c: &ChoiceN, l: usize) -> (r: Option<Rc<SumN>>)
    requires cvalid(*c)
    ensures osv(r) == kid(cv(*c), l as nat), ovalid(r), r is Some ==> l < c.kids@.len() && r == c.kids@[l as int]
{
    if l < c.kids.len() {
        assert(match c.kids@[l as int] { None => true, Some(s) => valid(*s) });
        match &c.kids[l] { Some(s) => Some(s.clone()), None => None }
    } else { None }
}
pub proof fn bound_upto_mono(s: Sum, i: nat, n: nat)
    requires i <= n <= s.kids.len()
    ensures bound_upto(s, i) <= bound_upto(s, n)
    decreases n
{ if i < n { bound_upto_mono(s, i, (n - 1) as nat); } }
pub proof fn points_le_bound(s: Sum) ensures s.points <= bound(s) {}

// One cell of merge.
pub proof fn merge_cell_model(x: Sum, y: Sum, i: nat, cells: nat)
    requires wf(x, cells), wf(y, cells), i < cells
    ensures merge(x, y).kids[i as int] == (match (x.kids[i as int], y.kids[i as int]) { (Some(c), Some(d)) => Some(cmerge(c, d)), (Some(c), None) => Some(c), (None, o) => o }),
        x.kids[i as int] is Some ==> cwf(x.kids[i as int]->0, cells),
        y.kids[i as int] is Some ==> cwf(y.kids[i as int]->0, cells),
        x.kids[i as int] is Some && y.kids[i as int] is Some ==> cbound(cmerge(x.kids[i as int]->0, y.kids[i as int]->0)) <= cbound(x.kids[i as int]->0) + cbound(y.kids[i as int]->0),
        bound_upto(x, (i + 1) as nat) <= bound(x), bound_upto(y, (i + 1) as nat) <= bound(y),
{
    assert(match x.kids[i as int] { None => true, Some(k) => cwf(k, cells) });
    assert(match y.kids[i as int] { None => true, Some(k) => cwf(k, cells) });
    bound_upto_mono(x, (i + 1) as nat, cells);
    bound_upto_mono(y, (i + 1) as nat, cells);
    if x.kids[i as int] is Some && y.kids[i as int] is Some { cmerge_bound(x.kids[i as int]->0, y.kids[i as int]->0, cells); }
}
// The merged node's bound after merging its first i cells. The other cells' children still
// count at their old bounds.
pub open spec fn partial_bound(x: Sum, y: Sum, i: nat) -> int {
    bound(x) + bound(y) - bound_upto(x, i) - bound_upto(y, i) + bound_upto(merge(x, y), i)
}
pub proof fn partial_bound_step(x: Sum, y: Sum, i: nat, cells: nat)
    requires wf(x, cells), wf(y, cells), i < cells
    ensures ({
        let (c, d) = (x.kids[i as int], y.kids[i as int]);
        partial_bound(x, y, (i + 1) as nat) == partial_bound(x, y, i)
            + (if c is Some && d is Some { cbound(cmerge(c->0, d->0)) - cbound(c->0) - cbound(d->0) } else { 0 })
    }),
        // Nothing underflows while the merged child's bound replaces the two old ones.
        x.kids[i as int] is Some && y.kids[i as int] is Some ==> cbound(x.kids[i as int]->0) + cbound(y.kids[i as int]->0) <= partial_bound(x, y, i),
{ merge_cell_model(x, y, i, cells); }
// One step of merge_sums. The bound only changes if both nodes have this cell, as in the C++.
fn merge_cell(a: &SumN, b: &SumN, i: usize, before: u32, Ghost(cells): Ghost<nat>) -> (r: (Option<Rc<ChoiceN>>, u32))
    requires valid(*a), valid(*b), wf(sv(*a), cells), wf(sv(*b), cells), a.bound + b.bound <= u32::MAX, i < cells,
        before == partial_bound(sv(*a), sv(*b), i as nat), before <= a.bound + b.bound,
    ensures ocv(r.0) == merge(sv(*a), sv(*b)).kids[i as int], ocvalid(r.0), r.1 == partial_bound(sv(*a), sv(*b), (i + 1) as nat), r.1 <= a.bound + b.bound,
    decreases sv(*a), 0nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound); hide(partial_bound);
    proof {
        merge_cell_model(sv(*a), sv(*b), i as nat, cells);
        partial_bound_step(sv(*a), sv(*b), i as nat, cells);
        assert(sv(*a).kids.len() == cells && sv(*b).kids.len() == cells) by { reveal(wf); }
        assert(ocvalid(a.kids@[i as int])); assert(ocvalid(b.kids@[i as int]));
        assert(sv(*a).kids[i as int] == ocv(a.kids@[i as int])); assert(sv(*b).kids[i as int] == ocv(b.kids@[i as int]));
    }
    match (&a.kids[i], &b.kids[i]) {
        (Some(c), Some(d)) => {
            let e = merge_choices(c, d, Ghost(cells));
            let after = before - c.bound - d.bound + e.bound;
            (Some(Rc::new(e)), after)
        }
        (Some(c), None) => (Some(c.clone()), before),
        (None, Some(d)) => (Some(d.clone()), before),
        (None, None) => (None, before),
    }
}
// merge_orderly_tree.
fn merge_sums(a: &SumN, b: &SumN, Ghost(cells): Ghost<nat>) -> (r: SumN)
    requires valid(*a), valid(*b), wf(sv(*a), cells), wf(sv(*b), cells), a.bound + b.bound <= u32::MAX
    ensures sv(r) == merge(sv(*a), sv(*b)), valid(r)
    decreases sv(*a), 1nat
{
    let ghost m = merge(sv(*a), sv(*b));
    let mut kids: Vec<Option<Rc<ChoiceN>>> = Vec::new();
    let mut bound: u32 = a.bound + b.bound;
    let mut i = 0;
    proof { points_le_bound(sv(*a)); points_le_bound(sv(*b)); }
    while i < a.kids.len()
        invariant i <= cells, a.kids@.len() == cells, valid(*a), valid(*b), wf(sv(*a), cells), wf(sv(*b), cells), m == merge(sv(*a), sv(*b)),
            a.bound + b.bound <= u32::MAX, kids@.len() == i, bound == partial_bound(sv(*a), sv(*b), i as nat), bound <= a.bound + b.bound,
            forall|j: int| 0 <= j < i ==> ocv(#[trigger] kids@[j]) == m.kids[j] && ocvalid(kids@[j]),
        decreases cells - i
    {
        let (k, after) = merge_cell(a, b, i, bound, Ghost(cells));
        bound = after;
        kids.push(k);
        i += 1;
    }
    let r = SumN { points: a.points + b.points, bound, kids };
    proof {
        assert(sv(r).kids =~= m.kids) by { assert forall|j: int| 0 <= j < cells implies sv(r).kids[j] == #[trigger] m.kids[j] by { assert(ocv(kids@[j]) == m.kids[j]); } }
        assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(c) => cvalid(*c) }) by { assert(ocvalid(kids@[j])); }
    }
    r
}
// One letter of cmerge.
pub open spec fn merge_kid(o: Option<Sum>, p: Option<Sum>) -> Option<Sum> {
    match (o, p) { (Some(s), Some(t)) => Some(merge(s, t)), (Some(s), None) => Some(s), (None, p) => p }
}
pub proof fn cmerge_kid(x: Choice, y: Choice, l: nat, cells: nat)
    requires cwf(x, cells), cwf(y, cells), l < cmerge(x, y).kids.len()
    ensures cmerge(x, y).kids[l as int] == merge_kid(kid(x, l), kid(y, l)),
        match kid(x, l) { None => true, Some(s) => wf(s, cells) && bound(s) <= cbound(x) },
        match kid(y, l) { None => true, Some(s) => wf(s, cells) && bound(s) <= cbound(y) },
{
    if l < x.kids.len() && x.kids[l as int] is Some { cbound_covers(x, l, x.kids.len()); }
    if l < y.kids.len() && y.kids[l as int] is Some { cbound_covers(y, l, y.kids.len()); }
}
// One step of merge_choices: the merged child for letter l.
fn merge_letter(a: &ChoiceN, b: &ChoiceN, l: usize, Ghost(cells): Ghost<nat>) -> (r: Option<Rc<SumN>>)
    requires cvalid(*a), cvalid(*b), cwf(cv(*a), cells), cwf(cv(*b), cells), a.bound + b.bound <= u32::MAX, l < cmerge(cv(*a), cv(*b)).kids.len()
    ensures osv(r) == cmerge(cv(*a), cv(*b)).kids[l as int], ovalid(r)
    decreases cv(*a), 0nat
{
    hide(merge); hide(cmerge); hide(wf); hide(cwf); hide(bound); hide(cbound);
    proof { cmerge_kid(cv(*a), cv(*b), l as nat, cells); }
    match (kid_at(a, l), kid_at(b, l)) {
        (Some(s), Some(t)) => {
            assert(cv(*a).kids[l as int] == Some(rsv(&s)));
            Some(Rc::new(merge_sums(&s, &t, Ghost(cells))))
        }
        (Some(s), None) => Some(s),
        (None, t) => t,
    }
}
// merge_orderly_choice_children.
fn merge_choices(a: &ChoiceN, b: &ChoiceN, Ghost(cells): Ghost<nat>) -> (r: ChoiceN)
    requires cvalid(*a), cvalid(*b), cwf(cv(*a), cells), cwf(cv(*b), cells), a.bound + b.bound <= u32::MAX
    ensures cv(r) == cmerge(cv(*a), cv(*b)), cvalid(r)
    decreases cv(*a), 1nat
{
    let ghost m = cmerge(cv(*a), cv(*b));
    let n = if a.kids.len() >= b.kids.len() { a.kids.len() } else { b.kids.len() };
    let mut kids: Vec<Option<Rc<SumN>>> = Vec::new();
    let mut bound: u32 = 0;
    let mut l = 0;
    while l < n
        invariant l <= n <= 32, n == m.kids.len(), m == cmerge(cv(*a), cv(*b)), cvalid(*a), cvalid(*b), cwf(cv(*a), cells), cwf(cv(*b), cells),
            a.bound + b.bound <= u32::MAX, kids@.len() == l, bound == cbound_upto(m, l as nat),
            forall|j: int| 0 <= j < l ==> osv(#[trigger] kids@[j]) == m.kids[j] && ovalid(kids@[j]),
        decreases n - l
    {
        let k = merge_letter(a, b, l, Ghost(cells));
        let kb = match &k { None => 0, Some(s) => s.bound };
        assert(cbound_upto(m, (l + 1) as nat) == max(cbound_upto(m, l as nat), kb as nat));
        if kb > bound { bound = kb; }
        kids.push(k);
        l += 1;
    }
    let r = ChoiceN { bound, kids };
    proof {
        assert(cv(r).kids =~= m.kids) by { assert forall|j: int| 0 <= j < n implies cv(r).kids[j] == #[trigger] m.kids[j] by { assert(osv(kids@[j]) == m.kids[j]); } }
        assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(s) => valid(*s) }) by { assert(ovalid(kids@[j])); }
    }
    r
}
// The node without its choice on one cell. Its other children are shared.
fn without_cell(s: &SumN, cell: usize, top: &ChoiceN) -> (r: SumN)
    requires valid(*s), cell < s.kids@.len(), s.kids@[cell as int] is Some, *top == *(s.kids@[cell as int]->0)
    ensures sv(r) == without(sv(*s), cell as int), valid(r)
{
    let ghost w = without(sv(*s), cell as int);
    let mut kids: Vec<Option<Rc<ChoiceN>>> = Vec::new();
    let mut i = 0;
    while i < s.kids.len()
        invariant i <= s.kids@.len(), kids@.len() == i, valid(*s), cell < s.kids@.len(), w == without(sv(*s), cell as int),
            forall|j: int| 0 <= j < i ==> ocv(#[trigger] kids@[j]) == w.kids[j] && ocvalid(kids@[j]),
        decreases s.kids@.len() - i
    {
        assert(match s.kids@[i as int] { None => true, Some(c) => cvalid(*c) });
        let k = if i == cell { None } else { match &s.kids[i] { Some(c) => Some(c.clone()), None => None } };
        kids.push(k);
        i += 1;
    }
    proof {
        assert(cvalid(*top)) by { assert(match s.kids@[cell as int] { None => true, Some(c) => cvalid(*c) }); }
        without_bound(sv(*s), cell as int, s.kids@.len());
        assert(sv(*s).kids[cell as int] == Some(cv(*top)));
    }
    let r = SumN { points: s.points, bound: s.bound - top.bound, kids };
    proof {
        assert(sv(r).kids =~= w.kids) by { assert forall|j: int| 0 <= j < s.kids@.len() implies sv(r).kids[j] == #[trigger] w.kids[j] by { assert(ocv(kids@[j]) == w.kids[j]); } }
        assert forall|j: int| 0 <= j < r.kids@.len() implies (match #[trigger] r.kids@[j] { None => true, Some(c) => cvalid(*c) }) by { assert(ocvalid(kids@[j])); }
    }
    r
}
// OrderlyForceCell: the tree for the boards with letter l on this cell.
pub fn force_cell(s: &Rc<SumN>, cell: usize, l: usize, Ghost(cells): Ghost<nat>) -> (r: Rc<SumN>)
    requires valid(**s), wf(rsv(s), cells), cell < cells
    ensures sv(*r) == force(rsv(s), cell as int, l as int), valid(*r)
{
    match &s.kids[cell] {
        None => s.clone(),
        Some(top) => {
            assert(match s.kids@[cell as int] { None => true, Some(c) => cvalid(*c) });
            assert(cwf(rcv(top), cells)) by { assert(rsv(s).kids[cell as int] == Some(rcv(top))); }
            let w = without_cell(s, cell, top);
            match kid_at(top, l) {
                None => Rc::new(w),
                Some(k) => {
                    proof {
                        assert(wf(rcv(top).kids[l as int]->0, cells));
                        without_wf(rsv(s), cell as int, cells);
                        without_bound(rsv(s), cell as int, cells);
                        cbound_covers(rcv(top), l as nat, rcv(top).kids.len());
                    }
                    Rc::new(merge_sums(&k, &w, Ghost(cells)))
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The whole breaker: force cells at the top of the tree, then switch to orderly_bound once
// the bound is at most `switchover`.
fn bound_rest(tree: &SumN, d: usize, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, choices: &mut Vec<usize>, out: &mut Vec<Found>, Ghost(pos): Ghost<Seq<nat>>)
    requires
        is_order(order@, pos), class@.len() == order@.len(), d <= order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        valid(*tree), wf(sv(*tree), order@.len()), orderly(sv(*tree), pos, d as nat), cutoff <= tree.bound,
        old(choices)@.len() == order@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] old(choices)@[c] < class@[c],
    ensures
        final(choices)@.len() == old(choices)@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] final(choices)@[c] == old(choices)@[c],
        extends(final(out)@, old(out)@),
        tree_exact(final(out)@, old(out)@.len() as int, sv(*tree), old(choices)@, pos, d as nat, class@, cutoff as nat),
        tree_complete(final(out)@, old(out)@.len() as int, sv(*tree), old(choices)@, pos, d as nat, class@, cutoff as nat),
{
    let ghost t = sv(*tree);
    let ghost n = order@.len();
    let ghost len0 = out@.len() as int;
    let mut stacks: Vec<Vec<&ChoiceN>> = Vec::new();
    while stacks.len() < order.len()
        invariant stacks@.len() <= order@.len(), forall|c: int| 0 <= c < stacks@.len() ==> (#[trigger] stacks@[c])@.len() == 0,
        decreases order@.len() - stacks@.len()
    { stacks.push(Vec::new()); }
    let ghost empty = ssv(stacks@);
    push_children(tree, &mut stacks);
    let ghost ss = ssv(stacks@);
    proof {
        push_wf(empty, t, n);
        push_orderly(empty, t, pos, d as nat);
        assert forall|b: Seq<nat>| tree.points + #[trigger] total_score(ss, b, n) == score(t, b) && total_bound(ss, n) + tree.points == bound(t) by {
            push_total(empty, t, b, n, n); empty_totals(empty, b, n);
        }
        let b0 = Seq::<nat>::empty();
        assert(tree.points + total_score(ss, b0, n) == score(t, b0));
    }
    step(tree.points, tree.bound - tree.points, d, order, class, cutoff, &mut stacks, choices, out, Ghost(pos));
    proof {
        assert forall|b: Seq<nat>| tree_wants(b, t, old(choices)@, pos, d as nat, class@, cutoff as nat) implies #[trigger] listed(out@, len0, b) by {
            assert(tree.points + total_score(ss, b, n) == score(t, b));
        }
    }
}
// b is in the class, agrees with the choices so far, and scores at least cutoff on the tree.
pub open spec fn tree_wants(b: Seq<nat>, t: Sum, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool {
    in_class(b, class) && compatible(b, choices, pos, d) && score(t, b) >= cutoff
}
pub open spec fn tree_complete(out: Seq<Found>, from: int, t: Sum, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool {
    forall|b: Seq<nat>| tree_wants(b, t, choices, pos, d, class, cutoff) ==> #[trigger] listed(out, from, b)
}
pub open spec fn tree_exact(out: Seq<Found>, from: int, t: Sum, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool {
    forall|i: int| from <= i < out.len() ==> ({
        let b = bv((#[trigger] out[i]).board@);
        tree_wants(b, t, choices, pos, d, class, cutoff) && out[i].bound == score(t, b)
    })
}

pub fn zeros(n: usize) -> (r: Vec<usize>)
    ensures r@.len() == n
{ vec![0; n] }

// The theorem. For an orderly tree with correct cached bounds, OrderlyBound returns exactly
// the boards in the class that score at least cutoff on the tree, each with its score.
pub fn orderly_bound(root: &SumN, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, Ghost(pos): Ghost<Seq<nat>>) -> (out: Vec<Found>)
    requires valid(*root), wf(sv(*root), order@.len()), is_order(order@, pos), orderly(sv(*root), pos, 0),
        class@.len() == order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
    ensures
        forall|b: Seq<nat>| in_class(b, class@) && score(sv(*root), b) >= cutoff ==> #[trigger] listed(out@, 0, b),
        forall|i: int| 0 <= i < out@.len() ==> ({
            let b = bv((#[trigger] out@[i]).board@);
            in_class(b, class@) && out@[i].bound >= cutoff && out@[i].bound == score(sv(*root), b)
        }),
{
    let mut out: Vec<Found> = Vec::new();
    if root.bound < cutoff {
        proof { assert forall|b: Seq<nat>| score(sv(*root), b) >= cutoff implies #[trigger] listed(out@, 0, b) by { bound_is_sound(sv(*root), b); } }
        return out;
    }
    let mut choices = zeros(order.len());
    let ghost ch0 = choices@;
    bound_rest(root, 0, order, class, cutoff, &mut choices, &mut out, Ghost(pos));
    proof {
        assert forall|b: Seq<nat>| in_class(b, class@) && score(sv(*root), b) >= cutoff implies #[trigger] listed(out@, 0, b) by {
            assert(tree_wants(b, sv(*root), ch0, pos, 0, class@, cutoff as nat));
        }
    }
    out
}

fn attack_tree(tree: &Rc<SumN>, d: usize, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, switchover: u32, choices: &mut Vec<usize>, out: &mut Vec<Found>, Ghost(pos): Ghost<Seq<nat>>)
    requires
        is_order(order@, pos), class@.len() == order@.len(), d <= order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        valid(**tree), wf(rsv(tree), order@.len()), orderly(rsv(tree), pos, d as nat),
        old(choices)@.len() == order@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] old(choices)@[c] < class@[c],
    ensures
        final(choices)@.len() == old(choices)@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] final(choices)@[c] == old(choices)@[c],
        extends(final(out)@, old(out)@),
        tree_exact(final(out)@, old(out)@.len() as int, rsv(tree), old(choices)@, pos, d as nat, class@, cutoff as nat),
        tree_complete(final(out)@, old(out)@.len() as int, rsv(tree), old(choices)@, pos, d as nat, class@, cutoff as nat),
    decreases order@.len() - d
{
    let ghost t = rsv(tree);
    let ghost n = order@.len();
    let ghost ch0 = choices@;
    let ghost out0 = out@;
    if tree.bound < cutoff {
        proof { assert forall|b: Seq<nat>| tree_wants(b, t, ch0, pos, d as nat, class@, cutoff as nat) implies #[trigger] listed(out@, out0.len() as int, b) by { bound_is_sound(t, b); } }
        return;
    }
    if tree.bound <= switchover || d == order.len() {
        bound_rest(tree, d, order, class, cutoff, choices, out, Ghost(pos));
        return;
    }
    let cell = order[d];
    let next = d + 1;
    let mut l: usize = 0;
    while l < class[cell]
        invariant
            is_order(order@, pos), class@.len() == n, n == order@.len(), d < n, next == d + 1, cell == order@[d as int], cell < n, l <= class@[cell as int],
            forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
            t == rsv(tree), valid(**tree), wf(t, n), orderly(t, pos, d as nat),
            choices@.len() == n, ch0.len() == n, forall|c: int| 0 <= c < n && pos[c] < d ==> #[trigger] choices@[c] == ch0[c], forall|c: int| 0 <= c < n && pos[c] < d ==> #[trigger] ch0[c] < class@[c],
            extends(out@, out0), tree_exact(out@, out0.len() as int, t, ch0, pos, d as nat, class@, cutoff as nat),
            forall|b: Seq<nat>| tree_wants(b, t, ch0, pos, d as nat, class@, cutoff as nat) && b[cell as int] < l ==> #[trigger] listed(out@, out0.len() as int, b),
        decreases class@[cell as int] - l
    {
        let ghost out1 = out@;
        let sub = force_cell(tree, cell, l, Ghost(n));
        let ghost u = rsv(&sub);
        choices.set(cell, l);
        let ghost ch1 = choices@;
        proof {
            assert(pos[cell as int] == d);
            force_wf(t, cell as int, l as int, n);
            assert forall|c: int| 0 <= c < n && c != cell implies #[trigger] pos[c] != pos[cell as int] by { assert(order@[pos[c] as int] == c); }
            force_orderly(t, cell as int, l as int, pos, n);
            assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] ch1[c] < class@[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } else { assert(ch0[c] < class@[c]); } }
        }
        attack_tree(&sub, next, order, class, cutoff, switchover, choices, out, Ghost(pos));
        proof {
            // A board with letter l here is wanted from the forced tree exactly when it's wanted from this one.
            assert forall|b: Seq<nat>| b.len() == n && b[cell as int] == l as nat implies
                (#[trigger] tree_wants(b, u, ch1, pos, (d + 1) as nat, class@, cutoff as nat) == tree_wants(b, t, ch0, pos, d as nat, class@, cutoff as nat)) && score(u, b) == score(t, b) by {
                force_preserves_score(t, cell as int, l as nat, b, n);
                if compatible(b, ch0, pos, d as nat) { assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] b[c] == ch1[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } } }
                if compatible(b, ch1, pos, (d + 1) as nat) { assert forall|c: int| 0 <= c < n && pos[c] < d implies #[trigger] b[c] == ch0[c] by { assert(b[c] == ch1[c]); } }
            }
            assert forall|i: int| out0.len() <= i < out@.len() implies ({
                let b = bv((#[trigger] out@[i]).board@);
                tree_wants(b, t, ch0, pos, d as nat, class@, cutoff as nat) && out@[i].bound == score(t, b)
            }) by {
                if i < out1.len() { assert(out@[i] == out1[i]); } else {
                    let b = bv(out@[i].board@);
                    assert(tree_wants(b, u, ch1, pos, (d + 1) as nat, class@, cutoff as nat));
                    assert(b[cell as int] == ch1[cell as int]);
                }
            }
            assert forall|b: Seq<nat>| tree_wants(b, t, ch0, pos, d as nat, class@, cutoff as nat) && b[cell as int] < l + 1 implies #[trigger] listed(out@, out0.len() as int, b) by {
                if b[cell as int] == l {
                    assert(tree_wants(b, u, ch1, pos, (d + 1) as nat, class@, cutoff as nat));
                    assert(listed(out@, out1.len() as int, b));
                } else {
                    assert(listed(out1, out0.len() as int, b));
                    let i = choose|i: int| out0.len() <= i < out1.len() && bv((#[trigger] out1[i]).board@) == b;
                    assert(out@[i] == out1[i]);
                }
            }
        }
        l += 1;
    }
}

// The theorem. Breaking an orderly tree with correct cached bounds returns exactly the boards
// in the class that score at least cutoff on it, each with its score, whatever the switchover.
pub fn break_tree(tree: &Rc<SumN>, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, switchover: u32, Ghost(pos): Ghost<Seq<nat>>) -> (out: Vec<Found>)
    requires valid(**tree), wf(rsv(tree), order@.len()), is_order(order@, pos), orderly(rsv(tree), pos, 0),
        class@.len() == order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
    ensures
        forall|b: Seq<nat>| in_class(b, class@) && score(rsv(tree), b) >= cutoff ==> #[trigger] listed(out@, 0, b),
        forall|i: int| 0 <= i < out@.len() ==> ({
            let b = bv((#[trigger] out@[i]).board@);
            in_class(b, class@) && out@[i].bound >= cutoff && out@[i].bound == score(rsv(tree), b)
        }),
{
    let mut out: Vec<Found> = Vec::new();
    let mut choices = zeros(order.len());
    let ghost ch0 = choices@;
    attack_tree(tree, 0, order, class, cutoff, switchover, &mut choices, &mut out, Ghost(pos));
    proof {
        assert forall|b: Seq<nat>| in_class(b, class@) && score(rsv(tree), b) >= cutoff implies #[trigger] listed(out@, 0, b) by {
            assert(tree_wants(b, rsv(tree), ch0, pos, 0, class@, cutoff as nat));
        }
    }
    out
}
}
