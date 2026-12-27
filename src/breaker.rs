use crate::arena::*;
use crate::dedup::{covers, drop_beaten, Index};
use crate::fastbuild::{tot, worth};
use crate::trees::*;
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------------------
// orderly_bound on the arena's nodes. The proof is the same as for ChoiceN: `m` is
// the arena's map from a node to the tree that it stands for.
pub open spec fn stv(st: Seq<u32>, m: Map<nat, Choice>) -> Seq<Choice> { Seq::new(st.len(), |i: int| m[st[i] as nat]) }
pub open spec fn ssv(ss: Seq<Vec<u32>>, m: Map<nat, Choice>) -> Stacks { Seq::new(ss.len(), |c: int| stv(ss[c]@, m)) }
pub open spec fn st_valid(st: Seq<u32>, m: Map<nat, Choice>) -> bool { forall|i: int| 0 <= i < st.len() ==> m.contains_key((#[trigger] st[i]) as nat) }
pub open spec fn ss_valid(ss: Seq<Vec<u32>>, m: Map<nat, Choice>) -> bool { forall|c: int| 0 <= c < ss.len() ==> st_valid((#[trigger] ss[c])@, m) }
pub open spec fn same(a: Seq<Vec<u32>>, b: Seq<Vec<u32>>) -> bool { a.len() == b.len() && forall|c: int| 0 <= c < a.len() ==> (#[trigger] a[c])@ == b[c]@ }

// Letters from f to t aren't in the last node, so it adds nothing to them.
proof fn letters_skip(cur: Seq<Choice>, f: nat, t: nat)
    requires cur.len() > 0, cur.last().kids.len() == 32, t <= 32, forall|l: int| f <= l < t ==> #[trigger] cur.last().kids[l] is None
    ensures forall|l: nat| f <= l < t ==> #[trigger] letter_points(cur, l) == letter_points(cur.drop_last(), l), forall|l: nat| f <= l < t ==> #[trigger] letter_bound(cur, l) == letter_bound(cur.drop_last(), l)
{
    assert forall|l: nat| f <= l < t implies #[trigger] letter_points(cur, l) == letter_points(cur.drop_last(), l) by { assert(cur.last().kids[l as int] is None); }
    assert forall|l: nat| f <= l < t implies #[trigger] letter_bound(cur, l) == letter_bound(cur.drop_last(), l) by { assert(cur.last().kids[l as int] is None); }
}
// One pass over a stack: each letter's points and bound, and the stack's total bound.
#[inline(never)]
fn letter_sums(ar: &Arena, st: &Vec<u32>) -> (r: ([u32; 32], [u32; 32], u32))
    requires ar.ok(), st_valid(st@, ar.choices@), stack_bound(stv(st@, ar.choices@)) <= u32::MAX
    ensures r.2 == stack_bound(stv(st@, ar.choices@)),
        forall|l: int| 0 <= l < 32 ==> #[trigger] r.0@[l] == letter_points(stv(st@, ar.choices@), l as nat),
        forall|l: int| 0 <= l < 32 ==> #[trigger] r.1@[l] == letter_bound(stv(st@, ar.choices@), l as nat),
{
    hide(wf); hide(cwf); hide(bound); hide(cbound);
    let mut lp = [0u32; 32];
    let mut lb = [0u32; 32];
    let mut total: u32 = 0;
    let ghost all = stv(st@, ar.choices@);
    let mut i = 0;
    while i < st.len()
        invariant ar.ok(), i <= st@.len(), all == stv(st@, ar.choices@), st_valid(st@, ar.choices@), stack_bound(all) <= u32::MAX,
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
            assert(ar.has_choice(st@[i as int]));
            choice_facts(*ar, c);
            assert(cur.last() == ar.choice(c));
            stack_bound_mono(all, (i + 1) as nat);
        }
        let ls = ar.v[c as usize + 1];
        let ghost ws = kw(ar.v@, c as nat, ones(ls));
        proof { few_ones(ls); all_left(ls); }
        let ghost kids = ar.choice(c).kids;
        total = total + ar.v[c as usize];
        let (mut j, mut rest) = (c as usize + 2, ls);
        let ghost mut f: nat = 0;
        while rest != 0
            invariant ar.ok(), ar.has_choice(c), j == c + 2 + rank(ls, f), c + 2 + ones(ls) <= ar.v@.len(), ws == kw(ar.v@, c as nat, ones(ls)), ws.len() == ones(ls) <= 32, kids == ar.choice(c).kids, kids.len() == 32, has(ls, kids), left(ls, rest, f), lists(ws, ar.sums@, kids, ls), f <= 32,
                cur.len() > 0, cur.drop_last() == pre, cur.last() == ar.choice(c), stack_bound(cur) <= u32::MAX,
                forall|l: int| 0 <= l < 32 ==> #[trigger] lp@[l] == (if l < f { letter_points(cur, l as nat) } else { letter_points(pre, l as nat) }),
                forall|l: int| 0 <= l < 32 ==> #[trigger] lb@[l] == (if l < f { letter_bound(cur, l as nat) } else { letter_bound(pre, l as nat) }),
            decreases rest
        {
            let l = rest.trailing_zeros() as usize;
            proof { let t = next_bit(ls, rest, f); here(ws, ar.sums@, kids, ls, f, t); }
            let k = ar.v[j];
            proof {
                assert(k == ws[j - c - 2]);
                letters_skip(cur, f, l as nat);
                sum_facts(*ar, k);
                letter_bound_le(cur, l as nat);
                assert(kid(cur.last(), l as nat) == Some(ar.sum(k)));
            }
            lp[l] = lp[l] + (ar.v[k as usize + 1] >> 16);
            lb[l] = lb[l] + ar.v[k as usize];
            proof { f = l as nat + 1; }
            j += 1;
            rest = rest & (rest - 1);
        }
        proof { nothing_left(ls, kids, f); letters_skip(cur, f, 32); }
        i += 1;
    }
    proof { assert(all.take(i as int) =~= all); }
    (lp, lb, total)
}

#[inline(always)]
fn push_children(ar: &Arena, s: u32, stacks: &mut Vec<Vec<u32>>)
    requires ar.ok(), ar.has_sum(s), ar.cells@ == old(stacks)@.len(), ss_valid(old(stacks)@, ar.choices@)
    ensures ssv(final(stacks)@, ar.choices@) == push(ssv(old(stacks)@, ar.choices@), ar.sum(s)), ss_valid(final(stacks)@, ar.choices@), final(stacks)@.len() == old(stacks)@.len(),
        forall|c: int| 0 <= c < old(stacks)@.len() ==> old(stacks)@[c]@.is_prefix_of(#[trigger] final(stacks)@[c]@),
{
    hide(wf); hide(cwf); hide(bound); hide(cbound);
    let ghost orig = stacks@;
    let ghost cm = ar.choices@;
    let ghost kids = ar.sum(s).kids;
    proof { sum_facts(*ar, s); }
    let cs = ar.v[s as usize + 1] & 0xffff;
    let ghost ws = kw(ar.v@, s as nat, ones(cs));
    proof { few_ones(cs); all_left(cs); }
    let (mut j, mut rest) = (s as usize + 2, cs);
    let ghost mut f: nat = 0;
    while rest != 0
        invariant j == s + 2 + rank(cs, f), s + 2 + ones(cs) <= ar.v@.len(), ws == kw(ar.v@, s as nat, ones(cs)), ws.len() == ones(cs) <= 32, cm == ar.choices@, kids.len() == orig.len(), has(cs, kids), left(cs, rest, f), lists(ws, cm, kids, cs), f <= kids.len() <= 32,
            stacks@.len() == orig.len(), ss_valid(stacks@, cm), ss_valid(orig, cm),
            forall|x: int| 0 <= x < orig.len() ==> (#[trigger] stacks@[x])@ == orig[x]@ || (x < f && kids[x] is Some && stacks@[x]@.len() == orig[x]@.len() + 1 && orig[x]@.is_prefix_of(stacks@[x]@) && cm.contains_key(stacks@[x]@.last() as nat) && cm[stacks@[x]@.last() as nat] == kids[x]->0),
            forall|x: int| 0 <= x < orig.len() && (x >= f || kids[x] is None) ==> (#[trigger] stacks@[x])@ == orig[x]@,
            forall|x: int| 0 <= x < f && kids[x] is Some ==> (#[trigger] stacks@[x])@.len() == orig[x]@.len() + 1,
        decreases rest
    {
        let ghost before = stacks@;
        let cell = rest.trailing_zeros() as usize;
        proof { let t = next_bit(cs, rest, f); here(ws, cm, kids, cs, f, t); }
        let w = ar.v[j];
        assert(w == ws[j - s - 2]);
        stacks[cell].push(w);
        proof {
            let c = cell as int;
            assert(stacks@[c]@ == orig[c]@.push(w));
            assert(st_valid(orig[c]@, cm));
            assert(ss_valid(stacks@, cm)) by { assert forall|x: int| 0 <= x < stacks@.len() implies st_valid((#[trigger] stacks@[x])@, cm) by { if x != c { assert(stacks@[x] == before[x]); } } }
            assert forall|x: int| 0 <= x < orig.len() implies (#[trigger] stacks@[x])@ == orig[x]@ || (x < cell + 1 && kids[x] is Some && stacks@[x]@.len() == orig[x]@.len() + 1 && orig[x]@.is_prefix_of(stacks@[x]@) && cm.contains_key(stacks@[x]@.last() as nat) && cm[stacks@[x]@.last() as nat] == kids[x]->0) by { if x != c { assert(stacks@[x] == before[x]); } }
            f = cell as nat + 1;
        }
        j += 1;
        rest = rest & (rest - 1);
    }
    proof {
        nothing_left(cs, kids, f);
        let want = push(ssv(orig, cm), ar.sum(s));
        assert forall|x: int| 0 <= x < orig.len() implies #[trigger] ssv(stacks@, cm)[x] == want[x] by {
            assert(stacks@[x]@.len() >= 0);
            assert(ssv(stacks@, cm)[x] =~= want[x]);
        }
        assert(ssv(stacks@, cm) =~= want);
    }
}

fn stack_sizes(stacks: &Vec<Vec<u32>>) -> (r: [usize; 32])
    requires stacks@.len() <= 32
    ensures forall|x: int| 0 <= x < stacks@.len() ==> #[trigger] r@[x] == stacks@[x]@.len()
{
    let mut r = [0usize; 32];
    let mut c = 0;
    while c < stacks.len()
        invariant c <= stacks@.len() <= 32, forall|x: int| 0 <= x < c ==> #[trigger] r@[x] == stacks@[x]@.len(),
        decreases stacks@.len() - c
    { r[c] = stacks[c].len(); c += 1; }
    r
}
// Take off whatever was pushed since the stacks had these sizes.
fn cut_back(stacks: &mut Vec<Vec<u32>>, sizes: &[usize; 32], Ghost(before): Ghost<Seq<Vec<u32>>>)
    requires old(stacks)@.len() == before.len() <= 32, forall|x: int| 0 <= x < before.len() ==> #[trigger] sizes@[x] == before[x]@.len(), forall|x: int| 0 <= x < before.len() ==> before[x]@.is_prefix_of(#[trigger] old(stacks)@[x]@)
    ensures same(final(stacks)@, before)
{
    let ghost full = stacks@;
    let mut c = 0;
    while c < stacks.len()
        invariant c <= stacks@.len(), stacks@.len() == before.len() <= 32, full.len() == before.len(),
            forall|x: int| 0 <= x < before.len() ==> #[trigger] sizes@[x] == before[x]@.len(), forall|x: int| 0 <= x < before.len() ==> before[x]@.is_prefix_of(#[trigger] full[x]@),
            forall|x: int| 0 <= x < c ==> (#[trigger] stacks@[x])@ == before[x]@, forall|x: int| c <= x < before.len() ==> (#[trigger] stacks@[x])@ == full[x]@,
        decreases stacks@.len() - c
    {
        let ghost now = stacks@;
        proof { assert(now[c as int]@ == full[c as int]@); assert(before[c as int]@.is_prefix_of(full[c as int]@)); assert(sizes@[c as int] == before[c as int]@.len()); }
        stacks[c].truncate(sizes[c]);
        proof {
            assert(stacks@[c as int]@ =~= before[c as int]@);
            assert forall|x: int| 0 <= x < before.len() && x != c implies #[trigger] stacks@[x] == now[x] by {}
        }
        c += 1;
    }
}
// Pick letter l on every node in st, pushing the children of what's there.
fn push_letter_kids(ar: &Arena, st: &Vec<u32>, l: u32, stacks: &mut Vec<Vec<u32>>, Ghost(sp): Ghost<Stacks>, Ghost(sst): Ghost<Seq<Choice>>, Ghost(pos): Ghost<Seq<nat>>, Ghost(d): Ghost<nat>)
    requires ar.ok(), l < 32, ar.cells@ == old(stacks)@.len() == pos.len(), st_valid(st@, ar.choices@), stv(st@, ar.choices@) == sst, ss_valid(old(stacks)@, ar.choices@), ssv(old(stacks)@, ar.choices@) == sp,
        stacks_wf(sp, ar.cells@), stacks_orderly(sp, pos, d + 1), forall|i: int| 0 <= i < sst.len() ==> cwf(#[trigger] sst[i], ar.cells@) && corderly(sst[i], pos, d),
    ensures ss_valid(final(stacks)@, ar.choices@), ssv(final(stacks)@, ar.choices@) == push_letter(sp, sst, l as nat), stacks_wf(ssv(final(stacks)@, ar.choices@), ar.cells@), stacks_orderly(ssv(final(stacks)@, ar.choices@), pos, d + 1),
        final(stacks)@.len() == old(stacks)@.len(), forall|x: int| 0 <= x < old(stacks)@.len() ==> old(stacks)@[x]@.is_prefix_of(#[trigger] final(stacks)@[x]@),
{
    let ghost before = stacks@;
    let ghost n = ar.cells@;
    let ghost cm = ar.choices@;
    let mut i = 0;
    assert(sst.take(0) =~= Seq::empty());
    while i < st.len()
        invariant ar.ok(), l < 32, cm == ar.choices@, ar.cells@ == n, i <= st@.len(), stv(st@, cm) == sst, st_valid(st@, cm), stacks@.len() == n, before.len() == n, ss_valid(stacks@, cm), pos.len() == n,
            forall|i: int| 0 <= i < sst.len() ==> cwf(#[trigger] sst[i], n) && corderly(sst[i], pos, d),
            ssv(stacks@, cm) == push_letter(sp, sst.take(i as int), l as nat), stacks_wf(ssv(stacks@, cm), n), stacks_orderly(ssv(stacks@, cm), pos, d + 1),
            forall|x: int| 0 <= x < n ==> before[x]@.is_prefix_of(#[trigger] stacks@[x]@),
        decreases st@.len() - i
    {
        let node = st[i];
        proof {
            assert(cm.contains_key(st@[i as int] as nat)); assert(sst[i as int] == ar.choice(node));
            assert(sst.take(i + 1).drop_last() =~= sst.take(i as int)); assert(sst.take(i + 1).last() == ar.choice(node));
        }
        if let Some(s) = kid_of(ar, node, l) {
            let ghost prev = stacks@;
            proof {
                assert(wf(ar.choice(node).kids[l as int]->0, n)); assert(orderly(ar.choice(node).kids[l as int]->0, pos, d + 1));
                push_wf(ssv(prev, cm), ar.sum(s), n); push_orderly(ssv(prev, cm), ar.sum(s), pos, d + 1);
            }
            push_children(ar, s, stacks);
            assert forall|x: int| 0 <= x < n implies before[x]@.is_prefix_of(#[trigger] stacks@[x]@) by { assert(before[x]@.is_prefix_of(prev[x]@)); assert(prev[x]@.is_prefix_of(stacks@[x]@)); }
        }
        i += 1;
    }
    assert(sst.take(i as int) =~= sst);
}
fn step(ar: &Arena, points: u32, pending: u32, d: usize, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32,
    stacks: &mut Vec<Vec<u32>>, choices: &mut Vec<usize>, out: &mut Vec<Found>, Ghost(pos): Ghost<Seq<nat>>)
    requires
        is_order(order@, pos), class@.len() == order@.len(), d <= order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        ar.ok(), ar.cells@ == order@.len() <= 32, ss_valid(old(stacks)@, ar.choices@), stacks_wf(ssv(old(stacks)@, ar.choices@), order@.len()), stacks_orderly(ssv(old(stacks)@, ar.choices@), pos, d as nat),
        old(choices)@.len() == order@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] old(choices)@[c] < class@[c],
        pending == total_bound(ssv(old(stacks)@, ar.choices@), order@.len()), cutoff <= points + pending <= u32::MAX,
    ensures
        same(final(stacks)@, old(stacks)@), final(choices)@.len() == old(choices)@.len(),
        forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] final(choices)@[c] == old(choices)@[c],
        extends(final(out)@, old(out)@),
        exact(final(out)@, old(out)@.len() as int, points as nat, ssv(old(stacks)@, ar.choices@), old(choices)@, pos, d as nat, class@, cutoff as nat),
        // Nothing is missed.
        forall|b: Seq<nat>| in_class(b, class@) && compatible(b, old(choices)@, pos, d as nat) && points + total_score(ssv(old(stacks)@, ar.choices@), b, order@.len()) >= cutoff
            ==> #[trigger] listed(final(out)@, old(out)@.len() as int, b),
    decreases order@.len() - d
{
    let ghost cm = ar.choices@;
    let ghost ss0 = ssv(stacks@, cm);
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
    let mut st: Vec<u32> = Vec::new();
    stacks.set_and_swap(cell, &mut st);
    let ghost popped = stacks@;
    let ghost sst = ss0[cell as int];
    let ghost sp = ss0.update(cell as int, Seq::empty());
    proof {
        assert(st@ == stacks0[cell as int]@);
        assert(stv(st@, cm) == sst);
        assert(ssv(popped, cm) =~= sp) by { assert(stv(popped[cell as int]@, cm) =~= Seq::<Choice>::empty()); }
        assert(st_valid(st@, cm));
        assert(ss_valid(popped, cm)) by { assert forall|x: int| 0 <= x < popped.len() implies st_valid(#[trigger] popped[x]@, cm) by { if x != cell { assert(popped[x] == stacks0[x]); } } }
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
    let (lp, lb, cell_bound) = letter_sums(ar, &st);
    let other = pending - cell_bound;
    let sizes = stack_sizes(stacks);
    let mut l: usize = 0;
    while l < class[cell]
        invariant
            forall|x: int| 0 <= x < n ==> #[trigger] sizes@[x] == popped[x]@.len(), n <= 32,
            ar.ok(), cm == ar.choices@, ar.cells@ == n,
            is_order(order@, pos), class@.len() == n, n == order@.len(), d < n, cell == order@[d as int], cell < n, l <= class@[cell as int],
            forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
            stv(st@, cm) == sst, st_valid(st@, cm), sst == ss0[cell as int], sp == ss0.update(cell as int, Seq::empty()), ss0.len() == n, stacks_wf(ss0, n), stacks_wf(sp, n),
            stacks_orderly(sp, pos, (d + 1) as nat), forall|i: int| 0 <= i < sst.len() ==> cwf(#[trigger] sst[i], n) && corderly(sst[i], pos, d as nat),
            popped.len() == n, ss_valid(popped, cm), ssv(popped, cm) == sp, same(stacks@, popped),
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
            assert(ssv(stacks@, cm) =~= sp) by { assert forall|x: int| 0 <= x < n implies ssv(stacks@, cm)[x] == ssv(popped, cm)[x] by { assert(stacks@[x]@ == popped[x]@); } }
            assert(ss_valid(stacks@, cm)) by { assert forall|x: int| 0 <= x < n implies st_valid(#[trigger] stacks@[x]@, cm) by { assert(stacks@[x]@ == popped[x]@); } }
            let ghost st_before = stacks@;
            push_letter_kids(ar, &st, l as u32, stacks, Ghost(sp), Ghost(sst), Ghost(pos), Ghost(d as nat));
            assert forall|x: int| 0 <= x < n implies popped[x]@.is_prefix_of(#[trigger] stacks@[x]@) by { assert(st_before[x]@.is_prefix_of(stacks@[x]@)); assert(st_before[x]@ == popped[x]@); }
            choices.set(cell, l);
            let ghost ch1 = choices@;
            let ghost full = stacks@;
            proof {
                assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] ch1[c] < class@[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } else { assert(ch0[c] < class@[c]); } }
            }
            step(ar, points + lp[l], other + lb[l] - lp[l], d + 1, order, class, cutoff, stacks, choices, out, Ghost(pos));
            cut_back(stacks, &sizes, Ghost(popped));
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
// The breaker: force cells at the top of the tree, then switch to orderly_bound once the bound
// is at most `switchover`. Whatever a branch adds to the arena is freed when it's done.
fn bound_rest(ar: &Arena, tree: u32, d: usize, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, choices: &mut Vec<usize>, out: &mut Vec<Found>, Ghost(pos): Ghost<Seq<nat>>)
    requires
        is_order(order@, pos), class@.len() == order@.len(), d <= order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        ar.ok(), ar.cells@ == order@.len(), ar.has_sum(tree), orderly(ar.sum(tree), pos, d as nat), cutoff <= bound(ar.sum(tree)),
        old(choices)@.len() == order@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] old(choices)@[c] < class@[c],
    ensures
        final(choices)@.len() == old(choices)@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] final(choices)@[c] == old(choices)@[c],
        extends(final(out)@, old(out)@),
        tree_exact(final(out)@, old(out)@.len() as int, ar.sum(tree), old(choices)@, pos, d as nat, class@, cutoff as nat),
        tree_complete(final(out)@, old(out)@.len() as int, ar.sum(tree), old(choices)@, pos, d as nat, class@, cutoff as nat),
{
    let ghost t = ar.sum(tree);
    let ghost n = order@.len();
    let ghost len0 = out@.len() as int;
    proof { sum_facts(*ar, tree); }
    let points = ar.v[tree as usize + 1] >> 16;
    let mut stacks: Vec<Vec<u32>> = Vec::new();
    while stacks.len() < order.len()
        invariant stacks@.len() <= order@.len(), forall|c: int| 0 <= c < stacks@.len() ==> (#[trigger] stacks@[c])@.len() == 0,
        decreases order@.len() - stacks@.len()
    { stacks.push(Vec::new()); }
    let ghost empty = ssv(stacks@, ar.choices@);
    push_children(ar, tree, &mut stacks);
    let ghost ss = ssv(stacks@, ar.choices@);
    proof {
        push_wf(empty, t, n);
        push_orderly(empty, t, pos, d as nat);
        assert forall|b: Seq<nat>| points + #[trigger] total_score(ss, b, n) == score(t, b) && total_bound(ss, n) + points == bound(t) by {
            push_total(empty, t, b, n, n); empty_totals(empty, b, n);
        }
        let b0 = Seq::<nat>::empty();
        assert(points + total_score(ss, b0, n) == score(t, b0));
    }
    step(ar, points, ar.v[tree as usize] - points, d, order, class, cutoff, &mut stacks, choices, out, Ghost(pos));
    proof {
        assert forall|b: Seq<nat>| tree_wants(b, t, old(choices)@, pos, d as nat, class@, cutoff as nat) implies #[trigger] listed(out@, len0, b) by {
            assert(points + total_score(ss, b, n) == score(t, b));
        }
    }
}
// What's found when paths may be dropped along the way. low(b) is a floor for board b: every board
// where that's at least the cutoff is listed, and what's listed for a board is between its floor
// and its score on the tree. Without dropping, the floor is the score.
pub type Floor = spec_fn(Seq<nat>) -> nat;
pub open spec fn floor_ok(low: Floor, t: Sum, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>) -> bool { forall|b: Seq<nat>| in_class(b, class) && #[trigger] compatible(b, choices, pos, d) ==> low(b) <= score(t, b) }
pub open spec fn floor_exact(out: Seq<Found>, from: int, t: Sum, low: Floor, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool {
    forall|i: int| from <= i < out.len() ==> ({
        let b = bv((#[trigger] out[i]).board@);
        in_class(b, class) && compatible(b, choices, pos, d) && cutoff <= out[i].bound && low(b) <= out[i].bound <= score(t, b)
    })
}
pub open spec fn floor_wants(b: Seq<nat>, low: Floor, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool { in_class(b, class) && compatible(b, choices, pos, d) && low(b) >= cutoff }
pub open spec fn floor_complete(out: Seq<Found>, from: int, low: Floor, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>, cutoff: nat) -> bool {
    forall|b: Seq<nat>| floor_wants(b, low, choices, pos, d, class, cutoff) ==> #[trigger] listed(out, from, b)
}
// The index goes with this tree, and dropping what it lists can't take a board below its floor.
pub open spec fn index_fits(idx: Option<&Index>, t: Sum, low: Floor, order: Seq<usize>, choices: Seq<usize>, pos: Seq<nat>, d: nat, class: Seq<usize>) -> bool {
    idx is Some ==> d < 2 && order.len() >= 2 && idx->0.ok(pos, order.len()) && idx->0.c0 == order[0] && idx->0.c1 == order[1]
        && forall|b: Seq<nat>| in_class(b, class) && #[trigger] compatible(b, choices, pos, d) ==> score(t, b) == tot(idx->0.kept@, worth(b, 0, idx->0.codes@)) && covers(idx->0.kept@, idx->0.codes@, low(b), b)
}
fn attack_tree(ar: &mut Arena, tree: u32, d: usize, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, switchover: u32, idx: Option<&Index>, mark: &mut Vec<u32>, choices: &mut Vec<usize>, out: &mut Vec<Found>, Ghost(pos): Ghost<Seq<nat>>, Ghost(low): Ghost<Floor>) -> (ok: bool)
    requires
        is_order(order@, pos), class@.len() == order@.len(), d <= order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        old(ar).ok(), old(ar).cells@ == order@.len(), old(ar).has_sum(tree), orderly(old(ar).sum(tree), pos, d as nat),
        old(choices)@.len() == order@.len(), forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] old(choices)@[c] < class@[c],
        floor_ok(low, old(ar).sum(tree), old(choices)@, pos, d as nat, class@), index_fits(idx, old(ar).sum(tree), low, order@, old(choices)@, pos, d as nat, class@),
    ensures ok ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).same(*old(ar)),
        ok ==> final(choices)@.len() == old(choices)@.len() && forall|c: int| 0 <= c < pos.len() && pos[c] < d ==> #[trigger] final(choices)@[c] == old(choices)@[c],
        ok ==> extends(final(out)@, old(out)@),
        ok ==> floor_exact(final(out)@, old(out)@.len() as int, old(ar).sum(tree), low, old(choices)@, pos, d as nat, class@, cutoff as nat),
        ok ==> floor_complete(final(out)@, old(out)@.len() as int, low, old(choices)@, pos, d as nat, class@, cutoff as nat),
    decreases order@.len() - d
{
    let ghost ar0 = *ar;
    let ghost t = ar.sum(tree);
    proof { sum_facts(ar0, tree); }
    let bnd = ar.v[tree as usize];
    let ghost n = order@.len();
    let ghost ch0 = choices@;
    let ghost out0 = out@;
    if bnd < cutoff {
        proof { assert forall|b: Seq<nat>| floor_wants(b, low, ch0, pos, d as nat, class@, cutoff as nat) implies #[trigger] listed(out@, out0.len() as int, b) by { bound_is_sound(t, b); } }
        return true;
    }
    if bnd <= switchover || d == order.len() {
        bound_rest(ar, tree, d, order, class, cutoff, choices, out, Ghost(pos));
        proof {
            assert forall|b: Seq<nat>| floor_wants(b, low, ch0, pos, d as nat, class@, cutoff as nat) implies #[trigger] listed(out@, out0.len() as int, b) by { assert(tree_wants(b, t, ch0, pos, d as nat, class@, cutoff as nat)); }
        }
        return true;
    }
    let cell = order[d];
    let next = d + 1;
    let tip = ar.tip;
    let mut l: usize = 0;
    while l < class[cell]
        invariant
            is_order(order@, pos), class@.len() == n, n == order@.len(), d < n, next == d + 1, cell == order@[d as int], cell < n, l <= class@[cell as int],
            forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
            n <= 32, ar0.ok(), ar.ok(), grows(ar0, *ar), ar.same(ar0), tip == ar.tip, ar.cells@ == n, ar0 == *old(ar), ar.has_sum(tree), t == ar.sum(tree), wf(t, n), orderly(t, pos, d as nat),
            choices@.len() == n, ch0.len() == n, forall|c: int| 0 <= c < n && pos[c] < d ==> #[trigger] choices@[c] == ch0[c], forall|c: int| 0 <= c < n && pos[c] < d ==> #[trigger] ch0[c] < class@[c],
            floor_ok(low, t, ch0, pos, d as nat, class@), index_fits(idx, t, low, order@, ch0, pos, d as nat, class@),
            extends(out@, out0), floor_exact(out@, out0.len() as int, t, low, ch0, pos, d as nat, class@, cutoff as nat),
            forall|b: Seq<nat>| floor_wants(b, low, ch0, pos, d as nat, class@, cutoff as nat) && b[cell as int] < l ==> #[trigger] listed(out@, out0.len() as int, b),
        decreases class@[cell as int] - l
    {
        let ghost (out1, ar1) = (out@, *ar);
        let sub = match force_node(ar, tree, cell as u32, l as u32) { None => { return false; } Some(sub) => sub };
        let ghost (u, ar2) = (ar.sum(sub), *ar);
        choices.set(cell, l);
        let ghost ch1 = choices@;
        proof {
            assert(pos[cell as int] == d);
            force_wf(t, cell as int, l as int, n);
            assert forall|c: int| 0 <= c < n && c != cell implies #[trigger] pos[c] != pos[cell as int] by { assert(order@[pos[c] as int] == c); }
            force_orderly(t, cell as int, l as int, pos, n);
            assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] ch1[c] < class@[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } else { assert(ch0[c] < class@[c]); } }
        }
        proof {
            // A board with letter l here is wanted from the forced tree exactly when it's wanted from this one.
            assert forall|b: Seq<nat>| #[trigger] compatible(b, ch1, pos, (d + 1) as nat) && in_class(b, class@) implies compatible(b, ch0, pos, d as nat) && b[cell as int] == l && score(u, b) == score(t, b) by {
                assert(b[cell as int] == ch1[cell as int]);
                assert forall|c: int| 0 <= c < n && pos[c] < d implies #[trigger] b[c] == ch0[c] by { assert(b[c] == ch1[c]); }
                force_preserves_score(t, cell as int, l as nat, b, n);
            }
            assert forall|b: Seq<nat>| #[trigger] compatible(b, ch0, pos, d as nat) && in_class(b, class@) && b[cell as int] == l implies compatible(b, ch1, pos, (d + 1) as nat) by {
                assert forall|c: int| 0 <= c < n && pos[c] < d + 1 implies #[trigger] b[c] == ch1[c] by { if pos[c] == d { assert(order@[pos[c] as int] == c); } }
            }
            assert(floor_ok(low, u, ch1, pos, (d + 1) as nat, class@));
        }
        // Once the first two cells have letters, drop the paths that don't matter any more.
        let mut sub = sub;
        let mut rest = idx;
        if next == 2 {
            if let Some(ix) = idx {
                let (c0, c1) = (order[0], order[1]);
                let (l0, l1) = (choices[c0], choices[c1]);
                proof { assert(pos[c0 as int] == 0 && pos[c1 as int] == 1); }
                match drop_beaten(ar, sub, ix, mark, l0, l1, Ghost(pos)) { None => { return false; } Some(less) => { sub = less; } }
                proof {
                    let kept = ix.kept@;
                    assert forall|b: Seq<nat>| in_class(b, class@) && #[trigger] compatible(b, ch1, pos, 2) implies low(b) <= score(ar.sum(sub), b) <= score(u, b) by {
                        assert(b[c0 as int] == ch1[c0 as int] && b[c1 as int] == ch1[c1 as int]);
                        assert(compatible(b, ch0, pos, d as nat));
                        assert(covers(kept, ix.codes@, low(b), b));
                    }
                }
            }
            rest = None;
        }
        let ghost (u2, ar3) = (ar.sum(sub), *ar);
        let ok = attack_tree(ar, sub, next, order, class, cutoff, switchover, rest, mark, choices, out, Ghost(pos), Ghost(low));
        if !ok { return false; }
        proof { grows_trans(ar0, ar1, ar2); grows_trans(ar0, ar2, ar3); grows_trans(ar0, ar3, *ar); }
        rewind(ar, tip, Ghost(ar0));
        proof {
            assert forall|i: int| out0.len() <= i < out@.len() implies ({
                let b = bv((#[trigger] out@[i]).board@);
                in_class(b, class@) && compatible(b, ch0, pos, d as nat) && cutoff <= out@[i].bound && low(b) <= out@[i].bound <= score(t, b)
            }) by {
                if i < out1.len() { assert(out@[i] == out1[i]); } else { let b = bv(out@[i].board@); assert(compatible(b, ch1, pos, (d + 1) as nat)); assert(score(u2, b) <= score(u, b)); }
            }
            assert forall|b: Seq<nat>| floor_wants(b, low, ch0, pos, d as nat, class@, cutoff as nat) && b[cell as int] < l + 1 implies #[trigger] listed(out@, out0.len() as int, b) by {
                if b[cell as int] == l {
                    assert(floor_wants(b, low, ch1, pos, (d + 1) as nat, class@, cutoff as nat));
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
    true
}

// The theorem. Breaking an orderly tree with correct cached bounds returns every board in the
// class whose floor is at least the cutoff, and only boards that score that much on the tree,
// whatever the switchover. If the floor is the score, then it's exactly those boards, each
// with its score.
pub fn break_tree(ar: &mut Arena, tree: u32, order: &Vec<usize>, class: &Vec<usize>, cutoff: u32, switchover: u32, idx: Option<&Index>, Ghost(pos): Ghost<Seq<nat>>, Ghost(low): Ghost<Floor>) -> (r: Option<Vec<Found>>)
    requires old(ar).ok(), old(ar).cells@ == order@.len(), old(ar).has_sum(tree), is_order(order@, pos), orderly(old(ar).sum(tree), pos, 0),
        class@.len() == order@.len(), forall|c: int| 0 <= c < class@.len() ==> #[trigger] class@[c] <= 32,
        forall|b: Seq<nat>| #[trigger] in_class(b, class@) ==> low(b) <= score(old(ar).sum(tree), b),
        idx is Some ==> order@.len() >= 2 && idx->0.ok(pos, order@.len()) && idx->0.c0 == order@[0] && idx->0.c1 == order@[1]
            && forall|b: Seq<nat>| #[trigger] in_class(b, class@) ==> score(old(ar).sum(tree), b) == tot(idx->0.kept@, worth(b, 0, idx->0.codes@)) && covers(idx->0.kept@, idx->0.codes@, low(b), b),
    ensures r is Some ==> ({
        let out = r->0;
        &&& forall|b: Seq<nat>| in_class(b, class@) && low(b) >= cutoff ==> #[trigger] listed(out@, 0, b)
        &&& forall|i: int| 0 <= i < out@.len() ==> ({
            let b = bv((#[trigger] out@[i]).board@);
            in_class(b, class@) && out@[i].bound >= cutoff && low(b) <= out@[i].bound <= score(old(ar).sum(tree), b)
        })
    }),
{
    let mut out: Vec<Found> = Vec::new();
    let mut choices = zeros(order.len());
    let mut mark: Vec<u32> = vec![0; match idx { None => 0, Some(ix) => ix.paths.len() }];
    let ghost ch0 = choices@;
    if !attack_tree(ar, tree, 0, order, class, cutoff, switchover, idx, &mut mark, &mut choices, &mut out, Ghost(pos), Ghost(low)) { return None; }
    proof {
        assert forall|b: Seq<nat>| in_class(b, class@) && low(b) >= cutoff implies #[trigger] listed(out@, 0, b) by { assert(floor_wants(b, low, ch0, pos, 0, class@, cutoff as nat)); }
    }
    Some(out)
}
}
