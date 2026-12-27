use crate::arena::*;
use crate::build::{on_board, Path};
use crate::fastbuild::*;
use crate::trees::*;
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------------------
// Taking paths back out of a tree. The list is sorted, like the one the tree was built from. If a
// path turns out not to be in the tree, this gives up, so nothing has to prove that it's there.

proof fn score_jump(s: Sum, b: Seq<nat>, f: nat, t: nat)
    requires f <= t <= s.kids.len(), forall|c: int| f <= c < t ==> #[trigger] s.kids[c] is None
    ensures score_upto(s, b, t) == score_upto(s, b, f)
    decreases t - f
{ if f < t { score_jump(s, b, f, (t - 1) as nat); } }
proof fn score_next(s: Sum, b: Seq<nat>, t: nat)
    requires t < s.kids.len(), s.kids[t as int] is Some
    ensures score_upto(s, b, t + 1) == score_upto(s, b, t) + cscore(s.kids[t as int]->0, t, b)
{}
proof fn score_all(s: Sum, b: Seq<nat>)
    ensures score(s, b) == s.points + score_upto(s, b, s.kids.len())
{}
proof fn letter_score(c: Choice, cell: nat, b: Seq<nat>, s: Sum)
    requires b[cell as int] < c.kids.len(), c.kids[b[cell as int] as int] == Some(s)
    ensures cscore(c, cell, b) == score(s, b)
{}
proof fn child_orderly(s: Sum, pos: Seq<nat>, d: nat, c: int)
    requires orderly(s, pos, d), 0 <= c < s.kids.len(), s.kids[c] is Some
    ensures pos[c] >= d, corderly(s.kids[c]->0, pos, pos[c])
{}
proof fn letter_orderly(k: Choice, pos: Seq<nat>, p: nat, l: int)
    requires corderly(k, pos, p), 0 <= l < k.kids.len(), k.kids[l] is Some
    ensures orderly(k.kids[l]->0, pos, p + 1)
{}
proof fn mask_fits(mask: u32, f: u64, z: u32)
    requires (mask as u64) < (1u64 << f), f <= z, z < 32
    ensures (mask as u64) < (1u64 << ((z + 1) as u64))
{ assert((mask as u64) < (1u64 << ((z + 1) as u64))) by (bit_vector) requires (mask as u64) < (1u64 << f), f <= z, z < 32; }
// Node 0 is the tree with nothing in it.
pub proof fn nothing(ar: Arena)
    requires ar.ok()
    ensures ar.has_sum(0), forall|b: Seq<nat>| #[trigger] score(ar.sum(0), b) == 0, bound(ar.sum(0)) == 0, ar.cells@ <= 16
{
    reveal(arena_ok);
    let cells = ar.cells@;
    assert(leaf_at(ar.sums@, 0, cells));
    assert(ar.sums@.contains_key(2 * 0nat));
    leaf_facts(0, cells, cells);
    assert forall|b: Seq<nat>| #[trigger] score(ar.sum(0), b) == 0 by { leaf_score(0, cells, cells, b); }
}
proof fn no_kids(s: Sum, points: nat, cells: nat)
    requires has(0, s.kids), s.points == points, s.kids.len() == cells
    ensures s == leaf(points, cells)
{
    no_bits();
    assert forall|c: int| 0 <= c < cells implies s.kids[c] == leaf(points, cells).kids[c] by { assert(!bit(0, c as nat)); assert(bit(0, c as nat) == (c < s.kids.len() && s.kids[c] is Some)); }
    assert(s.kids =~= leaf(points, cells).kids);
}

pub fn take_sum(ar: &mut Arena, scratch: &mut Vec<u32>, recs: &Vec<Rec>, a: usize, b: usize, i: usize, codes: &Vec<(u8, u8)>, t: u32, Ghost(pos): Ghost<Seq<nat>>, Ghost(d): Ghost<nat>) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(t), orderly(old(ar).sum(t), pos, d), a <= b <= recs@.len(), i <= 16, all_fit(recs@.subrange(a as int, b as int), i as nat, codes@, pos, d, old(ar).cells@)
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && final(scratch)@ == old(scratch)@ && orderly(final(ar).sum(r->0), pos, d)
        && forall|x: Seq<nat>| #[trigger] score(final(ar).sum(r->0), x) + tot(recs@.subrange(a as int, b as int), worth(x, i as nat, codes@)) == score(old(ar).sum(t), x),
    decreases 16 - i, 1nat
{
    hide(wf); hide(cwf); hide(orderly); hide(corderly); hide(bound); hide(cbound); hide(score); hide(cscore); hide(score_upto); hide(lists_to); hide(fits); hide(worth); hide(left); hide(bit);
    let ghost (ar0, s0, cells) = (*ar, scratch@, ar.cells@);
    let ghost (rs, cs, m, whole) = (recs@, codes@, i as nat, ar.sum(t));
    proof { sum_facts(ar0, t); assert(rs.subrange(a as int, a as int) =~= seq![]); }
    let y = ar.v[t as usize + 1];
    let mut points = y >> 16;
    let old_cells = y & 0xffff;
    let mut p = a;
    while p < b && byte(recs[p].key, i) == 0
        invariant a <= p <= b <= recs@.len(), rs == recs@, i <= 16, m == i, points <= whole.points, forall|x: Seq<nat>| points + #[trigger] tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == whole.points,
        decreases b - p
    {
        let here = recs[p].points;
        if here > points { return None; }
        proof {
            assert forall|x: Seq<nat>| points - here + #[trigger] tot(rs.subrange(a as int, p + 1), worth(x, m, cs)) == whole.points by {
                let q = rs.subrange(a as int, p + 1);
                assert(q.drop_last() =~= rs.subrange(a as int, p as int));
                assert(q.last() == rs[p as int]);
                assert(points + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == whole.points);
                assert(path_from(rs[p as int].key, m, cs) =~= seq![]);
                reveal(worth);
            }
        }
        points -= here;
        p += 1;
    }
    let ghost mut s = leaf(points as nat, cells);
    let ghost ws = kw(ar0.v@, t as nat, ones(old_cells));
    let from = scratch.len();
    let mut bnd = points;
    let mut mask: u32 = 0;
    let (mut j, mut rest) = (t as usize + 2, old_cells);
    let ghost mut f: nat = 0;
    proof {
        reveal(grows); reveal(lists_to);
        no_bits(); one_bit_shift(); rank_all(0); all_left(old_cells); few_ones(old_cells); half(y);
        leaf_facts(points as nat, cells, cells);
        assert(orderly(s, pos, d)) by { reveal(orderly); }
        assert forall|x: Seq<nat>| #[trigger] score(s, x) + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == whole.points + score_upto(whole, x, 0) by { reveal(score); reveal(score_upto); leaf_score(points as nat, cells, cells, x); assert(points + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == whole.points); }
        assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= seq![]);
        assert(1u64 << 0u64 == 1) by (bit_vector);
    }
    while rest != 0
        invariant a <= p <= b <= recs@.len(), rs == recs@, cs == codes@, i <= 16, m == i, ar0.ok(), ar.ok(), grows(ar0, *ar), ar.cells@ == cells, cells <= 16, ar0 == *old(ar), all_fit(rs.subrange(a as int, b as int), m, cs, pos, d, cells),
            whole == ar0.sum(t), whole.kids.len() == cells, orderly(whole, pos, d), has(old_cells, whole.kids), left(old_cells, rest, f), ws == kw(ar0.v@, t as nat, ones(old_cells)), ws.len() == ones(old_cells) <= 32, lists(ws, ar0.choices@, whole.kids, old_cells),
            j == t + 2 + rank(old_cells, f), t + 2 + ones(old_cells) <= ar0.tip <= ar0.v@.len(), f <= cells, (mask as u64) < (1u64 << (f as u64)),
            wf(s, cells), s.kids.len() == cells, s.points == points, bnd == bound(s), bnd <= LIMIT, orderly(s, pos, d),
            forall|x: Seq<nat>| #[trigger] score(s, x) + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == whole.points + score_upto(whole, x, f),
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists(scratch@.skip(from as int), ar.choices@, s.kids, mask), forall|c: int| f <= c < cells ==> #[trigger] s.kids[c] is None, has(mask, s.kids),
        decreases rest
    {
        let cell = rest.trailing_zeros();
        proof {
            let z = next_bit(old_cells, rest, f);
            here(ws, ar0.choices@, whole.kids, old_cells, f, z);
            assert(cell < cells);
            assert(ar.v@[j as int] == ar0.v@[j as int]) by { reveal(grows); }
        }
        let k = ar.v[j];
        assert(k == ws[j - t - 2]);
        let ghost (ar1, s1, before, old_kid) = (*ar, scratch@, s, ar0.choice(k));
        proof {
            assert(ar.has_choice(k) && ar.choice(k) == old_kid) by { reveal(grows); }
            child_orderly(whole, pos, d, cell as int);
        }
        let mut e = p;
        while e < b && { let u = byte(recs[e].key, i); u != 0 && u <= codes.len() && codes[u - 1].0 as u32 == cell }
            invariant p <= e <= b <= recs@.len(), rs == recs@, cs == codes@, i <= 16, m == i, cell < 16, forall|q: int| p <= q < e ==> starts(#[trigger] rs[q], m, cs, cell as nat),
            decreases b - e
        { e += 1; }
        let ghost sub = rs.subrange(p as int, e as int);
        let kid = if e == p { Some(k) } else {
            proof {
                assert(starts(rs[p as int], m, cs, cell as nat));
                assert forall|q: int| 0 <= q < sub.len() implies fits(path_from((#[trigger] sub[q]).key, m, cs), pos, d, cells) && starts(sub[q], m, cs, cell as nat) by { assert(sub[q] == rs[p + q]); assert(rs.subrange(a as int, b as int)[p + q - a] == rs[p + q]); }
                if i == 16 { assert(digit(rs[p as int].key, 16) == 0); }
            }
            let kid = take_choice(ar, scratch, recs, p, e, i, cell, codes, k, Ghost(pos), Ghost(d))?;
            proof { grows_trans(ar0, ar1, *ar); }
            kid
        };
        proof {
            // What this cell adds, before and after.
            assert forall|x: Seq<nat>| tot(sub, #[trigger] worth(x, m, cs)) + (match kid { None => 0, Some(c) => cscore(ar.choice(c), cell as nat, x) }) == cscore(old_kid, cell as nat, x) by { if e == p { assert(sub =~= seq![]); } }
            assert forall|x: Seq<nat>| #[trigger] tot(rs.subrange(a as int, e as int), worth(x, m, cs)) == tot(rs.subrange(a as int, p as int), worth(x, m, cs)) + tot(sub, worth(x, m, cs)) by { tot_split(rs, a as int, p as int, e as int, worth(x, m, cs)); }
            assert forall|x: Seq<nat>| #[trigger] score_upto(whole, x, (cell + 1) as nat) == score_upto(whole, x, f) + cscore(old_kid, cell as nat, x) by { score_jump(whole, x, f, cell as nat); score_next(whole, x, cell as nat); }
            lists_grow(s1.skip(from as int), ar1.choices@, ar.choices@, s.kids, mask, 32);
        }
        let ghost m0 = mask;
        match kid {
            None => {
                proof {
                    mask_fits(mask, f as u64, cell);
                }
            }
            Some(c) => {
                proof { choice_facts(*ar, c); with_kid_facts(before, cell as int, ar.choice(c), cells, pos, d); }
                let cb = ar.v[c as usize];
                if cb > LIMIT - bnd { return None; }
                bnd += cb;
                scratch.push(c);
                proof { bit_on(mask, f as u32, cell); }
                mask = mask | (1u32 << cell);
                proof {
                    scratch_push(s0, s1, c, from as int);
                    assert forall|z: nat| z >= cell implies !#[trigger] bit(m0, z) by { assert(bit(m0, z) == (z < s.kids.len() && s.kids[z as int] is Some)); }
                    lists_add(s1.skip(from as int), ar.choices@, s.kids, m0, mask, cell as nat, c);
                    s = with_kid(s, cell as int, ar.choice(c));
                }
            }
        }
        proof {
            assert forall|x: Seq<nat>| #[trigger] score(s, x) + tot(rs.subrange(a as int, e as int), worth(x, m, cs)) == whole.points + score_upto(whole, x, (cell + 1) as nat) by {
                assert(score(before, x) + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == whole.points + score_upto(whole, x, f));
                assert(tot(sub, worth(x, m, cs)) + (match kid { None => 0, Some(c) => cscore(ar.choice(c), cell as nat, x) }) == cscore(old_kid, cell as nat, x));
            }
            f = cell as nat + 1;
        }
        p = e;
        j += 1;
        rest = rest & (rest - 1);
    }
    if p < b { return None; }
    proof {
        nothing_left(old_cells, whole.kids, f);
        assert forall|x: Seq<nat>| #[trigger] score(s, x) + tot(rs.subrange(a as int, b as int), worth(x, m, cs)) == score(whole, x) by { score_jump(whole, x, f, cells); score_all(whole, x); }
    }
    if mask == 0 && points <= LEAVES {
        proof {
            no_kids(s, points as nat, cells);
            assert(leaf_at(ar.sums@, points as nat, cells)) by { reveal(arena_ok); }
            assert(scratch@.skip(from as int).len() == 0) by { reveal(lists_to); }
            assert(scratch@ =~= s0);
        }
        return Some(points * 2);
    }
    let ghost ar2 = *ar;
    let r = add_sum(ar, scratch, from, points, mask, bnd, Ghost(s))?;
    proof { grows_trans(ar0, ar2, *ar); }
    Some(r)
}
// None inside of the Option means that there's nothing left.
fn take_choice(ar: &mut Arena, scratch: &mut Vec<u32>, recs: &Vec<Rec>, a: usize, b: usize, i: usize, cell: u32, codes: &Vec<(u8, u8)>, t: u32, Ghost(pos): Ghost<Seq<nat>>, Ghost(d): Ghost<nat>) -> (r: Option<Option<u32>>)
    requires old(ar).ok(), old(ar).has_choice(t), corderly(old(ar).choice(t), pos, pos[cell as int]), a <= b <= recs@.len(), i < 16, cell < 16, all_fit(recs@.subrange(a as int, b as int), i as nat, codes@, pos, d, old(ar).cells@),
        forall|q: int| 0 <= q < b - a ==> starts(#[trigger] recs@.subrange(a as int, b as int)[q], i as nat, codes@, cell as nat),
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(scratch)@ == old(scratch)@ && (r->0 is Some ==> final(ar).has_choice(r->0->0) && corderly(final(ar).choice(r->0->0), pos, pos[cell as int]))
        && forall|x: Seq<nat>| tot(recs@.subrange(a as int, b as int), #[trigger] worth(x, i as nat, codes@)) + (match r->0 { None => 0, Some(c) => cscore(final(ar).choice(c), cell as nat, x) }) == cscore(old(ar).choice(t), cell as nat, x),
    decreases 16 - i, 0nat
{
    hide(wf); hide(cwf); hide(orderly); hide(corderly); hide(bound); hide(cbound); hide(score); hide(lists_to); hide(fits); hide(worth); hide(left); hide(bit);
    let ghost (ar0, s0, cells) = (*ar, scratch@, ar.cells@);
    let ghost (rs, cs, m, list, whole, pc) = (recs@, codes@, i as nat, recs@.subrange(a as int, b as int), ar.choice(t), pos[cell as int]);
    proof { choice_facts(ar0, t); assert(rs.subrange(a as int, a as int) =~= seq![]); }
    let old_letters = ar.v[t as usize + 1];
    let ghost ws = kw(ar0.v@, t as nat, ones(old_letters));
    let ghost mut s = no_letters();
    let from = scratch.len();
    let mut p = a;
    let mut bnd: u32 = 0;
    let mut mask: u32 = 0;
    let (mut j, mut rest) = (t as usize + 2, old_letters);
    let ghost mut f: nat = 0;
    proof {
        reveal(grows); reveal(lists_to);
        no_bits(); one_bit_shift(); rank_all(0); all_left(old_letters); few_ones(old_letters);
        no_letters_facts(cells, pos, pc);
        assert(s0.take(from as int) =~= s0); assert(s0.skip(from as int) =~= seq![]);
        assert(1u64 << 0u64 == 1) by (bit_vector);
    }
    while rest != 0
        invariant a <= p <= b <= recs@.len(), rs == recs@, cs == codes@, i < 16, m == i, ar0.ok(), ar.ok(), grows(ar0, *ar), ar.cells@ == cells, ar0 == *old(ar), list == rs.subrange(a as int, b as int), all_fit(list, m, cs, pos, d, cells), pc == pos[cell as int],
            forall|q: int| 0 <= q < b - a ==> starts(#[trigger] list[q], m, cs, cell as nat),
            whole == ar0.choice(t), whole.kids.len() == 32, corderly(whole, pos, pc), has(old_letters, whole.kids), left(old_letters, rest, f), ws == kw(ar0.v@, t as nat, ones(old_letters)), ws.len() == ones(old_letters) <= 32, lists(ws, ar0.sums@, whole.kids, old_letters),
            j == t + 2 + rank(old_letters, f), t + 2 + ones(old_letters) <= ar0.tip <= ar0.v@.len(), f <= 32, (mask as u64) < (1u64 << (f as u64)),
            cwf(s, cells), s.kids.len() == 32, bnd == cbound(s), bnd <= LIMIT, corderly(s, pos, pc),
            forall|x: Seq<nat>| #[trigger] cscore(s, cell as nat, x) + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == (if x[cell as int] < f { cscore(whole, cell as nat, x) } else { 0 }),
            from <= scratch@.len(), scratch@.take(from as int) == s0, lists(scratch@.skip(from as int), ar.sums@, s.kids, mask), forall|c: int| f <= c < 32 ==> #[trigger] s.kids[c] is None, has(mask, s.kids),
        decreases rest
    {
        let l = rest.trailing_zeros();
        proof {
            let z = next_bit(old_letters, rest, f);
            here(ws, ar0.sums@, whole.kids, old_letters, f, z);
            assert(ar.v@[j as int] == ar0.v@[j as int]) by { reveal(grows); }
        }
        let k = ar.v[j];
        assert(k == ws[j - t - 2]);
        let ghost (ar1, s1, before, old_kid) = (*ar, scratch@, s, ar0.sum(k));
        proof {
            assert(ar.has_sum(k) && ar.sum(k) == old_kid) by { reveal(grows); }
            assert(whole.kids[l as int] == Some(old_kid));
            letter_orderly(whole, pos, pc, l as int);
        }
        let mut e = p;
        if p < b {
            let u = byte(recs[p].key, i);
            proof { assert(list[p - a] == rs[p as int]); }
            if codes[u - 1].1 as u32 == l {
                e = p + 1;
                while e < b && byte(recs[e].key, i) == u
                    invariant p < e <= b <= recs@.len(), rs == recs@, i < 16, m == i, 0 < u, forall|q: int| p <= q < e ==> digit((#[trigger] rs[q]).key, m as int) == u,
                    decreases b - e
                { e += 1; }
                assert(forall|q: int| p <= q < e ==> digit((#[trigger] rs[q]).key, m as int) == u && pair(cs, u as nat).1 == l);
            }
        }
        let ghost sub = rs.subrange(p as int, e as int);
        proof {
            assert forall|q: int| 0 <= q < sub.len() implies fits(path_from((#[trigger] sub[q]).key, m + 1, cs), pos, pc + 1, cells)
                && forall|x: Seq<nat>| #[trigger] worth(x, m, cs)(sub[q]) == (if x[cell as int] == l { worth(x, m + 1, cs)(sub[q]) } else { 0 }) by { assert(sub[q] == rs[p + q]); assert(sub[q] == list[p + q - a]); step_down(sub[q], m, cs, pos, d, cells); }
        }
        let kid = if e == p { k } else {
            let kid = take_sum(ar, scratch, recs, p, e, i + 1, codes, k, Ghost(pos), Ghost((pc + 1) as nat))?;
            proof { grows_trans(ar0, ar1, *ar); }
            kid
        };
        let ghost kk = ar.sum(kid);
        proof {
            sum_facts(*ar, kid);
            assert forall|x: Seq<nat>| #[trigger] tot(sub, worth(x, m, cs)) == (if x[cell as int] == l { tot(sub, worth(x, m + 1, cs)) } else { 0 }) by {
                if x[cell as int] == l { tot_same(sub, worth(x, m, cs), worth(x, m + 1, cs)); } else { tot_zero(sub, worth(x, m, cs)); }
            }
            assert forall|x: Seq<nat>| #[trigger] score(kk, x) + tot(sub, worth(x, m + 1, cs)) == score(old_kid, x) by { if e == p { assert(sub =~= seq![]); } }
            assert forall|x: Seq<nat>| #[trigger] tot(rs.subrange(a as int, e as int), worth(x, m, cs)) == tot(rs.subrange(a as int, p as int), worth(x, m, cs)) + tot(sub, worth(x, m, cs)) by { tot_split(rs, a as int, p as int, e as int, worth(x, m, cs)); }
            lists_grow(s1.skip(from as int), ar1.sums@, ar.sums@, s.kids, mask, 32);
        }
        let ghost m0 = mask;
        // Leave it out if there's nothing left.
        if e > p && kid == 0 {
            proof {
                nothing(*ar);
                mask_fits(mask, f as u64, l);
            }
        } else {
            proof { with_letter_facts(before, l as int, kk, cells, pos, pc); }
            let kb = ar.v[kid as usize];
            if kb > bnd { bnd = kb; }
            scratch.push(kid);
            proof { bit_on(mask, f as u32, l); }
            mask = mask | (1u32 << l);
            proof {
                scratch_push(s0, s1, kid, from as int);
                assert forall|z: nat| z >= l implies !#[trigger] bit(m0, z) by { assert(bit(m0, z) == (z < s.kids.len() && s.kids[z as int] is Some)); }
                lists_add(s1.skip(from as int), ar.sums@, s.kids, m0, mask, l as nat, kid);
                s = with_letter(s, l as int, kk);
            }
        }
        proof {
            assert forall|x: Seq<nat>| #[trigger] cscore(s, cell as nat, x) + tot(rs.subrange(a as int, e as int), worth(x, m, cs)) == (if x[cell as int] < l + 1 { cscore(whole, cell as nat, x) } else { 0 }) by {
                assert(cscore(before, cell as nat, x) + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == (if x[cell as int] < f { cscore(whole, cell as nat, x) } else { 0 }));
                assert(score(kk, x) + tot(sub, worth(x, m + 1, cs)) == score(old_kid, x));
                assert(tot(sub, worth(x, m, cs)) == (if x[cell as int] == l { tot(sub, worth(x, m + 1, cs)) } else { 0 }));
                let xl = x[cell as int];
                if f <= xl < l { assert(whole.kids[xl as int] is None); assert(before.kids[xl as int] is None); assert(cscore(s, cell as nat, x) == 0); }
                if xl == l {
                    assert(before.kids[xl as int] is None);
                    letter_score(whole, cell as nat, x, old_kid);
                    assert(cscore(whole, cell as nat, x) == score(old_kid, x));
                    assert(cscore(before, cell as nat, x) == 0);
                    assert(cscore(s, cell as nat, x) == score(kk, x));
                }
                if xl > l { assert(cscore(before, cell as nat, x) == 0); assert(cscore(s, cell as nat, x) == 0); }
            }
            f = l as nat + 1;
        }
        p = e;
        j += 1;
        rest = rest & (rest - 1);
    }
    if p < b { return None; }
    proof {
        nothing_left(old_letters, whole.kids, f);
        assert forall|x: Seq<nat>| tot(list, #[trigger] worth(x, m, cs)) + cscore(s, cell as nat, x) == cscore(whole, cell as nat, x) by {
            assert(cscore(s, cell as nat, x) + tot(rs.subrange(a as int, p as int), worth(x, m, cs)) == (if x[cell as int] < f { cscore(whole, cell as nat, x) } else { 0 }));
            if f <= x[cell as int] < 32 { assert(whole.kids[x[cell as int] as int] is None); }
        }
    }
    if mask == 0 {
        proof {
            assert(scratch@.skip(from as int).len() == 0) by { reveal(lists_to); }
            assert(scratch@ =~= s0);
            no_bits();
            assert forall|x: Seq<nat>| #[trigger] cscore(s, cell as nat, x) == 0 by { let l = x[cell as int]; if l < 32 { assert(bit(0, l) == (l < s.kids.len() && s.kids[l as int] is Some)); } }
        }
        return Some(None);
    }
    let ghost ar2 = *ar;
    let r = add_choice(ar, scratch, from, mask, bnd, Ghost(s))?;
    proof { grows_trans(ar0, ar2, *ar); }
    Some(Some(r))
}

// ---------------------------------------------------------------------------
// Which paths to take out. Once the first two cells in the split order have letters, one path for
// a word can make another one pointless: if every board with path B also has path A, for the same
// word, then B can go. The index lists these pairs ahead of time. The rest of a path, without
// the first two cells, is its core. A's core has to be B's with nothing, one pair or two pairs
// cut out of it.

// The key without byte k. The bytes after it move up.
pub open spec fn cut(key: u128, k: int) -> u128 { let m = u128::MAX >> ((8 * k) as u128); (key & !m) | ((key << 8u128) & m) }
#[inline(always)]
fn cut_out(key: u128, k: usize) -> (r: u128)
    requires k < 16
    ensures r == cut(key, k as int)
{ let m = u128::MAX >> ((8 * k) as u128); (key & !m) | ((key << 8u128) & m) }
proof fn cut_before(key: u128, a: u128, t: u128)
    requires a <= 120, t <= 120, a % 8 == 0, t % 8 == 0, t + a >= 128
    ensures (((key & !(u128::MAX >> a)) | ((key << 8u128) & (u128::MAX >> a))) >> t) & 0xff == (key >> t) & 0xff
{
    let m = u128::MAX >> a;
    assert((((key & !m) | ((key << 8u128) & m)) >> t) & 0xff == (key >> t) & 0xff) by (bit_vector)
        requires a <= 120, t <= 120, a % 8 == 0, t % 8 == 0, a >= 128 - t, m == 0xffffffffffffffffffffffffffffffffu128 >> a;
}
proof fn cut_after(key: u128, a: u128, t: u128)
    requires a <= 120, t <= 120, a % 8 == 0, t % 8 == 0, t + a <= 120
    ensures (((key & !(u128::MAX >> a)) | ((key << 8u128) & (u128::MAX >> a))) >> t) & 0xff == (if t == 0 { 0 } else { (key >> ((t - 8) as u128)) & 0xff })
{
    let m = u128::MAX >> a;
    if t == 0 {
        assert((((key & !m) | ((key << 8u128) & m)) >> 0u128) & 0xff == 0) by (bit_vector) requires a <= 120, a % 8 == 0, m == 0xffffffffffffffffffffffffffffffffu128 >> a;
    } else {
        let u = (t - 8) as u128;
        assert((((key & !m) | ((key << 8u128) & m)) >> t) & 0xff == (key >> u) & 0xff) by (bit_vector)
            requires a <= 120, t <= 120, 8 <= t, u == t - 8, a % 8 == 0, t % 8 == 0, a <= 120 - t, m == 0xffffffffffffffffffffffffffffffffu128 >> a;
    }
}
proof fn cut_digits(key: u128, k: int)
    requires 0 <= k < 16
    ensures forall|j: int| 0 <= j < 16 ==> #[trigger] digit(cut(key, k), j) == (if j < k { digit(key, j) } else { digit(key, j + 1) })
{
    assert forall|j: int| 0 <= j < 16 implies #[trigger] digit(cut(key, k), j) == (if j < k { digit(key, j) } else { digit(key, j + 1) }) by {
        let (a, t) = ((8 * k) as u128, (120 - 8 * j) as u128);
        if j < k { cut_before(key, a, t); } else { cut_after(key, a, t); }
    }
}
proof fn path_up(key: u128, k: int, i: nat, codes: Codes)
    requires 0 <= k < 16, k <= i
    ensures path_from(cut(key, k), i, codes) == path_from(key, i + 1, codes)
    decreases 16 - i
{ if i < 16 { cut_digits(key, k); assert(digit(cut(key, k), i as int) == digit(key, i as int + 1)); path_up(key, k, i + 1, codes); } }
pub proof fn on_cons(x: (nat, nat), q: Path, b: Seq<nat>)
    ensures on_board(seq![x] + q, b) == (b[x.0 as int] == x.1 && on_board(q, b))
{
    let p = seq![x] + q;
    if on_board(p, b) { assert(b[p[0].0 as int] == p[0].1); assert forall|j: int| 0 <= j < q.len() implies b[(#[trigger] q[j]).0 as int] == q[j].1 by { assert(p[j + 1] == q[j]); } }
    if b[x.0 as int] == x.1 && on_board(q, b) { assert forall|j: int| 0 <= j < p.len() implies b[(#[trigger] p[j]).0 as int] == p[j].1 by { if j > 0 { assert(p[j] == q[j - 1]); } } }
}
// Cutting out a pair makes a path one shorter, and it's still on every board that it was on.
proof fn cut_path(key: u128, k: int, i: nat, codes: Codes)
    requires i <= k < 16, forall|j: int| 0 <= j <= k ==> #[trigger] digit(key, j) != 0
    ensures path_from(cut(key, k), i, codes).len() + 1 == path_from(key, i, codes).len(), forall|b: Seq<nat>| on_board(path_from(key, i, codes), b) ==> #[trigger] on_board(path_from(cut(key, k), i, codes), b)
    decreases k - i
{
    let x = pair(codes, digit(key, i as int));
    assert(digit(key, i as int) != 0);
    if i == k {
        path_up(key, k, i, codes);
        assert forall|b: Seq<nat>| on_board(path_from(key, i, codes), b) implies #[trigger] on_board(path_from(cut(key, k), i, codes), b) by { on_cons(x, path_from(key, i + 1, codes), b); }
    } else {
        cut_path(key, k, i + 1, codes);
        cut_digits(key, k);
        assert(digit(cut(key, k), i as int) == digit(key, i as int));
        assert forall|b: Seq<nat>| on_board(path_from(key, i, codes), b) implies #[trigger] on_board(path_from(cut(key, k), i, codes), b) by {
            on_cons(x, path_from(key, i + 1, codes), b);
            on_cons(x, path_from(cut(key, k), i + 1, codes), b);
        }
    }
}

// The list that the tree was built from, and the first two cells in the split order.
pub ghost struct Paths { pub kept: Seq<Rec>, pub codes: Codes, pub c0: nat, pub c1: nat }
// The code for cell c, if the path starts there, or else 0.
pub open spec fn first_at(key: u128, codes: Codes, c: nat) -> nat { let d = digit(key, 0); if d != 0 && pair(codes, d).0 == c { d } else { 0 } }
pub open spec fn past(key: u128, codes: Codes, c: nat) -> u128 { if first_at(key, codes, c) != 0 { cut(key, 0) } else { key } }
pub open spec fn has_code(b: Seq<nat>, codes: Codes, d: nat) -> bool { d == 0 || b[pair(codes, d).0 as int] == pair(codes, d).1 }
impl Paths {
    pub open spec fn on(self, key: u128, b: Seq<nat>) -> bool { on_board(path_from(key, 0, self.codes), b) }
    pub open spec fn has(self, b: Seq<nat>, d: nat) -> bool { has_code(b, self.codes, d) }
    pub open spec fn g0(self, i: int) -> nat { first_at(self.kept[i].key, self.codes, self.c0) }
    pub open spec fn g1(self, i: int) -> nat { first_at(past(self.kept[i].key, self.codes, self.c0), self.codes, self.c1) }
    pub open spec fn core(self, i: int) -> u128 { past(past(self.kept[i].key, self.codes, self.c0), self.codes, self.c1) }
    pub open spec fn size(self, i: int) -> nat { path_from(self.core(i), 0, self.codes).len() }
    // Path j makes path i pointless on boards that have the pairs with codes g0 and g1. j is
    // shorter or earlier than i, so this can't go around in circles.
    pub open spec fn beats(self, j: int, i: int, g0: nat, g1: nat) -> bool {
        0 <= j < self.kept.len() && self.kept[j].id == self.kept[i].id && (self.size(j) < self.size(i) || (self.size(j) == self.size(i) && j < i))
            && forall|b: Seq<nat>| self.has(b, g0) && self.has(b, g1) && #[trigger] self.on(self.kept[i].key, b) ==> self.on(self.kept[j].key, b)
    }
    pub open spec fn beaten(self, i: int, g0: nat, g1: nat) -> bool { exists|j: int| #[trigger] self.beats(j, i, g0, g1) }
    // x is path i's core.
    pub open spec fn core_rec(self, x: Rec, i: int) -> bool { 0 <= i < self.kept.len() && x.key == self.core(i) }
    pub open spec fn mate(self, x: Rec, id: nat) -> bool { self.core_rec(x, x.id as int) && self.kept[x.id as int].id == id && x.points == self.g0(x.id as int) * 256 + self.g1(x.id as int) }
    pub open spec fn mates(self, g: Seq<Rec>, id: nat) -> bool { forall|x: int| 0 <= x < g.len() ==> self.mate(#[trigger] g[x], id) }
    pub open spec fn path_ok(self, x: Rec, i: int, pos: Seq<nat>, cells: nat) -> bool {
        self.core_rec(x, i) && x.id == self.g0(i) * 256 + self.g1(i) && x.points == self.kept[i].points && fits(path_from(x.key, 0, self.codes), pos, 2, cells)
    }
    pub open spec fn paths_ok(self, paths: Seq<Rec>, src: Seq<int>, pos: Seq<nat>, cells: nat) -> bool { paths.len() == src.len() && forall|p: int| 0 <= p < paths.len() ==> self.path_ok(#[trigger] paths[p], src[p], pos, cells) }
    pub open spec fn entry_ok(self, e: Entry, src: Seq<int>) -> bool { e.p < src.len() && self.beaten(src[e.p as int], e.g0 as nat, e.g1 as nat) }
    pub open spec fn entries_ok(self, es: Seq<Vec<Entry>>, src: Seq<int>) -> bool { forall|k: int, m: int| 0 <= k < es.len() && 0 <= m < es[k]@.len() ==> self.entry_ok(#[trigger] es[k]@[m], src) }
}
pub open spec fn all_different(src: Seq<int>) -> bool { forall|p: int, q: int| 0 <= p < src.len() && 0 <= q < src.len() && p != q ==> #[trigger] src[p] != #[trigger] src[q] }

// Path p can go on boards that have g0 and g1, which are codes, or 0 for no condition.
#[derive(Clone, Copy)]
pub struct Entry { pub p: u32, pub g0: u8, pub g1: u8 }
// Each of `paths` has a path's core and its points, and its codes for the first two cells as
// g0 * 256 + g1. The entries are grouped by their conditions, 33 * (letter of g0) + letter of g1.
pub struct Index { pub paths: Vec<Rec>, pub entries: Vec<Vec<Entry>>, pub codes: Vec<(u8, u8)>, pub c0: usize, pub c1: usize, pub base0: usize, pub base1: usize, pub kept: Ghost<Seq<Rec>>, pub src: Ghost<Seq<int>> }
impl Index {
    pub open spec fn all(self) -> Paths { Paths { kept: self.kept@, codes: self.codes@, c0: self.c0 as nat, c1: self.c1 as nat } }
    pub open spec fn ok(self, pos: Seq<nat>, cells: nat) -> bool { self.all().paths_ok(self.paths@, self.src@, pos, cells) && all_different(self.src@) && self.all().entries_ok(self.entries@, self.src@) }
}

proof fn first_facts(key: u128, codes: Codes, c: nat)
    ensures forall|b: Seq<nat>| #[trigger] on_board(path_from(key, 0, codes), b) == (has_code(b, codes, first_at(key, codes, c)) && on_board(path_from(past(key, codes, c), 0, codes), b)), first_at(key, codes, c) < 256
{
    let s = 120u128;
    assert((key >> 120u128) & 0xff < 256) by (bit_vector);
    if first_at(key, codes, c) != 0 {
        path_up(key, 0, 0, codes);
        assert forall|b: Seq<nat>| #[trigger] on_board(path_from(key, 0, codes), b) == (has_code(b, codes, first_at(key, codes, c)) && on_board(path_from(past(key, codes, c), 0, codes), b)) by { on_cons(pair(codes, digit(key, 0)), path_from(key, 1, codes), b); }
    }
}
proof fn past_fits(key: u128, codes: Codes, c: nat, pos: Seq<nat>, d: nat, cells: nat)
    requires fits(path_from(key, 0, codes), pos, d, cells), pos[c as int] == d, c < cells, forall|x: int| 0 <= x < cells && x != c ==> #[trigger] pos[x] != d
    ensures fits(path_from(past(key, codes, c), 0, codes), pos, d + 1, cells)
{
    let p = path_from(key, 0, codes);
    if first_at(key, codes, c) != 0 {
        path_up(key, 0, 0, codes);
        step_down(Rec { key, id: 0, points: 0 }, 0, codes, pos, d, cells);
    } else {
        assert forall|j: int| 0 <= j < p.len() implies pos[(#[trigger] p[j]).0 as int] >= d + 1 by {
            assert(digit(key, 0) != 0);
            assert(p == seq![pair(codes, digit(key, 0))] + path_from(key, 1, codes));
            assert(p[0] == pair(codes, digit(key, 0)));
            assert(p[0].0 < cells);
            assert(pos[p[0].0 as int] != d);
            if j > 0 { assert(pos[p[0].0 as int] < pos[p[j].0 as int]); }
        }
    }
}
proof fn core_facts(ps: Paths, i: int)
    ensures forall|b: Seq<nat>| #[trigger] ps.on(ps.kept[i].key, b) == (ps.has(b, ps.g0(i)) && ps.has(b, ps.g1(i)) && ps.on(ps.core(i), b)), ps.g0(i) < 256, ps.g1(i) < 256
{
    let k = ps.kept[i].key;
    first_facts(k, ps.codes, ps.c0);
    first_facts(past(k, ps.codes, ps.c0), ps.codes, ps.c1);
    assert forall|b: Seq<nat>| #[trigger] ps.on(ps.kept[i].key, b) == (ps.has(b, ps.g0(i)) && ps.has(b, ps.g1(i)) && ps.on(ps.core(i), b)) by {
        assert(on_board(path_from(k, 0, ps.codes), b) == (has_code(b, ps.codes, ps.g0(i)) && on_board(path_from(past(k, ps.codes, ps.c0), 0, ps.codes), b)));
    }
}
#[inline(always)]
fn split_first(key: u128, codes: &Vec<(u8, u8)>, c: usize) -> (r: Option<(u32, u128)>)
    ensures r is Some ==> (r->0).0 == first_at(key, codes@, c as nat) && (r->0).0 < 256 && (r->0).1 == past(key, codes@, c as nat)
{
    let d = byte(key, 0);
    if d == 0 { return Some((0, key)); }
    if d > codes.len() { return None; }
    if codes[d - 1].0 as usize == c { Some((d as u32, cut_out(key, 0))) } else { Some((0, key)) }
}

// Everything in a sorted list was in it before.
proof fn from_before(a: Seq<Rec>, b: Seq<Rec>, i: int) -> (j: int)
    requires same_totals(a, b), 0 <= i < a.len()
    ensures 0 <= j < b.len(), b[j] == a[i]
{
    let g = |r: Rec| if r == a[i] { 1nat } else { 0 };
    tot_has(a, i, g);
    assert(tot(a, g) == tot(b, g));
    tot_finds(b, g)
}
#[inline(always)]
fn fits_guard(a: u32, b: u32) -> (r: bool) ensures r == (a == 0 || b == 0 || a == b) { a == 0 || b == 0 || a == b }
fn has_pair(v: &Vec<(u8, u8)>, x: (u8, u8)) -> bool {
    let mut i = 0;
    while i < v.len() decreases v@.len() - i { if v[i].0 == x.0 && v[i].1 == x.1 { return true; } i += 1; }
    false
}
// Look for paths whose core is `key`, and list when they beat path i.
fn find_mates(group: &Vec<Rec>, key: u128, i: usize, b0: u32, b1: u32, equal: bool, found: &mut Vec<(u8, u8)>, Ghost(ps): Ghost<Paths>)
    requires i < ps.kept.len(), ps.mates(group@, ps.kept[i as int].id as nat), b0 == ps.g0(i as int), b1 == ps.g1(i as int),
        equal ==> key == ps.core(i as int), !equal ==> path_from(key, 0, ps.codes).len() < ps.size(i as int), forall|b: Seq<nat>| #[trigger] ps.on(ps.core(i as int), b) ==> ps.on(key, b),
        forall|m: int| 0 <= m < old(found)@.len() ==> ps.beaten(i as int, (#[trigger] old(found)@[m]).0 as nat, old(found)@[m].1 as nat),
    ensures forall|m: int| 0 <= m < final(found)@.len() ==> ps.beaten(i as int, (#[trigger] final(found)@[m]).0 as nat, final(found)@[m].1 as nat),
{
    let n = group.len();
    let mut lo = 0;
    let mut hi = n;
    while lo < hi
        invariant lo <= hi <= n, n == group@.len(),
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2;
        if group[mid].key < key { lo = mid + 1; } else { hi = mid; }
    }
    while lo < n && group[lo].key == key
        invariant lo <= n, n == group@.len(), i < ps.kept.len(), ps.mates(group@, ps.kept[i as int].id as nat), b0 == ps.g0(i as int), b1 == ps.g1(i as int),
            equal ==> key == ps.core(i as int), !equal ==> path_from(key, 0, ps.codes).len() < ps.size(i as int), forall|b: Seq<nat>| #[trigger] ps.on(ps.core(i as int), b) ==> ps.on(key, b),
            forall|m: int| 0 <= m < found@.len() ==> ps.beaten(i as int, (#[trigger] found@[m]).0 as nat, found@[m].1 as nat),
        decreases n - lo
    {
        let a = group[lo];
        proof { assert(ps.mate(group@[lo as int], ps.kept[i as int].id as nat)); core_facts(ps, a.id as int); core_facts(ps, i as int); }
        if !equal || (a.id as usize) < i {
            let (a0, a1) = (a.points / 256, a.points % 256);
            if fits_guard(a0, b0) && fits_guard(a1, b1) {
                let g = (if b0 != 0 { 0u8 } else { a0 as u8 }, if b1 != 0 { 0u8 } else { a1 as u8 });
                proof {
                    let (x, y) = (a.id as int, i as int);
                    assert forall|b: Seq<nat>| ps.has(b, g.0 as nat) && ps.has(b, g.1 as nat) && #[trigger] ps.on(ps.kept[y].key, b) implies ps.on(ps.kept[x].key, b) by { assert(ps.on(ps.core(y), b)); assert(ps.on(key, b)); }
                    assert(ps.beats(x, y, g.0 as nat, g.1 as nat));
                }
                if !has_pair(found, g) { found.push(g); }
            }
        }
        lo += 1;
    }
}
fn path_size(key: u128, Ghost(codes): Ghost<Codes>) -> (n: usize)
    ensures n <= 16, forall|j: int| 0 <= j < n ==> #[trigger] digit(key, j) != 0
{
    let mut n = 0;
    while n < 16 && byte(key, n) != 0
        invariant n <= 16, forall|j: int| 0 <= j < n ==> #[trigger] digit(key, j) != 0,
        decreases 16 - n
    { n += 1; }
    n
}
// List when path i can go.
fn find_better(group: &Vec<Rec>, core: u128, i: usize, b0: u32, b1: u32, found: &mut Vec<(u8, u8)>, Ghost(ps): Ghost<Paths>)
    requires i < ps.kept.len(), ps.mates(group@, ps.kept[i as int].id as nat), core == ps.core(i as int), b0 == ps.g0(i as int), b1 == ps.g1(i as int),
    ensures forall|m: int| 0 <= m < final(found)@.len() ==> ps.beaten(i as int, (#[trigger] final(found)@[m]).0 as nat, final(found)@[m].1 as nat),
{
    found.clear();
    if b0 != 0 || b1 != 0 { find_mates(group, core, i, b0, b1, true, found, Ghost(ps)); }
    if b0 != 0 && b1 != 0 { return; }
    let n = path_size(core, Ghost(ps.codes));
    let mut k = 0;
    while k < n
        invariant k <= n <= 16, forall|j: int| 0 <= j < n ==> #[trigger] digit(core, j) != 0,
            i < ps.kept.len(), ps.mates(group@, ps.kept[i as int].id as nat), core == ps.core(i as int), b0 == ps.g0(i as int), b1 == ps.g1(i as int),
            forall|m: int| 0 <= m < found@.len() ==> ps.beaten(i as int, (#[trigger] found@[m]).0 as nat, found@[m].1 as nat),
        decreases n - k
    {
        let one = cut_out(core, k);
        proof { cut_path(core, k as int, 0, ps.codes); cut_digits(core, k as int); }
        find_mates(group, one, i, b0, b1, false, found, Ghost(ps));
        if b0 == 0 && b1 == 0 {
            let mut m = 0;
            while m < k
                invariant m <= k < n <= 16, one == cut(core, k as int), forall|j: int| 0 <= j < k ==> #[trigger] digit(one, j) != 0,
                    path_from(one, 0, ps.codes).len() + 1 == ps.size(i as int), forall|b: Seq<nat>| ps.on(core, b) ==> #[trigger] ps.on(one, b),
                    i < ps.kept.len(), ps.mates(group@, ps.kept[i as int].id as nat), core == ps.core(i as int), b0 == ps.g0(i as int), b1 == ps.g1(i as int),
                    forall|m: int| 0 <= m < found@.len() ==> ps.beaten(i as int, (#[trigger] found@[m]).0 as nat, found@[m].1 as nat),
                decreases k - m
            {
                let two = cut_out(one, m);
                proof {
                    cut_path(one, m as int, 0, ps.codes);
                    assert forall|b: Seq<nat>| #[trigger] ps.on(ps.core(i as int), b) implies ps.on(two, b) by { assert(ps.on(one, b)); assert(on_board(path_from(two, 0, ps.codes), b)); }
                }
                find_mates(group, two, i, b0, b1, false, found, Ghost(ps));
                m += 1;
            }
        }
        k += 1;
    }
}
// Where to file a condition: 0 for none, or else 1 + the letter.
fn slot(g: u8, base: usize) -> usize { if g == 0 || (g as usize) <= base { 0 } else { g as usize - base } }

// Paths in order of word. This isn't proved to list each path once, or even to have the right
// words. build_index checks both.
fn by_word(kept: &Vec<Rec>, words: usize) -> (r: Option<(Vec<u32>, Vec<u32>)>)
{
    let n = kept.len();
    if n > 0x7fff_ffff || words > 0x7fff_ffff { return None; }
    let mut start: Vec<u32> = vec![0; words + 1];
    let mut i = 0;
    while i < n
        invariant i <= n == kept@.len(), start@.len() == words + 1, words <= 0x7fff_ffff,
        decreases n - i
    {
        let id = kept[i].id as usize;
        if id >= words { return None; }
        start.set(id + 1, start[id + 1].wrapping_add(1));
        i += 1;
    }
    let mut w = 0;
    while w < words
        invariant w <= words, start@.len() == words + 1, words <= 0x7fff_ffff,
        decreases words - w
    { start.set(w + 1, start[w + 1].wrapping_add(start[w])); w += 1; }
    let mut list: Vec<u32> = vec![0; n];
    // Filling each word's part from the end leaves start[w + 1] at its beginning.
    i = n;
    while i > 0
        invariant i <= n == kept@.len(), n <= 0x7fff_ffff, start@.len() == words + 1, words <= 0x7fff_ffff, list@.len() == n,
        decreases i
    {
        i -= 1;
        let id = kept[i].id as usize;
        if id >= words { return None; }
        let at = start[id + 1].wrapping_sub(1);
        if at as usize >= n { return None; }
        start.set(id + 1, at);
        list.set(at as usize, i as u32);
    }
    Some((start, list))
}
pub open spec fn src_before(src: Seq<int>, kept: Seq<Rec>, w: nat, i: int) -> bool { forall|p: int| 0 <= p < src.len() ==> 0 <= #[trigger] src[p] < kept.len() && (kept[src[p]].id < w || (kept[src[p]].id == w && src[p] < i)) }

pub fn build_index(kept: &Vec<Rec>, codes: &Vec<(u8, u8)>, words: usize, c0: usize, c1: usize, base0: usize, base1: usize, Ghost(pos): Ghost<Seq<nat>>, Ghost(cells): Ghost<nat>) -> (r: Option<Index>)
    requires forall|i: int| 0 <= i < kept@.len() ==> fits(path_from((#[trigger] kept@[i]).key, 0, codes@), pos, 0, cells), c0 < cells, c1 < cells, pos[c0 as int] == 0, pos[c1 as int] == 1,
        forall|x: int| 0 <= x < cells && x != c0 ==> #[trigger] pos[x] != 0, forall|x: int| 0 <= x < cells && x != c1 ==> #[trigger] pos[x] != 1,
    ensures r is Some ==> r->0.ok(pos, cells) && r->0.kept@ == kept@ && r->0.codes@ == codes@ && r->0.c0 == c0 && r->0.c1 == c1
{
    if words > 0x7fff_ffff { return None; }
    let n = kept.len();
    let (start, list) = by_word(kept, words)?;
    if start.len() != words + 1 || list.len() != n { return None; }
    let mut codes2: Vec<(u8, u8)> = Vec::new();
    while codes2.len() < codes.len()
        invariant codes2@ == codes@.take(codes2@.len() as int), codes2@.len() <= codes@.len(),
        decreases codes@.len() - codes2@.len()
    {
        let c = codes[codes2.len()];
        codes2.push(c);
        assert(codes2@ =~= codes@.take(codes2@.len() as int));
    }
    assert(codes2@ =~= codes@);
    let ghost ps = Paths { kept: kept@, codes: codes@, c0: c0 as nat, c1: c1 as nat };
    let mut paths: Vec<Rec> = Vec::new();
    let mut entries: Vec<Vec<Entry>> = Vec::new();
    let ghost mut src: Seq<int> = seq![];
    while entries.len() < 33 * 33
        invariant entries@.len() <= 33 * 33, forall|k: int| 0 <= k < entries@.len() ==> (#[trigger] entries@[k])@.len() == 0,
        decreases 33 * 33 - entries@.len()
    { entries.push(Vec::new()); }
    let mut group: Vec<Rec> = Vec::new();
    let mut found: Vec<(u8, u8)> = Vec::new();
    let mut w = 0;
    while w < words
        invariant w <= words, words + 1 == start@.len(), n == kept@.len() == list@.len(), codes2@ == codes@, ps == (Paths { kept: kept@, codes: codes@, c0: c0 as nat, c1: c1 as nat }), entries@.len() == 33 * 33,
            forall|i: int| 0 <= i < kept@.len() ==> fits(path_from((#[trigger] kept@[i]).key, 0, codes@), pos, 0, cells), c0 < cells, c1 < cells, pos[c0 as int] == 0, pos[c1 as int] == 1,
            forall|x: int| 0 <= x < cells && x != c0 ==> #[trigger] pos[x] != 0, forall|x: int| 0 <= x < cells && x != c1 ==> #[trigger] pos[x] != 1,
            ps.paths_ok(paths@, src, pos, cells), all_different(src), ps.entries_ok(entries@, src), src_before(src, kept@, w as nat, 0),
        decreases words - w
    {
        let (a, z) = (start[w] as usize, start[w + 1] as usize);
        // by_word leaves each word's start one place along, and the last word ends at n.
        let (a, z) = (z, if w + 2 <= words { start[w + 2] as usize } else { n });
        if a > z || z > n { return None; }
        if z - a >= 2 {
            group.clear();
            let mut any = false;
            let mut k = a;
            while k < z
                invariant a <= k <= z <= n, n == kept@.len() == list@.len(), codes2@ == codes@, ps == (Paths { kept: kept@, codes: codes@, c0: c0 as nat, c1: c1 as nat }), ps.mates(group@, w as nat),
                decreases z - k
            {
                let i = list[k] as usize;
                if i >= n || kept[i].id as usize != w { return None; }
                let (g0, key) = split_first(kept[i].key, codes, c0)?;
                let (g1, key) = split_first(key, codes, c1)?;
                if g0 != 0 || g1 != 0 { any = true; }
                group.push(Rec { key, id: i as u32, points: g0 * 256 + g1 });
                k += 1;
            }
            if any {
                let len = group.len();
                let ghost before = group@;
                sort(&mut group, 0, len);
                proof { assert forall|x: int| 0 <= x < group@.len() implies ps.mate(#[trigger] group@[x], w as nat) by { let y = from_before(group@, before, x); assert(ps.mate(before[y], w as nat)); } }
                let mut next = 0;
                k = a;
                while k < z
                    invariant a <= k <= z <= n, n == kept@.len() == list@.len(), codes2@ == codes@, ps == (Paths { kept: kept@, codes: codes@, c0: c0 as nat, c1: c1 as nat }), ps.mates(group@, w as nat), entries@.len() == 33 * 33,
                        forall|i: int| 0 <= i < kept@.len() ==> fits(path_from((#[trigger] kept@[i]).key, 0, codes@), pos, 0, cells), c0 < cells, c1 < cells, pos[c0 as int] == 0, pos[c1 as int] == 1,
                        forall|x: int| 0 <= x < cells && x != c0 ==> #[trigger] pos[x] != 0, forall|x: int| 0 <= x < cells && x != c1 ==> #[trigger] pos[x] != 1,
                        ps.paths_ok(paths@, src, pos, cells), all_different(src), ps.entries_ok(entries@, src), src_before(src, kept@, w as nat, next as int), next <= n,
                    decreases z - k
                {
                    let i = list[k] as usize;
                    if i >= n || kept[i].id as usize != w || i < next { return None; }
                    let (g0, key) = split_first(kept[i].key, codes, c0)?;
                    let (g1, key) = split_first(key, codes, c1)?;
                    find_better(&group, key, i, g0, g1, &mut found, Ghost(ps));
                    if found.len() > 0 {
                        if paths.len() >= 0xffff_ffff { return None; }
                        let p = paths.len() as u32;
                        let rec = Rec { key, id: g0 * 256 + g1, points: kept[i].points };
                        let ghost src0 = src;
                        paths.push(rec);
                        proof {
                            src = src.push(i as int);
                            past_fits(kept@[i as int].key, codes@, c0 as nat, pos, 0, cells);
                            past_fits(past(kept@[i as int].key, codes@, c0 as nat), codes@, c1 as nat, pos, 1, cells);
                            assert(ps.path_ok(rec, i as int, pos, cells));
                            assert forall|k: int, m: int| 0 <= k < entries@.len() && 0 <= m < entries@[k]@.len() implies ps.entry_ok(#[trigger] entries@[k]@[m], src) by { assert(ps.entry_ok(entries@[k]@[m], src0)); }
                        }
                        let mut m = 0;
                        while m < found.len()
                            invariant m <= found@.len(), entries@.len() == 33 * 33, src.len() == p + 1, src[p as int] == i, ps.entries_ok(entries@, src), forall|m: int| 0 <= m < found@.len() ==> ps.beaten(i as int, (#[trigger] found@[m]).0 as nat, found@[m].1 as nat),
                            decreases found@.len() - m
                        {
                            let g = found[m];
                            let (s0, s1) = (slot(g.0, base0), slot(g.1, base1));
                            if s0 > 32 || s1 > 32 { return None; }
                            let ghost es = entries@;
                            let e = Entry { p, g0: g.0, g1: g.1 };
                            entries[s0 * 33 + s1].push(e);
                            proof {
                                let at = s0 * 33 + s1;
                                assert(ps.entry_ok(e, src));
                                assert forall|k: int, m: int| 0 <= k < entries@.len() && 0 <= m < entries@[k]@.len() implies ps.entry_ok(#[trigger] entries@[k]@[m], src) by {
                                    if k == at { if m < es[k]@.len() { assert(entries@[k]@[m] == es[k]@[m]); } } else { assert(entries@[k] == es[k]); }
                                }
                            }
                            m += 1;
                        }
                    }
                    next = i + 1;
                    k += 1;
                }
            }
        }
        w += 1;
    }
    Some(Index { paths, entries, codes: codes2, c0, c1, base0, base1, kept: Ghost(kept@), src: Ghost(src) })
}

// ---------------------------------------------------------------------------
// Dropping paths once the first two cells have letters.

// What's left of a list without the places in `gone`.
pub open spec fn remaining(rs: Seq<Rec>, gone: Set<int>) -> Seq<Rec> decreases rs.len() {
    if rs.len() == 0 { seq![] } else if gone.contains(rs.len() - 1) { remaining(rs.drop_last(), gone) } else { remaining(rs.drop_last(), gone).push(rs.last()) }
}
proof fn all_remain(rs: Seq<Rec>, gone: Set<int>)
    requires forall|i: int| 0 <= i < rs.len() ==> !gone.contains(i)
    ensures remaining(rs, gone) == rs
    decreases rs.len()
{ if rs.len() > 0 { all_remain(rs.drop_last(), gone); assert(rs.drop_last().push(rs.last()) =~= rs); } }
proof fn one_less(rs: Seq<Rec>, gone: Set<int>, i: int, g: spec_fn(Rec) -> nat)
    requires !gone.contains(i)
    ensures tot(remaining(rs, gone), g) == tot(remaining(rs, gone.insert(i)), g) + (if 0 <= i < rs.len() { g(rs[i]) } else { 0 })
    decreases rs.len()
{
    if rs.len() > 0 {
        let (a, more) = (rs.drop_last(), gone.insert(i));
        one_less(a, gone, i, g);
        let last = rs.len() - 1;
        assert(remaining(a, gone).push(rs.last()).drop_last() =~= remaining(a, gone));
        assert(remaining(a, more).push(rs.last()).drop_last() =~= remaining(a, more));
        if 0 <= i < last { assert(a[i] == rs[i]); }
    }
}
proof fn still_there(rs: Seq<Rec>, gone: Set<int>, i: int) -> (m: int)
    requires 0 <= i < rs.len(), !gone.contains(i)
    ensures 0 <= m < remaining(rs, gone).len(), remaining(rs, gone)[m] == rs[i]
    decreases rs.len()
{
    if i == rs.len() - 1 { remaining(rs, gone).len() - 1 } else { assert(rs.drop_last()[i] == rs[i]); still_there(rs.drop_last(), gone, i) }
}
proof fn was_there(rs: Seq<Rec>, gone: Set<int>, m: int) -> (i: int)
    requires 0 <= m < remaining(rs, gone).len()
    ensures 0 <= i < rs.len(), remaining(rs, gone)[m] == rs[i]
    decreases rs.len()
{
    if !gone.contains(rs.len() - 1) && m == remaining(rs, gone).len() - 1 { rs.len() - 1 } else { let i = was_there(rs.drop_last(), gone, m); assert(rs.drop_last()[i] == rs[i]); i }
}
// rs is part of the list, and has a path on this board for every word that the list has one for.
pub open spec fn keeps_words(rs: Seq<Rec>, kept: Seq<Rec>, codes: Codes, b: Seq<nat>) -> bool {
    (forall|m: int| 0 <= m < rs.len() ==> kept.contains(#[trigger] rs[m]))
        && forall|i: int| 0 <= i < kept.len() && #[trigger] on_board(path_from(kept[i].key, 0, codes), b) ==> has_word(rs, kept[i].id, codes, b)
}
pub open spec fn has_word(rs: Seq<Rec>, id: u32, codes: Codes, b: Seq<nat>) -> bool { exists|m: int| 0 <= m < rs.len() && (#[trigger] rs[m]).id == id && on_board(path_from(rs[m].key, 0, codes), b) }
// However many paths are dropped, the board is worth at least `low` as long as no word is lost.
pub open spec fn covers(kept: Seq<Rec>, codes: Codes, low: nat, b: Seq<nat>) -> bool { forall|rs: Seq<Rec>| #[trigger] keeps_words(rs, kept, codes, b) ==> low <= tot(rs, worth(b, 0, codes)) }

// If each path that's gone was beaten, then some path for its word is still there.
proof fn survivor(ps: Paths, gone: Set<int>, d0: nat, d1: nat, i: int, b: Seq<nat>) -> (j: int)
    requires forall|q: int| #[trigger] gone.contains(q) ==> ps.beaten(q, d0, d1), 0 <= i < ps.kept.len(), ps.has(b, d0), ps.has(b, d1), ps.on(ps.kept[i].key, b)
    ensures 0 <= j < ps.kept.len(), !gone.contains(j), ps.kept[j].id == ps.kept[i].id, ps.on(ps.kept[j].key, b)
    decreases ps.size(i), i
{
    if gone.contains(i) {
        let j = choose|j: int| #[trigger] ps.beats(j, i, d0, d1);
        survivor(ps, gone, d0, d1, j, b)
    } else { i }
}
proof fn beaten_if(ps: Paths, i: int, g0: nat, g1: nat, d0: nat, d1: nat)
    requires ps.beaten(i, g0, g1), g0 == 0 || g0 == d0, g1 == 0 || g1 == d1
    ensures ps.beaten(i, d0, d1)
{
    let j = choose|j: int| #[trigger] ps.beats(j, i, g0, g1);
    assert(ps.beats(j, i, d0, d1));
}

#[inline(always)]
fn code_for(codes: &Vec<(u8, u8)>, base: usize, c: usize, l: usize) -> (r: Option<u32>)
    ensures r is Some ==> pair(codes@, r->0 as nat) == (c as nat, l as nat) && 0 < r->0 < 256
{
    if base > 255 || l > 32 || base + l >= codes.len() || base + l >= 255 { return None; }
    if codes[base + l].0 as usize != c || codes[base + l].1 as usize != l { return None; }
    Some((base + l + 1) as u32)
}
// Take the paths that the index lists for these two letters out of a tree. mark[p] says when p
// was last taken, so that nothing is taken twice.
pub fn drop_beaten(ar: &mut Arena, tree: u32, idx: &Index, mark: &mut Vec<u32>, l0: usize, l1: usize, Ghost(pos): Ghost<Seq<nat>>) -> (r: Option<u32>)
    requires old(ar).ok(), old(ar).has_sum(tree), orderly(old(ar).sum(tree), pos, 2), idx.ok(pos, old(ar).cells@)
    ensures r is Some ==> final(ar).ok() && grows(*old(ar), *final(ar)) && final(ar).has_sum(r->0) && orderly(final(ar).sum(r->0), pos, 2)
        && forall|b: Seq<nat>, low: nat| b[idx.c0 as int] == l0 && b[idx.c1 as int] == l1 && score(old(ar).sum(tree), b) == tot(idx.kept@, worth(b, 0, idx.codes@)) && #[trigger] covers(idx.kept@, idx.codes@, low, b)
            ==> low <= score(final(ar).sum(r->0), b) <= score(old(ar).sum(tree), b)
{
    let ghost (ps, cells, kept, cs, src) = (idx.all(), ar.cells@, idx.kept@, idx.codes@, idx.src@);
    let d0 = code_for(&idx.codes, idx.base0, idx.c0, l0)?;
    let d1 = code_for(&idx.codes, idx.base1, idx.c1, l1)?;
    if l0 > 31 || l1 > 31 { return None; }
    let stamp = (l0 * 32 + l1 + 1) as u32;
    let mut ds: Vec<Rec> = Vec::new();
    let ghost mut gone: Set<int> = Set::empty();
    let mut which = 0;
    proof { all_remain(kept, gone); }
    while which < 4
        invariant which <= 4, l0 <= 31, l1 <= 31, idx.ok(pos, cells), ps == idx.all(), kept == idx.kept@, cs == idx.codes@, src == idx.src@, 0 < d0 < 256, 0 < d1 < 256, pair(cs, d0 as nat) == (idx.c0 as nat, l0 as nat), pair(cs, d1 as nat) == (idx.c1 as nat, l1 as nat),
            forall|q: int| #[trigger] gone.contains(q) ==> ps.beaten(q, d0 as nat, d1 as nat) && marked(mark@, src, q, stamp),
            forall|b: Seq<nat>| b[idx.c0 as int] == l0 && b[idx.c1 as int] == l1 ==> tot(remaining(kept, gone), #[trigger] worth(b, 0, cs)) + tot(ds@, worth(b, 0, cs)) == tot(kept, worth(b, 0, cs)),
            all_fit(ds@, 0, cs, pos, 2, cells),
        decreases 4 - which
    {
        let at = (if which < 2 { (l0 + 1) * 33 } else { 0 }) + (if which % 2 == 0 { l1 + 1 } else { 0 });
        if at >= idx.entries.len() { return None; }
        let list = &idx.entries[at];
        let mut m = 0;
        while m < list.len()
            invariant m <= list@.len(), at < idx.entries@.len(), list@ == idx.entries@[at as int]@, idx.ok(pos, cells), ps == idx.all(), kept == idx.kept@, cs == idx.codes@, src == idx.src@, 0 < d0 < 256, 0 < d1 < 256, pair(cs, d0 as nat) == (idx.c0 as nat, l0 as nat), pair(cs, d1 as nat) == (idx.c1 as nat, l1 as nat),
                forall|q: int| #[trigger] gone.contains(q) ==> ps.beaten(q, d0 as nat, d1 as nat) && marked(mark@, src, q, stamp),
                forall|b: Seq<nat>| b[idx.c0 as int] == l0 && b[idx.c1 as int] == l1 ==> tot(remaining(kept, gone), #[trigger] worth(b, 0, cs)) + tot(ds@, worth(b, 0, cs)) == tot(kept, worth(b, 0, cs)),
                all_fit(ds@, 0, cs, pos, 2, cells),
            decreases list@.len() - m
        {
            let e = list[m];
            assert(ps.entry_ok(idx.entries@[at as int]@[m as int], src));
            let p = e.p as usize;
            if p >= mark.len() { return None; }
            if (e.g0 == 0 || e.g0 as u32 == d0) && (e.g1 == 0 || e.g1 as u32 == d1) && mark[p] != stamp {
                let r = idx.paths[p];
                let (b0, b1) = (r.id / 256, r.id % 256);
                let ghost i = src[p as int];
                proof { assert(ps.path_ok(idx.paths@[p as int], src[p as int], pos, cells)); core_facts(ps, i); }
                if (b0 == 0 || b0 == d0) && (b1 == 0 || b1 == d1) {
                    let ghost (mark0, gone0, ds0) = (mark@, gone, ds@);
                    mark.set(p, stamp);
                    ds.push(r);
                    proof {
                        assert(!gone.contains(i)) by {
                            if gone.contains(i) { let q = choose|q: int| 0 <= q < src.len() && q < mark0.len() && #[trigger] src[q] == i && mark0[q] == stamp; assert(src[q] == src[p as int]); assert(q == p); }
                        }
                        gone = gone.insert(i);
                        beaten_if(ps, i, e.g0 as nat, e.g1 as nat, d0 as nat, d1 as nat);
                        assert forall|q: int| #[trigger] gone.contains(q) implies ps.beaten(q, d0 as nat, d1 as nat) && marked(mark@, src, q, stamp) by {
                            if q == i { assert(src[p as int] == i && mark@[p as int] == stamp); } else {
                                assert(gone0.contains(q));
                                let x = choose|x: int| 0 <= x < src.len() && x < mark0.len() && #[trigger] src[x] == q && mark0[x] == stamp;
                                assert(src[x] == q && mark@[x] == stamp);
                            }
                        }
                        assert forall|b: Seq<nat>| b[idx.c0 as int] == l0 && b[idx.c1 as int] == l1 implies tot(remaining(kept, gone), #[trigger] worth(b, 0, cs)) + tot(ds@, worth(b, 0, cs)) == tot(kept, worth(b, 0, cs)) by {
                            assert(tot(remaining(kept, gone0), worth(b, 0, cs)) + tot(ds0, worth(b, 0, cs)) == tot(kept, worth(b, 0, cs)));
                            one_less(kept, gone0, i, worth(b, 0, cs));
                            assert(ds@.drop_last() =~= ds0);
                            assert(ps.on(kept[i].key, b) == ps.on(ps.core(i), b));
                            assert(worth(b, 0, cs)(r) == worth(b, 0, cs)(kept[i]));
                        }
                    }
                }
            }
            m += 1;
        }
        which += 1;
    }
    let ghost left = remaining(kept, gone);
    proof {
        assert forall|b: Seq<nat>| b[idx.c0 as int] == l0 && b[idx.c1 as int] == l1 implies #[trigger] keeps_words(left, kept, cs, b) by {
            assert forall|m: int| 0 <= m < left.len() implies kept.contains(#[trigger] left[m]) by { let i = was_there(kept, gone, m); }
            assert forall|i: int| 0 <= i < kept.len() && #[trigger] on_board(path_from(kept[i].key, 0, cs), b) implies has_word(left, kept[i].id, cs, b) by {
                assert(ps.on(ps.kept[i].key, b));
                let j = survivor(ps, gone, d0 as nat, d1 as nat, i, b);
                let m = still_there(kept, gone, j);
                assert(left[m].id == kept[i].id);
            }
        }
    }
    let n = ds.len();
    let ghost ds0 = ds@;
    let mut scratch: Vec<u32> = Vec::new();
    sort(&mut ds, 0, n);
    proof {
        assert forall|q: int| 0 <= q < ds@.len() implies fits(path_from((#[trigger] ds@[q]).key, 0, cs), pos, 2, cells) by { let j = from_before(ds@, ds0, q); assert(fits(path_from(ds0[j].key, 0, cs), pos, 2, cells)); }
        assert(ds@.subrange(0, n as int) =~= ds@);
    }
    let r = if n == 0 { tree } else { take_sum(ar, &mut scratch, &ds, 0, n, 0, &idx.codes, tree, Ghost(pos), Ghost(2))? };
    proof {
        if n == 0 { reveal(grows); assert(ds@ =~= seq![]); }
        assert forall|b: Seq<nat>, low: nat| b[idx.c0 as int] == l0 && b[idx.c1 as int] == l1 && score(old(ar).sum(tree), b) == tot(idx.kept@, worth(b, 0, idx.codes@)) && #[trigger] covers(idx.kept@, idx.codes@, low, b)
            implies low <= score(ar.sum(r), b) <= score(old(ar).sum(tree), b) by {
            let g = worth(b, 0, cs);
            assert(tot(left, g) + tot(ds0, g) == tot(kept, g));
            assert(tot(ds@, g) == tot(ds0, g));
            assert(score(ar.sum(r), b) + tot(ds@, g) == score(old(ar).sum(tree), b));
            assert(keeps_words(left, kept, cs, b));
        }
    }
    Some(r)
}
pub open spec fn marked(mark: Seq<u32>, src: Seq<int>, q: int, stamp: u32) -> bool { exists|p: int| 0 <= p < src.len() && p < mark.len() && #[trigger] src[p] == q && mark[p] == stamp }
}
