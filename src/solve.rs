use crate::build::*;
use crate::fastbuild::break_class_fast;
use crate::score::*;
use crate::trees::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::prelude::*;
verus! {

// ---------------------------------------------------------------------------
// The w x h board. Cell c is at (c / h, c % h), as in the C++. Cells touch if they're at most
// one apart each way.
pub open spec fn near(a: nat, b: nat) -> bool { a <= b + 1 && b <= a + 1 }
pub open spec fn touching(h: nat, a: nat, b: nat) -> bool { a != b && near(a / h, b / h) && near(a % h, b % h) }
pub open spec fn is_grid(nbrs: Seq<Seq<nat>>, w: nat, h: nat) -> bool {
    nbrs.len() == w * h && forall|a: int, b: nat| 0 <= a < nbrs.len() ==> (#[trigger] nbrs[a].contains(b) <==> b < w * h && touching(h, a as nat, b))
}
proof fn coords(w: nat, h: nat, c: nat)
    requires c < w * h
    ensures h > 0, c / h < w, c % h < h, (c / h) * h + c % h == c
{
    assert(h > 0) by (nonlinear_arith) requires c < w * h;
    lemma_fundamental_div_mod(c as int, h as int);
    assert((c / h) * h + c % h == c) by (nonlinear_arith) requires c == h * (c / h) + c % h;
    assert(c / h < w) by (nonlinear_arith) requires c < w * h, (c / h) * h + c % h == c, h > 0;
}
proof fn at_coords(w: nat, h: nat, x: nat, y: nat)
    requires x < w, y < h
    ensures (x * h + y) / h == x, (x * h + y) % h == y, x * h + y < w * h
{
    lemma_fundamental_div_mod_converse((x * h + y) as int, h as int, x as int, y as int);
    assert(x * h + y < w * h) by (nonlinear_arith) requires x < w, y < h;
}

// ---------------------------------------------------------------------------
// Symmetry. Swap x and y, then flip either way. Swapping is only allowed on a square board.
pub struct Sym { pub swap: bool, pub fx: bool, pub fy: bool }
pub open spec fn sym_ok(g: Sym, w: nat, h: nat) -> bool { g.swap ==> w == h }
pub open spec fn flip(f: bool, n: nat, x: nat) -> nat { if f { (n - 1 - x) as nat } else { x } }
pub open spec fn moved(g: Sym, w: nat, h: nat, c: nat) -> nat {
    let (x, y) = if g.swap { (c % h, c / h) } else { (c / h, c % h) };
    flip(g.fx, w, x) * h + flip(g.fy, h, y)
}
pub open spec fn image(b: Seq<nat>, g: Sym, w: nat, h: nat) -> Seq<nat> { Seq::new(b.len(), |c: int| b[moved(g, w, h, c as nat) as int]) }
pub open spec fn after(f: Sym, g: Sym) -> Sym { Sym { swap: f.swap != g.swap, fx: f.fx != (if f.swap { g.fy } else { g.fx }), fy: f.fy != (if f.swap { g.fx } else { g.fy }) } }
pub open spec fn undo(g: Sym) -> Sym { Sym { swap: g.swap, fx: if g.swap { g.fy } else { g.fx }, fy: if g.swap { g.fx } else { g.fy } } }

proof fn moved_coords(g: Sym, w: nat, h: nat, c: nat)
    requires sym_ok(g, w, h), c < w * h
    ensures ({
        let (x, y) = if g.swap { (c % h, c / h) } else { (c / h, c % h) };
        let m = moved(g, w, h, c);
        m < w * h && m / h == flip(g.fx, w, x) && m % h == flip(g.fy, h, y) && x < w && y < h && h > 0
    })
{
    coords(w, h, c);
    let (x, y) = if g.swap { (c % h, c / h) } else { (c / h, c % h) };
    at_coords(w, h, flip(g.fx, w, x), flip(g.fy, h, y));
}
proof fn moved_twice(f: Sym, g: Sym, w: nat, h: nat, c: nat)
    requires sym_ok(f, w, h), sym_ok(g, w, h), c < w * h
    ensures moved(f, w, h, moved(g, w, h, c)) == moved(after(f, g), w, h, c), sym_ok(after(f, g), w, h)
{ moved_coords(g, w, h, c); }
proof fn image_twice(b: Seq<nat>, f: Sym, g: Sym, w: nat, h: nat)
    requires sym_ok(f, w, h), sym_ok(g, w, h), b.len() == w * h
    ensures image(image(b, f, w, h), g, w, h) == image(b, after(f, g), w, h), sym_ok(after(f, g), w, h)
{
    assert(image(image(b, f, w, h), g, w, h) =~= image(b, after(f, g), w, h)) by {
        assert forall|c: int| 0 <= c < b.len() implies image(image(b, f, w, h), g, w, h)[c] == image(b, after(f, g), w, h)[c] by { moved_twice(f, g, w, h, c as nat); moved_coords(g, w, h, c as nat); }
    }
}
proof fn image_undo(b: Seq<nat>, g: Sym, w: nat, h: nat)
    requires sym_ok(g, w, h), b.len() == w * h
    ensures image(image(b, g, w, h), undo(g), w, h) == b, sym_ok(undo(g), w, h)
{
    image_twice(b, g, undo(g), w, h);
    assert(image(b, after(g, undo(g)), w, h) =~= b) by { assert forall|c: int| 0 <= c < b.len() implies #[trigger] moved(after(g, undo(g)), w, h, c as nat) == c by { coords(w, h, c as nat); } }
}
// Symmetries keep neighbors together and cells apart, so they carry paths to paths.
proof fn moved_touching(g: Sym, w: nat, h: nat, a: nat, b: nat)
    requires sym_ok(g, w, h), a < w * h, b < w * h
    ensures moved(g, w, h, a) == moved(g, w, h, b) ==> a == b, touching(h, a, b) ==> touching(h, moved(g, w, h, a), moved(g, w, h, b))
{ moved_coords(g, w, h, a); moved_coords(g, w, h, b); coords(w, h, a); coords(w, h, b); }
proof fn image_has_word(nbrs: Seq<Seq<nat>>, word: Word, bd: Seq<nat>, g: Sym, w: nat, h: nat)
    requires is_grid(nbrs, w, h), sym_ok(g, w, h), bd.len() == w * h, found(nbrs, word, image(bd, g, w, h))
    ensures found(nbrs, word, bd)
{
    let p = choose|p: Seq<nat>| boggle_path(nbrs, p) && #[trigger] spell(p, image(bd, g, w, h)) == word;
    let q = Seq::new(p.len(), |i: int| moved(g, w, h, p[i]));
    assert forall|i: int| 0 <= i < q.len() implies #[trigger] q[i] < nbrs.len() by { assert(p[i] < nbrs.len()); moved_coords(g, w, h, p[i]); }
    assert(q.no_duplicates()) by { assert forall|i: int, j: int| 0 <= i < q.len() && 0 <= j < q.len() && i != j implies q[i] != q[j] by { assert(p[i] < nbrs.len() && p[j] < nbrs.len() && p[i] != p[j]); moved_touching(g, w, h, p[i], p[j]); } }
    assert forall|i: int| 0 < i < q.len() implies nbrs[q[i - 1] as int].contains(#[trigger] q[i]) by {
        assert(p[i - 1] < nbrs.len() && p[i] < nbrs.len());
        assert(nbrs[p[i - 1] as int].contains(p[i]));
        moved_touching(g, w, h, p[i - 1], p[i]);
        assert(q[i - 1] < nbrs.len() && q[i] < nbrs.len());
    }
    assert(boggle_path(nbrs, q));
    assert(spell(q, bd) =~= word) by { assert forall|i: int| 0 <= i < q.len() implies spell(q, bd)[i] == word[i] by { assert(p[i] < nbrs.len()); assert(spell(p, image(bd, g, w, h))[i] == word[i]); } }
}
// The theorem: rotating or reflecting a board doesn't change its score.
pub proof fn symmetry_keeps_score(nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, g: Sym, w: nat, h: nat)
    requires is_grid(nbrs, w, h), sym_ok(g, w, h), bd.len() == w * h
    ensures boggle_score(nbrs, dict, image(bd, g, w, h)) == boggle_score(nbrs, dict, bd)
{ symmetry_keeps_score_upto(nbrs, dict, bd, g, w, h, dict.len()); }
proof fn symmetry_keeps_score_upto(nbrs: Seq<Seq<nat>>, dict: Dict, bd: Seq<nat>, g: Sym, w: nat, h: nat, n: nat)
    requires is_grid(nbrs, w, h), sym_ok(g, w, h), bd.len() == w * h
    ensures boggle_score_upto(nbrs, dict, image(bd, g, w, h), n) == boggle_score_upto(nbrs, dict, bd, n)
    decreases n
{
    if n > 0 {
        let word = dict[n - 1].0;
        symmetry_keeps_score_upto(nbrs, dict, bd, g, w, h, (n - 1) as nat);
        if found(nbrs, word, image(bd, g, w, h)) { image_has_word(nbrs, word, bd, g, w, h); }
        if found(nbrs, word, bd) { image_undo(bd, g, w, h); image_has_word(nbrs, word, image(bd, g, w, h), undo(g), w, h); }
    }
}

// ---------------------------------------------------------------------------
// Letter buckets for each type of cell, as in parse_classes.
pub struct Buckets { pub center: Vec<Vec<usize>>, pub edge: Vec<Vec<usize>>, pub corner: Vec<Vec<usize>> }
pub open spec fn at_end(n: nat, x: nat) -> bool { x == 0 || x == n - 1 }
pub open spec fn buckets_at(bk: Buckets, w: nat, h: nat, c: nat) -> Seq<Vec<usize>> {
    let (ex, ey) = (at_end(w, c / h), at_end(h, c % h));
    if ex && ey { bk.corner@ } else if ex || ey { bk.edge@ } else { bk.center@ }
}
proof fn moved_buckets(bk: Buckets, g: Sym, w: nat, h: nat, c: nat)
    requires sym_ok(g, w, h), c < w * h
    ensures buckets_at(bk, w, h, moved(g, w, h, c)) == buckets_at(bk, w, h, c)
{ moved_coords(g, w, h, c); }

// Every letter is in some bucket. Letters are 0 to 25.
pub open spec fn has_letter(bs: Seq<Vec<usize>>, l: usize) -> bool { exists|k: int| 0 <= k < bs.len() && (#[trigger] bs[k])@.contains(l) }
pub open spec fn covering(bs: Seq<Vec<usize>>) -> bool {
    bs.len() > 0 && (forall|k: int| 0 <= k < bs.len() ==> (#[trigger] bs[k])@.len() <= 32) && (forall|k: int, i: int| 0 <= k < bs.len() && 0 <= i < bs[k]@.len() ==> #[trigger] bs[k]@[i] < 26)
        && forall|l: usize| l < 26 ==> #[trigger] has_letter(bs, l)
}
pub open spec fn buckets_ok(bk: Buckets) -> bool { covering(bk.center@) && covering(bk.edge@) && covering(bk.corner@) }

fn contains(v: &Vec<usize>, l: usize) -> (r: bool)
    ensures r == v@.contains(l)
{
    let mut i = 0;
    while i < v.len()
        invariant i <= v@.len(), forall|j: int| 0 <= j < i ==> v@[j] != l,
        decreases v@.len() - i
    { if v[i] == l { assert(v@[i as int] == l); return true; } i += 1; }
    false
}
fn is_covering(bs: &Vec<Vec<usize>>) -> (r: bool)
    ensures r ==> covering(bs@)
{
    let mut k = 0;
    while k < bs.len()
        invariant k <= bs@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] bs@[j])@.len() <= 32, forall|j: int, i: int| 0 <= j < k && 0 <= i < bs@[j]@.len() ==> #[trigger] bs@[j]@[i] < 26,
        decreases bs@.len() - k
    {
        let b = &bs[k];
        if b.len() > 32 { return false; }
        let mut i = 0;
        while i < b.len()
            invariant i <= b@.len(), forall|m: int| 0 <= m < i ==> #[trigger] b@[m] < 26,
            decreases b@.len() - i
        { if b[i] >= 26 { return false; } i += 1; }
        k += 1;
    }
    let mut l: usize = 0;
    while l < 26
        invariant l <= 26, forall|m: usize| m < l ==> #[trigger] has_letter(bs@, m),
        decreases 26 - l
    {
        let mut k = 0;
        let mut yes = false;
        while k < bs.len() && !yes
            invariant k <= bs@.len(), yes ==> has_letter(bs@, l),
            decreases bs@.len() - k
        { if contains(&bs[k], l) { yes = true; assert(bs@[k as int]@.contains(l)); } k += 1; }
        if !yes { return false; }
        l += 1;
    }
    bs.len() > 0
}

// ---------------------------------------------------------------------------
// Board class IDs. A class picks a bucket for each cell, ks[c]. Its ID is ks read as digits,
// least significant first, where digit c is in base nums[c].
pub open spec fn digits_ok(ks: Seq<nat>, nums: Seq<usize>) -> bool { ks.len() == nums.len() && forall|c: int| 0 <= c < nums.len() ==> #[trigger] ks[c] < nums[c] }
pub open spec fn code(ks: Seq<nat>, nums: Seq<usize>, i: nat) -> nat decreases nums.len() - i { if i >= nums.len() { 0 } else { ks[i as int] + (nums[i as int] as nat) * code(ks, nums, i + 1) } }
pub open spec fn count(nums: Seq<usize>, i: nat) -> nat decreases nums.len() - i { if i >= nums.len() { 1 } else { (nums[i as int] as nat) * count(nums, i + 1) } }
pub open spec fn nums_ok(nums: Seq<usize>, bk: Buckets, w: nat, h: nat) -> bool { nums.len() == w * h && forall|c: int| 0 <= c < nums.len() ==> #[trigger] nums[c] == buckets_at(bk, w, h, c as nat).len() }

proof fn code_small(ks: Seq<nat>, nums: Seq<usize>, i: nat)
    requires digits_ok(ks, nums)
    ensures code(ks, nums, i) < count(nums, i)
    decreases nums.len() - i
{
    if i < nums.len() {
        code_small(ks, nums, i + 1);
        let (k, n, r, m) = (ks[i as int], nums[i as int] as nat, code(ks, nums, i + 1), count(nums, i + 1));
        assert(k + n * r < n * m) by (nonlinear_arith) requires k < n, r < m;
    }
}
proof fn count_grows(nums: Seq<usize>, i: nat)
    requires i < nums.len(), forall|c: int| 0 <= c < nums.len() ==> #[trigger] nums[c] > 0
    ensures count(nums, i + 1) <= count(nums, i)
{ let (n, m) = (nums[i as int] as nat, count(nums, i + 1)); assert(m <= n * m) by (nonlinear_arith) requires n > 0; }
// from_board_id.
pub fn digits(id: u64, nums: &Vec<usize>) -> (r: Vec<usize>)
    requires forall|c: int| 0 <= c < nums@.len() ==> #[trigger] nums@[c] > 0
    ensures digits_ok(bv(r@), nums@), forall|ks: Seq<nat>| digits_ok(ks, nums@) && #[trigger] code(ks, nums@, 0) == id ==> ks == bv(r@)
{
    let mut left = id;
    let mut r: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < nums.len()
        invariant i <= nums@.len(), r@.len() == i, forall|c: int| 0 <= c < nums@.len() ==> #[trigger] nums@[c] > 0, forall|c: int| 0 <= c < i ==> #[trigger] r@[c] < nums@[c],
            forall|ks: Seq<nat>| digits_ok(ks, nums@) && #[trigger] code(ks, nums@, 0) == id ==> code(ks, nums@, i as nat) == left && forall|c: int| 0 <= c < i ==> #[trigger] ks[c] == r@[c],
        decreases nums@.len() - i
    {
        let ghost (left0, r0) = (left, r@);
        assert(nums@[i as int] > 0);
        let n = nums[i] as u64;
        let d = left % n;
        r.push(d as usize);
        left = left / n;
        proof {
            assert(d < n);
            assert forall|ks: Seq<nat>| digits_ok(ks, nums@) && #[trigger] code(ks, nums@, 0) == id implies code(ks, nums@, i as nat + 1) == left && forall|c: int| 0 <= c < i + 1 ==> #[trigger] ks[c] == r@[c] by {
                let (k, q) = (ks[i as int], code(ks, nums@, i as nat + 1));
                assert(left0 == k + n * q);
                assert(left0 == q * n + k) by (nonlinear_arith) requires left0 == k + n * q;
                lemma_fundamental_div_mod_converse(left0 as int, n as int, q as int, k as int);
                assert forall|c: int| 0 <= c < i + 1 implies #[trigger] ks[c] == r@[c] by { if c < i { assert(ks[c] == r0[c]); } }
            }
        }
        i += 1;
    }
    proof { assert forall|ks: Seq<nat>| digits_ok(ks, nums@) && #[trigger] code(ks, nums@, 0) == id implies ks == bv(r@) by { assert(ks =~= bv(r@)) by { assert forall|c: int| 0 <= c < ks.len() implies ks[c] == bv(r@)[c] by { assert(ks[c] == r@[c]); } } } }
    r
}
// The number of classes, if it fits.
fn total_classes(nums: &Vec<usize>) -> (r: Option<u64>)
    ensures r is Some ==> r->0 == count(nums@, 0)
{
    let mut m: u64 = 1;
    let mut i = nums.len();
    while i > 0
        invariant i <= nums@.len(), m == count(nums@, i as nat),
        decreases i
    {
        i -= 1;
        assert(nums@[i as int] * m == m * nums@[i as int]) by (nonlinear_arith);
        match m.checked_mul(nums[i] as u64) { None => { return None; } Some(x) => { m = x; } }
    }
    Some(m)
}

// ---------------------------------------------------------------------------
// A class is canonical if no rotation or reflection of it has a smaller ID.
pub open spec fn canonical(ks: Seq<nat>, nums: Seq<usize>, w: nat, h: nat) -> bool { forall|g: Sym| sym_ok(g, w, h) ==> code(ks, nums, 0) <= code(#[trigger] image(ks, g, w, h), nums, 0) }
pub open spec fn nth_sym(i: nat) -> Sym { Sym { swap: i >= 4, fx: i % 2 == 1, fy: (i / 2) % 2 == 1 } }
pub open spec fn sym_number(g: Sym) -> nat { (if g.swap { 4nat } else { 0 }) + (if g.fx { 1nat } else { 0 }) + (if g.fy { 2nat } else { 0 }) }
proof fn every_sym(g: Sym) ensures sym_number(g) < 8, nth_sym(sym_number(g)) == g {}
proof fn image_digits(ks: Seq<nat>, nums: Seq<usize>, bk: Buckets, g: Sym, w: nat, h: nat)
    requires digits_ok(ks, nums), nums_ok(nums, bk, w, h), sym_ok(g, w, h)
    ensures digits_ok(image(ks, g, w, h), nums)
{
    let m = image(ks, g, w, h);
    assert forall|c: int| 0 <= c < nums.len() implies #[trigger] m[c] < nums[c] by { moved_coords(g, w, h, c as nat); moved_buckets(bk, g, w, h, c as nat); let d = moved(g, w, h, c as nat) as int; assert(ks[d] < nums[d]); }
}
// One of the first n symmetries gives the smallest ID.
proof fn smallest_of(ks: Seq<nat>, nums: Seq<usize>, w: nat, h: nat, n: nat) -> (best: Sym)
    requires 0 < n <= 8
    ensures sym_ok(best, w, h), forall|i: nat| i < n && sym_ok(#[trigger] nth_sym(i), w, h) ==> code(image(ks, best, w, h), nums, 0) <= code(image(ks, nth_sym(i), w, h), nums, 0)
    decreases n
{
    if n == 1 { nth_sym(0) } else {
        let a = smallest_of(ks, nums, w, h, (n - 1) as nat);
        let b = nth_sym((n - 1) as nat);
        if sym_ok(b, w, h) && code(image(ks, b, w, h), nums, 0) < code(image(ks, a, w, h), nums, 0) { b } else { a }
    }
}
// So every class has a canonical image.
pub proof fn canonical_image(ks: Seq<nat>, nums: Seq<usize>, w: nat, h: nat) -> (g: Sym)
    requires ks.len() == w * h
    ensures sym_ok(g, w, h), canonical(image(ks, g, w, h), nums, w, h)
{
    let g = smallest_of(ks, nums, w, h, 8);
    let m = image(ks, g, w, h);
    assert forall|f: Sym| sym_ok(f, w, h) implies code(m, nums, 0) <= code(#[trigger] image(m, f, w, h), nums, 0) by {
        image_twice(ks, g, f, w, h);
        every_sym(after(g, f));
        assert(sym_ok(nth_sym(sym_number(after(g, f))), w, h));
    }
    g
}

// The board's letters are in the class's buckets.
pub open spec fn is_board(bd: Seq<nat>, w: nat, h: nat) -> bool { bd.len() == w * h && forall|c: int| 0 <= c < bd.len() ==> #[trigger] bd[c] < 26 }
pub open spec fn fits(bd: Seq<nat>, ks: Seq<nat>, bk: Buckets, w: nat, h: nat) -> bool { bd.len() == ks.len() && forall|c: int| 0 <= c < bd.len() ==> #[trigger] in_bucket(buckets_at(bk, w, h, c as nat), ks[c], bd[c]) }
pub open spec fn in_bucket(bs: Seq<Vec<usize>>, k: nat, l: nat) -> bool { k < bs.len() && exists|j: int| 0 <= j < bs[k as int]@.len() && #[trigger] bs[k as int]@[j] == l }
// The theorem: every board, after some rotation or reflection, is in a canonical class.
pub proof fn classes_cover_every_board(bd: Seq<nat>, nums: Seq<usize>, bk: Buckets, w: nat, h: nat) -> (r: (Sym, Seq<nat>))
    requires is_board(bd, w, h), buckets_ok(bk), nums_ok(nums, bk, w, h)
    ensures sym_ok(r.0, w, h), digits_ok(r.1, nums), canonical(r.1, nums, w, h), fits(image(bd, r.0, w, h), r.1, bk, w, h)
{
    let ks = Seq::new(bd.len(), |c: int| choose|k: nat| #[trigger] in_bucket(buckets_at(bk, w, h, c as nat), k, bd[c]));
    assert forall|c: int| 0 <= c < bd.len() implies #[trigger] in_bucket(buckets_at(bk, w, h, c as nat), ks[c], bd[c]) by {
        let bs = buckets_at(bk, w, h, c as nat);
        assert(bd[c] < 26);
        assert(has_letter(bs, bd[c] as usize));
        let k = choose|k: int| 0 <= k < bs.len() && (#[trigger] bs[k])@.contains(bd[c] as usize);
        let j = choose|j: int| 0 <= j < bs[k]@.len() && bs[k]@[j] == bd[c] as usize;
        assert(bs[k as nat as int]@[j] == bd[c]);
        assert(in_bucket(bs, k as nat, bd[c]));
    }
    assert(digits_ok(ks, nums)) by { assert forall|c: int| 0 <= c < nums.len() implies #[trigger] ks[c] < nums[c] by { assert(in_bucket(buckets_at(bk, w, h, c as nat), ks[c], bd[c])); } }
    let g = canonical_image(ks, nums, w, h);
    let m = image(ks, g, w, h);
    image_digits(ks, nums, bk, g, w, h);
    assert forall|c: int| 0 <= c < bd.len() implies #[trigger] in_bucket(buckets_at(bk, w, h, c as nat), m[c], image(bd, g, w, h)[c]) by {
        moved_coords(g, w, h, c as nat);
        moved_buckets(bk, g, w, h, c as nat);
        let d = moved(g, w, h, c as nat) as int;
        assert(in_bucket(buckets_at(bk, w, h, d as nat), ks[d], bd[d]));
    }
    (g, m)
}

// ---------------------------------------------------------------------------
// Executable versions.
fn moved_cell(g: &Sym, w: usize, h: usize, c: usize) -> (r: usize)
    requires sym_ok(*g, w as nat, h as nat), c < w * h, w <= 8, h <= 8
    ensures r == moved(*g, w as nat, h as nat, c as nat), r < w * h
{
    proof { moved_coords(*g, w as nat, h as nat, c as nat); }
    let (x, y) = if g.swap { (c % h, c / h) } else { (c / h, c % h) };
    let x = if g.fx { w - 1 - x } else { x };
    let y = if g.fy { h - 1 - y } else { y };
    assert(x * h <= 64) by (nonlinear_arith) requires x < 8, h <= 8;
    x * h + y
}
fn touch(h: usize, a: usize, b: usize) -> (r: bool)
    requires h > 0
    ensures r == touching(h as nat, a as nat, b as nat)
{
    let (ax, ay, bx, by_) = (a / h, a % h, b / h, b % h);
    a != b && (if ax > bx { ax - bx <= 1 } else { bx - ax <= 1 }) && (if ay > by_ { ay - by_ <= 1 } else { by_ - ay <= 1 })
}
// The neighbors of each cell.
pub fn grid(w: usize, h: usize) -> (r: Vec<Vec<usize>>)
    requires 0 < w <= 8, 0 < h <= 8
    ensures is_grid(nv(r@), w as nat, h as nat), nbrs_ok(r@), r@.len() == w * h
{
    assert(w * h <= 64) by (nonlinear_arith) requires w <= 8, h <= 8;
    let n = w * h;
    let mut r: Vec<Vec<usize>> = Vec::new();
    let mut a = 0;
    while a < n
        invariant n == w * h, h > 0, a <= n, r@.len() == a,
            forall|c: int, k: int| 0 <= c < a && 0 <= k < r@[c]@.len() ==> #[trigger] r@[c]@[k] < n,
            forall|c: int, b: nat| 0 <= c < a ==> (#[trigger] wv(r@[c]@).contains(b) <==> b < n && touching(h as nat, c as nat, b)),
        decreases n - a
    {
        let ghost r0 = r@;
        let mut v: Vec<usize> = Vec::new();
        let mut b = 0;
        while b < n
            invariant h > 0, b <= n, forall|k: int| 0 <= k < v@.len() ==> #[trigger] v@[k] < b, forall|x: nat| #[trigger] wv(v@).contains(x) <==> x < b && touching(h as nat, a as nat, x),
            decreases n - b
        {
            let ghost v0 = v@;
            if touch(h, a, b) {
                v.push(b);
                proof {
                    assert forall|x: nat| #[trigger] wv(v@).contains(x) <==> x < b + 1 && touching(h as nat, a as nat, x) by {
                        assert(wv(v0).contains(x) <==> x < b && touching(h as nat, a as nat, x));
                        if wv(v@).contains(x) { let k = choose|k: int| 0 <= k < wv(v@).len() && wv(v@)[k] == x; if k < v0.len() { assert(wv(v0)[k] == x); } }
                        if wv(v0).contains(x) { let k = choose|k: int| 0 <= k < wv(v0).len() && wv(v0)[k] == x; assert(wv(v@)[k] == x); }
                        if x == b { assert(wv(v@)[v0.len() as int] == x); }
                    }
                }
            }
            b += 1;
        }
        r.push(v);
        proof {
            assert forall|c: int, b: nat| 0 <= c < a + 1 implies (#[trigger] wv(r@[c]@).contains(b) <==> b < n && touching(h as nat, c as nat, b)) by { if c < a { assert(r@[c] == r0[c]); assert(wv(r0[c]@).contains(b) <==> b < n && touching(h as nat, c as nat, b)); } }
            assert forall|c: int, k: int| 0 <= c < a + 1 && 0 <= k < r@[c]@.len() implies #[trigger] r@[c]@[k] < n by { if c < a { assert(r@[c] == r0[c]); assert(r0[c]@[k] < n); } }
        }
        a += 1;
    }
    proof { assert forall|c: int, b: nat| 0 <= c < nv(r@).len() implies (#[trigger] nv(r@)[c].contains(b) <==> b < w * h && touching(h as nat, c as nat, b)) by { assert(nv(r@)[c] == wv(r@[c]@)); } }
    r
}
fn get_buckets<'a>(bk: &'a Buckets, w: usize, h: usize, c: usize) -> (r: &'a Vec<Vec<usize>>)
    requires 0 < w, 0 < h
    ensures r@ == buckets_at(*bk, w as nat, h as nat, c as nat)
{
    let (x, y) = (c / h, c % h);
    let (ex, ey) = (x == 0 || x == w - 1, y == 0 || y == h - 1);
    if ex && ey { &bk.corner } else if ex || ey { &bk.edge } else { &bk.center }
}
proof fn buckets_covering(bk: Buckets, w: nat, h: nat, c: nat) requires buckets_ok(bk) ensures covering(buckets_at(bk, w, h, c)) {}
fn bucket_counts(bk: &Buckets, w: usize, h: usize) -> (r: Vec<usize>)
    requires 0 < w <= 8, 0 < h <= 8, buckets_ok(*bk)
    ensures nums_ok(r@, *bk, w as nat, h as nat), forall|c: int| 0 <= c < r@.len() ==> #[trigger] r@[c] > 0
{
    assert(w * h <= 64) by (nonlinear_arith) requires w <= 8, h <= 8;
    let mut r: Vec<usize> = Vec::new();
    while r.len() < w * h
        invariant 0 < w, 0 < h, w * h <= 64, buckets_ok(*bk), r@.len() <= w * h, forall|c: int| 0 <= c < r@.len() ==> #[trigger] r@[c] == buckets_at(*bk, w as nat, h as nat, c as nat).len() && r@[c] > 0,
        decreases w * h - r@.len()
    { let c = r.len(); proof { buckets_covering(*bk, w as nat, h as nat, c as nat); } r.push(get_buckets(bk, w, h, c).len()); }
    r
}
proof fn count_le(nums: Seq<usize>, i: nat)
    requires i <= nums.len(), forall|c: int| 0 <= c < nums.len() ==> #[trigger] nums[c] > 0
    ensures count(nums, i) <= count(nums, 0)
    decreases i
{ if i > 0 { count_le(nums, (i - 1) as nat); count_grows(nums, (i - 1) as nat); } }
// board_id, for the class after a symmetry.
fn image_code(ks: &Vec<usize>, nums: &Vec<usize>, g: &Sym, w: usize, h: usize, Ghost(bk): Ghost<Buckets>) -> (r: u64)
    requires digits_ok(bv(ks@), nums@), nums_ok(nums@, bk, w as nat, h as nat), sym_ok(*g, w as nat, h as nat), w <= 8, h <= 8, count(nums@, 0) <= u64::MAX, forall|c: int| 0 <= c < nums@.len() ==> #[trigger] nums@[c] > 0
    ensures r == code(image(bv(ks@), *g, w as nat, h as nat), nums@, 0)
{
    let ghost m = image(bv(ks@), *g, w as nat, h as nat);
    proof { image_digits(bv(ks@), nums@, bk, *g, w as nat, h as nat); }
    let mut r: u64 = 0;
    let mut i = nums.len();
    while i > 0
        invariant i <= nums@.len(), nums@.len() == w * h, ks@.len() == nums@.len(), m == image(bv(ks@), *g, w as nat, h as nat), digits_ok(m, nums@), r == code(m, nums@, i as nat), count(nums@, 0) <= u64::MAX,
            sym_ok(*g, w as nat, h as nat), w <= 8, h <= 8, forall|c: int| 0 <= c < nums@.len() ==> #[trigger] nums@[c] > 0,
        decreases i
    {
        i -= 1;
        let k = ks[moved_cell(g, w, h, i)];
        assert(m[i as int] == k);
        proof {
            code_small(m, nums@, i as nat);
            count_le(nums@, i as nat);
            assert(nums@[i as int] * r >= 0) by (nonlinear_arith);
        }
        r = k as u64 + nums[i] as u64 * r;
    }
    r
}
// is_canonical_board_id.
pub fn is_canonical(ks: &Vec<usize>, nums: &Vec<usize>, w: usize, h: usize, Ghost(bk): Ghost<Buckets>) -> (r: bool)
    requires digits_ok(bv(ks@), nums@), nums_ok(nums@, bk, w as nat, h as nat), w <= 8, h <= 8, count(nums@, 0) <= u64::MAX, forall|c: int| 0 <= c < nums@.len() ==> #[trigger] nums@[c] > 0
    ensures r == canonical(bv(ks@), nums@, w as nat, h as nat)
{
    let ghost k = bv(ks@);
    let me = image_code(ks, nums, &Sym { swap: false, fx: false, fy: false }, w, h, Ghost(bk));
    proof { assert(image(k, nth_sym(0), w as nat, h as nat) =~= k) by { assert forall|c: int| 0 <= c < k.len() implies #[trigger] moved(nth_sym(0), w as nat, h as nat, c as nat) == c by { coords(w as nat, h as nat, c as nat); } } }
    let mut i: usize = 0;
    while i < 8
        invariant i <= 8, k == bv(ks@), me == code(k, nums@, 0), digits_ok(k, nums@), nums_ok(nums@, bk, w as nat, h as nat), w <= 8, h <= 8, count(nums@, 0) <= u64::MAX, forall|c: int| 0 <= c < nums@.len() ==> #[trigger] nums@[c] > 0,
            forall|j: nat| j < i && sym_ok(#[trigger] nth_sym(j), w as nat, h as nat) ==> me <= code(image(k, nth_sym(j), w as nat, h as nat), nums@, 0),
        decreases 8 - i
    {
        let g = Sym { swap: i >= 4, fx: i % 2 == 1, fy: (i / 2) % 2 == 1 };
        assert(g == nth_sym(i as nat));
        if !g.swap || w == h {
            if image_code(ks, nums, &g, w, h, Ghost(bk)) < me { assert(sym_ok(g, w as nat, h as nat)); return false; }
        }
        i += 1;
    }
    proof { assert forall|g: Sym| sym_ok(g, w as nat, h as nat) implies code(k, nums@, 0) <= code(#[trigger] image(k, g, w as nat, h as nat), nums@, 0) by { every_sym(g); assert(sym_ok(nth_sym(sym_number(g)), w as nat, h as nat)); } }
    true
}
fn copy(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@
{
    let mut r: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.take(i as int),
        decreases v@.len() - i
    { r.push(v[i]); assert(r@ =~= v@.take(i + 1)); i += 1; }
    assert(r@ =~= v@);
    r
}
pub open spec fn class_is(cls: Cells, ks: Seq<nat>, bk: Buckets, w: nat, h: nat) -> bool { cls.len() == ks.len() && forall|c: int| 0 <= c < cls.len() ==> (#[trigger] cls[c])@ == buckets_at(bk, w, h, c as nat)[ks[c] as int]@ }
pub fn class_letters(bk: &Buckets, ks: &Vec<usize>, nums: &Vec<usize>, w: usize, h: usize) -> (r: Vec<Vec<usize>>)
    requires 0 < w, 0 < h, digits_ok(bv(ks@), nums@), nums_ok(nums@, *bk, w as nat, h as nat)
    ensures class_is(r@, bv(ks@), *bk, w as nat, h as nat)
{
    let mut r: Vec<Vec<usize>> = Vec::new();
    let mut c = 0;
    while c < ks.len()
        invariant 0 < w, 0 < h, digits_ok(bv(ks@), nums@), nums_ok(nums@, *bk, w as nat, h as nat), c <= ks@.len(), r@.len() == c, forall|d: int| 0 <= d < c ==> (#[trigger] r@[d])@ == buckets_at(*bk, w as nat, h as nat, d as nat)[bv(ks@)[d] as int]@,
        decreases ks@.len() - c
    {
        assert(bv(ks@)[c as int] < nums@[c as int]);
        r.push(copy(&get_buckets(bk, w, h, c)[ks[c]]));
        c += 1;
    }
    r
}

// ---------------------------------------------------------------------------
// The whole search.
pub struct Setup { pub trie: TrieN, pub words: usize, pub w: usize, pub h: usize, pub nbrs: Vec<Vec<usize>>, pub nums: Vec<usize>, pub total: u64 }

pub open spec fn setup_ok(s: Setup, dict: Dict, bk: Buckets) -> bool {
    0 < s.w <= 8 && 0 < s.h <= 8 && trie_ok(s.trie, dict, seq![]) && s.words == dict.len() && distinct_words(dict) && total_upto(dict, dict.len()) <= u32::MAX
        && is_grid(nv(s.nbrs@), s.w as nat, s.h as nat) && nbrs_ok(s.nbrs@) && s.nbrs@.len() == s.w * s.h
        && buckets_ok(bk) && nums_ok(s.nums@, bk, s.w as nat, s.h as nat) && (forall|c: int| 0 <= c < s.nums@.len() ==> #[trigger] s.nums@[c] > 0) && s.total == count(s.nums@, 0)
}
// The board is in the canonical class with this ID.
pub open spec fn in_class_id(bd: Seq<nat>, id: nat, s: Setup, bk: Buckets) -> bool {
    exists|ks: Seq<nat>| digits_ok(ks, s.nums@) && #[trigger] code(ks, s.nums@, 0) == id && canonical(ks, s.nums@, s.w as nat, s.h as nat) && fits(bd, ks, bk, s.w as nat, s.h as nat)
}
// Everything reported is a real board with its real score.
pub open spec fn all_real(out: Seq<Found>, nbrs: Seq<Seq<nat>>, dict: Dict, w: nat, h: nat, cutoff: nat) -> bool {
    forall|i: int| 0 <= i < out.len() ==> ({ let bd = bv((#[trigger] out[i]).board@); is_board(bd, w, h) && out[i].bound == boggle_score(nbrs, dict, bd) && out[i].bound >= cutoff })
}
proof fn listed_extends(new: Seq<Found>, old: Seq<Found>, bd: Seq<nat>)
    requires extends(new, old), listed(old, 0, bd)
    ensures listed(new, 0, bd)
{ let i = choose|i: int| 0 <= i < old.len() && bv((#[trigger] old[i]).board@) == bd; assert(new[i] == old[i]); }
// A board that fits the class is one of the class's picks.
proof fn fits_picks(bd: Seq<nat>, ks: Seq<nat>, cls: Cells, bk: Buckets, w: nat, h: nat) -> (b: Seq<nat>)
    requires fits(bd, ks, bk, w, h), class_is(cls, ks, bk, w, h)
    ensures picks(b, cls), letters(cls, b) == bd
{
    let b = Seq::new(bd.len(), |c: int| choose|j: nat| j < cls[c]@.len() && #[trigger] cls[c]@[j as int] == bd[c]);
    assert forall|c: int| 0 <= c < bd.len() implies b[c] < cls[c]@.len() && cls[c]@[#[trigger] b[c] as int] == bd[c] by {
        assert(in_bucket(buckets_at(bk, w, h, c as nat), ks[c], bd[c]));
        let v = buckets_at(bk, w, h, c as nat)[ks[c] as int]@;
        assert(cls[c]@ == v);
        let j = choose|j: int| 0 <= j < v.len() && #[trigger] v[j] == bd[c];
        assert(cls[c]@[j as nat as int] == bd[c]);
    }
    assert(letters(cls, b) =~= bd);
    b
}
fn to_letters(cls: &Vec<Vec<usize>>, b: &Vec<usize>) -> (r: Vec<usize>)
    requires picks(bv(b@), cls@)
    ensures bv(r@) == letters(cls@, bv(b@))
{
    let mut r: Vec<usize> = Vec::new();
    let mut c = 0;
    while c < b.len()
        invariant picks(bv(b@), cls@), c <= b@.len(), r@.len() == c, forall|d: int| 0 <= d < c ==> #[trigger] r@[d] == letters(cls@, bv(b@))[d],
        decreases b@.len() - c
    { assert(bv(b@)[c as int] < cls@[c as int]@.len()); r.push(cls[c][b[c]]); c += 1; }
    assert(bv(r@) =~= letters(cls@, bv(b@)));
    r
}
// Keep the boards that really score at least the cutoff.
fn keep_real(found: &Vec<Found>, cls: &Vec<Vec<usize>>, s: &Setup, cutoff: u32, out: &mut Vec<Found>, Ghost(dict): Ghost<Dict>, Ghost(bk): Ghost<Buckets>)
    requires setup_ok(*s, dict, bk), all_real(old(out)@, nv(s.nbrs@), dict, s.w as nat, s.h as nat, cutoff as nat), cls@.len() == s.w * s.h,
        forall|c: int, i: int| 0 <= c < cls@.len() && 0 <= i < cls@[c]@.len() ==> #[trigger] cls@[c]@[i] < 26,
        forall|i: int| 0 <= i < found@.len() ==> picks(bv((#[trigger] found@[i]).board@), cls@),
    ensures extends(final(out)@, old(out)@), all_real(final(out)@, nv(s.nbrs@), dict, s.w as nat, s.h as nat, cutoff as nat),
        forall|b: Seq<nat>| #[trigger] listed(found@, 0, b) && boggle_score(nv(s.nbrs@), dict, letters(cls@, b)) >= cutoff ==> listed(final(out)@, 0, letters(cls@, b)),
{
    let ghost out0 = out@;
    let ghost g = nv(s.nbrs@);
    let mut i = 0;
    while i < found.len()
        invariant setup_ok(*s, dict, bk), g == nv(s.nbrs@), all_real(out@, g, dict, s.w as nat, s.h as nat, cutoff as nat), extends(out@, out0), cls@.len() == s.w * s.h, i <= found@.len(),
            forall|c: int, i: int| 0 <= c < cls@.len() && 0 <= i < cls@[c]@.len() ==> #[trigger] cls@[c]@[i] < 26,
            forall|i: int| 0 <= i < found@.len() ==> picks(bv((#[trigger] found@[i]).board@), cls@),
            forall|j: int| 0 <= j < i && boggle_score(g, dict, letters(cls@, bv((#[trigger] found@[j]).board@))) >= cutoff ==> listed(out@, 0, letters(cls@, bv(found@[j].board@))),
        decreases found@.len() - i
    {
        let ghost out1 = out@;
        let ghost b = bv(found@[i as int].board@);
        assert(picks(b, cls@));
        let bd = to_letters(cls, &found[i].board);
        let ghost m = bv(bd@);
        assert(is_board(m, s.w as nat, s.h as nat)) by { assert forall|c: int| 0 <= c < m.len() implies #[trigger] m[c] < 26 by { assert(b[c] < cls@[c]@.len()); assert(m[c] == cls@[c]@[b[c] as int]); } }
        assert(bd@.len() == m.len());
        let score = score_board(&s.trie, s.words, &s.nbrs, &bd, Ghost(dict));
        if score >= cutoff {
            out.push(Found { bound: score, board: bd });
            assert(bv(out@[out1.len() as int].board@) == m);
        }
        proof {
            assert(extends(out@, out1));
            assert forall|j: int| 0 <= j < i + 1 && boggle_score(g, dict, letters(cls@, bv((#[trigger] found@[j]).board@))) >= cutoff implies listed(out@, 0, letters(cls@, bv(found@[j].board@))) by { if j < i { listed_extends(out@, out1, letters(cls@, bv(found@[j].board@))); } }
            assert forall|k: int| 0 <= k < out@.len() implies ({ let bd = bv((#[trigger] out@[k]).board@); is_board(bd, s.w as nat, s.h as nat) && out@[k].bound == boggle_score(g, dict, bd) && out@[k].bound >= cutoff }) by { if k < out1.len() { assert(out@[k] == out1[k]); } }
        }
        i += 1;
    }
}
// One board class. Returns false if it had to give up.
// ---------------------------------------------------------------------------
// A split order for each class, as in split_order_for_class. Splitting a cell early multiplies the
// work below it by its number of letters, so this puts off the cells with 12 rare consonants. The
// rule was only tuned for 4x4 boards with these three buckets on the middle and edges, and any
// other class gets the standard order. Nothing about the rule matters to the proof: its answer
// is checked, and the search is right for any order.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind { Vowels, Common, Rare, Other }
fn kind_of(letters: &Vec<usize>) -> Kind {
    let mut m: u32 = 0;
    let mut i = 0;
    while i < letters.len() decreases letters@.len() - i { if letters[i] >= 26 { return Kind::Other; } m = m | (1u32 << (letters[i] as u32)); i += 1; }
    // aeijou, hklnrsty and bcdfgmpqvwxz
    if m == 0x0010_4311 { Kind::Vowels } else if m == 0x010e_2c80 { Kind::Common } else if m == 0x02e1_906e { Kind::Rare } else { Kind::Other }
}
fn is_middle(c: usize) -> bool { c == 5 || c == 6 || c == 9 || c == 10 }
fn is_corner(c: usize) -> bool { c == 0 || c == 3 || c == 12 || c == 15 }
// Add the cells of one kind, in the standard order.
fn add_kind(order: &Vec<usize>, kinds: &Vec<Kind>, vowels: bool, common: bool, middle: bool, out: &mut Vec<usize>) {
    let mut i = 0;
    while i < order.len()
        decreases order@.len() - i
    {
        let c = order[i];
        if c < kinds.len() && !is_corner(c) && is_middle(c) == middle {
            let wanted = match kinds[c] { Kind::Vowels => vowels, Kind::Common => common, _ => !vowels && !common };
            if wanted { out.push(c); }
        }
        i += 1;
    }
}
fn order_by_rule(cls: &Vec<Vec<usize>>, order: &Vec<usize>) -> (r: Option<Vec<usize>>)
{
    if cls.len() != 16 || order.len() != 16 { return None; }
    let mut kinds: Vec<Kind> = Vec::new();
    let mut vowels = 0;
    while kinds.len() < 16
        invariant kinds@.len() <= 16, cls@.len() == 16, vowels <= kinds@.len(),
        decreases 16 - kinds@.len()
    {
        let c = kinds.len();
        let k = kind_of(&cls[c]);
        if !is_corner(c) { match k { Kind::Other => { return None; } Kind::Vowels => { vowels += 1; } _ => {} } }
        kinds.push(k);
    }
    // With more vowel cells than this, the standard order is usually faster.
    if vowels > 6 { return None; }
    let mut out: Vec<usize> = Vec::new();
    let mut edges: Vec<usize> = Vec::new();
    add_kind(order, &kinds, true, false, true, &mut out);
    add_kind(order, &kinds, false, true, true, &mut out);
    add_kind(order, &kinds, true, false, false, &mut edges);
    add_kind(order, &kinds, false, true, false, &mut edges);
    let mut i = 0;
    while i < edges.len()
        decreases edges@.len() - i
    {
        if i == 2 { add_kind(order, &kinds, false, false, true, &mut out); }
        out.push(edges[i]);
        i += 1;
    }
    if edges.len() <= 2 { add_kind(order, &kinds, false, false, true, &mut out); }
    add_kind(order, &kinds, false, false, false, &mut out);
    i = 0;
    while i < order.len()
        decreases order@.len() - i
    { if is_corner(order[i]) { out.push(order[i]); } i += 1; }
    Some(out)
}
// Check that a list has every cell once.
fn check_order(order: &Vec<usize>, n: usize) -> (r: Option<Ghost<Seq<nat>>>)
    ensures r is Some ==> is_order(order@, r->0@) && order@.len() == n
{
    if order.len() != n { return None; }
    let mut pos: Vec<usize> = vec![0; n];
    let mut i = 0;
    while i < n
        invariant i <= n, order@.len() == n, pos@.len() == n,
        decreases n - i
    { if order[i] >= n { return None; } pos.set(order[i], i); i += 1; }
    i = 0;
    while i < n
        invariant i <= n, order@.len() == n, pos@.len() == n, forall|j: int| 0 <= j < i ==> #[trigger] order@[j] < n && pos@[order@[j] as int] == j, forall|c: int| 0 <= c < i ==> #[trigger] pos@[c] < n && order@[pos@[c] as int] == c,
        decreases n - i
    {
        if order[i] >= n || pos[order[i]] != i || pos[i] >= n || order[pos[i]] != i { return None; }
        i += 1;
    }
    let ghost ps = bv(pos@);
    assert forall|c: int| 0 <= c < ps.len() implies #[trigger] ps[c] < ps.len() && order@[ps[c] as int] == c by { assert(pos@[c] < n); }
    Some(Ghost(ps))
}
// The order to use for a class. Ties follow `order`.
pub fn order_for_class(cls: &Vec<Vec<usize>>, order: &Vec<usize>, Ghost(ps): Ghost<Seq<nat>>) -> (r: (Vec<usize>, Ghost<Seq<nat>>))
    requires is_order(order@, ps)
    ensures is_order(r.0@, r.1@), r.0@.len() == order@.len()
{
    if let Some(best) = order_by_rule(cls, order) {
        if let Some(p) = check_order(&best, order.len()) { return (best, p); }
    }
    (copy(order), Ghost(ps))
}

// Search one class, if it's canonical. With `per_class`, 4x4 classes get their own split orders.
pub fn search_class(id: u64, s: &Setup, bk: &Buckets, order: &Vec<usize>, cutoff: u32, switchover: u32, dedup: bool, index_min: usize, per_class: bool, out: &mut Vec<Found>, Ghost(dict): Ghost<Dict>, Ghost(ps): Ghost<Seq<nat>>) -> (ok: bool)
    requires setup_ok(*s, dict, *bk), is_order(order@, ps), order@.len() == s.w * s.h, all_real(old(out)@, nv(s.nbrs@), dict, s.w as nat, s.h as nat, cutoff as nat)
    ensures extends(final(out)@, old(out)@), all_real(final(out)@, nv(s.nbrs@), dict, s.w as nat, s.h as nat, cutoff as nat),
        ok ==> forall|bd: Seq<nat>| #[trigger] in_class_id(bd, id as nat, *s, *bk) && boggle_score(nv(s.nbrs@), dict, bd) >= cutoff ==> listed(final(out)@, 0, bd),
{
    let (w, h) = (s.w, s.h);
    let ghost out0 = out@;
    let ks = digits(id, &s.nums);
    let ghost k = bv(ks@);
    if !is_canonical(&ks, &s.nums, w, h, Ghost(*bk)) { return true; }
    let cls = class_letters(bk, &ks, &s.nums, w, h);
    proof {
        assert forall|c: int| 0 <= c < cls@.len() implies (#[trigger] cls@[c])@.len() <= 32 && forall|i: int| 0 <= i < cls@[c]@.len() ==> #[trigger] cls@[c]@[i] < 26 by {
            buckets_covering(*bk, w as nat, h as nat, c as nat);
            assert(k[c] < s.nums@[c]);
            let v = buckets_at(*bk, w as nat, h as nat, c as nat)[k[c] as int];
            assert(cls@[c]@ == v@);
        }
    }
    let (order, Ghost(ps)) = if per_class && w == 4 && h == 4 { order_for_class(&cls, order, Ghost(ps)) } else { (copy(order), Ghost(ps)) };
    match break_class_fast(&s.trie, s.words, &s.nbrs, &cls, &order, cutoff, switchover, dedup, index_min, Ghost(dict), Ghost(ps)) {
        None => false,
        Some(found) => {
            keep_real(&found, &cls, s, cutoff, out, Ghost(dict), Ghost(*bk));
            proof {
                assert forall|bd: Seq<nat>| #[trigger] in_class_id(bd, id as nat, *s, *bk) && boggle_score(nv(s.nbrs@), dict, bd) >= cutoff implies listed(out@, 0, bd) by {
                    let ks2 = choose|ks: Seq<nat>| digits_ok(ks, s.nums@) && #[trigger] code(ks, s.nums@, 0) == id && canonical(ks, s.nums@, w as nat, h as nat) && fits(bd, ks, *bk, w as nat, h as nat);
                    assert(ks2 == k);
                    let b = fits_picks(bd, k, cls@, *bk, w as nat, h as nat);
                    assert(listed(found@, 0, b));
                }
            }
            true
        }
    }
}
// Checks the buckets, and gives up if they miss a letter or make too many classes to number.
pub fn set_up(dict: &Vec<(Vec<usize>, u32)>, w: usize, h: usize, bk: &Buckets) -> (r: Option<Setup>)
    requires 0 < w <= 8, 0 < h <= 8, dict_ok(dict@), distinct_words(dv(dict@))
    ensures r is Some ==> setup_ok(r->0, dv(dict@), *bk) && r->0.w == w && r->0.h == h
{
    if !is_covering(&bk.center) || !is_covering(&bk.edge) || !is_covering(&bk.corner) { return None; }
    let nums = bucket_counts(bk, w, h);
    match total_classes(&nums) {
        None => None,
        Some(total) => { let trie = make_trie(dict); let nbrs = grid(w, h); Some(Setup { trie, words: dict.len(), w, h, nbrs, nums, total }) }
    }
}
// Up to symmetry, the list has the board.
pub open spec fn listed_up_to_symmetry(out: Seq<Found>, bd: Seq<nat>, w: nat, h: nat) -> bool { exists|g: Sym| sym_ok(g, w, h) && listed(out, 0, #[trigger] image(bd, g, w, h)) }
// The theorem for the whole board size, if every class has been searched. It doesn't matter
// what order they're searched in or on which machine.
pub proof fn all_classes_find_everything(out: Seq<Found>, s: Setup, dict: Dict, bk: Buckets, cutoff: nat)
    requires setup_ok(s, dict, bk), forall|id: nat, bd: Seq<nat>| id < s.total && #[trigger] in_class_id(bd, id, s, bk) && boggle_score(nv(s.nbrs@), dict, bd) >= cutoff ==> listed(out, 0, bd)
    ensures forall|bd: Seq<nat>| is_board(bd, s.w as nat, s.h as nat) && boggle_score(nv(s.nbrs@), dict, bd) >= cutoff ==> #[trigger] listed_up_to_symmetry(out, bd, s.w as nat, s.h as nat)
{
    let (w, h) = (s.w as nat, s.h as nat);
    assert forall|bd: Seq<nat>| is_board(bd, w, h) && boggle_score(nv(s.nbrs@), dict, bd) >= cutoff implies #[trigger] listed_up_to_symmetry(out, bd, w, h) by {
        let (g, ks) = classes_cover_every_board(bd, s.nums@, bk, w, h);
        let id = code(ks, s.nums@, 0);
        code_small(ks, s.nums@, 0);
        symmetry_keeps_score(nv(s.nbrs@), dict, bd, g, w, h);
        assert(in_class_id(image(bd, g, w, h), id, s, bk));
    }
}
// Every board of this size that scores at least the cutoff is listed, up to rotation and
// reflection. Everything listed is a board that scores that much, with its real score.
pub fn find_boards(dict: &Vec<(Vec<usize>, u32)>, w: usize, h: usize, bk: &Buckets, order: &Vec<usize>, cutoff: u32, switchover: u32, dedup: bool, index_min: usize, per_class: bool, Ghost(ps): Ghost<Seq<nat>>) -> (r: Option<Vec<Found>>)
    requires 0 < w <= 8, 0 < h <= 8, dict_ok(dict@), distinct_words(dv(dict@)), is_order(order@, ps), order@.len() == w * h
    ensures r is Some ==> exists|nbrs: Seq<Seq<nat>>| #[trigger] is_grid(nbrs, w as nat, h as nat) && all_real(r->0@, nbrs, dv(dict@), w as nat, h as nat, cutoff as nat)
        && forall|bd: Seq<nat>| is_board(bd, w as nat, h as nat) && boggle_score(nbrs, dv(dict@), bd) >= cutoff ==> #[trigger] listed_up_to_symmetry(r->0@, bd, w as nat, h as nat),
{
    let ghost d = dv(dict@);
    match set_up(dict, w, h, bk) {
        None => None,
        Some(s) => {
            let mut out: Vec<Found> = Vec::new();
            let mut id: u64 = 0;
            while id < s.total
                invariant setup_ok(s, d, *bk), s.w == w, s.h == h, id <= s.total, is_order(order@, ps), order@.len() == w * h, all_real(out@, nv(s.nbrs@), d, w as nat, h as nat, cutoff as nat),
                    forall|i: nat, bd: Seq<nat>| i < id && #[trigger] in_class_id(bd, i, s, *bk) && boggle_score(nv(s.nbrs@), d, bd) >= cutoff ==> listed(out@, 0, bd),
                decreases s.total - id
            {
                let ghost out0 = out@;
                if !search_class(id, &s, bk, order, cutoff, switchover, dedup, index_min, per_class, &mut out, Ghost(d), Ghost(ps)) { return None; }
                proof { assert forall|i: nat, bd: Seq<nat>| i < id + 1 && #[trigger] in_class_id(bd, i, s, *bk) && boggle_score(nv(s.nbrs@), d, bd) >= cutoff implies listed(out@, 0, bd) by { if i < id { listed_extends(out@, out0, bd); } } }
                id += 1;
            }
            proof { all_classes_find_everything(out@, s, d, *bk, cutoff as nat); }
            Some(out)
        }
    }
}
}
