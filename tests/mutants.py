#!/usr/bin/env python3
"""Break the code or its contract in several ways and check that Verus rejects each one.

Pass module names to only break those, e.g. "score solve".
"""

import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERUS = os.environ.get("VERUS", "verus")
SOURCES = {name: (ROOT / f"src/{name}.rs").read_text() for name in ("trees", "arena", "breaker", "build", "fastbuild", "dedup", "score", "solve")}

# name -> (original text, replacement). The original must occur exactly once.
TREES = {
    # The tree model
    "merge_drops_points": ("points: x.points + y.points", "points: x.points"),
    "merge_drops_child": ("(None, o) => o } } else", "(None, o) => None } } else"),
    "search_prunes_at_equal": ("if bound(s) < cutoff { false }", "if bound(s) <= cutoff { false }"),
    # orderly_bound
    "skip_at_equal": ("if points + other + lb[l] >= cutoff {", "if points + other + lb[l] > cutoff {"),
    "no_truncate": ("s.truncate(sizes[c]);", ""),
    "pending_keeps_points": ("other + lb[l] - lp[l], d + 1", "other + lb[l], d + 1"),
    "pending_keeps_cell": ("let other = pending - cell_bound;", "let other = pending;"),
    "last_letter_missed": ("let (lp, lb, cell_bound) = letter_sums(&st);\n    let other = pending - cell_bound;\n    let mut l: usize = 0;\n    while l < class[cell]\n", "let (lp, lb, cell_bound) = letter_sums(&st);\n    let other = pending - cell_bound;\n    let mut l: usize = 0;\n    while l + 1 < class[cell]\n"),
    "wrong_letter_recorded": ("choices.set(cell, l);\n            let ghost ch1", "choices.set(cell, 0);\n            let ghost ch1"),
    # Merging and forcing
    "force_keeps_the_cell": ("let k = if i == cell {", "let k = if i == cell && i != cell {"),
    "force_drops_other_cells": ("Rc::new(merge_sums(&k, &w, Ghost(cells)))", "k"),
    "merge_skips_bound_update": ("let after = before - c.bound - d.bound + e.bound;", "let after = before;"),
    "merge_takes_min_bound": ("if kb > bound {", "if kb < bound {"),
    "force_keeps_top_bound": ("bound: s.bound - top.bound", "bound: s.bound"),
    # The breaker
    "breaker_prunes_at_equal": ("if tree.bound < cutoff {", "if tree.bound <= cutoff {"),
    "breaker_forces_wrong_letter": ("force_cell(tree, cell, l, Ghost(n))", "force_cell(tree, cell, 0, Ghost(n))"),
    "breaker_starts_too_deep": ("bound_rest(tree, d, order", "bound_rest(tree, order.len(), order"),
    # Preconditions that the theorem needs
    "not_orderly": ("is_order(order@, pos), orderly(rsv(tree), pos, 0),", "is_order(order@, pos),"),
    "cached_bound_unchecked": ("s.bound == bound(sv(s)) && forall", "forall"),
    "no_overflow_limit": ("cutoff <= points + pending <= u32::MAX,", "cutoff <= points + pending,"),
}
ARENA = {
    # Storage
    "points_overflow_header": ("    if points > 0xffff { return None; }\n    proof { few_ones(all); }", "    proof { few_ones(all); }"),
    "built_points_overflow_header": ("    if points > 0xffff { return None; }\n    proof {\n", "    proof {\n"),
    "mask_overlaps_points": ("fill(ar, at + 1, (points << 16) | mask,", "fill(ar, at + 1, (points << 15) | mask,"),
    "children_left_on_scratch": ("    scratch.truncate(from);\n", ""),
    "child_not_copied": ("    let mut k = from;", "    let mut k = if from < n { from + 1 } else { from };"),
    "leaf_off_by_one": ("return Some(points * 2); }", "return Some(points * 2 + 2); }"),
    "big_leaf_shared": ("points <= LEAVES { return", "points <= LEAVES + 1 { return"),
    "not_enough_room": ("let end = at + 2 + n as usize;", "let end = at + 1 + n as usize;"),
    "array_not_lengthened": ("if end > ar.v.len() && !lengthen(&mut ar.v, end) { return None; }", ""),
    "room_taken_by_next_node": ("    ar.tip = end;\n", ""),
    "index_overflow": ("if at > u32::MAX as usize { return None; }", ""),
    "rewind_keeps_tip": ("    ar.tip = tip;\n", ""),
    # Merging and forcing
    "merge_drops_points": ("let points = (ha >> 16) + (hb >> 16);", "let points = ha >> 16;"),
    "merge_forgets_second_mask": ("    let all = am | bm;\n    let ghost (wa, wb) = (kw(ar0.v@, a as nat, ones(am)), kw(ar0.v@, b as nat, ones(bm)));\n    proof { merge_start", "    let all = am;\n    let ghost (wa, wb) = (kw(ar0.v@, a as nat, ones(am)), kw(ar0.v@, b as nat, ones(bm)));\n    proof { merge_start"),
    "merge_skips_bound_update": ("bnd = bnd - cb - db + eb;", ""),
    "merge_stops_early": ("    while rest != 0\n        invariant\n            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a)", "    while rest > 1\n        invariant\n            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a)"),
    "merge_takes_min_bound": ("if kb > bnd {", "if kb < bnd {"),
    "merge_wrong_letter": ("let e = merge_sums(ar, wj, wk)?;", "let e = merge_sums(ar, wj, wj)?;"),
    "force_keeps_the_cell": ("(if k >= skip { 1 } else { 0 })", "0"),
    "force_skips_wrong_child": ("(if k >= skip { 1 } else { 0 })", "(if k > skip { 1 } else { 0 })"),
    "wrong_rank": ("let k = (m & ((1u32 << c) - 1)).count_ones()", "let k = (m & (((1u32 << c) - 1) >> 1)).count_ones()"),
    "missing_child_found": ("if (m >> c) & 1 == 0 { return None; }", ""),
    "leaf_header_swapped": ("        v.push(p);\n        v.push(p << 16);", "        v.push(p << 16);\n        v.push(p);"),
    "force_keeps_the_bit": ("let keep = cs & !(1u32 << cell);", "let keep = cs;"),
    "force_keeps_top_bound": ("bnd - tb, Ghost(m)", "bnd, Ghost(m)"),
    "force_drops_the_rest": ("let r = merge_sums(ar, k, w)?;", "let r = k;"),
}
BREAKER = {
    "index_used_for_later_cells": ("            rest = None;\n", ""),
    "index_with_wrong_letters": ("(choices[c0], choices[c1])", "(choices[c1], choices[c0])"),
    "index_used_early": ("if next == 2 {", "if next == 1 {"),
    "bound_added_twice": ("total = total + ar.v[c as usize];", "total = total + ar.v[c as usize] + ar.v[c as usize];"),
    "wrong_child": ("rest = rest & (rest - 1);\n        }\n        proof { nothing_left(ls", "rest = rest & (rest - 1);\n            j -= 1;\n        }\n        proof { nothing_left(ls"),
    "letter_points_forgotten": ("lp[l] = lp[l] + (ar.v[k as usize + 1] >> 16);", ""),
    "wrong_stack": ("stacks[cell].push(w);", "stacks[0].push(w);"),
    "no_truncate": ("stacks[c].truncate(sizes[c]);", ""),
    "skip_at_equal": ("if points + other + lb[l] >= cutoff {", "if points + other + lb[l] > cutoff {"),
    "pending_keeps_cell": ("let other = pending - cell_bound;", "let other = pending;"),
    "wrong_letter_pushed": ("push_letter_kids(ar, &st, l as u32,", "push_letter_kids(ar, &st, 0,"),
    "prunes_at_equal": ("if bnd < cutoff {", "if bnd <= cutoff {"),
    "frees_too_much": ("rewind(ar, tip, Ghost(ar0));", "rewind(ar, tip - 1, Ghost(ar0));"),
    "frees_nothing": ("rewind(ar, tip, Ghost(ar0));", ""),
    "stops_early_quietly": ("if !ok { return false; }", "if !ok { return true; }"),
}
FASTBUILD = {
    "index_without_dedup": ("let index = if dedup && order.len() >= 2", "let index = if order.len() >= 2"),
    "index_for_wrong_cells": ("Some((order[0], order[1], index_min))", "Some((order[1], order[0], index_min))"),
    # Packing
    "bytes_overlap": ("encode_push(key, d, q, codes);", "encode_push(key, d, q, codes); }\n            if k > 0 { k -= 1; }\n            proof {"),
    "path_in_wrong_order": ("((d as u128) << ((120 - 8 * k) as u128));", "((d as u128) << ((8 * k) as u128));"),
    "too_many_cells": ("if cls.len() > 16 { return None; }", ""),
    "too_many_letters": ("if codes.len() + n > 255 { return None; }", ""),
    "codes_overlap": ("base.push(start);", "base.push(start / 2);"),
    # The search
    "cell_used_twice": ("if (used >> (c as u32)) & 1 == 0 {", "if true {"),
    "cell_not_marked_used": ("let used = used | (1u32 << (idx as u32));", ""),
    "cell_left_used": ("                at[o] = 0;\n", ""),
    "last_neighbor_missed": ("    while k < n\n        invariant cx.ok()", "    while k + 1 < n\n        invariant cx.ok()"),
    "last_letter_missed": ("    while j < n\n        invariant cx.ok()", "    while j + 1 < n\n        invariant cx.ok()"),
    "too_many_neighbors": ("near.len() > 8 || ", ""),
    "neighbor_truncated": ("if near[k] > 255 { return None; } ", ""),
    "letter_truncated": ("if cls[k] > 255 { return None; } ", ""),
    "id_truncated": ("    if words > u32::MAX as usize { return None; }\n", ""),
    # The list
    "swap_loses_one": ("    v[j] = x;\n", "    v[j] = y;\n"),
    "drops_same_path": ("{ a.key == b.key && a.id == b.id && a.points == b.points }", "{ a.key == b.key }"),
    "drops_too_many": ("    v.truncate(w);", "    v.truncate(w - 1);"),
    # Building the tree
    "bit_not_set": ("mask = mask | (1u32 << (cell as u32));", ""),
    "letter_bit_not_set": ("mask = mask | (1u32 << (l as u32));", ""),
    "order_unchecked": ("if (cell as u32) < next { return None; }", ""),
    "letter_order_unchecked": ("if (l as u32) < next { return None; }", ""),
    "end_of_path_ignored": ("if t == 0 || t > codes.len() { return None; }", "if t == 0 { p = p + 1; continue; }"),
    "points_overflow": ("if here > LIMIT - points { return None; }", ""),
    "bound_overflow": ("if cb > LIMIT - bnd { return None; }", ""),
    "choice_adds_bounds": ("if kb > bnd { bnd = kb; }", "bnd = kb;"),
    "byte_skipped": ("build_sum(ar, scratch, recs, p, e, i + 1, codes,", "build_sum(ar, scratch, recs, p, e, i, codes,"),
    "run_too_long": ("while e < b && byte(recs[e].key, i) == t", "while e < b"),
}
DEDUP = {
    # Taking paths out of a tree
    "take_keeps_points": ("        points -= here;\n", ""),
    "take_ignores_leftover_paths": ("    if p < b { return None; }\n    proof {\n        nothing_left(old_cells", "    proof {\n        nothing_left(old_cells"),
    "take_keeps_the_old_child": ("scratch.push(c);", "scratch.push(k);"),
    "take_keeps_the_old_letter": ("scratch.push(kid);", "scratch.push(k);"),
    "take_drops_any_letter": ("if e > p && kid == 0 {", "if kid == 0 || e > p {"),
    "take_bound_too_low": ("if kb > bnd { bnd = kb; }", "if kb < bnd { bnd = kb; }"),
    "take_wrong_cell": ("codes[u - 1].0 as u32 == cell }", "codes[u - 1].0 as u32 >= cell }"),
    "take_wrong_letter": ("if codes[u - 1].1 as u32 == l {", "if codes[u - 1].1 as u32 >= l {"),
    # Listing which paths can go
    "cut_wrong_byte": ("let one = cut_out(core, k);", "let one = cut_out(core, 0);"),
    "path_beats_itself": ("if !equal || (a.id as usize) < i {", "if !equal || (a.id as usize) <= i {"),
    "longer_path_wins": ("    if b0 != 0 || b1 != 0 { find_mates(group, core, i, b0, b1, true,", "    if b0 != 0 || b1 != 0 { find_mates(group, core, i, b0, b1, false,"),
    "clash_on_first_cell": ("if fits_guard(a0, b0) && fits_guard(a1, b1) {", "if fits_guard(a1, b1) {"),
    "clash_on_second_cell": ("if fits_guard(a0, b0) && fits_guard(a1, b1) {", "if fits_guard(a0, b0) {"),
    "condition_forgotten": ("if b0 != 0 { 0u8 } else { a0 as u8 }", "0u8"),
    "other_words_count": ("if i >= n || kept[i].id as usize != w { return None; }\n                let (g0", "if i >= n { return None; }\n                let (g0"),
    "path_listed_twice": ("kept[i].id as usize != w || i < next {", "kept[i].id as usize != w {"),
    "wrong_points_listed": ("id: g0 * 256 + g1, points: kept[i].points }", "id: g0 * 256 + g1, points: 1 }"),
    "whole_path_listed": ("group.push(Rec { key, id", "group.push(Rec { key: kept[i].key, id"),
    # Dropping them
    "dropped_twice": (" && mark[p] != stamp {", " {"),
    "condition_unchecked": ("if (e.g0 == 0 || e.g0 as u32 == d0) && (e.g1", "if (e.g1"),
    "path_not_in_tree": ("if (b0 == 0 || b0 == d0) && (b1", "if (b1"),
    "wrong_code": ("if codes[base + l].0 as usize != c || codes[base + l].1 as usize != l { return None; }", ""),
    # A false claim: dropping paths leaves every score alone
    "dropping_is_exact": ("==> low <= score(final(ar).sum(r->0), b) <= score(old(ar).sum(tree), b)", "==> low <= score(final(ar).sum(r->0), b) == score(old(ar).sum(tree), b)"),
}
BUILD = {
    # The trie and add_word
    "trie_overwrites_points": ("points: t.points + points, id", "points: points, id"),
    "add_word_keeps_bound": ("bound: s.bound + pts, kids", "bound: s.bound, kids"),
    "add_word_takes_min_bound": ("if k.bound > before {", "if k.bound < before {"),
    "add_word_counts_cell_twice": ("s.bound - before + e.bound", "s.bound + e.bound"),
    "no_overflow_check": ("if r.points > u32::MAX - root.bound { return None; }", ""),
    # The search
    "path_sorted_backwards": ("out[i - 1].0 }] > pos[x.0]", "out[i - 1].0 }] < pos[x.0]"),
    "cell_used_twice": ("if !used(choices, c) {", "if true {"),
    "last_neighbor_missed": ("while k < near.len()", "while k + 1 < near.len()"),
    "last_letter_missed": ("while j < here.len()", "while j + 1 < here.len()"),
    "wrong_trie_child": ("match trie_child(t, l) {", "match trie_child(t, j) {"),
    "letter_instead_of_index": ("choices.push((idx, j));", "choices.push((idx, l));"),
    "path_not_popped": ("choices.pop();", ""),
    "one_point_words_lost": ("if t.points > 0 {", "if t.points > 1 {"),
    # Dropping repeats
    "repeats_ignore_word": ("let mine = &seen[r.id];", "let mine = &seen[0];"),
    "repeats_ignore_letters": ("if a[i].0 != b[i].0 || a[i].1 != b[i].1 {", "if a[i].0 != b[i].0 {"),
    # False claims
    "dedup_is_exact": ("(!dedup ==> score(s, b) == multi_score(", "(score(s, b) == multi_score("),
    "tree_is_never_too_big": ("r is Some ==> ({\n        let s = sv(r->0);", "r is Some && ({\n        let s = sv(r->0);"),
}
SCORE = {
    "repeats_score_again": ("&& !seen[r.id] {", "{"),
    "word_not_marked": ("seen.set(r.id, true);", ""),
    "repeated_dictionary_words": ("i < dict.len() && 0 <= j < dict.len() && (#[trigger] dict[i]).0 == (#[trigger] dict[j]).0 ==> i == j", "i < dict.len() && 0 <= j < dict.len() && (#[trigger] dict[i]).0 == (#[trigger] dict[j]).0 ==> true"),
}
SOLVE = {
    # Split orders
    "order_unchecked": ("if order[i] >= n || pos[order[i]] != i || pos[i] >= n || order[pos[i]] != i { return None; }", ""),
    "order_repeats_a_cell": ("if order[i] >= n || pos[order[i]] != i || pos", "if order[i] >= n || pos"),
    "short_order": ("    if order.len() != n { return None; }\n", ""),
    # Symmetry
    "wrong_flip": ("let x = if g.fx { w - 1 - x }", "let x = if g.fy { w - 1 - x }"),
    "swap_any_board": ("if !g.swap || w == h {", "if true {"),
    "swaps_not_tried": ("while i < 8\n", "while i < 4\n"),
    "canonical_is_strict": ("Ghost(bk)) < me", "Ghost(bk)) <= me"),
    "canonical_is_largest": ("Ghost(bk)) < me", "Ghost(bk)) > me"),
    "swap_keeps_score_anywhere": ("{ g.swap ==> w == h }", "{ true }"),
    # Classes
    "missing_letter_allowed": ("if !yes { return false; }", ""),
    "last_letter_unchecked": ("while l < 26\n", "while l < 25\n"),
    "corner_buckets_unchecked": ("|| !is_covering(&bk.corner)", ""),
    "wrong_buckets": ("if ex && ey { &bk.corner }", "if ex && ey { &bk.edge }"),
    "digits_in_wrong_base": ("left = left / n;", "left = left / (n + 1);"),
    # The search
    "touches_itself": ("    a != b && (if ax", "    (if ax"),
    "last_class_missed": ("while id < s.total", "while id + 1 < s.total"),
    "class_skipped_on_failure": ("Ghost(ps)) { return None; }", "Ghost(ps)) { }"),
    "cutoff_not_met": ("if score >= cutoff {", "if score > cutoff {"),
    "multiboggle_score_reported": ("Found { bound: score, board: bd }", "Found { bound: found[i].bound, board: bd }"),
    # A false claim: the board itself is listed, not only an image of it
    "listed_as_is": ("sym_ok(g, w, h) && listed(out, 0, #[trigger] image(bd, g, w, h))", "sym_ok(g, w, h) && listed(out, 0, #[trigger] image(bd, g, w, h)) && listed(out, 0, bd)"),
}
GROUPS = {"trees": TREES, "arena": ARENA, "breaker": BREAKER, "build": BUILD, "fastbuild": FASTBUILD, "dedup": DEDUP, "score": SCORE, "solve": SOLVE}
MUTANTS = {
    f"{module}/{name}": (module, *edit)
    for module, edits in GROUPS.items()
    if module in (sys.argv[1:] or GROUPS)
    for name, edit in edits.items()
}



def rejected(name: str) -> bool:
    module, old, new = MUTANTS[name]
    path = ROOT / "build/mutants" / name
    path.mkdir(parents=True, exist_ok=True)
    shutil.copy(ROOT / "src/lib.rs", path)
    for other, source in SOURCES.items():
        (path / f"{other}.rs").write_text(source.replace(old, new) if other == module else source)
    out = subprocess.run(
        [VERUS, str(path / "lib.rs"), "--crate-type=lib", "--triggers-mode", "silent", "--verify-module", module],
        capture_output=True,
        text=True,
    )
    # Verus has to fail a proof. A syntax or type error doesn't count, and nor does running
    # out of resources, which says nothing about whether the code is right.
    text = out.stdout + out.stderr
    errors = [e for e in re.findall(r"^error(?:\[\w+\])?: (.*)", text, re.M) if "aborting" not in e]
    return "verification results::" in text and any("resource limit" not in e for e in errors)


def main():
    for name, (module, old, _) in MUTANTS.items():
        found = SOURCES[module].count(old)
        assert found == 1, f"{name}: found {found} times"
    with ThreadPoolExecutor(3) as pool:
        results = dict(zip(MUTANTS, pool.map(rejected, MUTANTS)))
    for name, ok in results.items():
        print(f"{'rejected' if ok else 'ACCEPTED':9} {name}")
    sys.exit(not all(results.values()))


if __name__ == "__main__":
    main()
