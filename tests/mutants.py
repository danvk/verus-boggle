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
SOURCES = {name: (ROOT / f"src/{name}.rs").read_text() for name in ("trees", "arena", "breaker", "build", "fastbuild", "score", "solve")}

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
    "limit_too_big": ("LIMIT: u32 = 0x3ff_ffff", "LIMIT: u32 = 0x7ff_ffff"),
    "children_left_on_scratch": ("    scratch.truncate(from);\n", ""),
    "child_not_copied": ("    let mut k = from;", "    let mut k = if from < n { from + 1 } else { from };"),
    "leaf_off_by_one": ("return Some(points); }", "return Some(points + 1); }"),
    "big_leaf_shared": ("points <= LEAVES { return", "points <= LEAVES + 1 { return"),
    # Merging and forcing
    "merge_drops_points": ("let points = ha.y / 64 + hb.y / 64;", "let points = ha.y / 64;"),
    "merge_skips_bound_update": ("bnd = bnd - cb - db + eb;", ""),
    "merge_stops_early": ("    while j < an || k < bn\n        invariant\n            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a)", "    while j < an && k < bn\n        invariant\n            ar0.ok(), ar.ok(), grows(ar0, *ar), ar0.has_sum(a)"),
    "merge_takes_min_bound": ("if kb > bnd {", "if kb < bnd {"),
    "merge_wrong_letter": ("let e = merge_sums(ar, scratch, wj.x, wk.x)?;", "let e = merge_sums(ar, scratch, wj.x, wj.x)?;"),
    "force_keeps_the_cell": ("if w.y != cell {", "if w.y != cell || j == 0 {"),
    "force_keeps_top_bound": ("h.x - tb, Ghost(m)", "h.x, Ghost(m)"),
    "force_drops_the_rest": ("let r = merge_sums(ar, scratch, k, w)?;", "let r = k;"),
}
BREAKER = {
    "bound_added_twice": ("total = total + h.x;", "total = total + h.x + h.x;"),
    "letter_points_forgotten": ("lp[l] = lp[l] + s.y / 64;", ""),
    "wrong_stack": ("stacks[w.y as usize].push(w.x);", "stacks[0].push(w.x);"),
    "no_truncate": ("stacks[c].truncate(sizes[c]);", ""),
    "skip_at_equal": ("if points + other + lb[l] >= cutoff {", "if points + other + lb[l] > cutoff {"),
    "pending_keeps_cell": ("let other = pending - cell_bound;", "let other = pending;"),
    "wrong_letter_pushed": ("push_letter_kids(ar, &st, l as u32,", "push_letter_kids(ar, &st, 0,"),
    "prunes_at_equal": ("if bnd < cutoff {", "if bnd <= cutoff {"),
    "frees_too_much": ("ar.v.truncate(tip);", "ar.v.truncate(tip - 1);"),
    "frees_nothing": ("ar.v.truncate(tip);", ""),
    "stops_early_quietly": ("if !ok { return false; }", "if !ok { return true; }"),
}
FASTBUILD = {
    # Packing
    "bytes_overlap": ("encode_push(key, d, q, codes);", "encode_push(key, d, q, codes); }\n            if k > 0 { k -= 1; }\n            proof {"),
    "path_in_wrong_order": ("((d as u128) << ((120 - 8 * k) as u128));", "((d as u128) << ((8 * k) as u128));"),
    "too_many_cells": ("if cls.len() > 16 { return None; }", ""),
    "too_many_letters": ("if codes.len() + n > 255 { return None; }", ""),
    "codes_overlap": ("base.push(start);", "base.push(start / 2);"),
    # The search
    "cell_used_twice": ("if at[cx.pos[c]] == 0 {", "if true {"),
    "cell_left_used": ("                at[o] = 0;\n", ""),
    "last_neighbor_missed": ("while k < near.len()", "while k + 1 < near.len()"),
    "last_letter_missed": ("while j < here.len()", "while j + 1 < here.len()"),
    "id_truncated": ("    if words > u32::MAX as usize { return None; }\n", ""),
    # The list
    "swap_loses_one": ("    v[j] = x;\n", "    v[j] = y;\n"),
    "drops_same_path": ("{ a.key == b.key && a.id == b.id && a.points == b.points }", "{ a.key == b.key }"),
    "drops_too_many": ("    v.truncate(w);", "    v.truncate(w - 1);"),
    # Building the tree
    "order_unchecked": ("if (cell as u32) < next { return None; }", ""),
    "letter_order_unchecked": ("if (l as u32) < next { return None; }", ""),
    "end_of_path_ignored": ("if t == 0 || t > codes.len() { return None; }", "if t == 0 { p = p + 1; continue; }"),
    "points_overflow": ("if here > LIMIT - points { return None; }", ""),
    "bound_overflow": ("if cb > LIMIT - bnd { return None; }", ""),
    "choice_adds_bounds": ("if kb > bnd { bnd = kb; }", "bnd = kb;"),
    "byte_skipped": ("build_sum(ar, scratch, recs, p, e, i + 1, codes,", "build_sum(ar, scratch, recs, p, e, i, codes,"),
    "run_too_long": ("while e < b && byte(recs[e].key, i) == t", "while e < b"),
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
GROUPS = {"trees": TREES, "arena": ARENA, "breaker": BREAKER, "build": BUILD, "fastbuild": FASTBUILD, "score": SCORE, "solve": SOLVE}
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
