#!/usr/bin/env python3
"""Break the code or its contract in several ways and check that Verus rejects each one."""

import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERUS = os.environ.get("VERUS", "verus")
SOURCES = {name: (ROOT / f"src/{name}.rs").read_text() for name in ("trees", "build")}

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
MUTANTS = {f"{module}/{name}": (module, *edit) for module, edits in (("trees", TREES), ("build", BUILD)) for name, edit in edits.items()}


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
