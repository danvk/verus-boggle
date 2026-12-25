#!/usr/bin/env python3
"""Break the code or its contract in several ways and check that Verus rejects each one."""

import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERUS = os.environ.get("VERUS", "verus")
SOURCE = (ROOT / "src/trees.rs").read_text()

# name -> (original text, replacement). The original must occur exactly once.
MUTANTS = {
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


def rejected(name: str) -> bool:
    old, new = MUTANTS[name]
    path = ROOT / "build" / f"mutant_{name}.rs"
    path.write_text(SOURCE.replace(old, new))
    out = subprocess.run(
        [VERUS, str(path), "--triggers-mode", "silent"], capture_output=True, text=True
    )
    # Verus has to fail a proof. A syntax or type error doesn't count, and nor does running
    # out of resources, which says nothing about whether the code is right.
    text = out.stdout + out.stderr
    errors = [e for e in re.findall(r"^error(?:\[\w+\])?: (.*)", text, re.M) if "aborting" not in e]
    return "verification results::" in text and any("resource limit" not in e for e in errors)


def main():
    (ROOT / "build").mkdir(exist_ok=True)
    for name, (old, _) in MUTANTS.items():
        assert SOURCE.count(old) == 1, f"{name}: found {SOURCE.count(old)} times"
    with ThreadPoolExecutor(3) as pool:
        results = dict(zip(MUTANTS, pool.map(rejected, MUTANTS)))
    for name, ok in results.items():
        print(f"{'rejected' if ok else 'ACCEPTED':9} {name}")
    sys.exit(not all(results.values()))


if __name__ == "__main__":
    main()
