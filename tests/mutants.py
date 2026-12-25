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
    "last_letter_missed": ("while l < class[cell]\n", "while l + 1 < class[cell]\n"),
    "wrong_letter_recorded": ("choices.set(cell, l);", "choices.set(cell, 0);"),
    # Preconditions that the theorem needs
    "not_orderly": ("is_order(order@, pos), orderly(sv(*root), pos, 0),", "is_order(order@, pos),"),
    "cached_bound_unchecked": ("s.bound == bound(sv(s)) && forall", "forall"),
    "no_overflow_limit": ("cutoff <= points + pending <= u32::MAX,", "cutoff <= points + pending,"),
}


def rejected(name: str) -> bool:
    source = (ROOT / "src/orderly_bound.rs").read_text()
    old, new = MUTANTS[name]
    assert source.count(old) == 1, f"{name}: found {source.count(old)} times"
    path = ROOT / "build" / f"mutant_{name}.rs"
    path.write_text(source.replace(old, new))
    out = subprocess.run(
        [VERUS, str(path), "--triggers-mode", "silent"], capture_output=True, text=True
    )
    # A syntax or type error doesn't count: Verus has to get as far as a failed proof.
    m = re.search(r"(\d+) verified, (\d+) errors", out.stdout + out.stderr)
    return bool(m) and int(m[2]) > 0


def main():
    (ROOT / "build").mkdir(exist_ok=True)
    with ThreadPoolExecutor(3) as pool:
        results = dict(zip(MUTANTS, pool.map(rejected, MUTANTS)))
    for name, ok in results.items():
        print(f"{'rejected' if ok else 'ACCEPTED':9} {name}")
    sys.exit(not all(results.values()))


if __name__ == "__main__":
    main()
