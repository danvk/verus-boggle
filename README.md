# verus-boggle

Machine-checked proofs, using [Verus], of the tree algorithms that
[hybrid-boggle] uses to find the highest-scoring Boggle boards. The algorithms are
described in [the paper][paper].

Everything is in [`src/orderly_bound.rs`](src/orderly_bound.rs). It has no `assume`,
`admit` or `external_body`.

## What's proved

About a mathematical model of Sum/Choice trees, where `score(T, B)` is the paper's
F(T, B) and `bound(T)` is U(T):

| Theorem | Statement |
|---|---|
| `bound_is_sound` | No board scores more than its tree's bound. |
| `merge_adds` | A merged tree's score is the sum of the two trees' scores, on every board. |
| `force_preserves_score` | Forcing a letter on a cell doesn't change the score of any board with that letter there. |
| `search_is_complete` | Splitting cells in any order, and pruning when the bound is below the cutoff, never loses a board that scores at least the cutoff. |
| `step_preserves_invariant` | The paper's lemma for `orderly_bound`: each step preserves `points + sum(F(n, B) for n in stacks) = M(B)`. It also covers the cached sum of bounds that the C++ keeps. |

About executable Rust:

- **`orderly_bound`**: given an orderly tree with correct cached bounds, it returns
  every board in the class that scores at least the cutoff on the tree, and only
  those boards, each with its exact score. It terminates, and its arithmetic can't
  overflow.
- **`pack`**: the 64-bit SumNode header holds its three fields without losing
  anything, if they're in range.

## What isn't

- **The C++ solver.** `orderly_bound` is the same algorithm as the C++, but on ordinary
  nested Rust data, not packed nodes in an arena. Only tests connect the two.
- **`orderly_bound`'s preconditions.** Nothing here shows that building a tree or
  forcing a cell gives an orderly tree with correct cached bounds.
- **The tree builder.** Nothing here relates a tree's score to a board's Boggle score.
- **Uniqueness.** `orderly_bound` isn't proved to list each board only once.
- **The overall result.** That also needs the symmetry reduction, the word list, and
  every board class to have been run.

## Running it

This was checked with Verus 0.2026.12.20.7c69201, which needs Rust 1.100.1. Get it from
the [Verus releases], then:

```bash
export VERUS=/path/to/verus
./verify.sh            # check the proofs (a few seconds)
tests/mutants.py       # break the code 12 ways; Verus must reject each one
tests/compare.sh       # compare with the C++ and with brute force
```

`tests/compare.sh` needs a hybrid-boggle checkout. It looks in `../hybrid-boggle`, or
wherever `HYBRID_BOGGLE` points.

[Verus]: https://github.com/verus-lang/verus
[Verus releases]: https://github.com/verus-lang/verus/releases
[hybrid-boggle]: https://github.com/danvk/hybrid-boggle
[paper]: https://github.com/danvk/boggle-paper
