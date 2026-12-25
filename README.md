# verus-boggle

Machine-checked proofs, using [Verus], of the tree algorithms that
[hybrid-boggle] uses to find the highest-scoring Boggle boards. The algorithms are
described in [the paper][paper].

[`src/build.rs`](src/build.rs) covers building a tree and [`src/trees.rs`](src/trees.rs)
covers searching it. There's no `assume`, `admit` or `external_body`.

## The main theorem

`break_class` takes a trie, a board class, a split order and a cutoff. It builds the tree
and breaks it, and it's proved that:

- Every board in the class that scores at least the cutoff **in real Boggle** is listed.
- Every board that's listed is in the class. The score given for it is at least the
  cutoff, at least its Boggle score S(B), and at most its Multiboggle score M(B).

S(B) is `boggle_score`, which is defined from the rules of the game: add up the points of
each dictionary word that some path of distinct, neighboring cells spells. It doesn't
mention tries, trees or searching. `make_trie` is proved to represent its word list.

## What's proved

About building trees, following the paper:

| Theorem | Statement |
|---|---|
| `add_word_score` | F(add_word(T, P, points), B) = F(T, B) + (points if P in B else 0). |
| `on_board_any_order` | P in B doesn't depend on the order of P, so paths can be sorted. |
| `add_word_orderly`, `add_word_bound` | Adding a sorted path keeps a tree orderly, and raises its bound by at most the path's points. |
| `build_tree` | F(BuildTree(C), B) = M(B) for every board B in C. With repeats dropped, S(B) <= F(BuildTree(C), B) <= M(B). Either way U(BuildTree(C)) >= S(B). The tree is orderly and its cached bounds are right. |

About a mathematical model of Sum/Choice trees, where `score(T, B)` is the paper's
F(T, B) and `bound(T)` is U(T):

| Theorem | Statement |
|---|---|
| `bound_is_sound` | No board scores more than its tree's bound. |
| `merge_adds` | A merged tree's score is the sum of the two trees' scores, on every board. |
| `force_preserves_score` | Forcing a letter on a cell doesn't change the score of any board with that letter there. |
| `force_orderly` | Forcing the next cell in the split order leaves an orderly tree. |
| `merge_bound`, `force_bound` | A merged tree's bound is at most the sum of the two bounds, and forcing a cell never raises a tree's bound. |
| `search_is_complete` | Splitting cells in any order, and pruning when the bound is below the cutoff, never loses a board that scores at least the cutoff. |
| `step_preserves_invariant` | The paper's lemma for `orderly_bound`: each step preserves `points + sum(F(n, B) for n in stacks) = M(B)`. It also covers the cached sum of bounds that the C++ keeps. |

About executable Rust:

- **`build_tree`**: the paper's Listing 4. With `dedup`, it also counts a word only once
  for each set of cells and letters, like the C++. It returns `None` if the root's bound
  would overflow 32 bits.
- **`break_tree`**: the hybrid breaker. It forces cells until the bound is at most the
  switchover, then calls `orderly_bound`. Given an orderly tree with correct cached
  bounds, it returns every board in the class that scores at least the cutoff on the
  tree, and only those boards, each with its exact score. This holds for any cutoff and
  switchover. It terminates, and its arithmetic can't overflow.
- **`orderly_bound`**: the same, without forcing anything.
- **`force_cell`**: returns exactly the tree that the model's `force` describes, with
  correct cached bounds. Like the C++, it shares subtrees that don't need merging and
  updates bounds incrementally.
- **`pack`**: the 64-bit SumNode header holds its three fields without losing
  anything, if they're in range.

## What isn't

- **The C++ solver.** These are the same algorithms as the C++, but on reference-counted
  Rust nodes, not packed nodes in an arena. Only tests connect the two.
- **The DedupIndex.** The C++ breaker can also drop dominated word paths after forcing
  two cells. That isn't modeled here.
- **How the C++ builds trees.** It sorts the whole list of paths and builds the tree from
  that. This adds one path at a time, like the paper. Tests show that the trees are the
  same. The C++ also leaves cells with only one letter out of its paths, which isn't
  modeled here.
- **How tight the dedup is.** It's proved safe, but not proved to drop every repeat.
- **When `build_tree` gives up.** Nothing says that it only returns `None` on overflow.
- **The inputs.** The theorems hold for whatever word list and neighbors they're given.
- **Uniqueness.** `break_tree` isn't proved to list each board only once.
- **The overall result.** That also needs the symmetry reduction, the word list, and
  every board class to have been run.

## Running it

This was checked with Verus 0.2026.12.20.7c69201, which needs Rust 1.100.1. Get it from
the [Verus releases], then:

```bash
export VERUS=/path/to/verus
./verify.sh            # check the proofs (10 seconds)
tests/mutants.py       # break the code 37 ways; Verus must reject each one (3 minutes)
tests/compare.sh       # compare with the C++ and with brute force (30 seconds)
```

`tests/compare.sh` needs a hybrid-boggle checkout. It looks in `../hybrid-boggle`, or
wherever `HYBRID_BOGGLE` points.

[Verus]: https://github.com/verus-lang/verus
[Verus releases]: https://github.com/verus-lang/verus/releases
[hybrid-boggle]: https://github.com/danvk/hybrid-boggle
[paper]: https://github.com/danvk/boggle-paper
