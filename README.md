# verus-boggle

Machine-checked proofs, using [Verus], of the tree algorithms that
[hybrid-boggle] uses to find the highest-scoring Boggle boards. The algorithms are
described in [the paper][paper].

There's no `assume`, `admit` or `external_body`. The proofs start from the paper's version
of the algorithms:

- [`src/trees.rs`](src/trees.rs): the model of a tree, and searching one.
- [`src/build.rs`](src/build.rs): the rules of Boggle, and building a tree for a board class
  one path at a time.

Then there's a second version with the same theorems, laid out like the C++. It's about
ten times faster, and it's the one that `find_boards` uses:

- [`src/arena.rs`](src/arena.rs): trees stored in one array, and merging and forcing them.
- [`src/breaker.rs`](src/breaker.rs): searching one of those trees.
- [`src/fastbuild.rs`](src/fastbuild.rs): building one from a sorted list of paths.

And the rest:

- [`src/score.rs`](src/score.rs): a board's exact Boggle score.
- [`src/solve.rs`](src/solve.rs): symmetry, board classes and the whole search.

## The main theorem

`find_boards` takes a word list, a board size, letter buckets, a split order and a
cutoff. It goes through every board class, skips those that aren't canonical, breaks the
rest and checks each candidate's real score. If it returns a list, then it's proved that:

- Every board of that size that scores at least the cutoff is listed, up to rotation and
  reflection.
- Everything listed is a board that scores at least the cutoff, with its exact score.

So the top board on the list is the best there is. `all_classes_find_everything` says the
same for a run that's split across machines: it only needs every class to have been
searched, in any order.

Scores are `boggle_score`, which is defined from the rules of the game: add up the points
of each dictionary word that some path of distinct, neighboring cells spells. It doesn't
mention tries, trees or searching.

## One board class

`break_class` takes a trie, a board class, a split order and a cutoff. It builds the tree
and breaks it, and it's proved that:

- Every board in the class that scores at least the cutoff **in real Boggle** is listed.
- Every board that's listed is in the class. The score given for it is at least the
  cutoff, at least its Boggle score S(B), and at most its Multiboggle score M(B).

`make_trie` is proved to represent its word list.

## What's proved

About symmetry and board classes:

| Theorem | Statement |
|---|---|
| `symmetry_keeps_score` | Rotating or reflecting a board doesn't change its Boggle score. |
| `canonical_image` | Every class has a rotation or reflection that's canonical, meaning that none of its own images has a smaller ID. |
| `classes_cover_every_board` | Every board, after some rotation or reflection, is in a canonical class. This needs every letter to be in a bucket for each type of cell, which the code checks. |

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

- **`score_board`**: a board's exact Boggle score.
- **`digits`**, **`is_canonical`**: the same as `from_board_id` and
  `is_canonical_board_id` in hybrid-boggle.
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
- **`break_class_fast`**: the same theorem as `break_class`, for the faster version. It
  gives up, returning `None`, on classes with more than 16 cells or 255 (cell, letter)
  pairs or a cell with more than 8 neighbors, if a bound goes over 2^32 - 1 or a node's
  points over 2^16 - 1, or if an arena reaches 32 GB.
- **`pack`**: the 64-bit SumNode header holds its three fields without losing
  anything, if they're in range.

## What isn't

- **The C++ solver.** The fast version uses the same algorithms and nearly the same layout,
  with bitmasks in 8-byte headers and a sorted list of packed paths, but it's separate code.
  Its links to children take 8 bytes, where the C++'s take 4.
  Only tests connect the two.
- **The DedupIndex.** The C++ breaker can also drop dominated word paths after forcing
  two cells. That isn't modeled here.
- **Cells with one letter.** The C++ leaves them out of its paths. That isn't modeled here.
- **That the sort sorts.** `fastbuild.rs` has its own quicksort. It's proved not to lose, add
  or change anything, but not to put the list in order. The builder checks the order as it
  goes and gives up if it's wrong, so a bad sort could stop a search but couldn't make it
  miss a board.
- **How tight the dedup is.** It's proved safe, but not proved to drop every repeat.
- **When the search gives up.** `find_boards` returns `None` if a bound overflows, if the
  buckets miss a letter, or if there are too many classes to number. Nothing says that
  those are the only times.
- **Split orders.** `find_boards` uses one order for every class. The C++ can pick one for
  each class. `search_class` is proved for any order.
- **Uniqueness.** `break_tree` isn't proved to list each board only once.
- **The published 4x4 results.** Those came from the C++. The theorem is about this code,
  which hasn't been run on all of 4x4. It takes about 1.1 times as long as the C++ on the
  same trees, with neither using the DedupIndex.

## Running it

This was checked with Verus 0.2026.12.20.7c69201, which needs Rust 1.100.1. Get it from
the [Verus releases], then:

```bash
export VERUS=/path/to/verus
./verify.sh            # check the proofs (20 seconds)
tests/mutants.py       # break the code 118 ways; Verus must reject each one (8 minutes)
tests/compare.sh       # compare with the C++ and with brute force (1 minute)
```

`tests/compare.sh` needs a hybrid-boggle checkout. It looks in `../hybrid-boggle`, or
wherever `HYBRID_BOGGLE` points.

[Verus]: https://github.com/verus-lang/verus
[Verus releases]: https://github.com/verus-lang/verus/releases
[hybrid-boggle]: https://github.com/danvk/hybrid-boggle
[paper]: https://github.com/danvk/boggle-paper
