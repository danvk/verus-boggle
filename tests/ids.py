"""Write what hybrid-boggle's board_id.py says about many board classes, for whole_board.rs."""

import math
import random
import sys

sys.path.insert(0, sys.argv[1])
from boggle.board_id import from_board_id, is_canonical_board_id, parse_classes  # noqa: E402

rng = random.Random(1)
with open(sys.argv[3], "w") as out:
    for dims in ((3, 3), (3, 4), (4, 4)):
        classes = parse_classes(sys.argv[2], dims)
        nums = [len(c) for c in classes]
        total = math.prod(nums)
        for i in range(total) if total < 50_000 else rng.sample(range(total), 50_000):
            canonical = int(is_canonical_board_id(nums, dims, i))
            out.write(f"{dims[0]}{dims[1]}\t{i}\t{canonical}\t{from_board_id(classes, i)}\n")
