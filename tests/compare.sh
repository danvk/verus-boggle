#!/bin/bash
# Run the verified code on trees built by the hybrid-boggle C++. Forced trees must match the
# C++ node for node. The boards and scores from orderly_bound, and from break_tree at three
# switchovers, must match the C++ OrderlyBound and a brute-force check of every board.
#
# HYBRID_BOGGLE is a checkout of https://github.com/danvk/hybrid-boggle.
set -o errexit -o pipefail
cd "$(dirname "$0")/.." > /dev/null
HB=${HYBRID_BOGGLE:-../hybrid-boggle}
mkdir -p build

# The harness isn't verified, so it goes outside the verus! block.
{ sed '/^fn main() {}$/,$d' src/trees.rs; cat tests/harness.rs.in; } > build/harness.rs
"${VERUS:-verus}" build/harness.rs --triggers-mode silent --compile -O -o build/harness
c++ -std=c++20 -O3 -march=native -w -I"$HB/cpp" tests/dump.cc \
    "$HB"/cpp/{trie,arena,eval_node}.cc -o build/dump

ORDER=5,6,9,10,1,13,2,14,4,7,8,11,0,12,3,15
compare() {
    build/dump "$HB/wordlists/twl06.txt" $ORDER "$1" "$2" build/tree.txt build/forced.txt | sort > build/cpp.txt
    build/harness build/tree.txt $ORDER "$1" "$2" build/forced.txt | sort > build/verified.txt
    cmp build/verified.txt build/cpp.txt
    echo "matches C++: $(wc -l < build/cpp.txt) boards"
}
compare "as re st ae sp ta ei nr ln id pe le dr re st es" 1500
compare "as re st ae sp ta ei nr ln id pe le dr re st es" 2500
compare "ab ce st ou sp ta ei nr gn id pe lk dr re st ey" 300
