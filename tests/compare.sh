#!/bin/bash
# Compare the verified code with the hybrid-boggle C++ on real board classes. The trees it
# builds and forces must match the C++ node for node. The boards that it finds must match the
# C++ and a check of every board in the class. On every one of those boards, the tree's score
# must be between the real Boggle score, from the C++, and the Multiboggle score.
#
# Then run the verified search on whole board sizes: every 2x2 board, checked by brute force,
# and some classes of 3x3 boards, checked against break_all's results in 3x3.enable2k.txt:
# those with boards in them, and every 25th.
# EVERY=1 searches all of the 3x3 classes, which takes 10 minutes.
#
# HYBRID_BOGGLE is a checkout of https://github.com/danvk/hybrid-boggle.
set -o errexit -o pipefail
cd "$(dirname "$0")/.." > /dev/null
HB=${HYBRID_BOGGLE:-../hybrid-boggle}
mkdir -p build

"${VERUS:-verus}" tests/harness.rs --triggers-mode silent --compile -O -o build/harness &
harness=$!
"${VERUS:-verus}" tests/whole_board.rs --triggers-mode silent --compile -O -o build/whole_board &
whole=$!
c++ -std=c++20 -O3 -march=native -w -I"$HB/cpp" tests/dump.cc \
    "$HB"/cpp/{trie,arena,eval_node}.cc -o build/dump
wait $harness
wait $whole

WORDS=$HB/wordlists/twl06.txt
ORDER=5,6,9,10,1,13,2,14,4,7,8,11,0,12,3,15
compare() {
    build/dump "$WORDS" $ORDER "$2" "$3" "build/$1." 2> /dev/null
    build/harness "$WORDS" $ORDER "$2" "$3" "build/$1."
}
compare 1 "as re st ae sp ta ei nr ln id pe le dr re st es" 1500 > build/1.log &
first=$!
compare 2 "ab ce st ou sp ta ei nr gn id pe lk dr re st ey" 300 > build/2.log &
second=$!
compare 3 "es er es re ev er se es er se re ve es er rs se" 3000 > build/3.log &
third=$!
status=0
for pid in $first $second $third; do wait $pid || status=1; done
cat build/{1,2,3}.log

BUCKETS='aeijou bcdfgmpqvwxz hklnrsty, corner:aeiosuy bcdfghjklmnpqrtvwxz'
ENABLE2K=$HB/wordlists/enable2k.txt
python3 tests/ids.py "$HB" "$BUCKETS" build/ids.txt
build/whole_board ids "$BUCKETS" build/ids.txt || status=1
build/whole_board 2x2 "$ENABLE2K" || status=1
build/whole_board 3x3 "$ENABLE2K" "$BUCKETS" 500 tests/3x3.enable2k.txt "${EVERY:-25}" || status=1
exit $status
