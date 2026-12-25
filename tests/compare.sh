#!/bin/bash
# Compare the verified code with the hybrid-boggle C++ on real board classes. The trees it
# builds and forces must match the C++ node for node. The boards that it finds must match the
# C++ and a check of every board in the class. On every one of those boards, the tree's score
# must be between the real Boggle score, from the C++, and the Multiboggle score.
#
# HYBRID_BOGGLE is a checkout of https://github.com/danvk/hybrid-boggle.
set -o errexit -o pipefail
cd "$(dirname "$0")/.." > /dev/null
HB=${HYBRID_BOGGLE:-../hybrid-boggle}
mkdir -p build

"${VERUS:-verus}" tests/harness.rs --triggers-mode silent --compile -O -o build/harness &
c++ -std=c++20 -O3 -march=native -w -I"$HB/cpp" tests/dump.cc \
    "$HB"/cpp/{trie,arena,eval_node}.cc -o build/dump
wait $!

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
exit $status
