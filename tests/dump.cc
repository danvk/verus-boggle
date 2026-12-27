// Writes the C++ solver's trees, boards and scores for harness.rs to compare against.
#include <fstream>
#include <sstream>

#include "boggler.h"
#define private public
#include "orderly_tree_builder.h"
#undef private

void Dump(ostream& f, const SumNode* s);
void Dump(ostream& f, const ChoiceNode* c) {
  f << c->bound_ << " " << c->child_letters_ << "\n";
  for (int i = 0; i < c->NumChildren(); i++) Dump(f, c->children_[i]);
}
void Dump(ostream& f, const SumNode* s) {
  f << s->Points() << " " << s->Bound() << " " << s->ChildCells() << "\n";
  for (int i = 0; i < s->NumChildren(); i++) Dump(f, s->children_[i]);
}

// BuildTree, but every path is a different word, so that none are dropped as repeats.
const SumNode* BuildWithRepeats(OrderlyTreeBuilder<4, 4>& tb, EvalNodeArena& arena) {
  tb.words_.clear();
  tb.words_.reserve(OrderlyTreeBuilder<4, 4>::kReservePaths);
  for (int cell = 0; cell < 16; cell++) tb.DoAllDescents(cell, 0, 0, tb.dict_, arena);
  for (int i = 0; i < tb.words_.size(); i++) tb.words_[i].word_id = i;
  sort(tb.words_.begin(), tb.words_.end(), tb.WordComparator);
  tb.UniqueWordList(tb.words_);
  tb.released_to_ = 0;
  tb.release_tip_ = reinterpret_cast<char*>(tb.words_.data());
  return tb.RangeToSumNode(tb.words_, {0, tb.words_.size()}, 0, arena);
}

int main(int argc, char** argv) {
  // words, split order, class, cutoff, prefix for output files
  auto trie = Trie::CreateFromFile(argv[1]);
  vector<string> cells;
  vector<int> order;
  string x;
  for (stringstream s(argv[3]); s >> x;) cells.push_back(x);
  for (stringstream s(argv[2]); getline(s, x, ',');) order.push_back(stoi(x));
  auto file = [&](const char* name) { return ofstream(string(argv[5]) + name); };

  auto arena = create_eval_node_arena();
  OrderlyTreeBuilder<4, 4> tb(trie.get());
  tb.SetSplitOrder(order);
  tb.ParseBoard(argv[3]);
  auto root = tb.BuildTree(*arena);
  auto tree = file("tree");
  Dump(tree, root);
  auto raw = file("raw");
  Dump(raw, BuildWithRepeats(tb, *arena));

  // Force each letter of the first cell, then the first letter of the second.
  auto forced = file("forced");
  for (int l = 0; l < cells[order[0]].size(); l++) {
    auto one = root->OrderlyForceCell(order[0], l, *arena);
    Dump(forced, one);
    Dump(forced, one->OrderlyForceCell(order[1], 0, *arena));
  }
  // The same trees with every pair of letters, less the paths that the DedupIndex drops.
  auto indexed = tb.BuildTree(*arena, false, 1);
  auto index = tb.TakeDedupIndex();
  auto dropped = file("dropped");
  for (int l0 = 0; l0 < cells[order[0]].size(); l0++) {
    auto one = indexed->OrderlyForceCell(order[0], l0, *arena);
    for (int l1 = 0; l1 < cells[order[1]].size(); l1++) {
      auto two = one->OrderlyForceCell(order[1], l1, *arena);
      Dump(dropped, index->Subtract(two, l0, l1, *arena));
    }
  }
  auto boards = file("boards");
  for (auto& [score, board] : root->OrderlyBound(atoi(argv[4]), cells, order, {})) {
    boards << score << " " << board << "\n";
  }

  // The real Boggle score of every board in the class.
  auto scores = file("scores");
  Boggler<4, 4> boggler(trie.get());
  int n = 1;
  for (auto& c : cells) n *= c.size();
  for (int i = 0; i < n; i++) {
    string board;
    int j = i;
    for (auto& c : cells) {
      board += c[j % c.size()];
      j /= c.size();
    }
    scores << boggler.Score(board.c_str()) << " " << board << "\n";
  }
}
