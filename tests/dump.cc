#include <sstream>
#include "orderly_tree_builder.h"
void D(FILE* f, const SumNode* s);
void D(FILE* f, const ChoiceNode* c) { fprintf(f, "%u %u\n", c->bound_, c->child_letters_); for (int i = 0; i < c->NumChildren(); i++) D(f, c->children_[i]); }
void D(FILE* f, const SumNode* s) { fprintf(f, "%u %u %u\n", s->Points(), s->Bound(), s->ChildCells()); for (int i = 0; i < s->NumChildren(); i++) D(f, s->children_[i]); }
int main(int c, char** v) {
  auto t = Trie::CreateFromFile(v[1]); vector<string> cells; vector<int> order;
  { stringstream s(v[3]); string x; while (s >> x) cells.push_back(x); } { stringstream s(v[2]); string x; while (getline(s, x, ',')) order.push_back(stoi(x)); }
  auto ar = create_eval_node_arena(); OrderlyTreeBuilder<4, 4> tb(t.get()); tb.SetSplitOrder(order); tb.ParseBoard(v[3]); auto r = tb.BuildTree(*ar);
  FILE* f = fopen(v[5], "w"); D(f, r); fclose(f); fprintf(stderr, "nodes %d bound %u\n", r->NodeCount(), r->Bound());
  // Force each letter of the first cell, then the first letter of the second.
  f = fopen(v[6], "w");
  for (int l = 0; l < cells[order[0]].size(); l++) {
    auto one = r->OrderlyForceCell(order[0], l, *ar); D(f, one);
    auto two = one->OrderlyForceCell(order[1], 0, *ar); D(f, two);
  }
  fclose(f);
  for (auto& [m, b] : r->OrderlyBound(atoi(v[4]), cells, order, {})) printf("%d %s\n", m, b.c_str());
}
