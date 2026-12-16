// Reuse the exact isomorphism test, not the extremal graph generator.
#define TRADE_GRAPH_ONLY
#include "../compensation/enumerate.cpp"
namespace closure {
using Mask = uint64_t;
int triples[1 << 15], id, num;
Mask variable[1 << 15], initial;
int pop(Mask s) { return __builtin_popcountll(s); }
vector<Graph> graph;
map<vector<vector<int>>, vector<int>> catalog;
long long visits, hits[8];
bool present(int t) {
  int i = __builtin_ctz(t);
  t &= t - 1;
  int j = __builtin_ctz(t);
  t &= t - 1;
  return graph[id].h[i][j][__builtin_ctz(t)];
}
void inspect(Mask kept) {
  if (kept == initial)
    return;
  Graph H;
  H.n = 15;
  for (int i = 0; i < 15; i++)
    for (int j = 0; j < i; j++)
      for (int l = 0; l < j; l++) {
        int t = (1 << i) | (1 << j) | (1 << l);
        if (variable[t] ? (kept & variable[t]) != 0 : present(t))
          H.add(i, j, l);
      }
  auto key = H.inv();
  for (int j : catalog[key])
    if (H.iso(graph[j])) {
      hits[j]++;
      return;
    }
  cerr << "exit " << id << " " << H.f.size() << endl;
  for (auto [i, j, l] : H.f)
    cerr << hex << i << j << l << " ";
  cerr << endl;
  abort();
}
// A clause is a set of variable triples that cannot all be kept.
void solve(Mask available, Mask fixed, Mask *clauses, int count, int budget) {
  visits++;
  if (budget < 0)
    return;
  Mask next[240], packed = 0, forced = 0;
  int degree[40] = {}, len = 0, left = budget, d = 0;
  Mask branch = 0;
  for (int i = 0; i < count; i++) {
    Mask s = clauses[i];
    if (s & ~available)
      continue;
    s &= ~fixed;
    if (!s)
      return;
    if (!(s & packed)) {
      packed |= s;
      if (--left < 0)
        return;
    }
    if (!(s & (s - 1))) {
      forced |= s;
      continue;
    }
    next[len++] = s;
    for (Mask t = s; t; t &= t - 1) {
      int a = __builtin_ctzll(t);
      if (++degree[a] > d)
        d = degree[a], branch = t & -t;
    }
  }
  if (forced) {
    solve(available ^ forced, fixed, next, len, budget - pop(forced));
    return;
  }
  if (!len) {
    // Any spare budget would already give a strict improvement.
    assert(!budget);
    inspect(available);
    return;
  }
  solve(available, fixed | branch, next, len, budget);
  solve(available ^ branch, fixed, next, len, budget - 1);
}
void check(int a, int b, int c) {
  int piv[] = {a, b, c};
  initial = 0;
  num = 0;
  for (int p : piv)
    for (int i = 0; i < 15; i++)
      if (!(p >> i & 1)) {
        int t = p | (1 << i);
        if (variable[t])
          continue;
        triples[num] = t;
        variable[t] = Mask(1) << num++;
        if (present(t))
          initial |= variable[t];
      }
  Mask clauses[240];
  int count = 0;
  for (int p : piv)
    for (int i = 0; i < 15; i++)
      if (!(p >> i & 1))
        for (int j = 0; j < i; j++)
          if (!(p >> j & 1)) {
            int q = p | (1 << i) | (1 << j);
            Mask clause = 0;
            for (int m = q; m; m &= m - 1) {
              int t = q ^ (m & -m);
              if (!variable[t] && !present(t)) {
                clause = 0;
                break;
              }
              clause |= variable[t];
            }
            if (clause)
              clauses[count++] = clause;
          }
  solve((Mask(1) << num) - 1, 0, clauses, count, num - pop(initial));
  for (int i = 0; i < num; i++)
    variable[triples[i]] = 0;
}
} // namespace closure
int main(int argc, char **argv) {
  using namespace closure;
  assert(argc == 2);
  id = stoi(argv[1]);
  assert(0 <= id && id < 8);
  string line;
  ifstream file("word15.dat");
  while (getline(file, line)) {
    Graph h;
    h.n = 15;
    for (stringstream in(line); in >> line;)
      h.add(stoi(line.substr(0, 1), 0, 16), stoi(line.substr(1, 1), 0, 16),
            stoi(line.substr(2, 1), 0, 16));
    auto key = h.inv();
    assert(h.f.size() == 275);
    for (int j : catalog[key])
      assert(!h.iso(graph[j]));
    catalog[key].push_back(graph.size());
    graph.push_back(h);
  }
  assert(graph.size() == 8);
  vector<int> pairs;
  for (int i = 0; i < 15; i++)
    for (int j = 0; j < i; j++)
      pairs.push_back((1 << i) | (1 << j));
  for (int a : pairs)
    for (int b : pairs)
      if (a < b)
        for (int c : pairs)
          if (b < c)
            check(a, b, c);
  cout << id << " " << visits;
  for (auto z : hits)
    cout << " " << z;
  cout << endl;
}
