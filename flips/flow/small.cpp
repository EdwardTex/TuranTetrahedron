// Input is the hex edge list produced by compensation/enumerate.cpp.
// Precompute all induced independence numbers by including or excluding
// the lowest vertex. Match unit requests to old internal triangles.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Face = array<int, 3>;
struct Pair {
  int i, j, nb;
  vector<int> pay, alpha;
};
int n;
vector<Face> faces;
vector<Pair> pairs;
int matchTo[300], seen[300], stamp;
bool augment(int e, bool probe = false) {
  for (int t : pairs[e].pay) {
    if (matchTo[t] == -2 || seen[t] == stamp)
      continue;
    seen[t] = stamp;
    if (matchTo[t] < 0 || augment(matchTo[t], probe)) {
      if (!probe)
        matchTo[t] = e;
      return true;
    }
  }
  return false;
}
int joint = 0;
int scan(int &positive, int &tight) {
  int all = (1 << n) - 1;
  int N[13][13] = {};
  vector<int> masks;
  for (auto f : faces) {
    auto [i, j, k] = f;
    masks.push_back((1 << i) | (1 << j) | (1 << k));
    for (int a : f)
      for (int b : f)
        if (a != b)
          N[a][b] |= 1 << (a ^ b ^ i ^ j ^ k);
  }
  pairs.clear();
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      int bits = (1 << i) | (1 << j);
      Pair p{i, j, N[i][j], {}, vector<int>(all + 1)};
      for (size_t t = 0; t < masks.size(); t++)
        if ((masks[t] & bits) == bits)
          p.pay.push_back(t);
      for (int s = 1; s <= all; s++) {
        int x = __builtin_ctz(s), a = s & (s - 1);
        int forbid = N[i][x] & N[j][x];
        p.alpha[s] = max(p.alpha[a], 1 + p.alpha[a & ~forbid]);
      }
      assert(p.alpha[all ^ bits] == __builtin_popcount(p.nb));
      pairs.push_back(move(p));
    }
  int best = 0;
  for (int U = 0; U <= all; U++) {
    int out = all ^ U;
    vector<pair<int, int>> requests;
    bool tie = false;
    for (size_t e = 0; e < pairs.size(); e++) {
      auto &p = pairs[e];
      if ((out >> p.i & 1) || (out >> p.j & 1))
        continue;
      int g = p.alpha[out] - __builtin_popcount(out & p.nb);
      if (g > 0) {
        requests.emplace_back(e, g);
        tie |= (g == __builtin_popcount(U & p.nb));
      }
    }
    if (requests.empty())
      continue;
    positive++;
    tight += tie;
    for (size_t t = 0; t < masks.size(); t++)
      matchTo[t] = (out & masks[t]) ? -2 : -1;
    int deficit = 0;
    for (auto [e, g] : requests)
      for (int k = 0; k < g; k++) {
        stamp++;
        deficit += !augment(e);
      }
    if (!tie && !deficit) {
      for (auto [e, g] : requests) {
        stamp++;
        if (!augment(e, true)) {
          joint++;
          break;
        }
      }
    }
    best = max(best, deficit);
  }
  return best;
}
int main(int argc, char **argv) {
  assert(argc == 2);
  int total = 0;
  for (n = 3; n <= 13; n++) {
    ifstream f(string(argv[1]) + "/" + to_string(n) + ".dat");
    assert(f);
    joint = 0;
    int count = 0, positive = 0, tight = 0;
    string line;
    while (getline(f, line)) {
      istringstream in(line);
      faces.clear();
      int x;
      while (in >> hex >> x)
        faces.push_back({x >> 8, x >> 4 & 15, x & 15});
      int best = scan(positive, tight);
      assert(!best);
      count++;
    }
    cout << n << " " << count << " " << (count << n) << " " << positive << " "
         << tight << " " << joint << endl;
    total += count;
  }
  assert(total == 218);
  // Terminal state of the nine-vertex best-pair path.
  n = 9;
  faces.clear();
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      for (int k = j + 1; k < n; k++) {
        bool h = (i == 0 && j == 1 && k == 2) || (i < 2 && j >= 2);
        for (auto [a, b, r] : vector<Face>{{2, 6, 0b110111000},
                                           {2, 8, 0b011111000},
                                           {5, 7, 0b101011000},
                                           {3, 4, 0b111000000},
                                           {0, 1, 0b001000100}}) {
          int s = (1 << i) | (1 << j) | (1 << k);
          if ((s >> a & 1) && (s >> b & 1))
            h = r >> (i ^ j ^ k ^ a ^ b) & 1;
        }
        if (h)
          faces.push_back({i, j, k});
      }
  assert(faces.size() == 52);
  int pos = 0, t = 0;
  int gain = scan(pos, t);
  assert(gain == 1);
  cout << "Nine-point best gain " << gain << endl;
}
