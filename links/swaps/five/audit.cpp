#include <bits/stdc++.h>
using namespace std;
using M = __uint128_t;
int first(M x) {
  uint64_t t = x;
  return t ? __builtin_ctzll(t) : 64 + __builtin_ctzll(x >> 64);
}
M single(int x) { return M(1) << x; }
int id(int i, int j, int k) { return 25 * i + 5 * j + k; }
using P = array<int, 5>;
using V = vector<P>;
int sum(P x) { return accumulate(x.begin(), x.end(), 0); }
struct Row {
  int val[125] = {}, limit;
  M mask = 0;
  int top = 0;
  void add(int i, int v) {
    if (v) {
      val[i] = v;
      mask |= single(i);
      top = max(top, v);
    }
  }
};
struct Group {
  M mask = 0;
  vector<Row> rows;
};
struct Search {
  vector<M> forbid;
  vector<Group> groups;
  int cost[125] = {};
  struct Pattern {
    M y, n;
  };
  struct Domain {
    M all = 0;
    vector<Pattern> D;
    int u = -1, v = -1;
    vector<int> q;
    void ad(M yes, M no, int val) {
      all |= yes | no;
      D.push_back({yes, no});
      q.push_back(val);
    }
  };
  vector<Domain> dd;
  long long count = 0;
  V rays;
  vector<vector<pair<M, M>>> reps;
  bool leader(M yes, M no) {
    for (auto &r : reps) {
      for (auto [a, b] : r) {
        if (!((yes | no) & a) || !((yes | no) & b))
          break;
        if (bool(yes & a) == bool(yes & b))
          continue;
        if (yes & a)
          return false;
        break;
      }
    }
    return true;
  }
  bool low(M y, const V &r) {
    for (auto a : r)
      for (auto b : r)
        for (auto c : r) {
          int z = 0;
          for (M x = y; x; x &= x - 1) {
            int i = first(x);
            z += a[i / 25] * b[i / 5 % 5] * c[i % 5];
          }
          if (9 * z > 5 * sum(a) * sum(b) * sum(c))
            return false;
        }
    return true;
  }
  void init(const V &R) {
    rays = R;
    P f = {};
    for (P u : R)
      for (int j = 0; j < 5; j++)
        f[j] += u[j];
    int w[32] = {};
    for (int x = 0; x < 32; x++)
      for (int j = 0; j < 5; j++)
        if (x >> j & 1)
          w[x] += f[j];
    P a = f;
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++)
        for (int k = 0; k < 5; k++) {
          cost[id(i, j, k)] = (1 + a[i]) * (1 + a[j]) * (1 + a[k]) *
                              (i == j || j == k ? 20
                               : i == k         ? 7
                                                : 3);
          for (int l = 0; l < 5; l++)
            forbid.push_back(single(id(i, j, k)) | single(id(i, j, l)) |
                             single(id(i, k, l)) | single(id(j, k, l)));
        }
    P pi = {0, 1, 2, 3, 4};
    vector<int> order(125);
    iota(order.begin(), order.end(), 0);
    stable_sort(order.begin(), order.end(),
                [&](int i, int j) { return cost[i] > cost[j]; });
    do {
      bool same = true;
      for (int i = 0; i < 5; i++)
        if (f[i] != f[pi[i]])
          same = false;
      if (!same)
        continue;
      for (int b = 0; b < 2; b++) {
        vector<pair<M, M>> r;
        for (int t : order) {
          int i = pi[t / 25], j = pi[t / 5 % 5], k = pi[t % 5];
          if (b)
            swap(i, k);
          if (id(i, j, k) != t)
            r.emplace_back(single(t), single(id(i, j, k)));
        }
        if (!r.empty())
          reps.push_back(r);
      }
    } while (next_permutation(pi.begin(), pi.end()));
    for (int l = 0; l < 2; l++)
      for (int i = 0; i < 5; i++) {
        Domain h;
        for (int x = 0; x < 32; x++)
          if (!(x >> i & 1) && w[x] >= f[i] && 2 * w[x] <= sum(f)) {
            M y = 0, n = 0;
            for (int j = 0; j < 5; j++)
              ((x >> j & 1) ? y : n) |= single(l ? id(j, i, i) : id(i, i, j));
            h.ad(y, n, w[x]);
          }
        dd.push_back(h);
      }
    vector<pair<int, int>> pat;
    for (int x = 0; x < 32; x++)
      for (int y = 0; y < 32; y++) {
        bool match = true;
        for (auto r : R) {
          int p = 0;
          for (int i = 0; i < 5; i++)
            p += r[i] * ((x >> i & 1) - (y >> i & 1));
          if (p)
            match = false;
        }
        if (match)
          pat.push_back({x, y});
      }
    for (int i = 0; i < 5; i++)
      for (int j = i + 1; j < 5; j++)
        for (int d = 0; d < 2; d++) {
          Domain h;
          h.u = 5 * d + i;
          h.v = 5 * d + j;
          for (auto [x, y] : pat) {
            M a = 0, b = 0;
            for (int k = 0; k < 5; k++) {
              ((x >> k & 1) ? a : b) |= single(d ? id(k, i, j) : id(i, j, k));
              ((y >> k & 1) ? a : b) |= single(d ? id(k, j, i) : id(j, i, k));
            }
            h.ad(a, b, w[x]);
          }
          dd.push_back(h);
        }

    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) {
        Domain h;
        h.u = i;
        h.v = 5 + j;
        for (int x = 0; x < 32; x++) {
          M y = 0, n = 0;
          for (int k = 0; k < 5; k++)
            ((x >> k & 1) ? y : n) |= single(id(i, k, j));
          h.ad(y, n, w[x]);
        }
        dd.push_back(h);
      }
    for (int i = 0; i < 5; i++) {
      for (int k = 0; k < 3; k++) {
        Group g;
        for (P u : R)
          for (P v : R)
            if (u <= v) {
              Row r;
              for (int j = 0; j < 5; j++)
                for (int l = 0; l < 5; l++) {
                  int x = k == 0   ? id(i, j, l)
                          : k == 1 ? id(j, i, l)
                                   : id(j, l, i);
                  r.add(x, 9 * (u[j] * v[l] + v[j] * u[l]));
                }
              r.limit = 8 * sum(u) * sum(v);
              g.rows.push_back(r);
              g.mask |= r.mask;
            }
        groups.push_back(g);
      }
    }
  }
  bool dfs(M yes = 0, M no = 0) {
    count++;
    while (true) {
      M old = yes | no;
      if (!leader(yes, no))
        return false;
      for (M c : forbid)
        if (!(no & c)) {
          M b = c & ~yes;
          if (!b)
            return false;
          if (!(b & (b - 1)))
            no |= b;
        }

      int minq[10], idx = 0;
      for (auto &h : dd) {
        int floor = h.u < 0 ? 0 : max(minq[h.u], minq[h.v]);
        M u = h.all, v = h.all;
        int mm = 99999;
        for (int j = 0; j < (int)h.D.size(); j++) {
          if (h.q[j] < floor)
            continue;
          auto [x, y] = h.D[j];
          if (!((yes & y) | (no & x))) {
            u &= x;
            v &= y;
            mm = min(mm, h.q[j]);
            if (h.u >= 0 && !(u | v))
              break;
          }
        }
        if (mm == 99999)
          return false;
        if (h.u < 0)
          minq[idx++] = mm;
        yes |= u;
        no |= v;
      }
      for (auto &g : groups) {
        M force = g.mask & ~(yes | no);
        bool feas = false;
        for (auto &r : g.rows) {
          int q = r.limit;
          for (M z = r.mask & no; z && q > 0; z &= z - 1)
            q -= r.val[first(z)];
          if (q <= 0)
            continue;
          feas = true;
          if (q > r.top) {
            force = 0;
            break;
          }
          M next = 0;
          for (M z = force & r.mask; z; z &= z - 1) {
            int t = first(z);
            if (r.val[t] >= q)
              next |= single(t);
          }
          force = next;
          if (!force)
            break;
        }
        if (!feas)
          return false;
        yes |= force;
      }
      if (old == (yes | no))
        break;
    }
    if (low((single(125) - 1) ^ no, rays))
      return false;
    int x = -1, mc = 0;
    for (int i = 0; i < 125; i++)
      if (!((yes | no) & single(i)) && cost[i] > mc)
        mc = cost[i], x = i;
    if (x < 0)
      return true;
    return dfs(yes | single(x), no) || dfs(yes, no | single(x));
  }
};

int main() {
  int N;
  cin >> N;
  assert(N == 4672);
  vector<V> data;
  for (int i = 0; i < N; i++) {
    int n;
    cin >> n;
    assert(n >= 1 && n <= 10);
    V r(n);
    for (auto &v : r) {
      for (auto &x : v) {
        cin >> x;
        assert(cin && 0 <= x && x <= 30);
      }
      assert(0 < sum(v) && sum(v) <= 30);
    }
    if (n > 1)
      data.push_back(r);
  }
  assert(data.size() == 4559);
  long long nodes = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : nodes)
  for (int i = 0; i < (int)data.size(); i++) {
    Search s;
    s.init(data[i]);
    if (s.dfs()) {
      cerr << "Unresolved cell " << i << endl;
      abort();
    }
    nodes += s.count;
  }
  cout << data.size() << " non-singleton cells, " << nodes
       << " nodes, 0 unresolved" << endl;
}
