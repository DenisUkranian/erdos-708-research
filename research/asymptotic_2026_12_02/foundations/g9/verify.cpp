// Earlier frontier generator: DenisUkranian/erdos-708-research, ba57dc6.
// New certificates cover the disjoint smooth cofactor demands in README.md.
#include <bits/stdc++.h>
using namespace std;
constexpr int L = 24009, V = 155;
int sp[L + 1], om[L + 1];
vector<int> dv[L + 1], S;
int C[V + 1][V + 1];
using B = bitset<V + 1>;
using E = array<int, 5>;
using U = uint64_t;
int ps[5] = {2, 3, 5, 7, 11};
U ex[V + 1];
struct Group {
  B a, allow;
  int d;
  U rest;
  U prod;
};
U encode(int u) {
  U z = 0;
  for (int i = 0; i < 5; i++)
    while (u % ps[i] == 0) {
      u /= ps[i];
      z += 1ULL << (8 * i);
    }
  assert(u == 1);
  return z;
}
bool pack(U z, int M, int r) {
  vector<int> P;
  for (int i = 4; i >= 0; i--)
    for (int j = 0; j < int(z >> (8 * i) & 255); j++)
      P.push_back(ps[i]);
  int cap[3] = {M / (r + 1), M / (r + 2), M / (r + 3)};
  for (int mode = 0; mode < 3; mode++) {
    int b[3] = {cap[0], cap[1], cap[2]};
    bool ok = true;
    for (int p : P) {
      int q = -1;
      for (int i = 0; i < 3; i++)
        if (b[i] >= p &&
            (q < 0 || (mode == 1 && b[i] < b[q]) || (mode == 2 && b[i] > b[q])))
          q = i;
      if (q < 0) {
        ok = false;
        break;
      }
      b[q] /= p;
    }
    if (ok)
      return true;
  }
  return false;
}

U checked_product(U a, U b) {
  if (b && a > UINT64_MAX / b)
    throw overflow_error("product");
  return a * b;
}
bool small(U h, int M) {
  for (U d = 1; d * d <= h; d++)
    if (h % d == 0 && 2 * (h / d) <= M && (d != h / d || 3 * d <= M))
      return true;
  return false;
}
vector<U> divisors(U x) {
  vector<U> ds{1};
  for (int p : ps) {
    int k = ds.size();
    while (x % p == 0) {
      x /= p;
      int len = ds.size();
      for (int j = len - k; j < len; j++)
        ds.push_back(ds[j] * p);
    }
  }
  assert(x == 1);
  sort(ds.begin(), ds.end());
  return ds;
}
bool packfour(U z, int M) {
  vector<int> P;
  for (int i = 4; i >= 0; i--)
    while (z % ps[i] == 0) {
      P.push_back(ps[i]);
      z /= ps[i];
    }
  assert(z == 1);
  for (int mode = 0; mode < 3; mode++) {
    int b[] = {M / 2, M / 3, M / 4, M / 5};
    bool ok = 1;
    for (int p : P) {
      int q = -1;
      for (int i = 0; i < 4; i++)
        if (b[i] >= p &&
            (q < 0 || (mode == 1 && b[i] < b[q]) || (mode == 2 && b[i] > b[q])))
          q = i;
      if (q < 0) {
        ok = 0;
        break;
      }
      b[q] /= p;
    }
    if (ok)
      return true;
  }
  return false;
}
bool bins(U z, int M, int start, int k) {
  int P[80], n = 0;
  for (int i = 4; i >= 0; i--)
    while (z % ps[i] == 0) {
      P[n++] = ps[i];
      z /= ps[i];
    }
  assert(z == 1);
  for (int mode = 0; mode < 3; ++mode) {
    int b[7];
    for (int j = 0; j < k; j++)
      b[j] = M / (start + j);
    bool ok = 1;
    for (int t = 0; t < n; t++) {
      int p = P[t], q = -1;
      for (int j = 0; j < k; j++)
        if (b[j] >= p &&
            (q < 0 || (mode == 1 && b[j] < b[q]) || (mode == 2 && b[j] > b[q])))
          q = j;
      if (q < 0) {
        ok = 0;
        break;
      }
      b[q] /= p;
    }
    if (ok)
      return true;
  }
  return false;
}
bool exactbins(U z, int M, int start, int count) {
  vector<int> atoms;
  for (int i = 4; i >= 0; i--)
    while (z % ps[i] == 0) {
      atoms.push_back(ps[i]);
      z /= ps[i];
    }
  assert(z == 1);
  vector<int> caps;
  for (int j = 0; j < count; j++)
    caps.push_back(M / (start + j));
  auto dfs = [&](auto &&self, int pos, vector<int> caps) -> bool {
    if (pos == (int)atoms.size())
      return true;
    int f = atoms[pos];
    sort(caps.begin(), caps.end());
    for (int j = 0; j < count; j++) {
      if (caps[j] < f || (j && caps[j] == caps[j - 1]))
        continue;
      int before = caps[j];
      caps[j] /= f;
      if (self(self, pos + 1, caps))
        return true;
      caps[j] = before;
    }
    return false;
  };
  return dfs(dfs, 0, caps);
}
int first(int a, int j, int M) {
  for (int d : dv[a])
    if (a / d <= M / j || om[a / d] <= 1)
      return d;
  abort();
}
bool peel(int a, int b, int M) {
  for (int i = 10; i <= 12; i++)
    for (int j = 10; j <= 12; j++)
      if (i != j) {
        int k = 33 - i - j, d = first(a, i, M), e = first(b, j, M);
        if (1LL * d * e <= M / k || om[d] + om[e] <= 1)
          return true;
      }
  return false;
}
int main() {
  for (int i = 2; i <= L; i++)
    if (!sp[i])
      for (int j = i; j <= L; j += i)
        if (!sp[j])
          sp[j] = i;
  for (int i = 2; i <= L; i++)
    om[i] = om[i / sp[i]] + 1;
  for (int i = 1; i <= L; i++)
    for (int j = i; j <= L; j += i)
      dv[j].push_back(i);
  for (int u = 2; u <= V; u++) {
    int z = u;
    while (z > 1 && sp[z] <= 11)
      z /= sp[z];
    if (z == 1)
      S.push_back(u);
  }
  for (int u : S)
    for (int v : S) {
      int c = INT_MAX;
      for (int i = 10; i <= 12; i++)
        for (int j = 10; j <= 12; j++)
          if (i != j) {
            int k = 33 - i - j;
            for (int d : dv[u])
              if (d == u || d >= i)
                for (int e : dv[v])
                  if (e == v || e >= j)
                    c = min(c, k * d * e);
          }
      C[u][v] = c;
    }
  // Independently generate the minimal smooth divisors and exact tail
  // threshold.
  vector<int> minimal;
  for (int u : S)
    if (u >= 11 && u <= 110) {
      bool ok = true;
      for (int d : dv[u])
        if (d != u && d >= 11)
          ok = false;
      if (ok)
        minimal.push_back(u);
    }
  assert(
      (minimal == vector<int>{11, 12, 14, 15, 16, 18, 20, 21, 25, 27, 35, 49}));
  int tail = 0;
  for (int u : minimal)
    for (int v : minimal) {
      int best = INT_MAX;
      for (int i = 10; i <= 12; i++)
        for (int j = 10; j <= 12; j++)
          if (i != j)
            for (int d : dv[u])
              if (d >= i)
                for (int e : dv[v])
                  if (e >= j)
                    best = min(best, (33 - i - j) * d * e);
      assert(best < INT_MAX);
      tail = max(tail, best);
    }
  assert(tail == 24010);
  for (int u : S)
    ex[u] = encode(u);
  int pass = 0, remain = 0, maxM = 0;
  long long total = 0, allpairs = 0, passed = 0, triples = 0;
  long long count9 = 0, left9 = 0, count8 = 0, left8 = 0;
  for (int M = 13; M <= L; M++) {
    unordered_map<U, bool> tested;
    unordered_map<U, vector<U>> bad, midbad;
    unordered_map<U, bool> packs4, packs5;
    if (om[M] < 2) {
      pass++;
      continue;
    }
    int x = M, large = 0;
    while (x > 1) {
      int p = sp[x];
      x /= p;
      if (p > 11) {
        if (large || 1LL * p * p <= M) {
          large = -1;
          break;
        }
        large = p;
      }
    }
    if (large < 0) {
      pass++;
      continue;
    }
    B adj[V + 1];
    for (int u : S)
      if (u * u < M)
        for (int v : S)
          if (v * v < M && C[u][v] > M)
            adj[u].set(v);
    vector<pair<int, vector<Group>>> groups;
    int p0 = 13;
    while (p0 * p0 <= M)
      ++p0;
    for (int p = p0; p <= M / 4; p++)
      if (sp[p] == p) {
        int T = M / p;
        vector<int> pool;
        for (int u : S)
          if (u <= T && 12 * p * u > M && (large || !peel(p * u, M, M)))
            pool.push_back(u);
        if (pool.size() < 4)
          continue;
        // all multiples of each source must already be in A; if a multiple
        // missing from pool, discard a.
        B available;
        for (int u : pool)
          available.set(u);
        vector<int> keep;
        for (int u : pool) {
          bool ok = true;
          int cnt = 0;
          for (int z = u; z <= T; z += u) {
            if (!available[z]) {
              ok = false;
              break;
            }
            cnt++;
          }
          if (ok && cnt <= 5)
            keep.push_back(u);
        }
        pool.swap(keep);
        if (pool.size() < 4)
          continue;
        if (p == large && find(pool.begin(), pool.end(), T) == pool.end())
          continue;
        vector<Group> g;
        auto dfs = [&](auto &&self, const vector<int> &P, B a, B al,
                       int d) -> void {
          if (d >= 4) {
            bool ok = true;
            for (int u : pool)
              if (a[u])
                for (int z = u; z <= T; z += u)
                  if (!a[z])
                    ok = false;
            if (ok && (p != large || a[T])) {
              U z = 0, last = 0;
              for (int u : pool)
                if (a[u]) {
                  z += ex[u];
                  last = ex[u];
                }
              U prod = 1;
              for (int u : pool)
                if (a[u])
                  prod *= u;
              g.push_back({a, al, d, z - last, prod});
            }
          }
          if (d == 5 || (!large && d == 4) || d + int(P.size()) < 4)
            return;
          for (int i = 0; i < (int)P.size(); i++) {
            int u = P[i];
            B aa = a;
            aa.set(u);
            B n = al & adj[u];
            vector<int> Q;
            for (int j = i + 1; j < (int)P.size(); j++)
              if (adj[u][P[j]])
                Q.push_back(P[j]);
            self(self, Q, aa, n, d + 1);
          }
        };
        B all;
        all.set();
        dfs(dfs, pool, B{}, all, 0);
        if (!g.empty())
          groups.push_back({p, move(g)});
      }
    bool possible = false;
    long long n = 0, np = 0;
    unordered_map<U, bool> cache[2];
    for (int i = 0; i < (int)groups.size(); i++)
      for (int j = i + 1; j < (int)groups.size(); j++) {
        if (large && groups[i].first != large && groups[j].first != large)
          continue;
        for (auto &a : groups[i].second)
          for (auto &b : groups[j].second)
            if (a.d + b.d <= 9 && (b.a & ~a.allow).none()) {
              np++;
              int m = a.d + b.d;
              vector<int> us;
              for (int u : S) {
                if (a.a[u])
                  us.push_back(u);
                if (b.a[u])
                  us.push_back(u);
              } // sorted
              // two distinct triple products <=M rule, or one for m=9 or known
              // smooth M
              int h = 0;
              bool close = false;
              for (int i = 0; i < m && !close; i++)
                for (int j = i + 1; j < m && !close; j++)
                  for (int k = j + 1; k < m; k++) {
                    int v = us[i] * us[j] * us[k];
                    if (v > M)
                      break;
                    if (m == 9 || (!large && v != M) || (h && h != v)) {
                      close = true;
                      break;
                    }
                    h = v;
                  }
              if (close) {
                triples++;
                continue;
              }
              int r =
                  11 - a.d - b.d; // m=8 -> r=3 (2 anchors + smooth), m=9 -> r=2
              U z = a.rest + b.rest;
              auto it = cache[r - 2].find(z);
              bool ok;
              if (it != cache[r - 2].end())
                ok = it->second;
              else {
                ok = pack(z, M, r);
                cache[r - 2][z] = ok;
              }
              if (ok)
                passed++;
              else {
                // Two quotient covers have at most one common point.
                if (m == 9) {
                  ++count9;
                  U h = gcd(a.prod, b.prod);
                  if (!tested.count(h)) {
                    bool good = false;
                    for (U d = 1; d * d <= h; d++)
                      if (h % d == 0 && 2 * (h / d) <= M &&
                          (d != h / d || 3 * d <= M)) {
                        good = true;
                        break;
                      }
                    tested[h] = good;
                  }
                  if (tested[h])
                    continue;
                  // Minimal divisors for which two neighbours of the common
                  // point do not suffice.
                  if (!bad.count(h)) {
                    vector<U> v;
                    for (U d : divisors(h)) {
                      bool old = false;
                      for (U x : v)
                        if (d % x == 0) {
                          old = true;
                          break;
                        }
                      if (!old && !small(d, M))
                        v.push_back(d);
                    }
                    bad[h] = v;
                  }
                  bool ok2 = true;
                  for (U d : bad[h]) {
                    assert((~0ULL) / a.prod >= b.prod);
                    if (!packfour(a.prod * b.prod / d, M)) {
                      ok2 = false;
                      break;
                    }
                  }
                  if (ok2)
                    continue;
                  if (left9 < 15) {
                    cerr << "LEFT9 " << M << " " << groups[i].first << " "
                         << groups[j].first << " " << h;
                    for (auto u : us)
                      cerr << " " << u;
                    cerr << "\n";
                  }
                  ++left9;
                } else {
                  ++count8;
                  U h = gcd(a.prod, b.prod);
                  if (2 * h <= M)
                    continue;
                  // Minimal deficits above half the interval length.
                  if (!midbad.count(h)) {
                    vector<U> v;
                    for (U d : divisors(h))
                      if (2 * d > M) {
                        bool old = false;
                        for (U x : v)
                          if (d % x == 0) {
                            old = true;
                            break;
                          }
                        if (!old)
                          v.push_back(d);
                      }
                    midbad[h] = v;
                  }
                  U D = checked_product(a.prod, b.prod);
                  bool ok = true;
                  for (U t : midbad[h]) {
                    if (!packs4.count(D / t))
                      packs4[D / t] = bins(D / t, M, 3, 4);
                    if (!packs4[D / t]) {
                      ok = 0;
                      break;
                    }
                  }
                  if (ok) {
                    if (!packs5.count(D))
                      packs5[D] = bins(D, M, 2, 5);
                    if (packs5[D])
                      continue;
                  }
                  // Enumerate the actual smooth ninth source only if uniform
                  // tests failed.
                  bool cert = true;
                  for (int f = 2; f <= M && cert; f++) {
                    int y = f;
                    while (y > 1 && sp[y] <= 11)
                      y /= sp[y];
                    if (y != 1 || (!large && f != M) || 12 * f <= M ||
                        om[f] <= 1)
                      continue;
                    bool peeled = false;
                    for (int u : S) {
                      if (a.a[u] && peel(u * groups[i].first, f, M))
                        peeled = true;
                      if (b.a[u] && peel(u * groups[j].first, f, M))
                        peeled = true;
                    }
                    if (peeled)
                      continue;
                    for (U k : divisors(h))
                      if (2 * k > M) {
                        bool good =
                            bins(k * f, M, 3, 3) ||
                            exactbins(checked_product(D / k, f), M, 2,
                                      5); // Keep the original banks, or retain
                                          // b and choose five small bins.
                        if (!good && exactbins(D / k, M, 3, 4) &&
                            (2 * f <= M ||
                             exactbins(D / (k / gcd(k, (U)f)), M, 2, 5)))
                          good = true;
                        if (!good) {
                          cert = false;
                          cerr << "TEST CLOSE FAIL " << M << " f=" << f
                               << " d=" << k << endl;
                          break;
                        }
                      }
                  }
                  if (cert)
                    continue;
                  if (++left8 <= 15)
                    cerr << "LEFT8 " << M << " " << D << " " << h << " "
                         << a.prod << " " << b.prod << " " << large << endl;
                }
                possible = true;
                n++;
              }
            }
      }
    allpairs += np;
    if (possible) {
      remain++;
      maxM = M;
      total += n;
      cout << M << " " << large << " " << np << " " << n << " "
           << cache[0].size() + cache[1].size() << "\n";
    } else
      pass++;
  }
  cerr << "NINE=" << count9 << " LEFT9=" << left9 << " EIGHT=" << count8
       << " LEFT8=" << left8 << endl;
  cerr << "ROWS EXCLUDED=" << pass << " REMAIN=" << remain << " MAX=" << maxM
       << " PAIRS FAILED=" << total << " ALL PAIRS=" << allpairs
       << " PASSED=" << passed << " TRIPLE=" << triples << "\n";
}
