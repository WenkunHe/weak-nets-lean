// Exact check of the finite statements for five probes at 5/12 (integers only).
// Build: c++ -std=c++17 -O3 -pthread check512.cpp -o check512
// Run:   ./check512 table512.bin trees512.txt [threads]
//
// A pattern on n positions is stored by the bits h(0,i,j), 1 <= i < j < n:
//   code(positions 0..n-1) = code(positions 0..n-2) << (n-2) | sum over i of h(0,i,n-1) << (i-1).
// A set of positions is a bit mask, a family of sets is a sorted vector of masks.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
typedef vector<uint8_t> Table;
typedef vector<int> List;
typedef vector<int> Family;
const uint8_t EXCLUDED = 0x80, SPECIAL = 0x40, UNKNOWN = 0xFF;
static void need(bool ok, const char* what) { if (!ok) { printf("FAILED: %s\n", what); exit(1); } }
static bool inside(int a, int b) { return (a & b) == a; }

struct Pattern {
  int n; uint8_t m[10][10];
  Pattern(int n_) : n(n_), m{} {}
  Pattern(int n_, uint64_t c) : n(n_), m{} {
    for (int j = n - 1; j >= 2; j--) for (int i = 1; i < j; i++) { m[i][j] = m[j][i] = c & 1; c >>= 1; }
  }
  int h(int a, int b, int c) const { return a == b || b == c || a == c ? 0 : m[a][b] ^ m[b][c] ^ m[a][c]; }
  uint64_t code(const int* p, int k) const {        // the pattern on the listed positions (repetitions allowed)
    uint64_t c = 0;
    for (int j = 2; j < k; j++) for (int i = j - 1; i >= 1; i--) c = c << 1 | h(p[0], p[i], p[j]);
    return c;
  }
  uint64_t face(int k) const { int p[10], l = 0; for (int i = 0; i < n; i++) if (i != k) p[l++] = i; return code(p, n - 1); }
  bool even(int S) const {
    for (int a = 0; a < n; a++) if (S >> a & 1) for (int b = 0; b < a; b++) if (S >> b & 1)
      for (int c = 0; c < b; c++) if ((S >> c & 1) && h(a, b, c)) return false;
    return true;
  }
  Family evenSets() const { Family E; for (int S = 1; S < 1 << n; S++) if (even(S)) E.push_back(S); return E; }
  bool hasEven(int size) const {
    for (int S = 0; S < 1 << n; S++) if (__builtin_popcount(S) == size && even(S)) return true;
    return false;
  }
};
static Pattern graph(int n, const char* e) {        // a triple is odd if it spans an odd number of edges
  Pattern g(n);
  for (; *e; e += e[2] ? 3 : 2) g.m[e[0] - '0'][e[1] - '0'] = g.m[e[1] - '0'][e[0] - '0'] = 1;
  return Pattern(n, [&] { int p[10]; iota(p, p + 10, 0); return g.code(p, n); }());
}
static Family sets(const char* s) {
  Family F; int S = 0;
  for (;; s++) if (*s >= '0' && *s <= '9') S |= 1 << (*s - '0'); else { F.push_back(S); S = 0; if (!*s) break; }
  sort(F.begin(), F.end()); return F;
}
static Family unite(Family a, const Family& b) {
  a.insert(a.end(), b.begin(), b.end()); sort(a.begin(), a.end()); a.erase(unique(a.begin(), a.end()), a.end()); return a;
}
template <class Map> static Family image(const Family& F, Map f) {   // replaces every position i by f(i)
  Family G;
  for (int S : F) { int R = 0; for (int i = 0; i < 10; i++) if (S >> i & 1) R |= 1 << f(i); G.push_back(R); }
  sort(G.begin(), G.end()); return G;
}

// ---------------------------------------------------------------- the formula Q
static int Q(const Pattern& x, const int* s) {
  auto h = [&](int a, int b, int c) { return x.h(s[a], s[b], s[c]); };
  auto U = [&](int a, int b, int c, int d) { return h(b, c, d) - h(a, c, d) + h(a, b, d) - h(a, b, c); };
  auto G = [&](int a, int b, int c, int d, int e) {
    return h(a, b, c) * h(c, d, e) + h(a, d, e) * U(a, b, c, d) + h(a, b, e) * U(b, c, d, e); };
  int r = G(0, 1, 2, 3, 4) * G(4, 5, 6, 7, 8);
  for (int i = 0; i <= 3; i++) {
    int f[5], H = 0;
    for (int t = 0; t < 5; t++) f[t] = t <= i ? t : t + 4;
    for (int k = 0; k < 6; k++) {
      int g[5], l = 0;
      for (int t = 0; t < 6; t++) if (t != k) g[l++] = i + t;
      H += (k % 2 ? -1 : 1) * G(g[0], g[1], g[2], g[3], g[4]);
    }
    r += G(f[0], f[1], f[2], f[3], f[4]) * H;
  }
  return (r + h(0, 1, 2) * U(2, 3, 4, 5) * U(5, 6, 7, 8)) & 15;
}

// ---------------------------------------------------------------- excluded and special patterns
static Table extend(int n, const Table& X) {        // marks the patterns on n + 1 positions that contain a marked one
  Table Y(size_t(1) << n * (n - 1) / 2);
  for (size_t y = 0; y < X.size(); y++) {
    Pattern x(n, y);
    size_t face[10]; int r = 0;
    for (int k = 0; k < n; k++) face[k] = x.face(k) << (n - 2);
    for (int i = 2; i < n; i++) r |= x.m[1][i] << (i - 2);
    for (int c = 0; c < 1 << (n - 1); c++) {
      uint8_t v = X[y] | X[face[0] | (c >> 1 ^ r ^ (c & 1 ? (1 << (n - 2)) - 1 : 0))];
      for (int k = 1; k < n; k++) v |= X[face[k] | (c & ((1 << (k - 1)) - 1)) | c >> k << (k - 1)];
      Y[y << (n - 1) | c] = v;
    }
  }
  return Y;
}
static void markWeighted(const char* edges, const List& w, Table& X) {
  Pattern g = graph(8, edges); int total = accumulate(w.begin(), w.end(), 0), best = 0, p[8];
  for (int S : g.evenSets()) { int s = 0; for (int i = 0; i < 8; i++) if (S >> i & 1) s += w[i]; best = max(best, s); }
  need(best == 5 && total == 12, "weights of the patterns on eight positions");
  iota(p, p + 8, 0);
  do X[g.code(p, 8)] = EXCLUDED; while (next_permutation(p, p + 8));
}
static Table excludedPatterns() {
  Table X(1 << 6);
  for (int c = 0; c < 1 << 6; c++) if (!Pattern(5, c).hasEven(3)) X[c] = EXCLUDED;
  X = extend(7, extend(6, extend(5, X)));
  for (int c = 0; c < 1 << 21; c++) if (!Pattern(8, c).hasEven(4)) X[c] = EXCLUDED;
  markWeighted("16 17 25 27 34 37 45 46 56", {1, 1, 1, 1, 2, 2, 2, 2}, X);
  markWeighted("04 06 15 16 24 25 27 37 45", {1, 1, 2, 1, 2, 2, 2, 1}, X);
  return extend(8, X);
}
static const Family A = sets("0156 0278 1267 1347 2346 358 458"), B = sets("0168 0257 1267 1347 2346 358 458"), W = unite(A, B);
struct Core { Pattern g; vector<Family> fam; vector<List> aut; };
static vector<Core> cores;                          // J, R, S
static List degrees(const Pattern& a) {             // number of odd triples that contain each position
  List d(a.n); for (int i = 0; i < a.n; i++) for (int j = 0; j < i; j++) for (int k = 0; k < j; k++) if (a.h(i, j, k)) { d[i]++; d[j]++; d[k]++; }
  return d;
}
static vector<List> isomorphisms(const Pattern& a, const Pattern& b, bool all) {  // lists p with a(i,j,k) = b(p_i,p_j,p_k)
  vector<List> out; List p, da = degrees(a), db = degrees(b);
  auto rec = [&](auto self) -> void {
    int i = p.size(); if (i == a.n) { out.push_back(p); return; }
    for (int x = 0; x < a.n && (all || out.empty()); x++) {
      bool ok = da[i] == db[x] && find(p.begin(), p.end(), x) == p.end();
      for (int s = 0; ok && s < i; s++) for (int t = 0; ok && t < s; t++) ok = a.h(s, t, i) == b.h(p[s], p[t], x);
      if (ok) { p.push_back(x); self(self); p.pop_back(); }
    }
  };
  rec(rec); return out;
}
static void setCores() {
  Pattern J(9); vector<Family> fam;
  for (int a = 0; a < 9; a++) for (int b = 0; b < 9; b++) J.m[a][b] = (a / 3 != b / 3) ^ (a % 3 != b % 3);
  int t[3] = {0, 1, 2};
  do {                                              // cells (r, t_r) and the rectangles outside the other six cells
    Family F{1 << t[0] | 1 << (3 + t[1]) | 1 << (6 + t[2])};
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) if (c != t[r]) {
      int S = 0; for (int x = 0; x < 9; x++) if (x / 3 != r && x % 3 != c) S |= 1 << x;
      F.push_back(S);
    }
    sort(F.begin(), F.end()); fam.push_back(F);
  } while (next_permutation(t, t + 3));
  int id[9]; iota(id, id + 9, 0);
  cores.push_back({Pattern(9, J.code(id, 9)), fam, {}});
  cores.push_back({graph(9, "12 17 26 36 37 38 45 46 47 58 67"), {A, B}, {}});
  cores.push_back({graph(9, "12 14 17 24 26 34 35 36 37 45 58 67"), {A, B, sets("0156 0238 0478 1267 1347 2346 257 358 458"),
                   sets("0138 0257 0468 1267 1347 2346 156 358 458")}, {}});
  for (auto& C : cores) {
    for (auto& F : C.fam) for (int S : F) need(C.g.even(S), "families consist of even sets");
    for (int a = 0; a < 9; a++) for (int b = 0; b < a; b++) { bool twins = true; for (int c = 0; c < 9; c++) if (C.g.h(a, b, c)) twins = false; need(!twins, "special patterns have no twins"); }
    C.aut = isomorphisms(C.g, C.g, true);
    for (auto& F : C.fam) for (auto& a : C.aut) need(count(C.fam.begin(), C.fam.end(), image(F, [&](int i) { return a[i]; })) == 1, "families are permuted");
  }
}

// ---------------------------------------------------------------- proof trees
// A claim: if (h, I) is admissible and all sets in known belong to I, then all sets of some goal belong to I.
static ifstream trees;
static long nodes = 0, claims = 0;
struct Claim { Pattern h; Family known; vector<Family> goals; Family allowed; };
static bool witnessed(const Family& F, const Family& known) {
  for (int S : F) if (none_of(known.begin(), known.end(), [&](int R) { return inside(S, R); })) return false;
  return true;
}
static bool bounded(const List& w, const Family& E) {   // 12 w(S) <= 5 w(all) for all S in E
  int total = 0; for (int x : w) { need(x >= 0, "weights"); total += x; } need(total > 0, "weights");
  for (int S : E) { int s = 0; for (size_t i = 0; i < w.size(); i++) if (S >> i & 1) s += w[i]; if (12 * s > 5 * total) return false; }
  return true;
}
static int parity(uint64_t x) { return __builtin_parityll(x); }
static bool separable(const Pattern& h, const Family& known) {
  int n = h.n; Family K;
  for (int S : known) if (__builtin_popcount(S) > 1 && none_of(known.begin(), known.end(), [&](int R) { return R != S && inside(S, R); })) K.push_back(S);
  // patterns y are bit vectors y(0,i,j); e(i,j) selects this bit
  auto e = [&](int i, int j) { if (i > j) swap(i, j); return i ? uint64_t(1) << ((j - 1) * (j - 2) / 2 + i - 1) : 0; };
  auto tri = [&](int a, int b, int c) { return e(a, b) ^ e(b, c) ^ e(a, c); };
  uint64_t target = 0; for (int j = 2; j < n; j++) for (int i = 1; i < j; i++) if (h.m[i][j]) target |= e(i, j);
  vector<uint64_t> V; for (int i = 0; i < (n - 1) * (n - 2) / 2; i++) V.push_back(uint64_t(1) << i);
  for (int S : K) for (int a = 0; a < n; a++) if (S >> a & 1) for (int b = 0; b < a; b++) if (S >> b & 1) for (int c = 0; c < b; c++) if (S >> c & 1) {
    uint64_t t = tri(a, b, c); need(!parity(t & target), "known sets are even");
    auto p = find_if(V.begin(), V.end(), [&](uint64_t v) { return parity(v & t); });
    if (p != V.end()) { uint64_t q = *p; V.erase(p); for (auto& v : V) if (parity(v & t)) v ^= q; }
  }
  int f = K.size(); need(f < 20 && V.size() < 24, "size of the separation test");
  // cycles[U]: closed walks that generate all closed walks in the graph of the pairs inside members of U
  vector<vector<uint64_t>> cycles(size_t(1) << f);
  for (int U = 0; U < 1 << f; U++) {
    uint64_t path[10] = {}; int root[10]; iota(root, root + 10, 0);
    for (int k = 0; k < f; k++) if (U >> k & 1) for (int a = 0; a < n; a++) if (K[k] >> a & 1) for (int b = 0; b < a; b++) if (K[k] >> b & 1) {
      uint64_t c = path[a] ^ path[b] ^ e(a, b);
      if (root[a] == root[b]) { if (c) cycles[U].push_back(c); }
      else { int old = root[b]; for (int x = 0; x < n; x++) if (root[x] == old) { root[x] = root[a]; path[x] ^= c; } }
    }
    sort(cycles[U].begin(), cycles[U].end()); cycles[U].erase(unique(cycles[U].begin(), cycles[U].end()), cycles[U].end());
  }
  auto flat = [&](uint64_t y, int U) { for (uint64_t c : cycles[U]) if (parity(y & c)) return false; return true; };
  // two patterns are equivalent if their sum is flat on K; the class is given by the values on the closed walks
  vector<uint64_t> gen;
  { vector<uint64_t> red; for (uint64_t c : cycles[(1 << f) - 1]) { uint64_t v = 0; for (size_t i = 0; i < V.size(); i++) v |= uint64_t(parity(V[i] & c)) << i;
      for (uint64_t r : red) v = min(v, v ^ r); if (v) { red.push_back(v); gen.push_back(c); } } }
  auto cls = [&](uint64_t y) { uint64_t s = 0; for (size_t i = 0; i < gen.size(); i++) s |= uint64_t(parity(y & gen[i])) << i; return s; };
  uint64_t goal = cls(target); if (!goal) return true;
  vector<uint64_t> quad;                            // triples of all quadruples
  for (int a = 0; a < n; a++) for (int b = 0; b < a; b++) for (int c = 0; c < b; c++) for (int d = 0; d < c; d++)
    for (uint64_t t : {tri(a, b, c), tri(a, b, d), tri(a, c, d), tri(b, c, d)}) quad.push_back(t);
  vector<uint64_t> cl; vector<vector<bool>> split; set<uint64_t> seen;
  for (uint64_t x = 0; x < uint64_t(1) << V.size(); x++) {
    uint64_t y = 0; for (size_t i = 0; i < V.size(); i++) if (x >> i & 1) y ^= V[i];
    uint64_t s = cls(y); if (!s || seen.count(s)) continue;
    bool bad = false;
    for (size_t q = 0; q < quad.size() && !bad; q += 4) bad = parity(y & quad[q]) && parity(y & quad[q + 1]) && parity(y & quad[q + 2]) && parity(y & quad[q + 3]);
    if (bad) continue;
    seen.insert(s); vector<bool> P; bool any = false;
    for (int U = 0; U < 1 << (f - 1); U++) { bool ok = flat(y, U) && flat(y, (1 << f) - 1 - U); P.push_back(ok); any |= ok; }
    if (any) { cl.push_back(s); split.push_back(P); }
  }
  int k = cl.size(); vector<vector<bool>> ok(k, vector<bool>(k));
  for (int a = 0; a < k; a++) for (int b = 0; b < k; b++) for (size_t U = 0; U < split[a].size() && !ok[a][b]; U++) ok[a][b] = split[a][U] && split[b][U];
  auto sum = [&](auto self, uint64_t s, const List& from, int left) -> bool {  // s = sum of at most left compatible classes
    if (!s) return true; if (!left) return false;
    for (size_t i = 0; i < from.size(); i++) {
      List rest; for (size_t j = i + 1; j < from.size(); j++) if (ok[from[i]][from[j]]) rest.push_back(from[j]);
      if (self(self, s ^ cl[from[i]], rest, left - 1)) return true;
    }
    return false;
  };
  List all(k); iota(all.begin(), all.end(), 0);
  return sum(sum, goal, all, 5);
}
static void proveNode(const Claim& c, const Family& known, const Family& allowed) {
  char t = 0; trees >> t; nodes++;
  if (t == 'w') { List w(c.h.n); for (int& x : w) trees >> x; need(bool(trees), "tree file"); need(bounded(w, allowed), "leaf w"); }
  else if (t == 's') need(!separable(c.h, known), "leaf s");
  else if (t == 'g') need(any_of(c.goals.begin(), c.goals.end(), [&](const Family& G) { return witnessed(G, known); }), "leaf g");
  else {
    int S = 0; trees >> S; need(t == 'b' && trees && binary_search(allowed.begin(), allowed.end(), S), "branch");
    Family rest; for (int R : allowed) if (!inside(S, R)) rest.push_back(R);
    proveNode(c, known, rest);                      // S does not belong to I
    proveNode(c, unite(known, {S}), allowed);       // S belongs to I
  }
}
static void prove(const Claim& c) { claims++; proveNode(c, c.known, c.allowed); }

// ---------------------------------------------------------------- the table of q
struct Linear {                                     // a linear map on codes, tabulated on two halves
  vector<uint32_t> lo, hi;
  Linear(List p) : lo(1 << 14), hi(1 << 14) {
    for (uint32_t c = 0; c < 1 << 14; c++) { lo[c] = Pattern(9, c).code(p.data(), p.size()); hi[c] = Pattern(9, c << 14).code(p.data(), p.size()); }
  }
  uint32_t operator()(uint32_t c) const { return lo[c & 16383] ^ hi[c >> 14]; }
};
static int rankOf(const int* w) { int r = 0; for (int i = 0; i < 9; i++) { int s = 0; for (int j = i + 1; j < 9; j++) s += w[j] < w[i]; r = r * (9 - i) + s; } return r; }
struct SpecialPattern { int core; List w; int q[6]; };  // position i corresponds to the element w_i of the core
static unordered_map<uint32_t, SpecialPattern> special;
static Table T;
static size_t classes = 0;
struct Propagation {                                // computes q from the bits in the certificate
  Table F[2]; vector<Linear> face, move;
  template <class Bit> Propagation(Bit bit) {
    for (int t = 0; t < 2; t++) for (size_t y = 0; y < size_t(1) << 21; y++) {
      int p[9] = {t ? 7 : 1, 0, 1, 2, 3, 4, 5, 6, 7};
      F[t].push_back((Q(Pattern(8, y), p) + 8 * bit(size_t(t) << 21 | y)) & 15);
    }
    for (int k = 0; k < 9; k++) { List p; for (int i = 0; i < 9; i++) if (i != k) p.push_back(i); face.push_back(Linear(p)); }
    move.push_back(Linear({1, 0, 2, 3, 4, 5, 6, 7, 8})); move.push_back(Linear({8, 0, 1, 2, 3, 4, 5, 6, 7}));
  }
  int step(uint32_t x, int value, int t) const {    // value after position j is moved to the front
    int j = t ? 8 : 1, v = value;
    for (int i = 0; i < 9; i++) if (i != j && !(j == 1 && i == 0)) v += (i % 2 ? 1 : -1) * F[t][face[i](x)];
    return (j % 2 ? -v : v) & 15;
  }
  void flood(uint32_t s, int e) {
    int id[9]; iota(id, id + 9, 0); vector<uint32_t> stack{s};
    T[s] = (Q(Pattern(9, s), id) + 8 * e) & 15;
    while (!stack.empty()) {
      uint32_t x = stack.back(); stack.pop_back();
      for (int t = 0; t < 2; t++) { uint32_t y = move[t](x); if (T[y] == UNKNOWN) { T[y] = step(x, T[x], t); stack.push_back(y); } }
    }
  }
  Table floodSpecial(const Pattern& C, int e) const {   // values for the family F on the lists w of all elements of C, by rank
    Table val(362880, UNKNOWN); List id(9); iota(id.begin(), id.end(), 0); vector<List> stack{id};
    val[0] = (Q(C, id.data()) + 8 * e) & 15;
    while (!stack.empty()) {
      List w = stack.back(); stack.pop_back(); uint32_t x = C.code(w.data(), 9);
      for (int t = 0; t < 2; t++) {
        List v = w; rotate(v.begin(), v.begin() + (t ? 8 : 1), v.begin() + (t ? 9 : 2)); uint8_t& y = val[rankOf(v.data())];
        if (y == UNKNOWN) { y = step(x, val[rankOf(w.data())], t); stack.push_back(v); }
      }
    }
    return val;
  }
};
static void markSpecial() {
  for (int c = 0; c < 3; c++) {
    List w(9); iota(w.begin(), w.end(), 0);
    do { uint32_t x = cores[c].g.code(w.data(), 9); need(T[x] != EXCLUDED, "special patterns are not excluded");
      if (T[x] != SPECIAL) { T[x] = SPECIAL; special[x] = {c, w, {-1, -1, -1, -1, -1, -1}}; } } while (next_permutation(w.begin(), w.end()));
  }
}
static void specialValues(const Propagation& prop, const int* seed) {
  static const int start[4][2] = {{0, 0}, {1, 0}, {2, 0}, {2, 2}};   // core, index of a family
  for (int s = 0; s < 4; s++) {
    Core& C = cores[start[s][0]]; const Family& F = C.fam[start[s][1]]; Table val = prop.floodSpecial(C.g, seed[s]);
    for (auto& [x, P] : special) if (P.core == start[s][0]) for (auto& a : C.aut) {
      List w(9), inv(9); for (int i = 0; i < 9; i++) { w[i] = a[P.w[i]]; inv[a[i]] = i; }
      int k = find(C.fam.begin(), C.fam.end(), image(F, [&](int i) { return inv[i]; })) - C.fam.begin(), v = val[rankOf(w.data())];
      need(P.q[k] < 0 || P.q[k] == v, "q is well defined on special patterns"); P.q[k] = v;
    }
  }
  int id[9]; iota(id, id + 9, 0);
  for (auto& [x, P] : special) for (size_t k = 0; k < cores[P.core].fam.size(); k++)
    need(P.q[k] >= 0 && (P.q[k] - Q(Pattern(9, x), id)) % 8 == 0, "q = Q modulo 8 on special patterns");
}

// ---------------------------------------------------------------- sums over the ten faces
struct Face { int i, core; vector<Family> fam; int q[6]; };   // a special face d_i h, its families and values
struct Sum { int base; vector<Face> face; };
static bool facesOf(const Pattern& h, Sum& s) {     // false if a face is excluded
  s.base = 0; s.face.clear();
  for (int i = 0; i < 10; i++) {
    uint32_t x = h.face(i); if (T[x] == EXCLUDED) return false;
    int sg = i % 2 ? -1 : 1;
    if (T[x] != SPECIAL) { s.base += sg * T[x]; continue; }
    const SpecialPattern& P = special.at(x); Face f{i, P.core, {}, {}}; int at[9];
    for (int t = 0; t < 9; t++) at[P.w[t]] = t + (t >= i);
    for (size_t k = 0; k < cores[P.core].fam.size(); k++) { f.fam.push_back(image(cores[P.core].fam[k], [&](int e) { return at[e]; })); f.q[k] = sg * P.q[k]; }
    s.face.push_back(f);
  }
  return true;
}
template <class Do> static void choices(const Sum& s, Do f) {  // all choices of one family for each special face
  List k(s.face.size());
  for (;;) {
    int v = s.base; for (size_t i = 0; i < k.size(); i++) v += s.face[i].q[k[i]];
    need(v % 8 == 0, "the sum is 0 or 8"); f(k, v % 16 != 0);
    size_t i = 0; while (i < k.size() && ++k[i] == int(s.face[i].fam.size())) k[i++] = 0;
    if (i == k.size()) return;
  }
}
static int indexOf(const List& k) { int r = 0; for (int x : k) r = 6 * r + x; return r; }
struct Model { bool exists = false; Pattern h{10}; Sum s; vector<bool> bad; };
static vector<Model> models;                        // core C on the positions 0,...,8 and a column c for position 9
static void setModels() {
  models.resize(3 * 256); int id[9]; iota(id, id + 9, 0);
  for (int c = 0; c < 3; c++) for (int col = 0; col < 256; col++) {
    Model& M = models[c * 256 + col]; M.h = Pattern(10, cores[c].g.code(id, 9) << 8 | col);
    if (!(M.exists = facesOf(M.h, M.s) && M.h.hasEven(5))) continue;
    M.bad.resize(36); need(M.s.face.size() <= 2, "at most two special faces");
    choices(M.s, [&](const List& k, bool b) { M.bad[indexOf(k)] = b; });
  }
}
// at: an isomorphism from the core c to the face of h at position at[9]. Compares the sums for h and for the model.
static void sameAsModel(const Pattern& h, int c, const int* at) {
  int to[10], col = 0; for (int x = 0; x < 10; x++) to[at[x]] = x;
  for (int x = 1; x < 9; x++) col |= h.h(at[0], at[x], at[9]) << (x - 1);
  const Model& M = models[c * 256 + col]; if (!M.exists) { need(!h.hasEven(5), "model"); return; }
  Sum s; need(facesOf(h, s) && M.s.face.size() == s.face.size(), "model");
  vector<pair<int, List>> tr;                       // face number and family numbers in the model
  for (auto& f : s.face) {
    size_t j = 0; while (j < M.s.face.size() && M.s.face[j].i != to[f.i]) j++;
    need(j < M.s.face.size() && M.s.face[j].core == f.core, "model"); List num;
    for (auto& F : f.fam) { Family G = image(F, [&](int x) { return to[x]; }); auto& V = M.s.face[j].fam;
      num.push_back(find(V.begin(), V.end(), G) - V.begin()); need(num.back() < int(V.size()), "model"); }
    tr.push_back({int(j), num});
  }
  choices(s, [&](const List& k, bool b) { List m(k.size()); for (size_t i = 0; i < k.size(); i++) m[tr[i].first] = tr[i].second[k[i]];
    need(M.bad[indexOf(m)] == b, "the sum does not depend on the order"); });
}
static const SpecialPattern& chart(const Pattern& h, int i, int* at) {   // an isomorphism from a core to the special face at i
  const SpecialPattern& P = special.at(h.face(i)); for (int t = 0; t < 9; t++) at[P.w[t]] = t + (t >= i); at[9] = i; return P;
}
static void checkSpecialFaces(const Pattern& h) {   // the sum vanishes exactly if it does for an isomorphic model
  int i = 0, at[10]; while (T[h.face(i)] != SPECIAL) i++;
  const SpecialPattern& P = chart(h, i, at); sameAsModel(h, P.core, at);
}
static void checkModels() {                         // isomorphic models have the same sums
  for (auto& M : models) if (M.exists) for (auto& f : M.s.face) {
    int at[10], b[10]; chart(M.h, f.i, at); b[9] = f.i;
    for (auto& a : cores[f.core].aut) { for (int x = 0; x < 9; x++) b[x] = at[a[x]]; sameAsModel(M.h, f.core, b); }
  }
}
static Family doubled(const Face& f) { return unite(f.fam[0], f.fam[1]); }   // union of the two families with seven sets
static vector<Pattern> refuted;                     // patterns on ten positions with a refutation in the tree file
static vector<List> refutedDegrees;
static bool isRefuted(const Pattern& h) {
  List d = degrees(h); sort(d.begin(), d.end());
  for (size_t i = 0; i < refuted.size(); i++) if (d == refutedDegrees[i] && !isomorphisms(refuted[i], h, false).empty()) return true;
  return !h.hasEven(5);
}
static void checkTable(int threads) {
  uint8_t cut[9][256];                              // column of position 9 after deleting position k
  for (int k = 1; k <= 8; k++) for (int c = 0; c < 256; c++) cut[k][c] = (c & ((1 << (k - 1)) - 1)) | c >> k << (k - 1);
  atomic<uint32_t> next{0}; atomic<long long> nine{0}, ten{0}, direct{0}, spec{0};
  auto work = [&] {
    long long n9 = 0, n10 = 0, nd = 0, ns = 0; int id[9]; iota(id, id + 9, 0);
    for (uint32_t s; (s = next.fetch_add(1 << 16)) < T.size();) for (uint32_t x = s; x < s + (1 << 16); x++) {
      if (T[x] == EXCLUDED) continue;
      n9++; Pattern g(9, x); int q0 = Q(g, id);
      need(q0 % 2 == (g.h(0, 1, 2) & g.h(2, 3, 4) & g.h(4, 5, 6) & g.h(6, 7, 8)), "(i)");
      if (T[x] != SPECIAL) {
        need(T[x] < 16 && (T[x] - q0) % 8 == 0, "q = Q modulo 8");
        for (int i = 0; i < 8; i++) { bool twins = true; for (int c = 0; c < 9; c++) if (g.h(i, i + 1, c)) twins = false; need(!twins || T[x] == 0, "(ii)"); }
      }
      uint8_t sum[256], bad[256]; int r = 0; const uint8_t* F[9];
      for (int k = 0; k < 9; k++) F[k] = &T[g.face(k) << 7];
      for (int i = 2; i <= 8; i++) r |= g.m[1][i] << (i - 2);
      for (int c = 0; c < 256; c++) sum[c] = bad[c] = F[0][c >> 1 ^ r ^ (c & 1 ? 127 : 0)];
      for (int k = 1; k <= 8; k++) for (int c = 0; c < 256; c++) { uint8_t v = F[k][cut[k][c]]; bad[c] |= v; sum[c] += k % 2 ? -v : v; }
      for (int c = 0; c < 256; c++) if (!(bad[c] & EXCLUDED)) {
        n10++;
        if ((bad[c] | T[x]) & SPECIAL) { ns++; checkSpecialFaces(Pattern(10, uint64_t(x) << 8 | c)); }
        else if ((sum[c] - T[x]) & 15) { nd++; need(isRefuted(Pattern(10, uint64_t(x) << 8 | c)), "(iii)"); }
      }
    }
    nine += n9; ten += n10; direct += nd; spec += ns;
  };
  vector<thread> pool; for (int i = 0; i < threads; i++) pool.emplace_back(work);
  for (auto& t : pool) t.join();
  printf("patterns on nine positions that are not excluded: %lld, special: %zu\n", nine.load(), special.size());
  printf("patterns on ten positions without excluded faces: %lld\n", ten.load());
  printf("  no special face and nonzero sum, refuted: %lld;  with special faces: %lld\n", direct.load(), spec.load());
}

// ---------------------------------------------------------------- the statements about admissible pairs
static void checkForced() {                         // some family of every special pattern is contained in I
  for (auto& C : cores) prove({C.g, {}, C.fam, C.g.evenSets()});
}
static void checkDefects() {                        // sum 8 forces a doubled face
  long cases = 0, reps = 0;
  for (int c = 0; c < 3; c++) for (int col = 0; col < 256; col++) {
    const Model& M = models[c * 256 + col]; if (!M.exists) continue;
    vector<Family> goals; for (auto& f : M.s.face) if (f.core) goals.push_back(doubled(f));
    choices(M.s, [&](const List& k, bool b) {
      if (!b) return; cases++; Family known;
      for (size_t i = 0; i < k.size(); i++) known = unite(known, M.s.face[i].fam[k[i]]);
      for (auto& a : cores[c].aut) {                // only the least of the images under automorphisms of the core
        int inv[10]; for (int i = 0; i < 9; i++) inv[a[i]] = i; inv[9] = 9;
        int col2 = 0; for (int x = 1; x < 9; x++) col2 |= M.h.h(a[0], a[x], 9) << (x - 1);
        if (make_pair(col2, image(known, [&](int i) { return inv[i]; })) < make_pair(col, known)) return;
      }
      reps++; prove({M.h, known, goals, M.h.evenSets()});
    });
  }
  printf("pairs (pattern, families) with sum 8: %ld, retained choices including ties: %ld\n", cases, reps);
}
static vector<uint32_t> active;
static void checkActive() {                         // the four equations
  auto mask = [](int a, int b, int c) { uint32_t r = 0; for (int i = 0; i < 28; i++) r |= uint32_t(Pattern(9, uint64_t(1) << i).h(a, b, c)) << i; return r; };
  vector<uint32_t> zero, one{mask(0, 1, 2), mask(0, 5, 8), mask(1, 2, 3), mask(3, 4, 5)};
  for (int S : W) for (int a = 0; a < 9; a++) for (int b = 0; b < a; b++) for (int c = 0; c < b; c++) if (inside(1 << a | 1 << b | 1 << c, S)) zero.push_back(mask(a, b, c));
  for (uint32_t x = 0; x < 1u << 28; x++) {
    bool ok = true; for (size_t i = 0; ok && i < 4; i++) ok = parity(x & one[i]); for (size_t i = 0; ok && i < zero.size(); i++) ok = !parity(x & zero[i]);
    if (ok) active.push_back(x);
  }
  need(active.size() == 8, "eight active patterns"); set<uint32_t> found;
  for (int c = 1; c < 3; c++) {
    List s(9); iota(s.begin(), s.end(), 0);         // position i of the pattern is the element s_i of the core
    do if (image(W, [&](int i) { return s[i]; }) == W) { uint32_t x = cores[c].g.code(s.data(), 9);
      for (auto& F : {A, B}) { Family G = image(F, [&](int i) { return s[i]; }); need(G == A || G == B, "A and B are permuted"); }
      need(count(active.begin(), active.end(), x) == 1, "charts are active"); found.insert(x); } while (next_permutation(s.begin(), s.end()));
  }
  need(found.size() == 8, "active patterns are red");
}
static void checkComparison() {
  struct Kept { Pattern h; int type; Family E; }; vector<Kept> kept; long all = 0, pairs = 0, byTree = 0, second = 0;
  auto moved = [](const Family& F, int j) { return image(F, [&](int i) { return i == j ? 9 : i; }); };   // j replaced by 9
  for (uint32_t a : active) for (int col = 0; col < 256; col++) {
    Pattern h(10, uint64_t(a) << 8 | col); Sum s; if (!facesOf(h, s) || !h.hasEven(5)) continue; all++;
    auto bad = [&](const Family& F9, const Family& Fj) {   // is the sum 8 for these families on face 9 and on the other special face
      int v = s.base; for (auto& f : s.face) v += f.q[find(f.fam.begin(), f.fam.end(), f.i == 9 ? F9 : Fj) - f.fam.begin()]; return v % 16 != 0; };
    int type = -1; Family Aj, Bj;                   // 0-8: a second special face; 10: type A; 11: type B
    if (s.face.size() == 1) { need(bad(A, A) != bad(B, B), "A and B have different values"); type = bad(A, A) ? 11 : 10; }
    else {
      const Face& f = s.face[0]; Aj = moved(A, f.i); Bj = moved(B, f.i);
      if (f.core > 0 && count(f.fam.begin(), f.fam.end(), Aj) && count(f.fam.begin(), f.fam.end(), Bj) && !bad(A, Aj) && !bad(B, Bj) && bad(A, Bj) && bad(B, Aj)) type = f.i;
    }
    char t = 0; trees >> t; need(t == 'x' || t == 'k', "tree file");
    if (t == 'x') { prove({h, W, {}, h.evenSets()}); continue; }
    need(type >= 0, "type");
    if (type < 10) for (auto& F : s.face[0].fam) if (F.size() == 9) { second++; prove({h, unite(W, F), {Aj, Bj}, h.evenSets()}); }
    kept.push_back({h, type, h.evenSets()});
  }
  int m = 0; trees >> m; vector<List> weights(m, List(10)); for (auto& w : weights) for (int& x : w) trees >> x; need(bool(trees), "tree file");
  for (size_t i = 0; i < kept.size(); i++) for (size_t j = 0; j < i; j++) if (kept[i].type != kept[j].type) {
    const Kept &u = kept[i].type >= 10 ? kept[i] : kept[j], &v = kept[i].type >= 10 ? kept[j] : kept[i]; Family known = W;   // u has type A or B if one of them has
    if (u.type >= 10 && v.type < 10) { Family O = moved(u.type == 10 ? B : A, v.type); if (any_of(O.begin(), O.end(), [&](int S) { return !u.h.even(S); })) continue; known = unite(W, O); }
    pairs++; Family E; set_intersection(u.E.begin(), u.E.end(), v.E.begin(), v.E.end(), back_inserter(E));
    if (any_of(weights.begin(), weights.end(), [&](const List& w) { return bounded(w, E); })) continue;
    byTree++; prove({u.h, known, {}, E});
  }
  int n[12] = {}; for (auto& k : kept) n[k.type]++;
  printf("extensions of the active patterns: %ld, not refuted %zu (type A %d, type B %d, type 0-8 %d), secondary families %ld\n", all, kept.size(), n[10], n[11], int(kept.size()) - n[10] - n[11], second);
  printf("pairs of different types: %ld, by %d weight vectors except %ld\n", pairs, m, byTree);
}

int main(int argc, char** argv) {
  need(argc >= 3, "usage: check512 table512.bin trees512.txt [threads]");
  ifstream f(argv[1], ios::binary); vector<uint8_t> cert((istreambuf_iterator<char>(f)), istreambuf_iterator<char>()); trees.open(argv[2]);
  auto bit = [&](size_t i) { need(i / 8 < cert.size(), "table file too short"); return cert[i / 8] >> (i % 8) & 1; };
  T = excludedPatterns(); setCores(); markSpecial();
  for (auto& v : T) if (v != EXCLUDED && v != SPECIAL) v = UNKNOWN;
  Propagation prop(bit); size_t p = size_t(1) << 22; int seed[4]; for (int& s : seed) s = bit(p++);
  for (size_t s = 0; s < T.size(); s++) if (T[s] == UNKNOWN) { prop.flood(s, bit(p++)); classes++; }
  need((p + 7) / 8 == cert.size(), "length of the table file");
  specialValues(prop, seed); setModels(); checkModels();
  printf("table computed, %zu classes on nine positions neither excluded nor special\n", classes);
  int m = 0; trees >> m; for (int i = 0; i < m; i++) { uint64_t c; trees >> c; need(bool(trees), "tree file"); Pattern h(10, c); refuted.push_back(h); refutedDegrees.push_back(degrees(h)); sort(refutedDegrees[i].begin(), refutedDegrees[i].end()); prove({h, {}, {}, h.evenSets()}); }
  checkForced(); checkDefects(); checkActive(); checkComparison();
  string rest; need(!(trees >> rest), "end of the tree file");
  printf("trees: %d refuted patterns, %ld claims, %ld nodes\n", m, claims, nodes); fflush(stdout);
  checkTable(argc > 3 ? max(1, atoi(argv[3])) : max(1u, thread::hardware_concurrency()));
  puts("VERIFIED");
}
