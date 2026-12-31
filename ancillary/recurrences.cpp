// Test mentioned after Question 7.3 of the paper: no linear recurrence with polynomial coefficients for {1324,1432} and {1234,1324}.
// Computes the numbers a_0,...,a_{N-1} of involutions modulo p=1000003 with the rules of Theorem 6.8, and then, for every r>=1 and the largest
// d with (r+1)(d+1) <= N-r, the rank modulo p of the homogeneous linear system for the coefficients of P_0,...,P_r (degree <= d) in
//      sum_j P_j(n) a_{n+j} = 0,   0 <= n < N-r.
// Full column rank modulo p implies that the only solution over the rational numbers is zero; smaller d use a subset of the columns.
// g++ -O2 -std=c++17 -o recurrences recurrences.cpp;  ./recurrences [N]
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
typedef unsigned long long u;
const u p = 1000003;
u power(u a, u e) { u r = 1; for (; e; e >>= 1, a = a * a % p) if (e & 1) r = r * a % p; return r; }
vector<u> numbers(char w, int N) {                    // w='a': {1234,1324}, labels (h,C,k);  w='c': {1324,1432}, labels (h,I,l)
    int S = N + 3; auto id = [&](int h, int i, int l) { return ((size_t)h * S + i) * S + l; };
    vector<vector<u>> f(3, vector<u>((size_t)S * S * S, 0)); vector<u> two(S, 1), a(N, 0); a[0] = 1;
    for (int i = 1; i < S; i++) two[i] = two[i-1] * 2 % p;
    auto add = [&](u &x, u y) { x += y; if (x >= p) x -= p; };
    // m full involutions with the label (h,i,l): labels of the ins_j that are not full
    auto step = [&](vector<u> &G, int h, int i, int l, u m, auto full) {
        for (int j = 0; j <= h; j++) { if (full(j)) continue; int H, J, L;
            if (w == 'c') { if (j == 0) H = i + 1, J = 1, L = i; else if (j < i) H = J = j + 1, L = 0; else if (j == i) H = i + l + 1, J = i + 1, L = l; else H = j + 1, J = i, L = min(l, j - i); }
            else { if (j == 0) H = h + 1, J = i + 1, L = l + 1; else if (j <= l) H = h + 1, J = j, L = 0; else if (j <= i) H = i + 1, J = j, L = 0; else H = j, J = i, L = l; }
            add(G[id(H, J, L)], m); } };
    for (int n = 1; n < N; n++) {
        auto &F = f[n % 3], &G1 = f[(n + 1) % 3], &G = f[(n + 2) % 3]; fill(G.begin(), G.end(), 0); u tot = 0;
        for (int h = 0; h <= n; h++) for (int i = 0; i <= h; i++) for (int l = 0; l <= h; l++) tot += F[id(h, i, l)];
        if (w == 'c') { tot++; step(G, n, n, 0, 1, [&](int) { return false; });
            for (int A = 1; 2 * A <= n; A++) { tot++; bool e = 2 * A == n; step(G, n, A, A, 1, [&](int j) { return e && j == A; }); }
            vector<u> s(S, 0);
            for (int i = 1; i <= n; i++) { for (int l = 0; i + l <= n; l++) { u z = 0;
                    for (int j = n; j > i; j--) { add(z, F[id(j, i, l)]); if (z) add(G[id(j + 1, i, min(l, j - i))], z); }
                    for (int h = i; h <= n; h++) if (u c = F[id(h, i, l)]) { add(s[i], c); add(G[id(i + l + 1, i + 1, l)], c); } }
                add(G[id(i + 1, 1, i)], s[i]); }
            u z = 0; for (int j = n; j >= 1; j--) { add(G[id(j + 1, j + 1, 0)], z); add(z, s[j]); } }
        else { tot++; step(G, n, n, n, 1, [&](int j) { return 2 * j <= n; });
            for (int i = 0; i < n; i++) for (int d = 1; 2 * i + d + 1 <= n; d++) {      // i blocks 1, then a block 1+(decreasing of length d)
                int r = n - 2 * i - 2 * (d + 1); u m = (r >= 0 ? two[r / 2] : 0) + (2 * i + d + 1 == n); if (!m) continue; m %= p;
                tot += m; step(G, n, i + d, i, m, [&](int j) { return j <= i; }); add(G1[id(n, i + d, i)], m); }
            for (int c = 1; c <= n; c++) for (int k = 0; k <= c; k++) { u z = 0;
                for (int j = n; j > c; j--) { add(z, F[id(j, c, k)]); if (z) add(G[id(j, c, k)], z); }
                for (int h = c; h <= n; h++) if (u q = F[id(h, c, k)]) add(G[id(h + 1, c + 1, k + 1)], q); }
            for (int h = 1; h <= n; h++) { vector<u> s(S, 0); for (int c = 1; c <= h; c++) for (int k = 0; k <= c; k++) add(s[k], F[id(h, c, k)]);
                u z = 0; for (int j = n; j >= 1; j--) { add(z, s[j]); add(G[id(h + 1, j, 0)], z); } }
            for (int c = 1; c <= n; c++) { vector<u> s(S, 0); for (int k = 0; k <= c; k++) for (int h = c; h <= n; h++) add(s[k], F[id(h, c, k)]);
                u z = 0; for (int j = 1; j <= c; j++) { add(z, s[j - 1]); add(G[id(c + 1, j, 0)], z); } } }
        a[n] = tot % p; }
    return a; }
bool full_rank(vector<vector<u>> M) { size_t r = 0, R = M.size(), C = M[0].size();
    for (size_t c = 0; c < C; c++) { size_t k = r; while (k < R && !M[k][c]) k++; if (k == R) return false; swap(M[k], M[r]);
        u iv = power(M[r][c], p - 2); for (size_t j = c; j < C; j++) M[r][j] = M[r][j] * iv % p;
        for (size_t i = r + 1; i < R; i++) if (u q = M[i][c]) for (size_t j = c; j < C; j++) M[i][j] = (M[i][j] + (p - q) * M[r][j]) % p;
        r++; }
    return true; }
int main(int argc, char **argv) { int N = argc > 1 ? atoi(argv[1]) : 231; bool good = true;
    for (char w : {'c', 'a'}) { auto a = numbers(w, N); int pairs = 0; bool ok = true;
        const int known[2][8] = {{17, 36, 77, 168, 360, 798, 1712, 3831}, {18, 38, 89, 196, 468, 1058, 2552, 5864}};    // Table 1, lengths 5..12
        for (int i = 0; i < 8 && i + 5 < N; i++) ok &= a[i + 5] == (u)known[w == 'a'][i];
        for (int r = 1; r < N; r++) { int e = N - r, d = e / (r + 1) - 1; if (d < 0) break; pairs += d + 1; vector<vector<u>> M(e);
            for (int n = 0; n < e; n++) for (int j = 0; j <= r; j++) { u v = a[n + j]; for (int k = 0; k <= d; k++) { M[n].push_back(v); v = v * n % p; } }
            if (!full_rank(M)) { ok = false; printf("no full rank: r=%d d=%d\n", r, d); } }
        printf("%s: %d numbers, %d pairs (r,d), no recurrence: %s\n", w == 'c' ? "{1324,1432}" : "{1234,1324}", N, pairs, ok ? "ok" : "ERROR"); good &= ok; }
    return !good; }
