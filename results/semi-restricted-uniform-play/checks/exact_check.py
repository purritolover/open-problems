"""Exact check of both charts with fractions, separate from the Lean proof.

For every vector of remaining uses it solves the one-round matrix game exactly and verifies
optimal strategies for both sides. Then it compares a uniform move with the best one.
Usage: python3 exact_check.py seven | eleven
"""
from fractions import Fraction as F
import itertools, sys

CHARTS = {
    "seven": ("0000111 1001100 1100001 1010001 0011010 0111000 0100110", (2, 3, 3, 1, 1, 1, 1)),
    "eleven": ("01110100001 00001011011 01000101101 01101010100 10100111000 01010010110 "
               "10100001110 10010100011 11001001010 10111000001 00011110100", (1,) * 11),
}


def solve(M):
    """Value of a matrix game (row player maximises), by the simplex method with Bland's rule."""
    m, k = len(M), len(M[0])
    s = 1 - min(map(min, M))
    T = [[x + s for x in M[i]] + [F(int(i == j)) for j in range(m)] + [F(1)] for i in range(m)]
    z = [F(-1)] * k + [F(0)] * (m + 1)
    B = [k + i for i in range(m)]
    while True:
        c = next((j for j in range(k + m) if z[j] < 0), None)
        if c is None:
            break
        r = min((i for i in range(m) if T[i][c] > 0), key=lambda i: (T[i][-1] / T[i][c], B[i]))
        q = T[r][c]
        T[r] = [x / q for x in T[r]]
        for i in range(m):
            if i != r and T[i][c] != 0:
                q = T[i][c]
                T[i] = [x - q * y for x, y in zip(T[i], T[r])]
        q = z[c]
        z = [x - q * y for x, y in zip(z, T[r])]
        B[r] = c
    w = 1 / z[-1]
    col = [F(0)] * k
    for i, b in enumerate(B):
        if b < k:
            col[b] = T[i][-1] * w
    row = [z[k + i] * w for i in range(m)]
    v = w - s
    assert min(col) >= 0 and min(row) >= 0 and sum(col) == 1 == sum(row)
    assert max(sum(a * b for a, b in zip(M[i], col)) for i in range(m)) == v
    assert min(sum(row[i] * M[i][j] for i in range(m)) for j in range(k)) == v
    return v, col


name = sys.argv[1]
rows, start = CHARTS[name]
rows = rows.split()
n = len(rows)
A = [[int(rows[i][j]) - int(rows[j][i]) for j in range(n)] for i in range(n)]
assert all(row.count("1") == n // 2 for row in rows)
assert all((A[i][j] != 0) == (i != j) for i in range(n) for j in range(n))
S = {(0,) * n: F(0)}
for r in itertools.product(*[range(x + 1) for x in start]):
    if any(r):
        left = [v for v in range(n) if r[v]]
        M = [[A[u][v] + S[tuple(x - (i == v) for i, x in enumerate(r))] for v in left]
             for u in range(n)]
        S[r], col = solve(M)
        if len(left) == n:
            excess = max(sum(row) / n for row in M) - S[r]
            if excess:
                print("uses", r, "value", float(S[r]), "a uniform move costs", float(excess))
print("positions:", len(S) - 1)
print("one optimal first move:", [round(float(x), 5) for x in col])
