"""Numerical test of the theorem. It supports the result but is not part of the proof.

For a set X of nonzero residues mod M with X = -X, and Y the other nonzero residues, it solves
    sqrt(sum_{k in X} l_k (1 - cos(2 pi jk/M))) + sqrt(sum_{k in Y} l_k (1 - cos(2 pi jk/M))) = 1
for l_k = l_{-k} >= 0 by least squares, builds the points and measures all distances.
It does not use the fixed point map from the paper. Needs numpy and scipy.
"""
import itertools
import numpy as np
from scipy.optimize import least_squares


def solve(M, half, tries=30):
    H = list(range(1, M // 2 + 1))
    rng = np.random.default_rng(0)
    C = np.array([[(1 if 2 * k == M else 2) * (1 - np.cos(2 * np.pi * j * k / M)) for k in H] for j in H])
    inX = np.array([k in half for k in H])

    def f(r):
        l = r * r
        return np.sqrt(C[:, inX] @ l[inX] + 1e-300) + np.sqrt(C[:, ~inX] @ l[~inX] + 1e-300) - 1

    best = None
    for _ in range(tries):
        s = least_squares(f, rng.uniform(.3, 1, len(H)) / np.sqrt(M), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        e = abs(s.fun).max()
        if best is None or e < best[0]:
            best = (e, s.x ** 2)
        if e < 1e-12:
            break
    return best[1], inX, H


def points(M, l, inX, H):
    """Coordinates sqrt(l_k/2)(cos + sin)(2 pi jk/M), one for each residue k."""
    j = np.arange(M)
    parts = ([], [])
    for lk, x, k in zip(l, inX, H):
        for m in {k, M - k}:
            t = 2 * np.pi * j * m / M
            parts[0 if x else 1].append(np.sqrt(lk / 2) * (np.cos(t) + np.sin(t)))
    return [np.array(c).T.reshape(M, -1) for c in parts]


def error(x, y):
    d = lambda z: np.sqrt(((z[:, None] - z[None]) ** 2).sum(-1))
    return abs((d(x) + d(y))[np.triu_indices(len(x), 1)] - 1).max()


def build(a, b):
    """a + b + 1 points in R^a x R^b, as in Section 4 of the paper."""
    if a % 2 and b % 2 == 0:
        y, x = build(b, a)
        return x, y
    e = a // 2
    M = 2 * e + b + 1
    if e == 0:
        x = np.zeros((M, 0))
        y = np.sqrt(.5) * np.linalg.svd(np.eye(M) - 1 / M)[0][:, :b]
    else:
        x, y = points(M, *solve(M, set(range(1, e + 1))))
    if a % 2:
        s2, r = (x[0] ** 2).sum(), np.linalg.norm(y[0])
        z = np.sqrt((1 - r) ** 2 - s2)
        x = np.vstack([np.hstack([x, np.zeros((M, 1))]), np.append(np.zeros(2 * e), z)])
        y = np.vstack([y, np.zeros(b)])
    assert x.shape == (a + b + 1, a) and y.shape == (a + b + 1, b)
    return x, y


worst = n = 0
for M in range(3, 17):
    H = range(1, M // 2 + 1)
    for r in range(1, len(H)):
        for half in itertools.combinations(H, r):
            worst = max(worst, error(*points(M, *solve(M, set(half)))))
            n += 1
print(f"all {n} symmetric splits X, Y with M <= 16: largest error {worst:.1e}")
print(f"all a, b <= 20: largest error {max(error(*build(a, b)) for a in range(1, 21) for b in range(1, 21)):.1e}")
for a, b in [(28, 40), (29, 39)]:
    print(f"(a, b) = ({a}, {b}), {a + b + 1} points: error {error(*build(a, b)):.1e}")
