"""Distance between A = sum of weighted coins and the paper's Y, by exact quantile coupling at 80 to 160 digits.
Part 1: the most distant examples found so far. Part 2: Bin(m,1/2) times 2/3."""
from fractions import Fraction as Fr
from mpmath import mp, mpf, exp, atan2, sin, cos, pi, nstr

def distance(weights, logodds, D):
    """weights: integers k, meaning k/D < 1."""
    o = [exp(mpf(s)) for s in logodds]
    tr = [(r, mpf(k)/D, sin(pi*k/D), cos(pi*k/D)) for r, k in zip(o, weights)]
    def F(s):
        return sum(atan2(r*exp(a*s)*si, 1 + r*exp(a*s)*c) for r, a, si, c in tr)/pi
    A = [mpf(1)]
    for r, k in zip(o, weights):
        n = [mpf(0)]*(len(A)+k)
        for i, v in enumerate(A):
            n[i] += v/(1+r); n[i+k] += v*r/(1+r)
        A = n
    B = [mpf(1)]; i = 1
    while Fr(2*i-1, 2) < Fr(sum(weights), D):
        lo, hi = mpf(-600), mpf(600)
        for _ in range(150):
            m = (lo+hi)/2
            if F(m) < i-mpf(1)/2: lo = m
            else: hi = m
        p, q = 1/(1+exp(lo)), 1/(1+exp(-lo))
        n = [mpf(0)]*(len(B)+1)
        for j, v in enumerate(B):
            n[j] += v*q; n[j+1] += v*p
        B = n; i += 1
    eps = mpf(10)**(-mp.dps+15)
    i = l = 0; a, b = A[0], B[0]; W = Fr(0)
    while True:
        while a <= eps and i < len(A)-1: i += 1; a += A[i]
        while b <= eps and l < len(B)-1: l += 1; b += B[l]
        if a <= eps or b <= eps: return W
        W = max(W, abs(Fr(i, D)-l)); m = min(a, b); a -= m; b -= m

mp.dps = 80
print("extreme examples (expected 37/26, 10/7, 7/5):",
      distance([25, 12], ['-18.8', '13.8'], 26),
      distance([16, 27, 15, 10], ['34', '34', '-14.3', '-15.4'], 28),
      distance([11, 14, 12, 14, 12, 12], ['-2.152', '-13.171', '33.092', '32.79', '-0.725', '29.59'], 15))
mp.dps = 160
for m in (6, 30, 90): print("Bin(%d,1/2) times 2/3:" % m, distance([2]*m, [0]*m, 3), flush=True)
