"""Exact checks of the rules in the paper. No packages needed. Usage: python3 check_rules.py

A table of results is a matrix R with R[x][y] = 1, 0, -1 if x beat, tied with, or lost to y.
For each rule we go through every table and check that the shares are nonnegative and add up to 1,
that renaming the players changes nothing, and that improving one result never costs the
improving player anything. Then we compute exact win probabilities of the actual tournaments."""
import itertools, json, os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))

def is_top(R, j):
    row = [R[j][k] for k in range(len(R)) if k != j]
    return min(row) >= 0 and row.count(0) <= 1

def general_rule(R):
    """The rule of Section 3, for n >= 5. Also checks that it does not depend on the choice of (a,b,c)."""
    n = len(R); u = F(1, n); w = F(1, n - 2); found = None
    for a, b, c in itertools.permutations(range(n), 3):
        if R[a][b] != 0: continue
        rest = [k for k in range(n) if k not in (a, b, c)]
        if any(R[a][k] < 1 or R[b][k] < 1 for k in rest): continue
        full = all(R[c][k] == 1 for k in rest)
        ac, bc = R[a][c], R[b][c]
        if (ac, bc) == (1, 1): s = {a: F(0), b: F(0), c: w}; r = w
        else:
            r = F(0)
            if (ac, bc) == (0, 0): v = (F(1, 3),) * 3
            elif ac == 1: v = (F(2, 3), F(0), F(1, 3))
            elif bc == 1: v = (F(0), F(2, 3), F(1, 3))
            elif (ac, bc) == (-1, 0): v = (F(1, 3), F(0), F(2, 3)) if full else (u, F(2, 3) - u, F(1, 3))
            elif (ac, bc) == (0, -1): v = (F(0), F(1, 3), F(2, 3)) if full else (F(2, 3) - u, u, F(1, 3))
            else: v = (F(0), F(0), F(1)) if is_top(R, c) else (u, u, 1 - 2 * u)
            s = dict(zip((a, b, c), v))
        share = [s.get(k, r) for k in range(n)]
        assert found is None or found == share, "not well defined"
        found = share
    if found: return found
    tops = [j for j in range(n) if is_top(R, j)]
    assert len(tops) <= 1
    if tops: return [F(int(k == tops[0])) for k in range(n)]
    return [u] * n

def table_rule(name, q):
    T = json.load(open(os.path.join(HERE, name)))
    def rule(R):
        i = 0
        for x, y in itertools.combinations(range(4), 2): i = 3 * i + R[x][y] + 1
        return [F(v, q) for v in T[i]]
    return rule

def check(n, rule, label):
    pairs = list(itertools.combinations(range(n), 2)); count = 0; memo = {}
    def matrix(t):
        R = [[0] * n for _ in range(n)]
        for (x, y), v in zip(pairs, t): R[x][y] = v; R[y][x] = -v
        return R
    for t in itertools.product((-1, 0, 1), repeat=len(pairs)): memo[t] = rule(matrix(t))
    key = lambda R: tuple(R[x][y] for x, y in pairs)
    for t, s in memo.items():
        R = matrix(t); count += 1
        assert min(s) >= 0 and sum(s) == 1
        for i in range(n - 1):  # swaps of neighbours generate all renamings
            p = list(range(n)); p[i], p[i + 1] = i + 1, i
            s2 = memo[key([[R[p[x]][p[y]] for y in range(n)] for x in range(n)])]
            assert all(s2[x] == s[p[x]] for x in range(n))
        for i, j in itertools.permutations(range(n), 2):
            if R[i][j] < 1:
                R[i][j] += 1; R[j][i] -= 1
                assert memo[key(R)][i] >= s[i]
                R[i][j] -= 1; R[j][i] += 1
    print(f"{label}: all {count} tables pass")

def win_vector(n, rule, wins, m):
    """Exact win probabilities if every pair plays m >= 2 matches. `wins` lists the sure results;
    all other matches are fair coin flips."""
    pairs = list(itertools.combinations(range(n), 2)); free = [p for p in pairs if p not in wins]
    e = F(1, 2 ** m); total = [F(0)] * n
    for t in itertools.product((-1, 0, 1), repeat=len(free)):
        R = [[0] * n for _ in range(n)]
        for x, y in wins: R[x][y] = 1; R[y][x] = -1
        pr = F(1)
        for (x, y), v in zip(free, t): R[x][y] = v; R[y][x] = -v; pr *= e if v else 1 - 2 * e
        for k, v in enumerate(rule(R)): total[k] += pr * v
    return " ".join(map(str, total))

worst, best = table_rule("four_worst.json", 24), table_rule("four_best.json", 12)
check(4, worst, "four players, rule for the worst player")
check(4, best, "four players, rule against the best player")
check(5, general_rule, "five players, general rule")
two = [(x, y) for x in (0, 1) for y in range(2, 5)]
print("\nExact win probabilities, player 1 first, if every pair plays m matches:")
print("five players, 1 and 2 always beat 3, 4 and 5, all else even")
for m in (2, 3, 4, 10): print("  m =", m, ":", win_vector(5, general_rule, two, m))
print("four players, 1 always beats 3 and 4, all else even")
for m in (2, 3, 4, 10): print("  m =", m, ":", win_vector(4, worst, [(0, 2), (0, 3)], m))
print("four players, 1 and 2 always beat 3 and 4, all else even")
for m in (2, 3, 4, 10): print("  m =", m, ":", win_vector(4, best, [(0, 2), (0, 3), (1, 2), (1, 3)], m))
