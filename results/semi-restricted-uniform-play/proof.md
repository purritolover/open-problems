# Proof

## Setting

Let D be an Eulerian tournament on n options. Write a(u, v) = 1 if u beats v, −1 if v beats u, and 0 if u = v. This is what Norman gets in a round when Norman plays u and Rei plays v. Let r be the vector of Rei's remaining uses, let e_v be the vector with a 1 at v and 0 elsewhere, and let S(r) be Norman's expected score from r when both sides play optimally.

**Charts.** Row u of each table lists what option u beats: a 1 in column v means that u beats v.

```
Seven options          Eleven options
r = (2,3,3,1,1,1,1)    r = (1,1,1,1,1,1,1,1,1,1,1)

0000111                01110100001
1001100                00001011011
1100001                01000101101
1010001                01101010100
0011010                10100111000
0111000                01010010110
0100110                10100001110
                       10010100011
                       11001001010
                       10111000001
                       00011110100
```

In both tables every row and every column has (n−1)/2 ones, and exactly one of any two different options beats the other. So both charts are Eulerian tournaments.

## Two bounds

**Upper bound.** Suppose that U(r) ≥ 0 is a number and p_r a probability distribution on the options with uses left, for every r below the starting vector, such that for every option u

  Σ_v p_r(v) · (a(u, v) + U(r − e_v)) ≤ U(r).  (1)

If Rei plays p_r at every r, then by induction on the number of rounds no strategy of Norman scores more than U(r) from r. So S(r) ≤ U(r).

**Lower bound.** Suppose that L(0) = 0 and that L(r) is a number and q_r a probability distribution on all options such that for every option v with uses left

  Σ_u q_r(u) · (a(u, v) + L(r − e_v)) ≥ L(r).  (2)

If Norman plays q_r at every r, then in the same way Norman scores at least L(r) from r against every strategy of Rei.

## A uniform start

Let r be the starting vector, and suppose that every option has uses left and that Rei's first move is uniform. Norman can play a fixed option u in the first round and q afterwards. By the lower bound, Norman then scores at least

  (1/n) · Σ_v (a(u, v) + L(r − e_v)),  (3)

whatever Rei does after the first round. If (3) is larger than U(r) for some u, then a uniform first move costs Rei at least the difference, so no optimal strategy starts that way from r.

## The tables

Tables of U, L, p and q for all vectors below the starting vector are in [`lean/SemiRPS/Data.lean`](lean/SemiRPS/Data.lean). There are 768 vectors for the first chart and 2048 for the second. All entries are whole multiples of 2^−26, so (1) and (2) are inequalities between whole numbers, and Lean checks every one of them. In both charts u is the first option. The results are:

| Chart | U(r) | (3) is larger than U(r) by more than |
|---|---|---|
| Seven options | 5.30578985 (rounded up) | 0.0001 |
| Eleven options | 4.77260446 (rounded up) | 0.0004 |

So in both games every strategy of Rei that starts with a uniform move is worse than optimal play. An optimal strategy in the sense of the paper attains S(r) from every r. Hence neither chart has an optimal strategy that is uniform whenever every option is available, and the answer to the question is no. ∎

## Exact values

The script [`checks/exact_check.py`](checks/exact_check.py) finds S(r) as an exact fraction, with optimal strategies for both sides at every vector. It does not use the tables above, and Lean does not check its output.

| Chart | S(r) | Cost of a uniform first move |
|---|---|---|
| Seven options | 5.3057896642… | 0.00010851615… |
| Eleven options | 4.7726042208… | 0.00049742067… |
