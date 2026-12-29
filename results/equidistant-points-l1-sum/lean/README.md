# Lean proof: a+b+1 equidistant points in the l1 sum of two Euclidean spaces

Lean 4.34.1 with Mathlib v4.34.1 accepts the whole proof. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

The statement is in [`Equi/Statement.lean`](Equi/Statement.lean), which uses nothing beyond Mathlib. The theorems are in [`Equi/Main.lean`](Equi/Main.lean):

- `linQuestion_true`: for all a, b ≥ 1, the space ℝ^a × ℝ^b with the norm |x| + |y| contains a + b + 1 points at pairwise distance 1.
- `equidistant_points`: the same, with the norm written out as square roots of sums of squares.

Lean checks that the proof is correct. It cannot check that the statement says what was meant, so `Statement.lean` is the file to read. Lean says nothing about whether the result is new.

## Brouwer's theorem is not ours

Mathlib v4.34.1 does not contain Brouwer's fixed point theorem. The folder [`FixedPointTheorems/`](FixedPointTheorems/) holds five files copied without changes from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4) (commit `93a3eed3364281a9dbf9652bb52356a8db65057c`), which prove it. They are copyright 2026 harfe and under the MIT licence, whose text is in [`FixedPointTheorems/LICENSE`](FixedPointTheorems/LICENSE).

## Files

| File | What it proves | In the paper |
|---|---|---|
| `Equi/Statement.lean` | the statement | Section 1 |
| `Equi/Fourier.lean` | facts about the cosine transform on ℤ/M | Section 2 |
| `Equi/Root.lean` | the lemma on square roots | Lemma 2 |
| `Equi/Fix.lean` | the fixed point argument, with Brouwer's theorem as a hypothesis | Proposition 3 |
| `Equi/Points.lean` | the points, the dimension count and the extra point | Section 4 |
| `Equi/Main.lean` | the theorems, with Brouwer's theorem supplied | Theorem 1 |
| `FixedPointTheorems/` | Brouwer's theorem, by harfe | used in Proposition 3 |

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes a minute or two. Near the end it prints the axioms that the two theorems depend on.
