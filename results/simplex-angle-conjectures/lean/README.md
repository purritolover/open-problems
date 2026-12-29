# Lean proofs: two conjectures on the dihedral angles of simplices

Lean 4.34.1 with Mathlib v4.34.1 accepts both proofs. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

The definitions are in [`SimplexAngles/Defs.lean`](SimplexAngles/Defs.lean), which uses nothing beyond Mathlib. The theorems are in [`SimplexAngles/Main.lean`](SimplexAngles/Main.lean). Both conjectures are from [arXiv:1512.02940](https://arxiv.org/abs/1512.02940).

- `conjecture_3_25`: if all k-dimensional faces of an n-simplex are nonobtuse, with 1 ≤ k ≤ n, then each facet makes an obtuse dihedral angle with at most n − k others, and there are at most (n + 1)(n − k)/2 obtuse dihedral angles. The matrix form is included, with the bound n − k + 1 for the positive entries of y, where the paper prints k + 1.
- `conjecture_7_5_false`: for every N there is a simplex of dimension n = N + 5 in ℝⁿ whose facets are all sub-orthocentric, but which has an obtuse dihedral angle and is not sub-orthocentric.

Not proved here: Remark 3 of the paper, which says that the bound n − k is attained and that the bound k + 1 fails when 2k < n.

Lean checks that the proofs are correct. It cannot check that the statements say what was meant, so `Defs.lean` and `Main.lean` are the files to read. Lean says nothing about whether the results are new.

## Files

| File | What it proves | In the paper |
|---|---|---|
| `Defs.lean` | the definitions | Section 1 |
| `Basic.lean` | normals, and normals of faces | Section 2 |
| `Conj325.lean` | the first conjecture | Section 3 |
| `Criterion.lean` | the elimination formula and the criterion | Section 2, Lemma 4 |
| `Existence.lean` | a simplex with given weights | Section 2 |
| `Network.lean` | the inequalities between the weights | Section 5, Cases A and B |
| `Conj75.lean` | the counterexample | Theorem 2 |
| `Main.lean` | the final statements | Theorems 1 and 2 |

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes a minute or two. Near the end it prints the axioms that the two theorems depend on.
