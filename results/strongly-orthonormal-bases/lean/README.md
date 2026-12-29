# Lean proof: strongly orthonormal bases do not characterize inner product spaces

Lean 4.34.1 with Mathlib v4.34.1 accepts the whole proof. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

The definitions and the conjecture are in [`InnerProd/Statement.lean`](InnerProd/Statement.lean), which uses nothing beyond Mathlib. The theorems are at the end of [`InnerProd/Main.lean`](InnerProd/Main.lean):

- `conjecture_false`: for every n ≥ 3, Conjecture 2.11 of [arXiv:1407.5016](https://arxiv.org/abs/1407.5016) is false for spaces of dimension n.
- `exists_counterexample`: for every n ≥ 3 there is a real normed space of dimension n that is smooth and strictly convex, in which every unit vector belongs to a strongly orthonormal basis, and whose norm does not come from an inner product.

"Smooth" is stated as: the norm is differentiable at every nonzero point. `Nonempty (InnerProductSpace ℝ E)` says that the given norm comes from an inner product.

Lean checks that the proof is correct. It cannot check that the statement says what was meant, so `Statement.lean` is the file to read. Lean says nothing about whether the result is new.

## Files

| File | What it proves | In the paper |
|---|---|---|
| `Statement.lean` | the definitions and the conjecture | Section 1 |
| `Plane.lean` | the plane norm and its support functionals | Lemma 2 |
| `Space.lean` | the norm on H × ℝ, its properties and the family of vectors | Lemma 3, Section 3 |
| `Main.lean` | the theorems | Theorem 1 |

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes a minute or two. Near the end it prints the axioms that the two theorems depend on.
