# Lean proof: quotients of expansive actions of the Heisenberg group

Lean 4.34.1 with Mathlib v4.34.1 accepts the whole proof. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No published theorem is assumed: everything that is not in Mathlib is proved here.

## What is proved

The definitions are in [`Heis/Statement.lean`](Heis/Statement.lean), which uses nothing beyond Mathlib. `QuotientsOfExpansiveAreExpansive Γ` says: whenever Γ acts on a compact Hausdorff abelian group X by continuous automorphisms, the action is expansive, and Y is a closed invariant subgroup, the action on X/Y is expansive.

The theorems are at the end of [`Heis/Main.lean`](Heis/Main.lean):

- `heisenberg_quotients_expansive`: this holds for the discrete Heisenberg group. This is Problem 5.26 of Lind and Schmidt.
- `quotients_expansive`: it holds for every group Γ with a homomorphism from the product of the Heisenberg group and some Z^k onto a subgroup of finite index.

Lean checks that the proof is correct. It cannot check that the statement says what was meant, so `Statement.lean` is the file to read. Lean says nothing about whether the result is new.

## Files

| File | What it proves | In the paper |
|---|---|---|
| `Statement.lean` | the definitions and the statement | Theorem 1 |
| `Noeth.lean` | the group rings are noetherian | quoted as standard |
| `Chars.lean`, `Dual.lean` | the facts about characters of compact abelian groups | quoted as standard |
| `Transfer.lean` | expansiveness in terms of bounded functionals | Proposition 2 |
| `Approx.lean`, `Eigen.lean` | bounded functionals that are eigenvectors of a central element | Lemma 4 |
| `Bounded.lean` | bounded functionals, the Artin–Rees argument, and making central elements scalar | Lemmas 5 and 6 |
| `Model.lean`, `Density.lean` | twisted ℓ¹ and its link with bounded functionals | Proposition 7 |
| `Rank.lean` | twisted ℓ¹ is torsion-free | Lemma 8 |
| `Tensor.lean`, `Step.lean` | the step for torsion-free quotients | Lemmas 9 and 10 |
| `Torus.lean`, `Algebra.lean` | the algebraic theorem | Theorem 3 |
| `Main.lean` | the final theorems, and the axioms used | Theorem 1 |

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes a minute or two. Near the end it prints the axioms that the two theorems depend on.
