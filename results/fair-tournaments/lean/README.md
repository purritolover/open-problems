# Lean proof: symmetric and honest tournaments that favour the worst players

Lean 4.34.1 with Mathlib v4.34.1 accepts the whole proof. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

The definitions and the four statements are in [`FairT/Statement.lean`](FairT/Statement.lean), which uses nothing beyond Mathlib. The theorems are at the end of [`FairT/Main.lean`](FairT/Main.lean):

- `conjecture_fails`: for every n ≥ 4, the sets 𝒜\*ₙ and 𝒜ₙ of [arXiv:1803.00823](https://arxiv.org/abs/1803.00823) are different, so Conjecture 4.2 is false.
- `best_two_never_win`: for every n ≥ 5, the vector (0, 0, 1/(n−2), …, 1/(n−2)) is in 𝒜ₙ.
- `worst_of_four`: 3/8 is the largest last coordinate of a vector in 𝒜₄.
- `best_of_four`: 1/6 is the smallest first coordinate of a vector in 𝒜₄.

Nothing from the paper is assumed. The step from a table to an actual tournament and the bounds for four players are proved here.

## How a tournament is modelled

A tournament is a finite decision tree. A node is a match between two players, a random choice with finitely many outcomes, or the end with a winner. Honesty is required at every match in the tree and for every matrix of match-winning probabilities. As in the paper, 𝒜ₙ is the closure of the set of win vectors at doubly monotonic matrices. Players are numbered from 0.

The tree allows random choices with probability 0 and asks for honesty there too. This does not change the set of win vectors, because such branches can be removed.

Lean checks that the proof is correct. It cannot check that the statement says what was meant, so `Statement.lean` is the file to read. Lean says nothing about whether the result is new.

## Files

| File | What it proves | In the paper |
|---|---|---|
| `Statement.lean` | the definitions and statements | Section 1 |
| `Basic.lean` | the bounds for four players, and the bound for 𝒜\*ₙ | Sections 1 and 4 |
| `Grid.lean` | from a rule on tables to a tournament | Lemma 4 |
| `Many.lean`, `Honest.lean` | the rule for five or more players | Lemma 5 |
| `Tables.lean`, `Four.lean` | the two rules for four players | Section 4, appendix |
| `Main.lean` | the theorems | Theorems 1 and 2, Corollary 3 |

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes a few minutes. Near the end it prints the axioms that the theorems depend on. It also prints deprecation warnings, which are harmless.
