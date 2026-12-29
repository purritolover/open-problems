# Lean proof: splitting the real line into three everywhere isomorphic pieces

Lean 4.34.1 with Mathlib v4.34.1 accepts the whole proof. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

The statement is `MainStatement` in [`RealSplit/Statement.lean`](RealSplit/Statement.lean), which uses nothing beyond Mathlib. In words: for every n ≥ 3 there are n sets of real numbers such that

- every real number is in exactly one of them;
- for every open interval I, bounded or not, the parts of any two of the sets inside I are isomorphic as linear orders.

The proof is `main` in [`RealSplit/Main.lean`](RealSplit/Main.lean). [`RealSplit/Check.lean`](RealSplit/Check.lean) restates it without any definitions of this project: `ervin_three` is the question as Ervin asked it, for sets A, B, C, and `ervin_n` is the version for n sets.

Lean checks that the proof is correct. It cannot check that the statement says what was meant, so `Statement.lean` and `Check.lean` are the files to read. Lean says nothing about whether the result is new.

## Files

| File | What it proves | In the paper |
|---|---|---|
| `Statement.lean` | the statement | Theorem 1 |
| `Glue.lean` | maps between consecutive points of a sequence can be glued | Lemma 2 |
| `Generic.lean` | the generic choice of the maps | Lemma 3 |
| `Color.lean` | the colouring | Lemma 4 and the compactness argument |
| `Main.lean` | the theorem, using Hall's theorem from Mathlib | proof of Theorem 1 |
| `Check.lean` | the statements without definitions, and the axioms used | |

The proof of Lemma 4 in Lean is an induction that differs from the one in the paper. The paper's remark on a countably infinite number of sets is not checked here.

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes a minute or two. Near the end it prints the axioms that `ervin_three` and `ervin_n` depend on.
