# Lean proof: uniform play is not always optimal

Lean 4.34.1 with Mathlib v4.34.1 accepts the whole proof. There is no `sorry`, and the final theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

The definitions and statements are in [`SemiRPS/Statement.lean`](SemiRPS/Statement.lean), which uses nothing beyond Mathlib. The theorems are at the end of [`SemiRPS/Main.lean`](SemiRPS/Main.lean):

- `question_answer_no`: it is not true that for every Eulerian tournament, Rei has an optimal strategy that plays every option with probability 1/|V| whenever every option is still available.
- `eleven_options_once_each`: in a chart with eleven options, each used once, every strategy of Rei that starts with a uniform move costs Rei more than 0.0004 compared with optimal play.
- `seven_options`: the same in a chart with seven options, used 2, 3, 3, 1, 1, 1, 1 times, with 0.0001.

Nothing from the paper is assumed.

## How the game is modelled

As in Section 2 of [arXiv:2207.11272](https://arxiv.org/abs/2207.11272), a strategy gives a probability for every option at every vector of remaining uses. The expected score is defined round by round. The score against a strategy of Rei is the supremum over Norman's strategies, and the value is the infimum of that over Rei's strategies. The paper writes these as a maximum and a minimum. A strategy is optimal if it attains the value from every starting vector, which is the paper's definition. Nothing is asked of Rei's strategy at the zero vector, where the game is over.

Lean checks that the proof is correct. It cannot check that the statement says what was meant, so `Statement.lean` is the file to read. Lean says nothing about whether the result is new.

## Files

| File | What it proves |
|---|---|
| `Statement.lean` | the definitions and statements |
| `Basic.lean` | a strategy that keeps a bound in every round keeps it in the whole game |
| `Check.lean` | a check on whole numbers, and the proof that passing it is enough |
| `Data.lean` | the two charts and their tables, made by `../checks/make_certificates.py` |
| `Main.lean` | the check passes for both charts (`decide +kernel`), and the theorems |

## How to check it

Install Lean through [elan](https://github.com/leanprover/elan), then run this in this folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib, which takes several gigabytes of disk space. The build then takes about a minute. At the end it prints the axioms that the theorems depend on.
