# Uniform play is not always optimal in semi-restricted Rock, Paper, Scissors

**Question** (S. Spiro, E. Surya and J. Zeng, *Semi-restricted Rock, Paper, Scissors*, [arXiv:2207.11272](https://arxiv.org/abs/2207.11272), Problem 5.2; Problem 20 in the [journal version](https://doi.org/10.37236/11563)). Take a game like Rock, Paper, Scissors with any number of options, where any two different options have a winner and every option beats as many options as it loses to. Such a chart is called an Eulerian tournament. Two players, Rei and Norman, play many rounds, and each round is worth one point. Norman may play anything. Rei must use each option v exactly r(v) times in total, for numbers r(v) that both players know. Does Rei always have an optimal strategy that picks uniformly at random among all the options as long as every option is still available? The authors call this "possible (though seemingly unlikely)".

**Answer.** No. We give two charts in which a uniform first move is a mistake, however well Rei plays afterwards.

- **Eleven options, each used exactly once.** A uniform first move costs Rei more than 0.0004 points (0.000497… by exact computation).
- **Seven options, used 2, 3, 3, 1, 1, 1 and 1 times.** A uniform first move costs Rei more than 0.0001 points (0.000108… by exact computation).

The proof is in [`proof.md`](proof.md).

A comparison of ours, which is not in the paper: in Pokémon terms, the options are moves, the numbers r(v) are their PP, and Rei has to use up all of it. On a perfectly balanced type chart, choosing at random can be wrong even while every move still has PP.

## Status

- **Lean:** checked. A computer has verified a complete proof that the answer is no, and of the bounds 0.0004 and 0.0001 above, starting from the paper's definitions. There is no `sorry`, and only Lean's three standard axioms are used. A clean build and a replay of every module with `leanchecker` passed. The definitions and statements are in [`lean/SemiRPS/Statement.lean`](lean/SemiRPS/Statement.lean). The longer decimals above come from the script `checks/exact_check.py`, not from Lean.
- **Human review:** No human mathematician has reviewed the proof, as far as we know.
- **Earlier answers:** We searched on 30 December 2026 and found none.
  - The journal version (December 2023) still states the problem as open.
  - We found three later papers that cite it, through OpenAlex, Semantic Scholar and arXiv: [arXiv:2402.14676](https://arxiv.org/abs/2402.14676) (S. Janson), [arXiv:2511.00374](https://arxiv.org/abs/2511.00374) and its second part, [arXiv:2511.13736](https://arxiv.org/abs/2511.13736). We searched their text and found no answer to this problem.
  - We also searched the web, arXiv, Zenodo and public collections of AI-generated answers. All this could miss an answer in different wording.

Corrections are welcome: please open an issue.

## How this was made

August Norman directed the project and chose to pursue this question. Claude (Opus 5.6, Anthropic) found the question and the two charts by computer search, and wrote the proof, the scripts and the Lean files.

## What is new and what is not

- The game, the definitions and the question are from the paper of Spiro, Surya and Zeng. They also prove that for almost every Eulerian tournament, Rei has no optimal strategy that is uniform on the options left at every stage (Theorem 4.5). Their proof uses positions where one option has run out, which is why they ask about the positions where none has.
- What appears to be new is the two charts, and so the answer to the question.
- Our search in floating point found no failure on the three charts with seven options when every option has the same number of uses, up to four, or on the fifteen charts with nine options when each is used once. This is not proved.
- Still open, as far as we know: for which charts and numbers of uses a uniform move is optimal, and how much it can cost.

## Files

| File | What it is |
|---|---|
| `proof.md` | the proof in Markdown |
| `checks/exact_check.py` | solves both games exactly with fractions. It is separate from the Lean proof |
| `checks/make_certificates.py` | writes the tables in `lean/SemiRPS/Data.lean`, which Lean then checks |
| `lean/` | the Lean proof, with its own [README](lean/README.md) |

## How to run the checks

For the Lean proof, install Lean through [elan](https://github.com/leanprover/elan), then run:

```
cd lean
lake exe cache get
lake build
```

The first `lake` command downloads several gigabytes. The build then takes about a minute.

The scripts need only Python 3 and take a few seconds:

```
python3 checks/exact_check.py seven
python3 checks/exact_check.py eleven
python3 checks/make_certificates.py Data.lean
```

## How to cite

```bibtex
@misc{norman2026semirestricted,
  author = {Norman, August},
  title  = {Uniform play is not always optimal in semi-restricted Rock, Paper, Scissors},
  year   = {2026},
  url    = {https://github.com/purritolover/open-problems/tree/main/results/semi-restricted-uniform-play},
  note   = {Proof generated by an AI model (Claude) and checked in Lean. Not reviewed by a human mathematician}
}
```
