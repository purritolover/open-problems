# Symmetric and honest tournaments that favour the worst players

**Question** (P. Hegarty, A. Martinsson and E. Wedin, *The "No Justice in the Universe" phenomenon: why honesty of effort may not be rewarded in tournaments*, [arXiv:1803.00823](https://arxiv.org/abs/1803.00823), Conjecture 4.2). A tournament is *symmetric* if its rules treat all players alike, and *honest* if nobody can ever gain by losing a match. How unfair can such a tournament still be? The conjecture says that the possible win probabilities of the n players, from best to worst, form a certain polytope 𝒜\*ₙ. It would follow that the best player always wins with probability at least 1/n, and the worst with probability at most 1/n. The paper proves the conjecture for n ≤ 3 and says that these two bounds are open for every n ≥ 4.

**Answer.** The conjecture is false for every n ≥ 4, and so are both bounds.

- **Five or more players:** there is a symmetric and honest tournament in which the two best players beat everybody else in every match, and yet each of them wins the tournament with probability as close to 0 as we like. All the others share the win equally. For example, with five players and three matches per pair, the win probabilities are 1/8, 1/8, 1/4, 1/4, 1/4.
- **Four players:** the best player's chance can be brought down to 1/6, and the worst player's chance can be brought up to 3/8. The paper's own bounds show that neither can go further.

The proof is in [`paper.pdf`](paper.pdf) (6 pages).

## Status

- **Lean:** checked. A computer has verified a complete proof of both theorems and of the failure of the conjecture for every n ≥ 4, starting from the paper's definitions. There is no `sorry`, and only Lean's three standard axioms are used. A clean build and a replay of every module with `leanchecker` passed. The definitions and statements are in [`lean/FairT/Statement.lean`](lean/FairT/Statement.lean). The two remarks in the paper, and the exact probabilities for a given number of matches, are not checked in Lean.
- **Human review:** No human mathematician has reviewed the proof, as far as we know.
- **Earlier answers:** We searched on 29 and 30 December 2026 and found none.
  - We searched the web and Zenodo. OpenAlex lists no paper that cites the question's paper, and we found no published version of it. We could not check Semantic Scholar.
  - We looked at the [slides of a talk](https://www.math.chalmers.se/~hegarty/uppsala_march2018.pdf) that Hegarty gave in March 2018, which still state the conjecture, and searched the introduction to Wedin's [doctoral thesis](https://gupea.ub.gu.se/items/977056b7-a467-449c-a43e-3d8f67d2e974/full), which only lists the paper.
  - We searched public collections of AI-generated answers: [unsolved-science](https://github.com/Okidoki9903/unsolved-science), [loose-ends](https://github.com/73is37backwards/loose-ends), [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures), the issues of [open-math-agents](https://github.com/lefttosolve2/open-math-agents), and the repository names of [lean4human](https://github.com/lean4human). All this could miss an answer in different wording.

Corrections are welcome: please open an issue.

## How this was made

August Norman directed the project and chose to pursue this question. Claude (Opus 5.6, Anthropic) selected the question, found the examples and the proofs, and wrote the paper, the script and the Lean files. One session found the first four-player example with a linear program. A separate session of the same model checked it, found the rule for five or more players and the second four-player example, and wrote the Lean proof.

## What is new and what is not

- The definitions, the polytope and the bounds 1/6 and 3/8 for four players are from the paper of Hegarty, Martinsson and Wedin. So is the idea of passing from a rule on match statistics to a tournament.
- What appears to be new is the rule for five or more players, the two rules for four players, and so the answer to the conjecture.
- Still open, as far as we know: the largest win probability of the worst of n players for n ≥ 5 (we show that it is at least 1/(n−2)), and a full description of the possible win probabilities for any n ≥ 4.

## Files

| File | What it is |
|---|---|
| `paper.pdf`, `paper.tex` | the paper |
| `checks/` | a script that checks the rules for four and five players on every table of results, and computes exact win probabilities. The two `.json` files hold the four-player rules |
| `lean/` | the Lean proof, with its own [README](lean/README.md) |

## How to run the checks

For the Lean proof, install Lean through [elan](https://github.com/leanprover/elan), then run:

```
cd lean
lake exe cache get
lake build
```

The first `lake` command downloads several gigabytes. The build then takes a few minutes.

The script needs only Python 3 and takes a few seconds:

```
python3 checks/check_rules.py
```

## How to cite

```bibtex
@misc{norman2026fairtournaments,
  author = {Norman, August},
  title  = {Symmetric and honest tournaments that favour the worst players},
  year   = {2026},
  url    = {https://github.com/purritolover/open-problems/tree/main/results/fair-tournaments},
  note   = {Proof generated by an AI model (Claude) and checked in Lean. Not reviewed by a human mathematician}
}
```
