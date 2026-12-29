# Scaled sums of coin flips

**Questions** (S. Ghosh, T. M. Liggett and R. Pemantle, *Multivariate CLT follows from strong Rayleigh property*, [arXiv:1607.03036](https://arxiv.org/abs/1607.03036), Questions 3 and 4). Let X be a sum of independent coin flips with any biases.

- **Question 3.** Is there always another such sum Y that can be coupled with X so that Y stays within a fixed distance of 2X/3? (In the paper's words: "Is there an O(1) stable multiplication by 2/3?")
- **Question 4.** Let X now be a random vector with real stable generating polynomial and maximum value M, and let a be a positive real vector. Find such a Y within o(M^(1/3)) of a·X.

**Answer.**

- **Question 3: yes.** This holds for every ratio between 0 and 1, with one constant that works for all X and all ratios.
- **Question 4: it depends on the weights.** If every weight is at most 1, there is always such a Y within a fixed distance of a·X. If some weight is above 1, there is no such Y in general.

This also answers the first part of Open Problem 4.6 in W. Tang and F. Tang, [arXiv:1908.10024](https://arxiv.org/abs/1908.10024). The second part asks for the best possible distance, which we do not determine. As printed, that problem allows Y only n coins, which is impossible for a trivial reason. Their definition (4.6) allows 2n, and we answer that version.

The proof is in [`paper.pdf`](paper.pdf) (7 pages).

## Status

- **Lean:** Question 3 is checked, for every ratio between 0 and 1. The rest is not.
  - Checked: there is one constant C such that every sum X of independent coin flips and every ratio a between 0 and 1 have a second such sum Y, coupled with X, with |Y − aX| ≤ C. It is also proved in the wording of the question, for variables with real stable generating polynomials. The statements are in [`lean/CoinFlip/Statement.lean`](lean/CoinFlip/Statement.lean).
  - Not checked: Question 4 (several variables with weights, including the negative answer for weights above 1) and the explicit constant.
  - The Lean proof uses the paper's construction with some shortcuts for one variable. It confirms the theorem, not each step of the paper.
  - It has no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. A clean build and a replay of every module with `leanchecker` passed.
- **Human review:** No human mathematician has reviewed the proof, as far as we know.
- **AI review:** Two AI checks found no error. Neither is a human review or a Lean check.
  - A separate session of the model that found the proof (Claude) tried to break it.
  - A different model, OpenAI's GPT-6.3 Astra, audited the complete proof as it stood at commit [`91320b3`](https://github.com/purritolover/open-problems/commit/91320b3). The only changes to the paper since then are the note on Open Problem 4.6, the explicit constant, the description of this audit, and the description of the Lean proof. The audit did not cover the Lean proof.
- **Earlier answers:** We searched on 29 December 2026 and found none. We searched the web and went through the papers that OpenAlex lists as citing the two papers above (17 and 86), by title and, where there was one, abstract. OpenAlex's lists can be incomplete, and we did not read most of those papers in full. We did not read the supplement to the published Tang and Tang article.

Corrections are welcome: please open an issue.

## How this was made

August Norman directed the project and chose which question to pursue. Claude (Opus 5.6, Anthropic) proposed the question, found the proof, and wrote the paper, the scripts and the Lean proof. August Norman had GPT-6.3 Astra (OpenAI) audit the proof. That audit suggested the note on Open Problem 4.6 and supplied the explicit constant.

## What is new and what is not

- X. Zhang's preprint of November 2026, [doi:10.5281/zenodo.23851299](https://doi.org/10.5281/zenodo.23851299), already has one main ingredient: the positivity in Lemma 5 of the paper, and in substance the formula in Lemma 6. It uses them for concentration inequalities. Our proof of Lemma 5 is different.
- The central limit theorem in Corollary 2(3) is not new. It is due to M. Michelen and J. Sahasrabudhe, [arXiv:1908.09020](https://arxiv.org/abs/1908.09020).
- Ghosh, Liggett and Pemantle solved the case of ratios 1/k.
- The counterexample to Conjecture 4.5 of the published Tang and Tang article, mentioned at the end of the paper, is [T. M. Liggett's](https://celebratio.org/Liggett_T/article/858/). We only rechecked it.
- What appears to be new is the choice of the coins in Y, the proof that Y stays within a fixed distance, and so the answers to Questions 3 and 4.

## Files

| File | What it is |
|---|---|
| `paper.pdf`, `paper.tex` | the paper |
| `checks/` | scripts that compute the distance between a·X and Y in examples. They support the result but are not part of the proof |
| `lean/` | the Lean proof of Question 3, for every ratio between 0 and 1. `Statement.lean` has the statements, and `Check.lean` restates the main theorem using only Mathlib's definitions |

The constant in the proof is very large (6,400,000,002). The largest distance found in any example is 10/7.

## How to run the checks

You need Python 3 with `numpy` and `mpmath`. Each command takes about a minute or less.

```
python3 checks/extreme_and_binomial_check.py    # the most distant examples found, and Bin(m,1/2) times 2/3
python3 checks/determinantal_check.py 1 25      # random determinantal processes with random weights (seed, trials)
python3 checks/weighted_coins_check.py 1 5      # coins with random biases and weights, 250 digits (seed, trials)
python3 checks/liggett_example.py               # Liggett's example
```

## How to check the Lean proof

You need [Lean](https://lean-lang.org/install/) (`elan`, which fetches Lean 4.34.1 by itself) and several GB of disk space. The build takes a few minutes after Mathlib's compiled files have been downloaded.

```
cd lean
lake exe cache get
lake build
for f in CoinFlip/*.lean; do lake env leanchecker CoinFlip.$(basename $f .lean) && echo $f ok; done
```

The build prints the axioms used by `coin_flip`, `stable_multiplication` and `question3`. It also prints deprecation warnings, which are harmless. The last command replays each module through Lean's kernel. It takes a minute or two and prints one `ok` per file. It runs the modules one at a time because replaying them together ran out of memory on a 15 GB machine.

## How to cite

```bibtex
@misc{norman2026scaledcoinflips,
  author = {Norman, August},
  title  = {Weighted sums of strongly {R}ayleigh variables are within {$O(1)$} of sums of independent coin flips},
  year   = {2026},
  url    = {https://github.com/purritolover/open-problems/tree/main/results/scaled-coin-flips},
  note   = {Proof generated by an AI model (Claude). Question 3 checked in Lean, Question 4 not. Not reviewed by a human mathematician}
}
```
