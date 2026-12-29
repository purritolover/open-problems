# Strongly orthonormal bases do not characterize inner product spaces

**Question** (D. Sain, K. Paul and L. Debnath, *Characterization of inner product spaces*, [arXiv:1407.5016](https://arxiv.org/abs/1407.5016), Conjecture 2.11). A basis of unit vectors is *strongly orthonormal*, in the sense of Birkhoff and James, if adding to any one of its vectors a nontrivial combination of the others always makes it longer. The conjecture says that a smooth real normed space of finite dimension at least 3 is an inner product space if and only if every unit vector belongs to such a basis.

**Answer.** No. In every dimension from 3 up there is a smooth and strictly convex norm that has such a basis through every unit vector but does not come from an inner product. Its unit sphere is obtained by rotating a plane curve made of parabola and ellipse arcs.

The proof is in [`paper.pdf`](paper.pdf) (5 pages).

## Status

- **Lean:** checked. A computer has verified a complete proof that the conjecture is false in every dimension from 3 up, and that the counterexample is smooth and strictly convex. There is no `sorry`, and only Lean's three standard axioms are used. A clean build and a replay of every module with `leanchecker` passed. The definitions and the conjecture are in [`lean/InnerProd/Statement.lean`](lean/InnerProd/Statement.lean). The remark at the end of the paper, about other curves, is not checked in Lean.
- **Human review:** No human mathematician has reviewed the proof, as far as we know.
- **Earlier answers:** We searched on 29 December 2026 and found none.
  - We searched the web, Zenodo (by phrase), and the papers that OpenAlex and Semantic Scholar list as citing the conjecture's paper (by title). We also searched the text of the 2020 survey *A Glimpse on Birkhoff-James Orthogonality in Banach Spaces*.
  - We searched public collections of AI-generated answers. By text, we searched [unsolved-science](https://github.com/Okidoki9903/unsolved-science) (all branches and pull requests), [loose-ends](https://github.com/73is37backwards/loose-ends) (all files and pull requests) and [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) (the latest version of each branch and pull request). We also used GitHub's search on the issues of [open-math-agents](https://github.com/lefttosolve2/open-math-agents), and on the names, descriptions and READMEs of [lean4human](https://github.com/lean4human), where we read only some of the matching names. All this could miss an answer in different wording.
  - We read the conjecture and the definitions in both the arXiv version and the [journal version](https://doi.org/10.1007/s40819-015-0036-8), and they agree. OpenAlex lists [one paper](https://doi.org/10.1016/j.laa.2016.03.009) that cites it. We had only a machine summary of that paper's web page. It describes results about operators, with no mention of the conjecture. We did not have access to reviews in MathSciNet or zbMATH.

Corrections are welcome: please open an issue.

## How this was made

August Norman directed the project and chose to pursue open questions of this kind. Claude (Opus 5.6, Anthropic) selected the question, found the counterexample and the proof, and wrote the paper, the script and the Lean files. A separate session of the same model checked the first version of the argument, found the simpler curve used here, and wrote the Lean proof.

## What is new and what is not

- **Dimension 2 was already known.** Sain and Paul, two of the conjecture's three authors, showed with K. Jha that a smooth strictly convex plane has such a basis through every unit vector exactly when its unit curve is a *Radon curve* ([*Strictly convex space: strong orthogonality and conjugate diameters*](https://doi.org/10.68381/jca22064), J. Convex Anal. 22 (2015), Theorem 4.3). Radon curves have been known since 1916, and many of them are not ellipses.
- **What appears to be new** is the answer in dimension 3 and up. The one new step is to rotate a suitable Radon curve around an axis. This is short, and experts on Radon curves may find it easy.

## Files

| File | What it is |
|---|---|
| `paper.pdf`, `paper.tex` | the paper |
| `checks/` | a numerical test of the counterexample. It supports the result but is not part of the proof |
| `lean/` | the Lean proof, with its own [README](lean/README.md) |

## How to run the checks

For the Lean proof, install Lean through [elan](https://github.com/leanprover/elan), then run:

```
cd lean
lake exe cache get
lake build
```

The first `lake` command downloads several gigabytes. The build then takes a minute or two.

The numerical test needs Python with `numpy` and `scipy`, and takes under a minute:

```
python3 checks/numerical_check.py
```

## How to cite

```bibtex
@misc{norman2026stronglyorthonormal,
  author = {Norman, August},
  title  = {Strongly orthonormal bases do not characterize inner product spaces},
  year   = {2026},
  url    = {https://github.com/purritolover/open-problems/tree/main/results/strongly-orthonormal-bases},
  note   = {Proof generated by an AI model (Claude) and checked in Lean. Not reviewed by a human mathematician}
}
```
