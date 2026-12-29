# Two conjectures on the dihedral angles of simplices

**Questions** (J. Brandts and A. Cihangir, *Geometric aspects of the symmetric inverse M-matrix problem*, [arXiv:1512.02940](https://arxiv.org/abs/1512.02940), Conjectures 3.25 and 7.5). A simplex is *nonobtuse* if no two of its facets meet at an obtuse angle.

1. If all k-dimensional faces of an n-simplex are nonobtuse, does each facet make an obtuse angle with at most n − k other facets?
2. A simplex is *sub-orthocentric* if its facets are nonobtuse and each vertex projects into a certain subset of the opposite facet (Definitions 7.3 and 7.4 of the paper). If all facets of a simplex are sub-orthocentric, is the simplex sub-orthocentric too?

**Answers.**

1. Yes, for all 1 ≤ k ≤ n. So the simplex has at most (n + 1)(n − k)/2 obtuse angles.
2. No, in every dimension from 5 up. There is a simplex whose facets are all sub-orthocentric, but which has an obtuse angle and so is not sub-orthocentric. Brandts and Cihangir proved that the answer is yes in dimension 4.

The proofs are in [`paper.pdf`](paper.pdf) (6 pages).

## Status

- **Lean:** both theorems are checked. A computer has verified complete proofs of answer 1, including its matrix form, and of answer 2 for every dimension from 5 up. There is no `sorry`, and only Lean's three standard axioms are used. A clean build and a replay of every module with `leanchecker` passed. The definitions are in [`lean/SimplexAngles/Defs.lean`](lean/SimplexAngles/Defs.lean) and the final statements in [`lean/SimplexAngles/Main.lean`](lean/SimplexAngles/Main.lean).
- **Not checked in Lean:** the two parts of Remark 3 in the paper. They say that the bound n − k is attained for all k and n, and that the bound k + 1 discussed below fails when 2k < n. The paper proves both, and a script confirms them for n up to 6.
- **Human review:** No human mathematician has reviewed the proofs, as far as we know.
- **Earlier answers:** We searched on 29 December 2026 and found none.
  - We searched the web, OpenAlex and Zenodo. We looked through the seven works that OpenAlex lists as citing the paper, and the authors' later papers, by title.
  - We searched the text of three public collections of AI-generated answers, with their branches and pull requests: [unsolved-science](https://github.com/Okidoki9903/unsolved-science), [loose-ends](https://github.com/73is37backwards/loose-ends) and [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).
  - We used GitHub's search on the issues of [open-math-agents](https://github.com/lefttosolve2/open-math-agents). There were no results for the paper's number, "Cihangir", "nonobtuse" or "orthocentric". We read the titles of all results for "obtuse", for "inverse M-matrix", and for "simplex" together with "dihedral angle" or "M-matrix". "Simplex" alone gave 351 results and "dihedral" alone gave 121, and we read only the first 100 titles of each. We also searched the names of its files.
  - We used GitHub's search on the names, descriptions and READMEs of [lean4human](https://github.com/lean4human), which has almost 8,000 repositories. There were no results for "Cihangir" or "nonobtuse". We read the names of all results for "simplex", "dihedral", "obtuse", "orthocentric" and "M-matrix", and none is about either question. We did not open the repositories.
  - All this could miss an answer in different wording.
  - We used the arXiv version of the paper and did not compare it with the [journal version](https://doi.org/10.1016/j.laa.2016.05.015). We did not have access to reviews in MathSciNet or zbMATH.

Corrections are welcome: please open an issue.

## Two notes on the wording of Conjecture 3.25

We read two small details differently from the printed text, in line with the rest of the paper. Neither affects the substance of the conjecture.

- In the matrix form, the last bound is printed as k + 1. We believe that n − k + 1 is meant, since that agrees with the case k = n − 1 proved in the paper's Theorem 3.11. We prove the bound n − k + 1.
- The first claim is printed for the normals of the simplex. We state it for the facets, as in the paper's Theorems 3.10 and 3.24.

## How this was made

August Norman directed the project and chose to pursue open questions of this kind. Claude (Opus 5.6, Anthropic) selected the conjectures, found the proofs and the counterexample, and wrote the paper, the script and the Lean files. A separate session of the same model checked the first version of the arguments, found the proof of answer 1 used here, and wrote the Lean proofs.

## What is new and what is not

- **Known cases of question 1.** M. Fiedler proved the case k = 1 in 1957. Brandts and Cihangir proved k = 2 and k = n − 1. The case k = n is trivial.
- **Known method.** Describing a simplex by a weighted graph is due to Fiedler (*Matrices and Graphs in Geometry*, Cambridge University Press, 2011). Both proofs rest on it.
- **What appears to be new** is the answer to question 1 for the other values of k, and the counterexample to question 2.

## Files

| File | What it is |
|---|---|
| `paper.pdf`, `paper.tex` | the paper |
| `checks/` | an exact test of the counterexample in dimensions 5, 6 and 7, straight from the definitions, and of Remark 3 for n up to 6. It supports the results but is not part of the proofs |
| `lean/` | the Lean proofs, with their own [README](lean/README.md) |

## How to run the checks

For the Lean proofs, install Lean through [elan](https://github.com/leanprover/elan), then run:

```
cd lean
lake exe cache get
lake build
```

The first `lake` command downloads several gigabytes. The build then takes a minute or two.

The exact test needs Python with `sympy`, and takes a few seconds. From this folder, run:

```
python3 checks/exact_check.py
```

## How to cite

```bibtex
@misc{norman2026simplexangles,
  author = {Norman, August},
  title  = {Two conjectures of {Brandts} and {Cihangir} on the dihedral angles of simplices},
  year   = {2026},
  url    = {https://github.com/purritolover/open-problems/tree/main/results/simplex-angle-conjectures},
  note   = {Proofs generated by an AI model (Claude) and checked in Lean. Not reviewed by a human mathematician}
}
```
