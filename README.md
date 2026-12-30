# Open problems

Answers to open problems in mathematics, found with AI. Each result comes with its paper or proof and a plain statement of how far it has been checked.

## Results

| Result | Question | Checked in Lean | Full proof reviewed by a human expert |
|---|---|---|---|
| [A two-generated simple group of spread one](https://github.com/purritolover/spread-one-simple-group) | Question 3.3 of [arXiv:2210.09635](https://arxiv.org/abs/2210.09635) (S. Harper) | Yes, the theorem | No. A separate AI† has checked and validated this proof |
| [Unions of congruent stadiums](https://github.com/purritolover/perimeter-area-overlapping-copies) | Question 4.8 of [arXiv:1402.5452](https://arxiv.org/abs/1402.5452) (V. Kiss and Z. Vidnyánszky) | No | No. A separate AI† has checked and validated this proof |
| [2-homogeneous colourings of cubic graphs](https://github.com/purritolover/two-homogeneous-cubic) ([paper](https://hexagonmath.org/2612.08707v1)) | Problems 5.1 and 5.2 of [arXiv:2511.02892](https://arxiv.org/abs/2511.02892) (B. Lužar and R. Soták) | Yes, both theorems. An author of the problems says the Lean statements appear to match what they asked, but has not said that they checked the proof | No |
| [Scaled sums of coin flips](results/scaled-coin-flips/) | Questions 3 and 4 of [arXiv:1607.03036](https://arxiv.org/abs/1607.03036) (S. Ghosh, T. M. Liggett and R. Pemantle) | Question 3: yes, for every ratio between 0 and 1. Question 4: not checked | No. A separate AI† has checked and validated this proof |
| [Quotients of expansive actions of the Heisenberg group](results/heisenberg-expansive-quotients/) | Problem 5.26 of [arXiv:1502.06243](https://arxiv.org/abs/1502.06243) (D. Lind and K. Schmidt) | Yes, the theorem | No |
| [Splitting the real line into three everywhere isomorphic pieces](results/real-line-three-pieces/) | The Question in Section 1 of [arXiv:2303.11532](https://arxiv.org/abs/2303.11532) (G. Ervin) | Yes, the theorem | No |
| [Strongly orthonormal bases do not characterize inner product spaces](results/strongly-orthonormal-bases/) | Conjecture 2.11 of [arXiv:1407.5016](https://arxiv.org/abs/1407.5016) (D. Sain, K. Paul and L. Debnath) | Yes, the theorem | No |
| [Equidistant points in the l1 sum of two Euclidean spaces](results/equidistant-points-l1-sum/) | A question of R. Karasev, recorded as open in [arXiv:1811.04783](https://arxiv.org/abs/1811.04783) (A. Lin) | Yes, the theorem | No |
| [Two conjectures on the dihedral angles of simplices](results/simplex-angle-conjectures/) | Conjectures 3.25 and 7.5 of [arXiv:1512.02940](https://arxiv.org/abs/1512.02940) (J. Brandts and A. Cihangir) | Yes, both theorems | No |
| [Symmetric and honest tournaments that favour the worst players](results/fair-tournaments/) | Conjecture 4.2 of [arXiv:1803.00823](https://arxiv.org/abs/1803.00823) (P. Hegarty, A. Martinsson and E. Wedin) | Yes, the theorems | No |
| [Uniform play is not always optimal in semi-restricted Rock, Paper, Scissors](results/semi-restricted-uniform-play/) | Problem 5.2 of [arXiv:2207.11272](https://arxiv.org/abs/2207.11272) (S. Spiro, E. Surya and J. Zeng) | Yes, the theorems | No |

† GPT-6.3 Astra (OpenAI). Each result's own page records the audit.

The first three have their own repositories. The others are in this one, each in its own folder under `results/`.

## What the columns mean

- **Checked in Lean** means that a computer has verified every step of a complete proof of the theorem, using the [Lean](https://lean-lang.org/) proof assistant. The proof has no gaps (`sorry`) and uses only Lean's three standard axioms. If only part of a result is checked, the table says which part, and everything here applies to that part only. For what is checked, trusting that the theorem is true does not depend on a human having read the proof. What people can still usefully check is that the Lean statement says what the question asked, and that the result is new. The checks were run within this project, and we do not know of anyone outside it who has repeated one. Where there is also a paper, its sentences are not themselves checked by Lean.
- **Full proof reviewed by a human expert** means that a mathematician in the field has read the whole proof and found it correct. "No" means that we know of no such review. It does not mean that anyone has found a problem. This matters most for results that are not checked in Lean. A mark such as † means that a different AI model from the one that found the proof has audited it. The note under the table names the model. That is not a human review or a Lean check.

We search for earlier answers before we list a result, but a search can miss one.

## How this is made

August Norman directs the project and chooses which questions, or which kinds of question, to pursue. Claude (Anthropic) finds the proofs and writes the papers, Lean files and scripts. Each result's own page says who did what, including any other AI model that took part.

## Corrections

Corrections are welcome, and so are pointers to earlier work: please [open an issue](https://github.com/purritolover/open-problems/issues) and say which result it is about.

## Layout

| Path | What it is |
|---|---|
| `results/<name>/` | one folder per result, with its paper, proof, check scripts and Lean files |
| [`template/`](template/) | the starting page for a new result |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | how results are added and what each folder contains |

## License

Unless a result's folder says otherwise, code (including Lean files) is under the Apache License 2.0, see [`LICENSE`](LICENSE). Papers and other text are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The files in `results/equidistant-points-l1-sum/lean/FixedPointTheorems/` are copyright harfe, under the MIT License. The repositories linked above have their own license files.
