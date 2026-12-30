import Mathlib

/-!
# Symmetric and honest tournaments: definitions and final statements

The definitions follow P. Hegarty, A. Martinsson and E. Wedin, *The "No Justice in the
Universe" phenomenon*, arXiv:1803.00823, Sections 2 and 4. Players are `0, ..., n-1` instead
of `1, ..., n`, so player `0` is the best and player `n-1` the worst.
-/

open scoped BigOperators

namespace FairT

/-- The rules of an `n`-player tournament, as a finite decision tree. A node is a state:
* `winner k`: the tournament is over and `k` has won;
* `draw m w next`: a random choice, going on with `next x` with probability `w x`;
* `play i j a b`: players `i` and `j` play a match; go on with `a` if `i` wins and `b` if `j` wins.
The tree is finite, so there is a bound on the number of matches. -/
inductive Tournament (n : ℕ) : Type
  | winner (k : Fin n) : Tournament n
  | draw (m : ℕ) (w : Fin m → ℝ) (next : Fin m → Tournament n) : Tournament n
  | play (i j : Fin n) (a b : Tournament n) : Tournament n

namespace Tournament
variable {n : ℕ}

/-- The random choices are probability distributions, and nobody plays against themselves. -/
def Valid : Tournament n → Prop
  | winner _ => True
  | draw _ w next => (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧ ∀ x, (next x).Valid
  | play i j a b => i ≠ j ∧ a.Valid ∧ b.Valid

/-- `T.winProb P k` is the probability that `k` wins the tournament when `i` beats `j` with
probability `P i j` in every match between them, independently. -/
def winProb : Tournament n → (Fin n → Fin n → ℝ) → Fin n → ℝ
  | winner k', _, k => if k' = k then 1 else 0
  | draw _ w next, P, k => ∑ x, w x * (next x).winProb P k
  | play i j a b, P, k => P i j * a.winProb P k + P j i * b.winProb P k

end Tournament

/-- The matrices of match-winning probabilities: entries in `[0,1]` with `P + Pᵀ = 1`. -/
def Matrices (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {P | ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1 ∧ P i j + P j i = 1}

/-- Doubly monotonic matrices: a player with a smaller number is at least as good. -/
def DoublyMonotonic {n : ℕ} (P : Fin n → Fin n → ℝ) : Prop :=
  (∀ i i' j, i ≤ i' → P i' j ≤ P i j) ∧ (∀ i j j', j ≤ j' → P i j ≤ P i j')

namespace Tournament
variable {n : ℕ}

/-- Renaming the players does not change anybody's chances. -/
def Symmetric (T : Tournament n) : Prop :=
  ∀ P ∈ Matrices n, ∀ (σ : Equiv.Perm (Fin n)) (Q : Fin n → Fin n → ℝ),
    (∀ i j, Q (σ i) (σ j) = P i j) → ∀ i, T.winProb P i = T.winProb Q (σ i)

/-- Whenever `i` and `j` are about to play, neither of them would be better off losing. -/
def Honest : Tournament n → Prop
  | winner _ => True
  | draw _ _ next => ∀ x, (next x).Honest
  | play i j a b =>
      (∀ P ∈ Matrices n, b.winProb P i ≤ a.winProb P i ∧ a.winProb P j ≤ b.winProb P j) ∧
        a.Honest ∧ b.Honest

end Tournament

/-- The win vectors of symmetric and honest tournaments at doubly monotonic matrices. -/
def Achievable (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ T : Tournament n, T.Valid ∧ T.Symmetric ∧ T.Honest ∧
    ∃ P ∈ Matrices n, DoublyMonotonic P ∧ T.winProb P = x}

/-- The set `𝒜_n` of the paper: the closure of the achievable win vectors. -/
def A (n : ℕ) : Set (Fin n → ℝ) := closure (Achievable n)

/-- The digraphs `𝒢_n` of the paper. `G i 0` and `G i 1` are the ends of the two arcs out of
`i`. Arcs go to equal or smaller numbers, and a double arc is a double loop or ends at the
first vertex. -/
def IsArcGraph {n : ℕ} (G : Fin n → Fin 2 → Fin n) : Prop :=
  (∀ i e, G i e ≤ i) ∧ ∀ i, G i 0 = G i 1 → (G i 0 : ℕ) = 0 ∨ G i 0 = i

/-- The vector `v(G)` of the paper: indegree divided by `2n`. -/
noncomputable def graphVector {n : ℕ} (G : Fin n → Fin 2 → Fin n) (i : Fin n) : ℝ :=
  ((Finset.univ.filter fun p : Fin n × Fin 2 => G p.1 p.2 = i).card : ℝ) / (2 * n)

/-- The polytope `𝒜*_n` of the paper. -/
def AStar (n : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ G : Fin n → Fin 2 → Fin n, IsArcGraph G ∧ graphVector G = x}

/-- Conjecture 4.2 of the paper is `∀ n, AStar n = A n`. It fails for every `n ≥ 4`. -/
def ConjectureFails : Prop := ∀ n, 4 ≤ n → AStar n ≠ A n

/-- With `n ≥ 5` players, the two best players can both have win probability (arbitrarily close
to) `0`, while all the others win with equal probability. -/
def BestTwoNeverWin : Prop :=
  ∀ n, 5 ≤ n → (fun k : Fin n => if (k : ℕ) < 2 then (0 : ℝ) else 1 / ((n : ℝ) - 2)) ∈ A n

/-- With four players, the largest win probability of the worst player is exactly `3/8`. -/
def WorstOfFour : Prop := IsGreatest {p | ∃ x ∈ A 4, x 3 = p} (3 / 8)

/-- With four players, the smallest win probability of the best player is exactly `1/6`. -/
def BestOfFour : Prop := IsLeast {p | ∃ x ∈ A 4, x 0 = p} (1 / 6)

end FairT
