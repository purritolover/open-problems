import Mathlib

/-!
# Semi-restricted games: definitions and final statements

The definitions follow S. Spiro, E. Surya and J. Zeng, *Semi-restricted Rock, Paper, Scissors*,
arXiv:2207.11272, Sections 1.2 and 2.
-/

open scoped BigOperators

namespace SemiRPS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D u v` means that option `u` beats option `v`. In a tournament, exactly one of any two
different options beats the other, and no option beats itself. It is Eulerian if every option
beats as many options as it loses to. -/
def IsEulerianTournament (D : V → V → Prop) : Prop :=
  (∀ u, ¬ D u u) ∧ (∀ u v, u ≠ v → (D u v ↔ ¬ D v u)) ∧
    ∀ u, {v | D u v}.ncard = {v | D v u}.ncard

open Classical in
/-- The points Norman gets in one round when Norman plays `u` and Rei plays `v`. -/
noncomputable def pay (D : V → V → Prop) (u v : V) : ℝ :=
  if D u v then 1 else if D v u then -1 else 0

/-- A strategy gives, for every vector `r` of remaining uses, the probability of each option.
Norman may play anything. -/
def IsNorman (N : (V → ℕ) → V → ℝ) : Prop :=
  ∀ r, (∀ u, 0 ≤ N r u) ∧ ∑ u, N r u = 1

/-- Rei may only play an option that has uses left. Nothing is asked at `r = 0`, where the game
is over. -/
def IsRei (R : (V → ℕ) → V → ℝ) : Prop :=
  ∀ r, r ≠ 0 → (∀ v, 0 ≤ R r v) ∧ ∑ v, R r v = 1 ∧ ∀ v, r v = 0 → R r v = 0

/-- Norman's expected score over the next `k` rounds, when Rei has `r v` uses of `v` left. -/
noncomputable def scoreAux (D : V → V → Prop) (N R : (V → ℕ) → V → ℝ) : ℕ → (V → ℕ) → ℝ
  | 0, _ => 0
  | k + 1, r => ∑ u, ∑ v, N r u * R r v * (pay D u v + scoreAux D N R k (r - Pi.single v 1))

/-- Norman's expected score in the whole game: Rei must use each `v` exactly `r v` times, so
there are `∑ v, r v` rounds. -/
noncomputable def score (D : V → V → Prop) (r : V → ℕ) (N R : (V → ℕ) → V → ℝ) : ℝ :=
  scoreAux D N R (∑ v, r v) r

/-- Norman's best expected score against the strategy `R`. The paper writes `S_D(r; R)`. -/
noncomputable def scoreAgainst (D : V → V → Prop) (r : V → ℕ) (R : (V → ℕ) → V → ℝ) : ℝ :=
  ⨆ N : {N : (V → ℕ) → V → ℝ // IsNorman N}, score D r N R

/-- Norman's expected score when both players play optimally. The paper writes `S_D(r)`. -/
noncomputable def value (D : V → V → Prop) (r : V → ℕ) : ℝ :=
  ⨅ R : {R : (V → ℕ) → V → ℝ // IsRei R}, scoreAgainst D r R

/-- An optimal strategy for Rei. -/
def IsOptimal (D : V → V → Prop) (R : (V → ℕ) → V → ℝ) : Prop :=
  IsRei R ∧ ∀ r, scoreAgainst D r R = value D r

/-- What the question asks about `D`: Rei has an optimal strategy that plays every option with
probability `1/|V|` whenever every option is still available. -/
def UniformWhileFull (D : V → V → Prop) : Prop :=
  ∃ R, IsOptimal D R ∧ ∀ r : V → ℕ, (∀ v, 0 < r v) → ∀ v, R r v = 1 / Fintype.card V

/-- The question: is this so for every Eulerian tournament? -/
def Question : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop), IsEulerianTournament D → UniformWhileFull D

/-- `D` is an Eulerian tournament, and in the game that starts from `r`, a strategy of Rei that
starts with a uniformly random move costs Rei more than `ε` compared with optimal play, whatever
Rei does later. -/
def UniformStartCosts (D : V → V → Prop) (r : V → ℕ) (ε : ℝ) : Prop :=
  IsEulerianTournament D ∧ (∀ v, 0 < r v) ∧
    ∀ R, IsRei R → (∀ v, R r v = 1 / Fintype.card V) → value D r + ε < scoreAgainst D r R

end SemiRPS
