import Mathlib

/-!
Conjecture 2.11 of D. Sain, K. Paul, L. Debnath, "Characterization of inner product spaces"
(arXiv 1407.5016): a finite-dimensional real smooth normed space of dimension at least 3 is an
inner product space if and only if every unit vector belongs to a Hamel basis that is strongly
orthonormal in the sense of Birkhoff and James.
-/

open Module

/-- A finite family is strongly orthonormal (Birkhoff-James) if every member has norm one, and
adding to it any nontrivial combination of the other members strictly increases its norm. -/
def StronglyOrthonormal {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) : Prop :=
  ∀ i, ‖x i‖ = 1 ∧ ∀ c : ι → ℝ, (∃ j, j ≠ i ∧ c j ≠ 0) →
    ‖x i‖ < ‖x i + ∑ j ∈ Finset.univ.erase i, c j • x j‖

/-- Every unit vector belongs to a strongly orthonormal basis. -/
def EveryUnitVectorInStrongBasis (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : E, ‖x‖ = 1 → ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, StronglyOrthonormal b ∧ ∃ i, b i = x

/-- The norm is differentiable away from zero. -/
def SmoothNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : E, x ≠ 0 → DifferentiableAt ℝ (fun y : E => ‖y‖) x

/-- The conjecture, for spaces of dimension `n`. `Nonempty (InnerProductSpace ℝ E)` says that the
given norm of `E` comes from an inner product. -/
def SainPaulDebnathConjecture (n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    finrank ℝ E = n → SmoothNorm E →
      (Nonempty (InnerProductSpace ℝ E) ↔ EveryUnitVectorInStrongBasis E)
