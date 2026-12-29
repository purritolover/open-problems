import Mathlib
/-! The statement that is proved. It uses nothing beyond Mathlib. -/
namespace Equi

/-- `E^a ⊕₁ E^b`: the product `ℝ^a × ℝ^b` with the norm `‖x‖₂ + ‖y‖₂`. -/
abbrev L1Sum (a b : ℕ) : Type := WithLp 1 (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))

/-- The question of Karasev and Lin (arXiv:1811.04783): for all `a, b ≥ 1`, does `E^a ⊕₁ E^b`
contain `a + b + 1` points with all pairwise distances equal to one? -/
def LinQuestion : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∃ f : Fin (a + b + 1) → L1Sum a b, ∀ i j, i ≠ j → dist (f i) (f j) = 1

end Equi
