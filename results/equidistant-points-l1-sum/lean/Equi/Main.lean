import Equi.Statement
import Equi.Points
import FixedPointTheorems.brouwer
/-! The theorem. Brouwer's fixed point theorem comes from harfe/fixed-point-theorems-lean4 (MIT). -/
namespace Equi

theorem brouwer : Brouwer := by
  intro ι _ s hc hk hne f hf hm
  obtain ⟨x, hx⟩ := brouwer_fixed_point s hc hk hne ⟨hm.restrict f s s, hf.mapsToRestrict hm⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

/-- The answer is yes for all `a, b ≥ 1`. -/
theorem linQuestion_true : LinQuestion := by
  intro a b _ hb
  obtain ⟨f, hf⟩ := main_of_brouwer brouwer a b hb
  refine ⟨fun i => WithLp.toLp 1 (f i), fun i j hij => ?_⟩
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1]
  exact hf i j hij

/-- The same with the norm written out. -/
theorem equidistant_points (a b : ℕ) (hb : 1 ≤ b) :
    ∃ f : Fin (a + b + 1) → EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
      ∀ i j, i ≠ j →
        √(∑ k, ((f i).1 k - (f j).1 k) ^ 2) + √(∑ k, ((f i).2 k - (f j).2 k) ^ 2) = 1 := by
  obtain ⟨f, hf⟩ := main_of_brouwer brouwer a b hb
  refine ⟨f, fun i j hij => ?_⟩
  simpa [EuclideanSpace.norm_eq] using hf i j hij

end Equi

#print axioms Equi.linQuestion_true
#print axioms Equi.equidistant_points
