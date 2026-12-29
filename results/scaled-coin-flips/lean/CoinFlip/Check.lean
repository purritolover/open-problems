import CoinFlip.Stable
open MeasureTheory ProbabilityTheory Polynomial

/-- The main theorem with every definition of this project unfolded: only Mathlib notions remain. -/
example : ∃ K : ℝ, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    ∃ (m : ℕ) (q : Fin m → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℕ) (Y : Fin m → Ω → ℕ),
      ((∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i ω, X i ω = 0 ∨ X i ω = 1) ∧
        ∀ i, P.real {ω | X i ω = 1} = p i) ∧
      ((∀ i, Measurable (Y i)) ∧ iIndepFun Y P ∧ (∀ i ω, Y i ω = 0 ∨ Y i ω = 1) ∧
        ∀ i, P.real {ω | Y i ω = 1} = q i) ∧
      ∀ ω, |((∑ i, Y i ω : ℕ) : ℝ) - a * ((∑ i, X i ω : ℕ) : ℝ)| ≤ K := by
  obtain ⟨K, H⟩ := coin_flip
  refine ⟨K, fun a h0 h1 n p hp => ?_⟩
  obtain ⟨m, q, Ω, i1, P, i2, X, Y, hX, hY, h⟩ := H a ⟨h0, h1⟩ n p hp
  exact ⟨m, q, Ω, i1, P, i2, X, Y, ⟨hX.1, hX.2, hX.3, hX.4⟩, ⟨hY.1, hY.2, hY.3, hY.4⟩, h⟩

#print axioms coin_flip
#print axioms stable_multiplication
#print axioms question3
