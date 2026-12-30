import SemiRPS.Check
import SemiRPS.Data

/-! # The final theorems -/

open scoped BigOperators

namespace SemiRPS

/-- Seven options, with 2, 3, 3, 1, 1, 1, 1 uses. -/
def seven : Cert where
  n := 7
  N := 768
  rows := sevenRows
  ds := [3, 4, 4, 2, 2, 2, 2]
  pws := [1, 3, 12, 48, 96, 192, 384]
  U := sevenU
  L := sevenL
  P := sevenP
  Q := sevenQ

/-- Eleven options with one use each. -/
def eleven : Cert where
  n := 11
  N := 2048
  rows := elevenRows
  ds := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  pws := [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024]
  U := elevenU
  L := elevenL
  P := elevenP
  Q := elevenQ

/-- The option `u` beats the option `v` in the chart with seven options. -/
def D₇ (u v : Fin 7) : Prop := (sevenRows.getD u []).getD v 0 = 1

/-- The option `u` beats the option `v` in the chart with eleven options. -/
def D₁₁ (u v : Fin 11) : Prop := (elevenRows.getD u []).getD v 0 = 1

instance : DecidableRel D₇ := fun _ _ => inferInstanceAs (Decidable (_ = _))
instance : DecidableRel D₁₁ := fun _ _ => inferInstanceAs (Decidable (_ = _))

lemma eulerian_of {n : ℕ} (D : Fin n → Fin n → Prop) [DecidableRel D]
    (h : (∀ u, ¬ D u u) ∧ (∀ u v, u ≠ v → (D u v ↔ ¬ D v u)) ∧
      ∀ u, (Finset.univ.filter fun v => D u v).card = (Finset.univ.filter fun v => D v u).card) :
    IsEulerianTournament D := by
  refine ⟨h.1, h.2.1, fun u => ?_⟩
  have := h.2.2 u
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at this
  simpa using this

lemma good_seven : seven.Good where
  pw_eq := by decide +kernel
  N_eq := by decide +kernel
  d_pos := by decide +kernel
  L0 := by decide +kernel

lemma good_eleven : eleven.Good where
  pw_eq := by decide +kernel
  N_eq := by decide +kernel
  d_pos := by decide +kernel
  L0 := by decide +kernel

lemma ok_seven : seven.okAll = true := by decide +kernel

lemma ok_eleven : eleven.okAll = true := by decide +kernel

lemma D_seven : seven.D = D₇ := by
  funext u v; exact propext ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by
    have h' : (sevenRows.getD u []).getD v 0 = 1 := h
    show Nat.beq ((sevenRows.getD u []).getD v 0) 1 = true
    rw [h']; rfl⟩

lemma D_eleven : eleven.D = D₁₁ := by
  funext u v; exact propext ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by
    have h' : (elevenRows.getD u []).getD v 0 = 1 := h
    show Nat.beq ((elevenRows.getD u []).getD v 0) 1 = true
    rw [h']; rfl⟩

/-- Seven options, used 2, 3, 3, 1, 1, 1 and 1 times: a uniform start costs Rei more than
`0.0001`. -/
theorem seven_options : UniformStartCosts D₇ ![2, 3, 3, 1, 1, 1, 1] (1 / 10000) := by
  refine ⟨eulerian_of _ (by decide +kernel), by decide, fun R hR hU => ?_⟩
  have hs : (![2, 3, 3, 1, 1, 1, 1] : Fin 7 → ℕ) = seven.start :=
    funext (show ∀ v : Fin 7, (![2, 3, 3, 1, 1, 1, 1] : Fin 7 → ℕ) v = seven.d v - 1 by decide +kernel)
  have := seven.uniform_costs good_seven ok_seven (by decide +kernel) (0 : Fin 7) 1
    (by decide +kernel) hR (by rw [← hs]; exact hU)
  rw [← hs, D_seven] at this
  exact_mod_cast this

/-- Eleven options, each used exactly once: a uniform start costs Rei more than `0.0004`. -/
theorem eleven_options_once_each : UniformStartCosts D₁₁ (fun _ => 1) (4 / 10000) := by
  refine ⟨eulerian_of _ (by decide +kernel), fun _ => one_pos, fun R hR hU => ?_⟩
  have hs : (fun _ => 1 : Fin 11 → ℕ) = eleven.start :=
    funext (show ∀ v : Fin 11, 1 = eleven.d v - 1 by decide +kernel)
  have := eleven.uniform_costs good_eleven ok_eleven (by decide +kernel) (0 : Fin 11) 4
    (by decide +kernel) hR (by rw [← hs]; exact hU)
  rw [← hs, D_eleven] at this
  exact_mod_cast this

/-- The answer to the question is no. -/
theorem question_answer_no : ¬ Question := by
  intro h
  obtain ⟨R, ⟨hR, hopt⟩, hu⟩ := h 7 D₇ seven_options.1
  have h1 := seven_options.2.2 R hR (hu _ seven_options.2.1)
  rw [hopt] at h1
  linarith

end SemiRPS

#print axioms SemiRPS.question_answer_no
#print axioms SemiRPS.seven_options
#print axioms SemiRPS.eleven_options_once_each
