import CoinFlip.Cmp
open Finset

namespace CF
variable {n m : ℕ}

def rf (p : Fin n → ℝ) : Fin n → ℝ := fun i => 1 - p i

theorem rf_isP {p : Fin n → ℝ} (h : IsP p) : IsP (rf p) := fun i =>
  ⟨by unfold rf; linarith [(h i).2], by unfold rf; linarith [(h i).1]⟩

theorem Ex_rf (p : Fin n → ℝ) (g : ℝ → ℝ) (α e : ℝ) :
    Ex (rf p) (fun k => g (α * k + (-(α * n) - e))) = Ex p fun k => g (-(α * k + e)) := by
  unfold Ex
  let E : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun ω i => !ω i, fun ω i => !ω i, fun ω => by funext i; simp, fun ω => by funext i; simp⟩
  rw [← E.sum_comp]
  refine sum_congr rfl fun ω _ => ?_
  have h1 : wt (rf p) (E ω) = wt p ω := by
    refine prod_congr rfl fun i _ => ?_
    simp only [E, Equiv.coe_fn_mk, rf]
    by_cases h : ω i = true <;> simp [h]
  have h2 : cnt (E ω) + cnt ω = n := by
    unfold cnt
    rw [← sum_add_distrib]
    have : ∀ i ∈ (univ : Finset (Fin n)), ((if E ω i then 1 else 0) + if ω i then 1 else 0) = 1 := by
      intro i _; simp only [E, Equiv.coe_fn_mk]; by_cases h : ω i = true <;> simp [h]
    rw [sum_congr rfl this]; simp
  have h3 : (cnt (E ω) : ℝ) = n - cnt ω := by
    have : ((cnt (E ω) + cnt ω : ℕ) : ℝ) = n := by rw [h2]
    push_cast at this; linarith
  simp only [h1, h3]; congr 2; ring

theorem tl_rf {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (c : ℝ) : tl (1 - x) c = 1 - tl x (-c) := by
  have h1 := (den_pos (x := 1 - x) ⟨by linarith [h.2], by linarith [h.1]⟩ c).ne'
  have h2 := (den_pos h (-c)).ne'
  rw [one_sub_tl h, tl, div_eq_div_iff h1 h2]
  unfold den
  have : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1 - x) * x * this

theorem mu_rf {p : Fin n → ℝ} (h : IsP p) (α e u : ℝ) :
    mu (rf p) α (-(α * n) - e) u = -mu p α e (-u) := by
  have : me (tilt (rf p) (α * u)) = n - me (tilt p (α * -u)) := by
    unfold me tilt rf
    simp_rw [tl_rf (h _)]
    rw [sum_sub_distrib]; simp
  rw [mu, mu, this]; ring

theorem vv_rf {p : Fin n → ℝ} (h : IsP p) (α u : ℝ) : vv (rf p) α u = vv p α (-u) := by
  unfold vv va tilt rf
  simp_rw [tl_rf (h _)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_neg]; ring

theorem Close.symm {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ} {β e' : ℝ}
    (h : Close p α e q β e') : Close q β e' p α e := by
  obtain ⟨hp, hq, ha, ha1, hb0, hb1, h1, h2⟩ := h
  exact ⟨hq, hp, hb0, hb1, ha, ha1, fun u => by rw [abs_sub_comm]; exact h1 u,
    fun u => by rw [abs_sub_comm]; exact h2 u⟩

theorem Close.refl {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ} {β e' : ℝ}
    (h : Close p α e q β e') : Close (rf p) α (-(α * n) - e) (rf q) β (-(β * m) - e') := by
  obtain ⟨hp, hq, ha, ha1, hb0, hb1, h1, h2⟩ := h
  refine ⟨rf_isP hp, rf_isP hq, ha, ha1, hb0, hb1, fun u => ?_, fun u => ?_⟩
  · rw [mu_rf hp, mu_rf hq, neg_sub_neg, abs_sub_comm]; exact h1 _
  · rw [vv_rf hp, vv_rf hq]; exact h2 _

theorem U_anti {p : Fin n → ℝ} (hp : IsP p) (α e : ℝ) {x y : ℝ} (h : x ≤ y) :
    U p α e y ≤ U p α e x := by
  refine Ex_mono hp fun k => ?_
  by_cases h1 : y ≤ α * k + e
  · rw [if_pos h1, if_pos (h.trans h1)]
  · rw [if_neg h1]; split_ifs <;> norm_num

/-- Tail comparison at every level. -/
theorem both : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ}
    {β e' : ℝ}, Close p α e q β e' → ∀ x, U p α e (x + C) ≤ U q β e' x := by
  obtain ⟨C0, h0, H⟩ := upper
  refine ⟨2 * C0 + 2, by linarith, ?_⟩
  intro n m p α e q β e' h x
  have h' := h
  obtain ⟨hp, hq, ha, ha1, hb0, hb1, h1, h2⟩ := h'
  rcases le_total (mu q β e' 0) x with c1 | c1
  · exact (U_anti hp α e (by linarith)).trans (H h x c1)
  rcases le_total (mu q β e' 0 - C0 - 2) x with c2 | c2
  · exact (U_anti hp α e (by linarith)).trans ((H h _ le_rfl).trans (U_anti hq β e' c1))
  · have a1 := (abs_le.1 (h1 0)).1
    have key := H h.symm.refl (-(x + C0)) (by rw [mu_rf hp, neg_zero]; linarith)
    unfold U at key
    rw [Ex_rf q (fun t => if -(x + C0) + C0 ≤ t then 1 else 0),
      Ex_rf p (fun t => if -(x + C0) ≤ t then 1 else 0)] at key
    -- `P(Q ≤ x) ≤ P(P ≤ x + C0)`
    have b1 : 1 ≤ Ex q (fun k => if -(x + C0) + C0 ≤ -(β * k + e') then 1 else 0) + U q β e' x := by
      rw [U, ← Ex_add]
      refine (Ex_const q 1).ge.trans ?_
      refine Ex_mono hq fun k => ?_
      by_cases c : x ≤ β * k + e'
      · rw [if_pos c]; split_ifs <;> norm_num
      · rw [if_neg c, if_pos (by linarith)]; norm_num
    have b2 : U p α e (x + (2 * C0 + 2)) +
        Ex p (fun k => if -(x + C0) ≤ -(α * k + e) then 1 else 0) ≤ 1 := by
      rw [U, ← Ex_add]
      refine le_trans ?_ (Ex_const p 1).le
      refine Ex_mono hp fun k => ?_
      by_cases c : -(x + C0) ≤ -(α * k + e)
      · rw [if_pos c, if_neg (by linarith)]; norm_num
      · rw [if_neg c]; split_ifs <;> norm_num
    linarith

end CF
