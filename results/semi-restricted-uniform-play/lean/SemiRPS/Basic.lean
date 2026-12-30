import SemiRPS.Statement

/-! # Bounds on scores from strategies of either player -/

open scoped BigOperators

set_option linter.unusedSectionVars false

namespace SemiRPS

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}

lemma abs_pay_le (u v : V) : |pay D u v| ≤ 1 := by
  unfold pay; split_ifs <;> simp

lemma sum_sub_single {r : V → ℕ} {v : V} (h : r v ≠ 0) {k : ℕ} (hk : ∑ w, r w = k + 1) :
    ∑ w, (r - Pi.single v 1 : V → ℕ) w = k := by
  have h1 : r = (r - Pi.single v 1 : V → ℕ) + Pi.single v 1 := by
    funext w
    by_cases hw : w = v
    · subst hw; simp; omega
    · simp [hw]
  have h2 : ∑ w, r w = ∑ w, (r - Pi.single v 1 : V → ℕ) w + 1 := by
    conv_lhs => rw [h1]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    simp
  omega

lemma ne_zero_of_sum {r : V → ℕ} {k : ℕ} (hk : ∑ w, r w = k + 1) : r ≠ 0 := by
  rintro rfl; simp at hk

/-- An upper bound that Rei's strategy keeps, one round at a time. -/
lemma scoreAux_le {N R : (V → ℕ) → V → ℝ} (hN : IsNorman N) (hR : IsRei R)
    (S : (V → ℕ) → Prop) (hS : ∀ r v, S r → S (r - Pi.single v 1)) (B : (V → ℕ) → ℝ)
    (h0 : ∀ r, 0 ≤ B r)
    (hB : ∀ r, r ≠ 0 → S r → ∀ u, ∑ v, R r v * (pay D u v + B (r - Pi.single v 1)) ≤ B r) :
    ∀ k r, ∑ w, r w = k → S r → scoreAux D N R k r ≤ B r := by
  intro k
  induction k with
  | zero => intro r _ _; simpa [scoreAux] using h0 r
  | succ k ih =>
    intro r hk hr
    have hne := ne_zero_of_sum hk
    obtain ⟨p0, -, ps⟩ := hR r hne
    obtain ⟨n0, n1⟩ := hN r
    calc scoreAux D N R (k + 1) r
        ≤ ∑ u, N r u * ∑ v, R r v * (pay D u v + B (r - Pi.single v 1)) := by
          rw [scoreAux]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (n0 u)
          by_cases hv : r v = 0
          · simp [ps v hv]
          · have := ih _ (sum_sub_single hv hk) (hS r v hr)
            exact mul_le_mul_of_nonneg_left (by linarith) (p0 v)
      _ ≤ ∑ u, N r u * B r :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hB r hne hr u) (n0 u)
      _ = B r := by rw [← Finset.sum_mul, n1, one_mul]

/-- A lower bound that Norman's strategy keeps, one round at a time. -/
lemma le_scoreAux {N R : (V → ℕ) → V → ℝ} (hN : IsNorman N) (hR : IsRei R)
    (S : (V → ℕ) → Prop) (hS : ∀ r v, S r → S (r - Pi.single v 1)) (B : (V → ℕ) → ℝ)
    (h0 : B 0 ≤ 0)
    (hB : ∀ r, S r → ∀ v, r v ≠ 0 → B r ≤ ∑ u, N r u * (pay D u v + B (r - Pi.single v 1))) :
    ∀ k r, ∑ w, r w = k → S r → B r ≤ scoreAux D N R k r := by
  intro k
  induction k with
  | zero =>
    intro r hk _
    have : r = 0 := by
      funext w; exact (Finset.sum_eq_zero_iff.mp hk) w (Finset.mem_univ w)
    subst this; simpa [scoreAux] using h0
  | succ k ih =>
    intro r hk hr
    have hne := ne_zero_of_sum hk
    obtain ⟨p0, p1, ps⟩ := hR r hne
    obtain ⟨n0, -⟩ := hN r
    calc B r = ∑ v, R r v * B r := by rw [← Finset.sum_mul, p1, one_mul]
      _ ≤ ∑ v, ∑ u, N r u * R r v * (pay D u v + scoreAux D N R k (r - Pi.single v 1)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases hv : r v = 0
          · simp [ps v hv]
          · refine (mul_le_mul_of_nonneg_left (hB r hr v hv) (p0 v)).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun u _ => ?_
            have := ih _ (sum_sub_single hv hk) (hS r v hr)
            have h2 : N r u * R r v * (pay D u v + B (r - Pi.single v 1)) ≤
                N r u * R r v * (pay D u v + scoreAux D N R k (r - Pi.single v 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (n0 u) (p0 v))
            linarith
      _ = scoreAux D N R (k + 1) r := by rw [scoreAux, Finset.sum_comm]

lemma scoreAux_congr {N N' R : (V → ℕ) → V → ℝ} (hR : IsRei R) :
    ∀ k r, ∑ w, r w = k → (∀ r', ∑ w, r' w ≤ k → N r' = N' r') →
      scoreAux D N R k r = scoreAux D N' R k r := by
  intro k
  induction k with
  | zero => intro r _ _; rfl
  | succ k ih =>
    intro r hk h
    obtain ⟨-, -, ps⟩ := hR r (ne_zero_of_sum hk)
    rw [scoreAux, scoreAux, h r hk.le]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : r v = 0
    · simp [ps v hv]
    · rw [ih _ (sum_sub_single hv hk) fun r' hr' => h r' (by omega)]

lemma sum_mul_pay_le {p : V → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∑ v, p v = 1) (f : V → ℝ)
    (c : ℝ) (hf : ∀ v, p v ≠ 0 → f v ≤ c) : ∑ v, p v * f v ≤ c := by
  calc ∑ v, p v * f v ≤ ∑ v, p v * c := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : p v = 0
        · simp [hv]
        · exact mul_le_mul_of_nonneg_left (hf v hv) (h0 v)
    _ = c := by rw [← Finset.sum_mul, h1, one_mul]

lemma score_le_sum {N R : (V → ℕ) → V → ℝ} (hN : IsNorman N) (hR : IsRei R) (r : V → ℕ) :
    score D r N R ≤ ((∑ v, r v : ℕ) : ℝ) := by
  refine scoreAux_le hN hR (fun _ => True) (fun _ _ _ => trivial)
    (fun r => ((∑ v, r v : ℕ) : ℝ)) (fun r => by positivity) ?_ _ r rfl trivial
  intro r hne _ u
  obtain ⟨p0, p1, ps⟩ := hR r hne
  refine sum_mul_pay_le p0 p1 _ _ fun v hv => ?_
  have hv' : r v ≠ 0 := fun h => hv (ps v h)
  obtain ⟨k, hk⟩ : ∃ k, ∑ w, r w = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hv' ((Finset.sum_eq_zero_iff.mp h) v (by simp))
  rw [sum_sub_single hv' hk, hk]
  have := (abs_le.mp (abs_pay_le (D := D) u v)).2
  push_cast; linarith

lemma neg_sum_le_score {N R : (V → ℕ) → V → ℝ} (hN : IsNorman N) (hR : IsRei R) (r : V → ℕ) :
    -((∑ v, r v : ℕ) : ℝ) ≤ score D r N R := by
  refine le_scoreAux hN hR (fun _ => True) (fun _ _ _ => trivial)
    (fun r => -((∑ v, r v : ℕ) : ℝ)) (by simp) ?_ _ r rfl trivial
  intro r _ v hv'
  obtain ⟨n0, n1⟩ := hN r
  obtain ⟨k, hk⟩ : ∃ k, ∑ w, r w = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hv' ((Finset.sum_eq_zero_iff.mp h) v (by simp))
  have := sum_mul_pay_le n0 n1 (fun u => -(pay D u v + -((∑ w, (r - Pi.single v 1 : V → ℕ) w : ℕ) : ℝ)))
    ((k : ℝ) + 1) fun u _ => by
      have := (abs_le.mp (abs_pay_le (D := D) u v)).1
      rw [sum_sub_single hv' hk]; linarith
  simp only [mul_neg, Finset.sum_neg_distrib] at this
  rw [hk]; push_cast at this ⊢; linarith

lemma score_le_scoreAgainst {N R : (V → ℕ) → V → ℝ} (hN : IsNorman N) (hR : IsRei R)
    (r : V → ℕ) : score D r N R ≤ scoreAgainst D r R :=
  le_ciSup (f := fun N : {N : (V → ℕ) → V → ℝ // IsNorman N} => score D r N R)
    ⟨_, by rintro _ ⟨N, rfl⟩; exact score_le_sum N.2 hR r⟩ ⟨N, hN⟩

/-- If one strategy of Rei keeps every Norman at or below `B`, the value is at most `B`. -/
lemma value_le {R N₀ : (V → ℕ) → V → ℝ} (hR : IsRei R) (hN₀ : IsNorman N₀) {r : V → ℕ} {B : ℝ}
    (h : ∀ N, IsNorman N → score D r N R ≤ B) : value D r ≤ B := by
  have : Nonempty {N : (V → ℕ) → V → ℝ // IsNorman N} := ⟨⟨N₀, hN₀⟩⟩
  refine (ciInf_le (f := fun R : {R : (V → ℕ) → V → ℝ // IsRei R} => scoreAgainst D r R)
    ⟨-((∑ v, r v : ℕ) : ℝ), ?_⟩ ⟨R, hR⟩).trans (ciSup_le fun N => h N N.2)
  rintro _ ⟨R, rfl⟩
  exact (neg_sum_le_score hN₀ R.2 r).trans (score_le_scoreAgainst hN₀ R.2 r)

end SemiRPS
