import CoinFlip.Tail
open MeasureTheory Set Finset

namespace CF

/-- closeness of the two scaled coin sums at every tilt -/
def Close {n m : ℕ} (p : Fin n → ℝ) (α e : ℝ) (q : Fin m → ℝ) (β e' : ℝ) : Prop :=
  IsP p ∧ IsP q ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧
  (∀ u, |mu p α e u - mu q β e' u| ≤ 2) ∧ ∀ u, |vv p α u - vv q β u| ≤ 1

theorem ka_cmp {n m : ℕ} {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ} {β e' : ℝ}
    (h : Close p α e q β e') {u : ℝ} (hu : 0 ≤ u) : ka p α e u ≤ ka q β e' u + 2 * u := by
  obtain ⟨hp, hq, -, -, -, -, h1, -⟩ := h
  have hd : ∀ x, HasDerivAt (fun u => ka q β e' u + 2 * u - ka p α e u)
      (mu q β e' x + 2 - mu p α e x) x := fun x =>
    (((ka_deriv hq β e' x).add ((hasDerivAt_id x).const_mul 2)).sub (ka_deriv hp α e x)).congr_deriv
      (by simp)
  have mono : Monotone fun u => ka q β e' u + 2 * u - ka p α e u :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]; linarith [(abs_le.1 (h1 x)).2]
  have := mono hu
  simp only [ka_zero] at this
  linarith

/-- The case of small variance. -/
theorem small {n m : ℕ} {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ} {β e' : ℝ}
    (h : Close p α e q β e') {M R C0 x u : ℝ} (hu : 0 ≤ u) (hR : 3 * M + 2 ≤ R)
    (hC : 2 * R + 3 * M + 6 ≤ C0) (hv : vv q β u ≤ M) (hb : mu q β e' u = x + R) :
    U p α e (x + C0) ≤ U q β e' x := by
  have hk := ka_cmp h hu
  obtain ⟨hp, hq, ha, ha1, hb0, hb1, h1, h2⟩ := h
  have hM : 0 ≤ M := (vv_nonneg hq β u).trans hv
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hq' := tilt_isP hq (β * u)
  have c := conc hq' hb0 hb1 e' (R := R) (by rw [vv_tilt hq, add_zero]; linarith)
  rw [mu_tilt hq, add_zero, hb, add_sub_cancel_right] at c
  have low := W_ge hq β e' x (x + R + R) hu
  have mon : W q β e' x (x + R + R) ≤ U q β e' x := by
    refine Ex_mono hq fun k => ?_
    by_cases h : x ≤ β * k + e'
    · simp only [h, true_and, if_true]; split_ifs <;> norm_num
    · simp [h]
  have up := U_markov hp α e (x + C0) (by linarith : 0 ≤ u + 1)
  have s1 := ka_up hp α e u zero_le_one
  have s2 := mu_step hp ha ha1 e u zero_le_one
  have s3 : vv p α u ≤ M + 1 := by linarith [(abs_le.1 (h2 u)).2]
  have s4 : Real.exp 1 * vv p α u ≤ 3 * (M + 1) := mul_le_mul he s3 (vv_nonneg hp α u) (by norm_num)
  have s5 := (abs_le.1 (h1 u)).2
  have key : ka p α e (u + 1) - (u + 1) * (x + C0) ≤ ka q β e' u - u * (x + R + R) + (-1) := by
    have : 0 ≤ u * (C0 - 2 * R - 2) := mul_nonneg hu (by linarith)
    linarith
  have half : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
  have E := Real.exp_pos (ka q β e' u - u * (x + R + R))
  calc _ ≤ _ := up
    _ ≤ Real.exp (ka q β e' u - u * (x + R + R)) * Real.exp (-1) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 key
    _ ≤ Real.exp (ka q β e' u - u * (x + R + R)) * W (tilt q (β * u)) β e' x (x + R + R) :=
        mul_le_mul_of_nonneg_left (half.trans c) E.le
    _ ≤ _ := low.trans mon

/-- The case of large variance, at a tilt `u` with `u √v ≥ 1/2`. -/
theorem large : ∃ K1 K2 : ℝ, 0 < K1 ∧ 2 ≤ K2 ∧ ∀ {n m : ℕ} {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ}
    {β e' : ℝ}, Close p α e q β e' → ∀ {x z y u : ℝ}, 0 < u → x ≤ z → z + K1 + 3 ≤ y →
    K2 ≤ √(vv q β u) → 1 / 2 ≤ u * √(vv q β u) → |mu q β e' u - z| ≤ 5 * √(vv q β u) →
    U p α e y ≤ U q β e' x := by
  obtain ⟨C, c, hC, hc, hW⟩ := windows
  -- the window length
  set K1 := 26 * C / c with hK1
  have hK1p : 0 < K1 := by positivity
  refine ⟨K1, K1 + C * K1 + 2, hK1p, by nlinarith [mul_pos hC hK1p], ?_⟩
  intro n m p α e q β e' h x z y u hu hxz hzy hK hus hmu
  have hk := ka_cmp h hu.le
  obtain ⟨hp, hq, ha, ha1, hb0, hb1, h1, h2⟩ := h
  set v := vv q β u with hv
  have hCK := mul_pos hC hK1p
  have hv0 : 0 ≤ v := vv_nonneg hq β u
  have hsq := Real.sq_sqrt hv0
  set r := √v with hr
  have hr2 : 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hv2 : 2 ≤ v := by nlinarith
  have hvp : 0 < v := by linarith
  have hp' := tilt_isP hp (α * u)
  have hq' := tilt_isP hq (β * u)
  set J := ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * W (tilt q (β * u)) β e' y (y + s) with hJ
  have G := hW m (tilt q (β * u)) hq' β e' hb0 hb1 v rfl hv2
  have w1 : ∀ s, 0 ≤ s → W (tilt q (β * u)) β e' y (y + s) ≤ C / r * s + C / r := fun s hs => by
    refine ((G y s hs).1).trans (le_of_eq ?_); ring
  have w3 : ∀ s, 0 ≤ s → W (tilt p (α * u)) α e y (y + s) - W (tilt q (β * u)) β e' y (y + s) ≤
      C / v * s + C / r := fun s hs => by
    refine ((abs_le.1 ((G y s hs).2.2 n (tilt p (α * u)) hp' α e ha ha1 (h2 u) (h1 u))).2).trans
      (le_of_eq ?_); ring
  have IP := Wlayer_int (tilt p (α * u)) hu α e y
  have IQ := Wlayer_int (tilt q (β * u)) hu β e' y
  have j1 : J ≤ C / r * (2 / u) + C / r := avg_le hu (by positivity) _ IQ w1
  have j2 : (∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * W (tilt p (α * u)) α e y (y + s)) - J ≤
      C / v * (2 / u) + C / r := by
    rw [hJ, ← integral_sub IP IQ]
    have := avg_le hu (by positivity : 0 ≤ C / v) (B := C / r)
      (fun s => W (tilt p (α * u)) α e y (y + s) - W (tilt q (β * u)) β e' y (y + s))
      ((IP.sub IQ).congr_fun (fun s _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi) w3
    refine le_trans (le_of_eq ?_) this
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring
  have UP := U_layer hp α e y hu
  have UQ := U_layer hq β e' y hu
  rw [← hJ] at UQ
  set JP := ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * W (tilt p (α * u)) α e y (y + s)
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun s _ => by
    have : 0 ≤ W (tilt q (β * u)) β e' y (y + s) := by
      have := Ex_mono hq' (f := fun _ => 0) (g := fun k => if y ≤ β * k + e' ∧ β * k + e' ≤ y + s then 1 else 0)
        fun k => by split_ifs <;> norm_num
      rwa [Ex_const] at this
    positivity
  -- error of J
  have j3 : C / v * (2 / u) ≤ 4 * (C / r) := by
    have : C / v * (2 / u) = C / r * (2 / (u * r)) := by rw [← hsq]; field_simp
    rw [this, mul_comm (4:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]; linarith
  have w2 := (G z K1 hK1p.le).2.1 (fun t ht => by
    have : |t - mu q β e' u| ≤ |t - z| + |mu q β e' u - z| := by
      rw [abs_sub_comm (mu q β e' u) z]; exact abs_sub_le _ _ _
    have h3 : |t - z| ≤ K1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine this.trans ?_
    linarith)
  have w2' : 24 * (C / r) ≤ W (tilt q (β * u)) β e' z (z + K1) := by
    refine le_trans ?_ w2
    have a1 : c * K1 / r = 26 * (C / r) := by rw [hK1]; field_simp
    have a2 : C * (K1 / v) ≤ C / r := by
      have : C * (K1 / v) = C / r * (K1 / r) := by rw [← hsq]; field_simp
      rw [this]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one hr0]; linarith
    linarith
  have low := W_ge hq β e' z (z + K1) hu.le
  have split : U q β e' y + W q β e' z (z + K1) ≤ U q β e' x := by
    rw [U, W, ← Ex_add]
    refine Ex_mono hq fun k => ?_
    by_cases a1 : y ≤ β * k + e'
    · rw [if_pos a1, if_neg (by rintro ⟨_, h⟩; linarith), if_pos (by linarith)]; norm_num
    · rw [if_neg a1]
      by_cases a2 : z ≤ β * k + e' ∧ β * k + e' ≤ z + K1
      · rw [if_pos a2, if_pos (by linarith [a2.1])]; norm_num
      · rw [if_neg a2]; split_ifs <;> norm_num
  -- assemble
  set D := C / r with hD
  have hD0 : 0 < D := by positivity
  set X := Real.exp u with hX
  have hX1 : 1 + u ≤ X := by linarith [Real.add_one_le_exp u]
  have ex2 : Real.exp (2 * u) = X ^ 2 := by rw [hX, ← Real.exp_nat_mul]; norm_num
  have ex3 : Real.exp (3 * u) = X ^ 3 := by rw [hX, ← Real.exp_nat_mul]; norm_num
  have ex : X ^ 2 - 1 ≤ 2 * u * X ^ 2 := by
    have h5 : Real.exp (-(2 * u)) * X ^ 2 = 1 := by rw [← ex2, ← Real.exp_add]; simp
    have h6 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * u))) (sq_nonneg X)
    rw [h5] at h6; linarith
  have g1 : X ^ 2 * JP ≤ J + 11 * D * X ^ 3 := by
    have h5 : JP ≤ J + 5 * D := by linarith
    have h6 : (X ^ 2 - 1) * J ≤ 2 * u * X ^ 2 * (D * (2 / u) + D) :=
      mul_le_mul ex j1 hJ0 (by positivity)
    have h7 : 2 * u * X ^ 2 * (D * (2 / u) + D) = D * X ^ 2 * (4 + 2 * u) := by field_simp; try ring
    have h8 : D * X ^ 2 * (4 + 2 * u) ≤ D * X ^ 2 * (4 * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h10 := mul_le_mul_of_nonneg_left h5 (sq_nonneg X)
    have h11 := mul_le_mul_of_nonneg_left h9 hD0.le
    nlinarith
  set A := Real.exp (ka q β e' u - u * y) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have g2 : U p α e y ≤ A * (X ^ 2 * JP) := by
    have hJP : 0 ≤ JP := by
      have := U_nonneg hp α e y
      rw [UP] at this
      exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
    rw [UP, ← mul_assoc, ← ex2, hA, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hJP
  have g3 : A * X ^ 3 ≤ Real.exp (ka q β e' u - u * (z + K1)) := by
    rw [← ex3, hA, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hzy hu.le]
  have g4 := mul_le_mul g3 w2' (by positivity) (Real.exp_pos _).le
  have g5 := mul_le_mul_of_nonneg_left g1 hA0.le
  have g6 : 0 ≤ A * X ^ 3 * D := by positivity
  calc U p α e y ≤ A * J + 11 * (A * X ^ 3 * D) := by linarith
    _ ≤ U q β e' y + W q β e' z (z + K1) := by rw [UQ]; linarith
    _ ≤ _ := split

/-- One-sided tail comparison above the mean. -/
theorem upper : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ {n m : ℕ} {p : Fin n → ℝ} {α e : ℝ} {q : Fin m → ℝ}
    {β e' : ℝ}, Close p α e q β e' → ∀ x, mu q β e' 0 ≤ x → U p α e (x + C0) ≤ U q β e' x := by
  obtain ⟨K1, K2, hK1, hK2, hL⟩ := large
  set M := 4 * K2 ^ 2 with hM
  have hM0 : 16 ≤ M := by nlinarith
  set R := 3 * M + 2 with hR
  refine ⟨2 * R + 3 * M + 6 + K1, by linarith, ?_⟩
  set C0 := 2 * R + 3 * M + 6 + K1 with hC0
  intro n m p α e q β e' h x hx
  have h' := h
  obtain ⟨hp, hq, ha, ha1, hb0, hb1, h1, h2⟩ := h'
  by_cases hcase : ∀ u, 0 ≤ u → mu q β e' u < x + R
  · -- the mean never reaches `x + R`
    have hz : U p α e (x + C0) ≤ 0 := by
      have lim : Filter.Tendsto (fun u : ℝ => Real.exp (-u)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      refine ge_of_tendsto lim ?_
      filter_upwards [Filter.eventually_ge_atTop 0] with u hu
      refine (U_markov hp α e _ hu).trans (Real.exp_le_exp.2 ?_)
      have a1 := ka_up hp α e 0 hu
      rw [ka_zero, zero_add] at a1
      have a2 := (abs_le.1 (h1 u)).2
      have a3 := hcase u hu
      have a4 : mu p α e u ≤ x + C0 - 1 := by linarith
      have := mul_le_mul_of_nonneg_left a4 hu
      linarith
    exact hz.trans (U_nonneg hq _ _ _)
  · push Not at hcase
    obtain ⟨u1, hu1, hu2⟩ := hcase
    have cont : ContinuousOn (mu q β e') (Icc 0 u1) := fun t _ =>
      (mu_deriv hq β e' t).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hmu⟩ := intermediate_value_Icc hu1 cont ⟨by linarith, hu2⟩
    by_cases hv : vv q β u ≤ M
    · exact small h hu.1 le_rfl (by linarith) hv hmu
    · push Not at hv
      set V := vv q β u with hV
      have hV0 : 0 < V := by linarith
      have hsV := Real.sqrt_pos.2 hV0
      have hsV2 := Real.sq_sqrt hV0.le
      set r := √V with hr
      have hr1 : 2 * K2 ≤ r := by
        refine Real.le_sqrt_of_sq_le ?_; nlinarith
      have hr1' : 1 ≤ r := by linarith
      set u' := max u (1 / r) with hu'
      have hu'0 : 0 < u' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have d0 : 0 ≤ u' - u := by linarith [le_max_left u (1 / r)]
      have d1 : u' - u ≤ 1 / r := by
        rcases le_total u (1 / r) with h | h
        · rw [hu', max_eq_right h]; linarith [hu.1]
        · rw [hu', max_eq_left h, sub_self]; positivity
      have d2 : 1 / r ≤ 1 := by rw [div_le_one hsV]; exact hr1'
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have v1 : V ≤ 3 * vv q β u' := by
        have := vv_le hq hb0 hb1 u' (u - u')
        rw [add_sub_cancel, abs_sub_comm, abs_of_nonneg d0] at this
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (vv_nonneg hq _ _))
        exact (Real.exp_le_exp.2 (d1.trans d2)).trans he
      set v := vv q β u' with hvdef
      have hv0 : 0 ≤ v := vv_nonneg hq _ _
      have r2 : r ≤ 2 * √v := by
        rw [hr, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hv0]; linarith
      have st := mu_step hq hb0 hb1 e' u d0
      rw [add_sub_cancel] at st
      refine hL h hu'0 (by linarith : x ≤ x + R) (by linarith) (by linarith) ?_ ?_
      · have : 1 / r ≤ u' := le_max_right _ _
        rw [div_le_iff₀ hsV] at this
        nlinarith
      · rw [← hmu, abs_of_nonneg (by linarith [mu_mono hq β e' (le_max_left u (1 / r))])]
        refine st.trans ?_
        have t1 : (u' - u) * (Real.exp (u' - u) * V) ≤ 1 / r * (Real.exp (1 / r) * V) := by
          have := Real.exp_le_exp.2 d1
          have := Real.exp_pos (u' - u)
          gcongr
        refine t1.trans ?_
        have t2 : 1 / r * (Real.exp (1 / r) * V) = Real.exp (1 / r) * r := by
          rw [← hsV2]; field_simp
        rw [t2]
        have t3 : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
        have t4 : Real.exp (1 / 2) ≤ 2 := by
          have : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        have t5 := (Real.exp_le_exp.2 t3).trans t4
        have t6 := mul_le_mul t5 r2 hsV.le (by norm_num)
        have := Real.sqrt_nonneg v
        linarith

end CF
