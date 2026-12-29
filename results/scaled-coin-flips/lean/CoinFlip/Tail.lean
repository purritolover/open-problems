import CoinFlip.Win
open MeasureTheory Set Finset

namespace CF
variable {n : ℕ}

/-- probability that `α * heads + e` is at least `y` -/
noncomputable def U (p : Fin n → ℝ) (α e y : ℝ) : ℝ :=
  Ex p fun k => if y ≤ α * k + e then 1 else 0

noncomputable def ka (p : Fin n → ℝ) (α e u : ℝ) : ℝ := Lg p (α * u) + u * e
noncomputable def mu (p : Fin n → ℝ) (α e u : ℝ) : ℝ := α * me (tilt p (α * u)) + e
noncomputable def vv (p : Fin n → ℝ) (α u : ℝ) : ℝ := α ^ 2 * va (tilt p (α * u))

theorem ka_zero (p : Fin n → ℝ) (α e : ℝ) : ka p α e 0 = 0 := by
  simp [ka, Lg, den]

theorem ka_deriv {p : Fin n → ℝ} (hp : IsP p) (α e u : ℝ) :
    HasDerivAt (ka p α e) (mu p α e u) u := by
  have h1 := (hasDerivAt_Lg hp (α * u)).comp u ((hasDerivAt_id u).const_mul α)
  have h2 := (hasDerivAt_id u).mul_const e
  exact (h1.add h2).congr_deriv (by simp [mu]; ring)

theorem mu_deriv {p : Fin n → ℝ} (hp : IsP p) (α e u : ℝ) :
    HasDerivAt (mu p α e) (vv p α u) u := by
  have h1 := (hasDerivAt_me hp (α * u)).comp u ((hasDerivAt_id u).const_mul α)
  exact ((h1.const_mul α).add_const e).congr_deriv (by simp [vv]; ring)

theorem vv_nonneg {p : Fin n → ℝ} (hp : IsP p) (α u : ℝ) : 0 ≤ vv p α u :=
  mul_nonneg (sq_nonneg _) (va_nonneg (tilt_isP hp _))

theorem vv_le {p : Fin n → ℝ} (hp : IsP p) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (u s : ℝ) :
    vv p α (u + s) ≤ Real.exp |s| * vv p α u := by
  unfold vv
  have h := va_tilt_le hp (α * u) (α * s)
  rw [← mul_add] at h
  have h2 : Real.exp |α * s| ≤ Real.exp |s| := by
    rw [Real.exp_le_exp, abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_left (abs_nonneg _) ha1
  have h3 := h.trans (mul_le_mul_of_nonneg_right h2 (va_nonneg (tilt_isP hp _)))
  have := mul_le_mul_of_nonneg_left h3 (sq_nonneg α)
  linarith

theorem mu_mono {p : Fin n → ℝ} (hp : IsP p) (α e : ℝ) : Monotone (mu p α e) :=
  monotone_of_deriv_nonneg (fun u => (mu_deriv hp α e u).differentiableAt) fun u => by
    rw [(mu_deriv hp α e u).deriv]; exact vv_nonneg hp α u

theorem mu_step {p : Fin n → ℝ} (hp : IsP p) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (e u : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : mu p α e (u + d) - mu p α e u ≤ d * (Real.exp d * vv p α u) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  obtain ⟨x, hx, h2⟩ := exists_hasDerivAt_eq_slope (mu p α e) (vv p α) (by linarith : u < u + d)
    (fun x _ => (mu_deriv hp α e x).continuousAt.continuousWithinAt) fun x _ => mu_deriv hp α e x
  rw [add_sub_cancel_left, eq_div_iff h.ne'] at h2
  rw [← h2, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have := vv_le hp ha ha1 u (x - u)
  rw [add_sub_cancel] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (vv_nonneg hp α u))
  rw [Real.exp_le_exp, abs_of_pos (by linarith [hx.1])]; linarith [hx.2]

theorem mu_step' {p : Fin n → ℝ} (hp : IsP p) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (e u : ℝ) {d : ℝ}
    (hd : 0 ≤ d) : mu p α e u - mu p α e (u - d) ≤ d * (Real.exp d * vv p α u) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  obtain ⟨x, hx, h2⟩ := exists_hasDerivAt_eq_slope (mu p α e) (vv p α) (by linarith : u - d < u)
    (fun x _ => (mu_deriv hp α e x).continuousAt.continuousWithinAt) fun x _ => mu_deriv hp α e x
  rw [sub_sub_cancel, eq_div_iff h.ne'] at h2
  rw [← h2, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have := vv_le hp ha ha1 u (x - u)
  rw [add_sub_cancel] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (vv_nonneg hp α u))
  rw [Real.exp_le_exp, abs_of_neg (by linarith [hx.2])]; linarith [hx.1]

theorem ka_up {p : Fin n → ℝ} (hp : IsP p) (α e u : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ka p α e (u + d) - ka p α e u ≤ d * mu p α e (u + d) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  obtain ⟨x, hx, h2⟩ := exists_hasDerivAt_eq_slope (ka p α e) (mu p α e) (by linarith : u < u + d)
    (fun x _ => (ka_deriv hp α e x).continuousAt.continuousWithinAt) fun x _ => ka_deriv hp α e x
  rw [add_sub_cancel_left, eq_div_iff h.ne'] at h2
  rw [← h2, mul_comm]
  exact mul_le_mul_of_nonneg_left (mu_mono hp α e hx.2.le) hd

theorem ka_dn {p : Fin n → ℝ} (hp : IsP p) (α e u : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ka p α e (u - d) - ka p α e u ≤ -(d * mu p α e (u - d)) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  obtain ⟨x, hx, h2⟩ := exists_hasDerivAt_eq_slope (ka p α e) (mu p α e) (by linarith : u - d < u)
    (fun x _ => (ka_deriv hp α e x).continuousAt.continuousWithinAt) fun x _ => ka_deriv hp α e x
  rw [sub_sub_cancel, eq_div_iff h.ne'] at h2
  have := mul_le_mul_of_nonneg_left (mu_mono hp α e hx.1.le) hd
  linarith

theorem Ex_exp' {p : Fin n → ℝ} (hp : IsP p) (α e u : ℝ) :
    Ex p (fun k => Real.exp (u * (α * k + e))) = Real.exp (ka p α e u) := by
  have : (fun k : ℕ => Real.exp (u * (α * k + e))) = fun k : ℕ => Real.exp (u * e) * Real.exp ((α * u) * k) := by
    funext k; rw [← Real.exp_add]; ring_nf
  rw [this, Ex_mul, Ex_exp hp, ← Real.exp_add, ka, add_comm]

theorem U_nonneg {p : Fin n → ℝ} (hp : IsP p) (α e y : ℝ) : 0 ≤ U p α e y := by
  have := Ex_mono hp (f := fun _ => 0) (g := fun k => if y ≤ α * k + e then 1 else 0)
    fun k => by split_ifs <;> norm_num
  rwa [Ex_const] at this

/-- Markov / Chernoff -/
theorem U_markov {p : Fin n → ℝ} (hp : IsP p) (α e y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    U p α e y ≤ Real.exp (ka p α e u - u * y) := by
  rw [sub_eq_add_neg, Real.exp_add, ← Ex_exp' hp, mul_comm, ← Ex_mul]
  refine Ex_mono hp fun k => ?_
  rw [← Real.exp_add]
  split_ifs with h
  · rw [Real.one_le_exp_iff]; nlinarith
  · exact (Real.exp_pos _).le

theorem L_markov {p : Fin n → ℝ} (hp : IsP p) (α e y : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Ex p (fun k => if α * k + e ≤ y then 1 else 0) ≤ Real.exp (ka p α e (-u) + u * y) := by
  rw [Real.exp_add, ← Ex_exp' hp, mul_comm, ← Ex_mul]
  refine Ex_mono hp fun k => ?_
  rw [← Real.exp_add]
  split_ifs with h
  · rw [Real.one_le_exp_iff]; nlinarith
  · exact (Real.exp_pos _).le

theorem tilt_ex {p : Fin n → ℝ} (hp : IsP p) (α e u : ℝ) (f : ℕ → ℝ) :
    Ex p f = Real.exp (ka p α e u) * Ex (tilt p (α * u)) fun k => Real.exp (-(u * (α * k + e))) * f k := by
  rw [Ex_tilt hp (α * u), ka, Real.exp_add, mul_assoc]
  congr 1
  rw [← Ex_mul]
  congr 1; funext k
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem mu_tilt {p : Fin n → ℝ} (hp : IsP p) (α e u s : ℝ) :
    mu (tilt p (α * u)) α e s = mu p α e (u + s) := by
  rw [mu, tilt_tilt hp, ← mul_add, mu]

theorem vv_tilt {p : Fin n → ℝ} (hp : IsP p) (α u s : ℝ) :
    vv (tilt p (α * u)) α s = vv p α (u + s) := by
  rw [vv, tilt_tilt hp, ← mul_add, vv]

/-- concentration around the mean -/
theorem conc {p : Fin n → ℝ} (hp : IsP p) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (e : ℝ) {R : ℝ}
    (hR : 3 * vv p α 0 + 2 ≤ R) :
    1 / 2 ≤ W p α e (mu p α e 0 - R) (mu p α e 0 + R) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hv := vv_nonneg hp α 0
  have hev := mul_le_mul_of_nonneg_right he hv
  have h4 : Real.exp (-2) ≤ 1 / 4 := by
    have h : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1:ℝ)])
    have : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos (-1)]
  have a1 : U p α e (mu p α e 0 + R) ≤ 1 / 4 := by
    refine (U_markov hp α e _ zero_le_one).trans ((Real.exp_le_exp.2 ?_).trans h4)
    have h1 := ka_up hp α e 0 zero_le_one
    have h2 := mu_step hp ha ha1 e 0 zero_le_one
    rw [ka_zero] at h1
    simp only [zero_add] at h1 h2
    linarith
  have a2 : Ex p (fun k => if α * k + e ≤ mu p α e 0 - R then 1 else 0) ≤ 1 / 4 := by
    refine (L_markov hp α e _ zero_le_one).trans ((Real.exp_le_exp.2 ?_).trans h4)
    have h1 := ka_dn hp α e 0 zero_le_one
    have h2 := mu_step' hp ha ha1 e 0 zero_le_one
    rw [ka_zero] at h1
    simp only [zero_sub] at h1 h2
    linarith
  have h1 : Ex p (fun _ => (1:ℝ)) ≤ Ex p fun k => (if mu p α e 0 - R ≤ α * k + e ∧ α * k + e ≤ mu p α e 0 + R
      then 1 else 0) + ((if mu p α e 0 + R ≤ α * k + e then 1 else 0) +
        (if α * k + e ≤ mu p α e 0 - R then 1 else 0)) := by
    refine Ex_mono hp fun k => ?_
    by_cases h1 : mu p α e 0 + R ≤ α * k + e
    · simp only [h1, if_true]; split_ifs <;> norm_num
    · by_cases h2 : α * k + e ≤ mu p α e 0 - R
      · simp only [h2, if_true]; split_ifs <;> norm_num
      · rw [if_pos ⟨(not_le.1 h2).le, (not_le.1 h1).le⟩, if_neg h1, if_neg h2]; norm_num
  rw [Ex_const, Ex_add, Ex_add] at h1
  unfold W; unfold U at a1
  linarith

theorem exp_layer {u : ℝ} (hu : 0 < u) (d : ℝ) :
    ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * (if 0 ≤ d ∧ d ≤ s then 1 else 0) =
      if 0 ≤ d then Real.exp (-(u * d)) else 0 := by
  split_ifs with h
  · have : ∀ s, u * Real.exp (-(u * s)) * (if 0 ≤ d ∧ d ≤ s then (1:ℝ) else 0) =
        (Ici d).indicator (fun s => u * Real.exp (-(u * s))) s := by
      intro s; by_cases hs : d ≤ s <;> simp [indicator, hs, h]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ici]
    have e : ∫ s in Ioi (0:ℝ) ∩ Ici d, u * Real.exp (-(u * s)) = ∫ s in Ioi d, u * Real.exp (-(u * s)) := by
      rw [← integral_Ici_eq_integral_Ioi (x := d)]
      refine setIntegral_congr_set ?_
      rcases h.eq_or_lt with h0 | h0
      · rw [← h0]
        have : Set.Ioi (0:ℝ) ∩ Set.Ici 0 = Set.Ioi 0 := Set.inter_eq_left.2 Set.Ioi_subset_Ici_self
        rw [this]; exact Ioi_ae_eq_Ici
      · have : Set.Ioi (0:ℝ) ∩ Set.Ici d = Set.Ici d :=
          Set.inter_eq_right.2 (fun x (hx : x ∈ Set.Ici d) => h0.trans_le (Set.mem_Ici.1 hx))
        rw [this]
    rw [e, integral_const_mul]
    have := integral_exp_mul_Ioi (neg_lt_zero.2 hu) d
    simp only [neg_mul] at this
    rw [this]; field_simp
  · have : ∀ s, u * Real.exp (-(u * s)) * (if 0 ≤ d ∧ d ≤ s then (1:ℝ) else 0) = 0 := by
      intro s; simp [h]
    simp [this]

theorem exp_int {u : ℝ} (hu : 0 < u) : IntegrableOn (fun s => u * Real.exp (-(u * s))) (Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hu) 0).const_mul u
  simp only [neg_mul] at this; exact this

theorem layer_int {u : ℝ} (hu : 0 < u) (d : ℝ) :
    IntegrableOn (fun s => u * Real.exp (-(u * s)) * (if 0 ≤ d ∧ d ≤ s then 1 else 0)) (Ioi 0) := by
  refine Integrable.mul_bdd (c := 1) (exp_int hu) ?_ (ae_of_all _ fun s => ?_)
  · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
    by_cases h : 0 ≤ d
    · simp only [h, true_and]; exact measurableSet_Ici
    · simp [h]
  · split_ifs <;> simp

theorem Wlayer_int (p : Fin n → ℝ) {u : ℝ} (hu : 0 < u) (α e y : ℝ) :
    IntegrableOn (fun s => u * Real.exp (-(u * s)) * W p α e y (y + s)) (Ioi 0) := by
  have : (fun s => u * Real.exp (-(u * s)) * W p α e y (y + s)) = fun s => ∑ ω, wt p ω *
      (u * Real.exp (-(u * s)) * (if 0 ≤ α * cnt ω + e - y ∧ α * cnt ω + e - y ≤ s then 1 else 0)) := by
    funext s
    rw [W, Ex, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [sub_nonneg, sub_le_iff_le_add']; ring
  rw [this]
  exact integrable_finset_sum _ fun ω _ => (layer_int hu _).const_mul _

/-- tail probability as an exponential average of tilted window probabilities -/
theorem U_layer {p : Fin n → ℝ} (hp : IsP p) (α e y : ℝ) {u : ℝ} (hu : 0 < u) :
    U p α e y = Real.exp (ka p α e u - u * y) *
      ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * W (tilt p (α * u)) α e y (y + s) := by
  have e1 : ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * W (tilt p (α * u)) α e y (y + s) =
      Ex (tilt p (α * u)) fun k => if 0 ≤ α * k + e - y then Real.exp (-(u * (α * k + e - y))) else 0 := by
    have : ∀ s, u * Real.exp (-(u * s)) * W (tilt p (α * u)) α e y (y + s) = ∑ ω, wt (tilt p (α * u)) ω *
        (u * Real.exp (-(u * s)) * (if 0 ≤ α * cnt ω + e - y ∧ α * cnt ω + e - y ≤ s then 1 else 0)) := by
      intro s
      rw [W, Ex, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [sub_nonneg, sub_le_iff_le_add']; ring
    simp_rw [this]
    rw [integral_finset_sum _ fun ω _ => (layer_int hu _).const_mul _]
    simp_rw [integral_const_mul, exp_layer hu]
    rfl
  rw [e1, U, tilt_ex hp α e u, sub_eq_add_neg, Real.exp_add, mul_assoc]
  congr 1
  rw [← Ex_mul]
  congr 1; funext k
  simp only [sub_nonneg]
  split_ifs
  · rw [mul_one, ← Real.exp_add]; congr 1; ring
  · simp

/-- lower bound for the mass of a window -/
theorem W_ge {p : Fin n → ℝ} (hp : IsP p) (α e y z : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (ka p α e u - u * z) * W (tilt p (α * u)) α e y z ≤ W p α e y z := by
  rw [W, W, tilt_ex hp α e u, sub_eq_add_neg, Real.exp_add, mul_assoc, ← Ex_mul]
  refine mul_le_mul_of_nonneg_left (Ex_mono (tilt_isP hp _) fun k => ?_) (Real.exp_pos _).le
  split_ifs with h
  · simp only [mul_one]; rw [Real.exp_le_exp]; nlinarith [h.2]
  · simp

theorem int_exp_one {u : ℝ} (hu : 0 < u) : ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) = 1 := by
  have := exp_layer hu 0
  simp only [le_refl, true_and, mul_zero, neg_zero, Real.exp_zero, if_true] at this
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp [(mem_Ioi.1 hs).le]

theorem us_le {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    u * Real.exp (-(u * s)) * s ≤ 2 / u * (u / 2 * Real.exp (-(u / 2 * s))) := by
  have h1 : u * s * Real.exp (-(u / 2 * s)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ u / 2 * s)
    nlinarith [sq_nonneg (u / 2 * s - 1)]
  have h2 : Real.exp (-(u * s)) = Real.exp (-(u / 2 * s)) * Real.exp (-(u / 2 * s)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(u / 2 * s))).le
  rw [h2]
  calc _ = u * s * Real.exp (-(u / 2 * s)) * Real.exp (-(u / 2 * s)) := by ring
    _ ≤ _ := h3
    _ = _ := by field_simp

/-- if `W ≤ A s + B` then its exponential average is `≤ 2 A / u + B` -/
theorem avg_le {u A B : ℝ} (hu : 0 < u) (hA : 0 ≤ A) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun s => u * Real.exp (-(u * s)) * f s) (Ioi 0))
    (h : ∀ s, 0 ≤ s → f s ≤ A * s + B) :
    ∫ s in Ioi (0:ℝ), u * Real.exp (-(u * s)) * f s ≤ A * (2 / u) + B := by
  have hu2 : 0 < u / 2 := by positivity
  have i1 : IntegrableOn (fun s => A * (2 / u) * (u / 2 * Real.exp (-(u / 2 * s))) +
      B * (u * Real.exp (-(u * s)))) (Ioi 0) :=
    ((exp_int hu2).const_mul _).add ((exp_int hu).const_mul _)
  have := setIntegral_mono_on hf i1 measurableSet_Ioi fun s hs => by
    have hs0 := (mem_Ioi.1 hs).le
    have h1 := mul_le_mul_of_nonneg_left (h s hs0) (by positivity : 0 ≤ u * Real.exp (-(u * s)))
    have h2 := mul_le_mul_of_nonneg_left (us_le hu hs0) hA
    refine h1.trans ?_
    linarith
  refine this.trans ?_
  rw [integral_add ((exp_int hu2).const_mul _) ((exp_int hu).const_mul _), integral_const_mul (A * (2 / u)),
    integral_const_mul B, int_exp_one hu, int_exp_one hu2]
  simp

end CF
