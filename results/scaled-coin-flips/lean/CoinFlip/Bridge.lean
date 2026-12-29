import Mathlib
open Filter Topology Set Complex

namespace CF

/-- logistic function -/
noncomputable def lo (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- density of the bridge distribution -/
noncomputable def fb (a b : ℝ) : ℝ :=
  Real.sin (Real.pi * a) * Real.exp (-(a * b)) /
    (Real.pi * ((1 + Real.exp (-(a * b)) * Real.cos (Real.pi * a)) ^ 2 +
      (Real.exp (-(a * b)) * Real.sin (Real.pi * a)) ^ 2))

variable {a : ℝ}

theorem sin_pos' (h0 : 0 < a) (h1 : a < 1) : 0 < Real.sin (Real.pi * a) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])

theorem dq_pos (h0 : 0 < a) (h1 : a < 1) (b : ℝ) :
    0 < (1 + Real.exp (-(a * b)) * Real.cos (Real.pi * a)) ^ 2 +
      (Real.exp (-(a * b)) * Real.sin (Real.pi * a)) ^ 2 := by
  have := mul_pos (Real.exp_pos (-(a * b))) (sin_pos' h0 h1)
  positivity

theorem fb_nonneg (h0 : 0 < a) (h1 : a < 1) (b : ℝ) : 0 ≤ fb a b :=
  div_nonneg (mul_nonneg (sin_pos' h0 h1).le (Real.exp_pos _).le)
    (mul_nonneg Real.pi_pos.le (dq_pos h0 h1 b).le)

theorem fb_cont (h0 : 0 < a) (h1 : a < 1) : Continuous (fb a) := by
  unfold fb
  refine Continuous.div (by fun_prop) (by fun_prop) fun b => ?_
  exact (mul_pos Real.pi_pos (dq_pos h0 h1 b)).ne'

theorem fb_le (h0 : 0 < a) (h1 : a < 1) (b : ℝ) :
    fb a b ≤ 1 / (Real.pi * Real.sin (Real.pi * a)) * Real.exp (-(a * |b|)) := by
  have hs := sin_pos' h0 h1
  have hX := Real.exp_pos (-(a * b))
  have hq := dq_pos h0 h1 b
  have hcs := Real.sin_sq_add_cos_sq (Real.pi * a)
  unfold fb
  set s := Real.sin (Real.pi * a)
  set c := Real.cos (Real.pi * a)
  rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos Real.pi_pos hq) (mul_pos Real.pi_pos hs)]
  have key : s ^ 2 * Real.exp (-(a * b)) ≤ Real.exp (-(a * |b|)) *
      ((1 + Real.exp (-(a * b)) * c) ^ 2 + (Real.exp (-(a * b)) * s) ^ 2) := by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
      set X := Real.exp (-(a * b))
      have : s ^ 2 ≤ (1 + X * c) ^ 2 + (X * s) ^ 2 := by nlinarith [sq_nonneg (X + c)]
      nlinarith
    · rw [abs_of_nonpos hb]
      have hY := Real.exp_pos (-(a * -b))
      have hXY : Real.exp (-(a * b)) * Real.exp (-(a * -b)) = 1 := by
        rw [← Real.exp_add]; simp
      set X := Real.exp (-(a * b))
      set Y := Real.exp (-(a * -b))
      have : Y * (X * s) ^ 2 = s ^ 2 * X := by
        calc _ = (X * Y) * (s ^ 2 * X) := by ring
          _ = _ := by rw [hXY, one_mul]
      nlinarith [mul_nonneg hY.le (sq_nonneg (1 + X * c))]
  nlinarith [mul_le_mul_of_nonneg_left key Real.pi_pos.le]

theorem exp_abs_int (h0 : 0 < a) : MeasureTheory.Integrable fun b : ℝ => Real.exp (-(a * |b|)) := by
  rw [← MeasureTheory.integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine MeasureTheory.IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic h0 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.1 hx)]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 h0) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.1 hx)]; ring_nf

theorem fb_int (h0 : 0 < a) (h1 : a < 1) : MeasureTheory.Integrable (fb a) := by
  refine ((exp_abs_int h0).const_mul (1 / (Real.pi * Real.sin (Real.pi * a)))).mono'
    (fb_cont h0 h1).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun b => ?_)
  rw [Real.norm_of_nonneg (fb_nonneg h0 h1 b)]
  exact fb_le h0 h1 b

noncomputable def hh (a : ℝ) (z : ℂ) : ℂ := 1 / (1 + cexp (-(a * z)))
noncomputable def EE (v : ℝ) (z : ℂ) : ℂ := 1 - cexp (v - z)

theorem hh_den (h0 : 0 < a) (h1 : a < 1) {z : ℂ} (hz : |z.im| * a < Real.pi) :
    1 + cexp (-(a * z)) ≠ 0 := by
  intro h
  have h2 : cexp (-(a * z)) = -1 := by linear_combination h
  have him := congrArg Complex.im h2
  have hre := congrArg Complex.re h2
  rw [Complex.exp_im] at him
  rw [Complex.exp_re] at hre
  have e : (-(a * z)).im = -(a * z.im) := by simp
  rw [e] at him hre
  have hb : |a * z.im| < Real.pi := by rw [abs_mul, abs_of_pos h0, mul_comm]; exact hz
  rw [abs_lt] at hb
  simp only [Complex.neg_im, Complex.one_im, neg_zero, mul_eq_zero, Real.exp_ne_zero, false_or] at him
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 him
  rw [this, Real.cos_zero] at hre
  simp at hre; linarith [Real.exp_pos (-(a * z.re))]

theorem EE_ne {v : ℝ} {z : ℂ} (hz : |z.im| ≤ Real.pi) (h : z ≠ v) : EE v z ≠ 0 := by
  intro h2
  have h3 : cexp (v - z) = 1 := by unfold EE at h2; linear_combination -h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_pos
  have : n = 0 := by
    by_contra hn0
    have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have : |z.im| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [← abs_neg, him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith
  rw [this] at hn
  apply h
  simp at hn
  linear_combination -hn

noncomputable def gg (a v : ℝ) (z : ℂ) : ℂ := dslope (hh a) v z / dslope (EE v) v z

theorem gg_eq {v : ℝ} {z : ℂ} (h : z ≠ v) : gg a v z = (hh a z - hh a v) / EE v z := by
  have h' : z - v ≠ 0 := sub_ne_zero.2 h
  have e0 : EE v v = 0 := by simp [EE]
  rw [gg, dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field, e0, sub_zero,
    div_div_div_cancel_right₀ h']

theorem gg_diff (h0 : 0 < a) (h1 : a < 1) (v : ℝ) :
    DifferentiableOn ℂ (gg a v) {z | |z.im| ≤ Real.pi} := by
  have op : IsOpen {z : ℂ | |z.im| * a < Real.pi} :=
    isOpen_lt (by fun_prop) continuous_const
  have hsub : {z : ℂ | |z.im| ≤ Real.pi} ⊆ {z | |z.im| * a < Real.pi} := by
    intro z hz
    simp only [mem_ofPred_eq] at hz ⊢
    nlinarith [Real.pi_pos, abs_nonneg z.im]
  have hv : (v : ℂ) ∈ {z : ℂ | |z.im| * a < Real.pi} := by simp [Real.pi_pos]
  refine DifferentiableOn.div ?_ ?_ ?_
  · refine DifferentiableOn.mono ?_ hsub
    rw [Complex.differentiableOn_dslope (op.mem_nhds hv)]
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.div (by fun_prop) (by fun_prop) (hh_den h0 h1 hz)
  · refine DifferentiableOn.mono ?_ (subset_univ _)
    rw [Complex.differentiableOn_dslope univ_mem]
    intro z _
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold EE; fun_prop
  · intro z hz
    by_cases h : z = v
    · rw [h, dslope_same]
      have : HasDerivAt (EE v) (-(cexp (v - v) * (-1))) (v : ℂ) :=
        (((hasDerivAt_id (v : ℂ)).const_sub (v : ℂ)).cexp).const_sub 1
      rw [this.deriv]; simp
    · rw [dslope_of_ne _ h, slope_def_field]
      have e0 : EE v v = 0 := by simp [EE]
      rw [e0, sub_zero]
      exact div_ne_zero (EE_ne hz h) (sub_ne_zero.2 h)

theorem norm_exp_line (t x y : ℝ) : ‖cexp (-(t * (x + y * I)))‖ = Real.exp (-(t * x)) := by
  rw [Complex.norm_exp]; simp

theorem hh_top (h0 : 0 < a) (y : ℝ) : Tendsto (fun x : ℝ => hh a (x + y * I)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => cexp (-(a * (x + y * I)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_exp_line]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h0))
  have := (h.const_add 1).inv₀ (by simp)
  simpa [hh] using this

theorem hh_bot (h0 : 0 < a) (y : ℝ) : Tendsto (fun x : ℝ => hh a (x + y * I)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun x : ℝ => Real.exp (-(a * x)) - 1) atBot atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot h0)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_inv_atTop_zero.comp h)
  filter_upwards [h.eventually_gt_atTop 0] with x hx
  rw [hh, norm_div, norm_one, one_div]
  refine inv_anti₀ hx ?_
  have := norm_sub_le (1 + cexp (-(a * (x + y * I)))) 1
  rw [add_sub_cancel_left, norm_exp_line, norm_one] at this
  linarith


theorem EE_top (v y : ℝ) : Tendsto (fun x : ℝ => 1 / EE v (x + y * I)) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => cexp (v - (x + y * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : ∀ x : ℝ, ‖cexp (v - (x + y * I))‖ = Real.exp (v - x) := by
      intro x; rw [Complex.norm_exp]; simp
    simp_rw [this]
    exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ v tendsto_neg_atTop_atBot)
  have := (h.const_sub 1).inv₀ (by simp)
  simpa [EE] using this

theorem EE_bot (v y : ℝ) : Tendsto (fun x : ℝ => 1 / EE v (x + y * I)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun x : ℝ => Real.exp (v - x) - 1) atBot atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_left _ v tendsto_neg_atBot_atTop))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_inv_atTop_zero.comp h)
  filter_upwards [h.eventually_gt_atTop 0] with x hx
  rw [norm_div, norm_one, one_div]
  refine inv_anti₀ hx ?_
  have := norm_sub_le (EE v (x + y * I) - 1) (-1)
  have e : ‖EE v (x + y * I) - 1‖ = Real.exp (v - x) := by
    rw [EE, sub_sub_cancel_left, norm_neg, Complex.norm_exp]; simp
  have := norm_sub_norm_le (EE v (x + y * I) - 1) (-1)
  simp only [norm_neg, norm_one, e, sub_neg_eq_add, sub_add_cancel] at this
  exact this

/-- bounds for the dominated convergence on the vertical sides -/
theorem hh_bd (h0 : 0 < a) : ∃ R, ∀ x : ℝ, R ≤ |x| → ∀ y : ℝ, ‖hh a (x + y * I)‖ ≤ 2 := by
  refine ⟨2 / a, fun x hx y => ?_⟩
  rw [hh, norm_div, norm_one, div_le_iff₀']
  · have h2 : 2 ≤ a * |x| := by rwa [div_le_iff₀' h0] at hx
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at h2
      have h3 : Real.exp (-(a * x)) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ two_pos ?_
        linarith [Real.add_one_le_exp (a * x)]
      have := norm_sub_norm_le (1 : ℂ) (-cexp (-(a * (x + y * I))))
      rw [sub_neg_eq_add, norm_neg, norm_exp_line, norm_one] at this
      linarith
    · rw [abs_of_nonpos h] at h2
      have h3 : 3 ≤ Real.exp (-(a * x)) := by linarith [Real.add_one_le_exp (-(a * x))]
      have := norm_sub_norm_le (cexp (-(a * (x + y * I)))) (-1)
      rw [sub_neg_eq_add, norm_neg, norm_exp_line, norm_one, add_comm (cexp _)] at this
      linarith
  · rw [norm_pos_iff]
    have h2 : 2 ≤ a * |x| := by rwa [div_le_iff₀' h0] at hx
    intro h
    have h3 : cexp (-(a * (x + y * I))) = -1 := by linear_combination h
    have h4 := norm_exp_line a x y
    rw [h3] at h4
    rw [norm_neg, norm_one] at h4
    have h5 := (Real.exp_eq_one_iff _).1 h4.symm
    have : a * |x| = |a * x| := by rw [abs_mul, abs_of_pos h0]
    rw [this, neg_eq_zero.1 h5, abs_zero] at h2; linarith

theorem EE_bd (v : ℝ) : ∃ R, ∀ x : ℝ, R ≤ |x| → ∀ y : ℝ, ‖1 / EE v (x + y * I)‖ ≤ 2 := by
  refine ⟨|v| + 1, fun x hx y => ?_⟩
  have hn : ‖cexp (v - (x + y * I))‖ = Real.exp (v - x) := by rw [Complex.norm_exp]; simp
  have key : 1 / 2 ≤ ‖EE v (x + y * I)‖ := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      have h3 : Real.exp (v - x) ≤ 1 / 2 := by
        have : Real.exp (v - x) = (Real.exp (x - v))⁻¹ := by rw [← Real.exp_neg]; ring_nf
        rw [this, one_div]
        refine inv_anti₀ two_pos ?_
        linarith [Real.add_one_le_exp (x - v), le_abs_self v]
      have := norm_sub_norm_le (1 : ℂ) (cexp (v - (x + y * I)))
      rw [hn, norm_one] at this
      unfold EE; linarith
    · rw [abs_of_nonpos h] at hx
      have h3 : 2 ≤ Real.exp (v - x) := by
        linarith [Real.add_one_le_exp (v - x), neg_abs_le v]
      have := norm_sub_norm_le (cexp (v - (x + y * I))) 1
      rw [hn, norm_one, norm_sub_rev] at this
      unfold EE; linarith
  rw [norm_div, norm_one, div_le_iff₀' (by linarith)]
  linarith

theorem vert (h0 : 0 < a) (h1 : a < 1) (v : ℝ) (l : Filter ℝ) [l.IsCountablyGenerated]
    (hl : ∀ R : ℝ, ∀ᶠ x in l, R ≤ |x|)
    (A B : ℂ) (hA : ∀ y : ℝ, Tendsto (fun x : ℝ => hh a (x + y * I)) l (𝓝 A))
    (hB : ∀ y : ℝ, Tendsto (fun x : ℝ => 1 / EE v (x + y * I)) l (𝓝 B))
    :
    Tendsto (fun x : ℝ => ∫ y in (-Real.pi)..Real.pi, gg a v (x + y * I)) l
      (𝓝 (2 * Real.pi * ((A - hh a v) * B))) := by
  obtain ⟨R1, hR1⟩ := hh_bd h0
  obtain ⟨R2, hR2⟩ := EE_bd v
  have hne : ∀ x : ℝ, |v| + 1 ≤ |x| → ∀ y : ℝ, (x + y * I : ℂ) ≠ v := by
    intro x hx y h
    have := congrArg Complex.re h
    simp at this
    rw [this] at hx; linarith
  have : (2 * Real.pi * ((A - hh a v) * B) : ℂ) =
      ∫ y in (-Real.pi)..Real.pi, (A - hh a v) * B := by
    rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  rw [this]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => (2 + ‖hh a v‖) * 2) ?_ ?_ (by simp) ?_
  · filter_upwards with x
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine (gg_diff h0 h1 v).continuousOn.comp (by fun_prop) fun y hy => ?_
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hy
    simpa using abs_le.2 ⟨hy.1.le, hy.2⟩
  · filter_upwards [hl R1, hl R2, hl (|v| + 1)] with x h1 h2 h3
    refine MeasureTheory.ae_of_all _ fun y _ => ?_
    rw [gg_eq (hne x h3 y), div_eq_mul_one_div, norm_mul]
    refine mul_le_mul ?_ (hR2 x h2 y) (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [hR1 x h1 y])
  · refine MeasureTheory.ae_of_all _ fun y _ => ?_
    refine (((hA y).sub_const _).mul (hB y)).congr' ?_
    filter_upwards [hl (|v| + 1)] with x h3
    rw [gg_eq (hne x h3 y), div_eq_mul_one_div (hh a _ - _)]

theorem edge (h0 : 0 < a) (h1 : a < 1) (v x : ℝ) :
    gg a v (x + (-Real.pi : ℝ) * I) - gg a v (x + (Real.pi : ℝ) * I) =
      -(2 * Real.pi * I) * ((fb a x * lo (x - v) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have ne1 : (x + (-Real.pi : ℝ) * I : ℂ) ≠ v := by
    intro h; have := congrArg Complex.im h; simp at this
  have ne2 : (x + (Real.pi : ℝ) * I : ℂ) ≠ v := by
    intro h; have := congrArg Complex.im h; simp at this
  have E1 : EE v (x + (-Real.pi : ℝ) * I) = ((1 + Real.exp (-(x - v)) : ℝ) : ℂ) := by
    have : (v - (x + (-Real.pi : ℝ) * I) : ℂ) = ((-(x - v) : ℝ) : ℂ) + Real.pi * I := by
      push_cast; ring
    rw [EE, this, Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
  have E2 : EE v (x + (Real.pi : ℝ) * I) = ((1 + Real.exp (-(x - v)) : ℝ) : ℂ) := by
    have : (v - (x + (Real.pi : ℝ) * I) : ℂ) = ((-(x - v) : ℝ) : ℂ) - Real.pi * I := by
      push_cast; ring
    rw [EE, this, Complex.exp_sub, Complex.exp_pi_mul_I]; push_cast; ring
  have hq := dq_pos h0 h1 x
  have H : ∀ e : ℝ, cexp (-(a * (x + (e * Real.pi : ℝ) * I))) =
      ((Real.exp (-(a * x)) : ℝ) : ℂ) *
        (Real.cos (Real.pi * a * e) - Real.sin (Real.pi * a * e) * I) := by
    intro e
    have : (-(a * (x + (e * Real.pi : ℝ) * I)) : ℂ) =
        ((-(a * x) : ℝ) : ℂ) + ((-(Real.pi * a * e) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have H1 := H (-1)
  have H2 := H 1
  simp only [mul_neg, mul_one, neg_mul, one_mul, Real.cos_neg, Real.sin_neg] at H1 H2
  rw [gg_eq ne1, gg_eq ne2, E1, E2, ← sub_div, sub_sub_sub_cancel_right, hh, hh, H1, H2]
  have hL : (0 : ℝ) < 1 + Real.exp (-(x - v)) := by positivity
  have hLo : ((1 + Real.exp (-(x - v)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold fb lo
  set X := Real.exp (-(a * x))
  set s := Real.sin (Real.pi * a)
  set c := Real.cos (Real.pi * a)
  set L := 1 + Real.exp (-(x - v))
  have fac : ((1 + X * c) ^ 2 + (X * s) ^ 2 : ℂ) =
      (1 + X * (c + s * I)) * (1 + X * (c - s * I)) := by
    linear_combination ((X * s) ^ 2 : ℂ) * I_sq
  have hq' : ((1 + X * c) ^ 2 + (X * s) ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have n1 := left_ne_zero_of_mul (fac ▸ hq')
  have n2 := right_ne_zero_of_mul (fac ▸ hq')
  have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast
  rw [fac]
  have n1' : (1 + X * (c - -(s : ℂ) * I) : ℂ) ≠ 0 := by simpa [sub_neg_eq_add] using n1
  simp only [neg_mul, sub_neg_eq_add]
  rw [div_sub_div _ _ n1 n2]
  field_simp
  ring

theorem bridge' (h0 : 0 < a) (h1 : a < 1) (v : ℝ) :
    ∫ b, fb a b * lo (b - v) = 1 - lo (a * v) := by
  have hpi := Real.pi_pos
  have lo_b : ∀ x, 0 ≤ lo x ∧ lo x ≤ 1 := by
    intro x
    have := Real.exp_pos (-x)
    exact ⟨by unfold lo; positivity, by unfold lo; rw [div_le_one (by positivity)]; linarith⟩
  have loc : Continuous fun b => lo (b - v) := by
    unfold lo
    refine Continuous.div (by fun_prop) (by fun_prop) fun b => ?_
    positivity
  have hint : MeasureTheory.Integrable fun b => fb a b * lo (b - v) := by
    refine (fb_int h0 h1).mono' ((fb_cont h0 h1).mul loc).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun b => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (fb_nonneg h0 h1 b) (lo_b _).1)]
    exact mul_le_of_le_one_right (fb_nonneg h0 h1 b) (lo_b _).2
  have hEc : ∀ x : ℝ, Continuous fun y : ℝ => EE v (x + y * I) := by
    intro x; unfold EE; fun_prop
  have T1 := vert h0 h1 v atTop (fun R => (eventually_ge_atTop R).mono fun x hx => hx.trans (le_abs_self x))
    1 1 (hh_top h0) (EE_top v)
  have T2 := vert h0 h1 v atBot (fun R => (eventually_le_atBot (-R)).mono fun x hx => by
    linarith [neg_abs_le x]) 0 0 (hh_bot h0) (EE_bot v)
  have T2' := T2.comp tendsto_neg_atTop_atBot
  have T3 : Tendsto (fun R : ℝ => ∫ b in (-R)..R, fb a b * lo (b - v)) atTop
      (𝓝 (∫ b, fb a b * lo (b - v))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have T3' := (Complex.continuous_ofReal.tendsto _).comp T3
  have hcont : ∀ y : ℝ, |y| ≤ Real.pi → Continuous fun x : ℝ => gg a v (x + y * I) := by
    intro y hy
    refine (gg_diff h0 h1 v).continuousOn.comp_continuous (by fun_prop) fun x => ?_
    simpa using hy
  have key : ∀ᶠ R : ℝ in atTop,
      -(2 * Real.pi * I) * ((∫ b in (-R)..R, fb a b * lo (b - v) : ℝ) : ℂ)
      + I * (∫ y in (-Real.pi)..Real.pi, gg a v (R + y * I))
      - I * (∫ y in (-Real.pi)..Real.pi, gg a v ((-R : ℝ) + y * I)) = 0 := by
    filter_upwards [eventually_ge_atTop 0] with R hR
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (gg a v)
      (-R + (-Real.pi : ℝ) * I) (R + (Real.pi : ℝ) * I) ?_
    · simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, neg_im, neg_zero, mul_im, zero_add, smul_eq_mul] at H
      rw [← intervalIntegral.integral_sub] at H
      · simp_rw [edge h0 h1 v] at H
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at H
        exact H
      · exact (hcont _ (by rw [abs_neg, abs_of_pos hpi])).intervalIntegrable _ _
      · exact (hcont _ (by rw [abs_of_pos hpi])).intervalIntegrable _ _
    · refine (gg_diff h0 h1 v).mono ?_
      intro z hz
      have := hz.2
      simp only [mem_preimage, add_im, neg_im, ofReal_im, neg_zero, mul_im, ofReal_re, I_im, mul_one,
        I_re, mul_zero, add_zero, zero_add] at this
      rw [uIcc_of_le (by linarith)] at this
      exact abs_le.2 this
  have lim := ((T3'.const_mul (-(2 * Real.pi * I))).add (T1.const_mul I)).sub (T2'.const_mul I)
  have := tendsto_nhds_unique (lim.congr' (key.mono fun R hR => by simpa using hR)) tendsto_const_nhds
  have hv : hh a v = ((lo (a * v) : ℝ) : ℂ) := by unfold hh lo; push_cast; rfl
  rw [hv] at this
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [hpi.ne']
  have h3 : (2 * Real.pi * I : ℂ) * ((∫ b, fb a b * lo (b - v) : ℝ) : ℂ) =
      (2 * Real.pi * I : ℂ) * ((1 - lo (a * v) : ℝ) : ℂ) := by
    push_cast at this ⊢
    linear_combination -this
  exact_mod_cast mul_left_cancel₀ h2 h3

end CF
