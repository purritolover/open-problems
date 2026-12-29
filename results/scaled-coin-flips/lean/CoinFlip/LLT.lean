import CoinFlip.Basic
open Finset MeasureTheory Complex

namespace CF

theorem exp_taylor3 (x : ℝ) : ‖cexp (x * I) - (1 + x * I - x ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  have hx0 := abs_nonneg x
  rcases le_total |x| 1 with h | h
  · have e : cexp (x * I) - (1 + x * I - x ^ 2 / 2) =
        ((Real.cos x - (1 - x ^ 2 / 2) : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * I := by
      rw [Complex.exp_mul_I]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := Real.cos_bound h
    have h2 := Real.sin_bound h
    have h3 : |Real.sin x - x| ≤ |x| ^ 5 / 100 + |x| ^ 3 / 6 := by
      have : Real.sin x - x = (Real.sin x - (x - x ^ 3 / 6)) + (-(x ^ 3 / 6)) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add h2 ?_)
      rw [abs_neg, abs_div, abs_pow]; norm_num
    have h4 : |x| ^ 4 ≤ |x| ^ 3 := pow_le_pow_of_le_one hx0 h (by norm_num)
    have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one hx0 h (by norm_num)
    have h6 : 0 ≤ |x| ^ 3 := by positivity
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I]
    have : ‖(1 + x * I - x ^ 2 / 2 : ℂ)‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans ?_) ?_
      · simp
      · simp
    have h2 : |x| ≤ |x| ^ 3 := le_self_pow₀ h (by norm_num)
    have h3 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h (by norm_num)
    linarith

/-- centred characteristic function of one coin -/
noncomputable def ps (p t : ℝ) : ℂ :=
  (1 - p) * cexp ((-(p * t) : ℝ) * I) + p * cexp (((1 - p) * t : ℝ) * I)

theorem ps_near {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖ps p t - Real.exp (-(p * (1 - p)) * t ^ 2 / 2)‖ ≤ 5 * (p * (1 - p)) * |t| ^ 3 := by
  have hp1 : 0 ≤ 1 - p := by linarith [h.2]
  set v := p * (1 - p) with hv
  have hv0 : 0 ≤ v := mul_nonneg h.1 hp1
  have hv4 : v ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have t0 := abs_nonneg t
  have e : ps p t - Real.exp (-v * t ^ 2 / 2) =
      (1 - p) * (cexp ((-(p * t) : ℝ) * I) - (1 + (-(p * t) : ℝ) * I - ((-(p * t) : ℝ) : ℂ) ^ 2 / 2))
      + p * (cexp (((1 - p) * t : ℝ) * I) - (1 + ((1 - p) * t : ℝ) * I - (((1 - p) * t : ℝ) : ℂ) ^ 2 / 2))
      - ((Real.exp (-v * t ^ 2 / 2) - (1 - v * t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [ps, hv]; push_cast; ring
  rw [e]
  have b3 : |Real.exp (-v * t ^ 2 / 2) - (1 - v * t ^ 2 / 2)| ≤ v * |t| ^ 3 := by
    set y := v * t ^ 2 / 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have e1 : -v * t ^ 2 / 2 = -y := by rw [hy]; ring
    rw [e1, abs_of_nonneg (by linarith [Real.add_one_le_exp (-y)])]
    have h1 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      have := Real.quadratic_le_exp_of_nonneg hy0
      have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.exp_pos (-y)
      have h4 : Real.exp (-y) * (1 + y + y ^ 2 / 2) ≤ 1 := by
        exact (mul_le_mul_of_nonneg_left this h3.le).trans_eq h2
      have h5 : 0 < 1 + y + y ^ 2 / 2 := by positivity
      have h6 : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [sq_nonneg (y ^ 2)]
      exact le_of_mul_le_mul_right (h4.trans h6) h5
    have h2 : y ^ 2 / 2 ≤ v * |t| ^ 3 := by
      have : y ^ 2 / 2 = v * |t| ^ 3 * (v * |t| / 8) := by
        rw [hy, ← sq_abs t]; ring
      rw [this]
      refine mul_le_of_le_one_right (by positivity) ?_
      have := mul_le_mul hv4 ht t0 (by norm_num)
      linarith [Real.pi_lt_four]
    linarith
  have b1 := exp_taylor3 (-(p * t))
  have b2 := exp_taylor3 ((1 - p) * t)
  have a1 : |-(p * t)| = p * |t| := by rw [abs_neg, abs_mul, abs_of_nonneg h.1]
  have a2 : |(1 - p) * t| = (1 - p) * |t| := by rw [abs_mul, abs_of_nonneg hp1]
  rw [a1] at b1
  rw [a2] at b2
  have n1 : ‖(1 - p : ℂ)‖ = 1 - p := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hp1]
  have n2 : ‖(p : ℂ)‖ = p := by rw [Complex.norm_real, Real.norm_of_nonneg h.1]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul, norm_mul, n1, n2, Complex.norm_real, Real.norm_eq_abs]
  have c1 := mul_le_mul_of_nonneg_left b1 hp1
  have c2 := mul_le_mul_of_nonneg_left b2 h.1
  have T : 0 ≤ |t| ^ 3 := by positivity
  have c3 : (1 - p) * (4 * (p * |t|) ^ 3) + p * (4 * ((1 - p) * |t|) ^ 3) ≤ 4 * v * |t| ^ 3 := by
    have : (1 - p) * (4 * (p * |t|) ^ 3) + p * (4 * ((1 - p) * |t|) ^ 3) =
        4 * v * |t| ^ 3 * (p ^ 2 + (1 - p) ^ 2) := by rw [hv]; ring
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    nlinarith [mul_nonneg h.1 hp1]
  linarith

theorem ps_norm {p : ℝ} (h : 0 ≤ p ∧ p ≤ 1) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖ps p t‖ ≤ Real.exp (-(p * (1 - p)) * (2 * t ^ 2 / Real.pi ^ 2)) := by
  have hv0 : 0 ≤ p * (1 - p) := mul_nonneg h.1 (by linarith [h.2])
  have e : ps p t = cexp ((-(p * t) : ℝ) * I) * ((1 - p + p * Real.cos t : ℝ) + (p * Real.sin t : ℝ) * I) := by
    have : (((1 - p) * t : ℝ) * I : ℂ) = (-(p * t) : ℝ) * I + t * I := by push_cast; ring
    rw [ps, this, Complex.exp_add, Complex.exp_mul_I (t : ℂ)]; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [Complex.sq_norm, Complex.normSq_add_mul_I, ← Real.exp_nat_mul]
  have hc := Real.cos_le_one_sub_mul_cos_sq ht
  have h1 : (1 - p + p * Real.cos t) ^ 2 + (p * Real.sin t) ^ 2 =
      1 - 2 * (p * (1 - p)) * (1 - Real.cos t) := by
    have := Real.sin_sq_add_cos_sq t
    linear_combination p ^ 2 * this
  rw [h1]
  have h2 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (-(p * (1 - p)) * (2 * t ^ 2 / Real.pi ^ 2)))
  refine le_trans ?_ h2
  have h3 : 2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hv0
  have h5 : 2 * t ^ 2 / Real.pi ^ 2 = 2 / Real.pi ^ 2 * t ^ 2 := by ring
  rw [h5]; push_cast; linarith

theorem prod_sub_prod {ι : Type} (s : Finset ι) (a b : ι → ℂ) (r d : ι → ℝ)
    (ha : ∀ i, ‖a i‖ ≤ r i) (hb : ∀ i, ‖b i‖ ≤ r i) (hd : ∀ i, ‖a i - b i‖ ≤ d i * r i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ (∑ i ∈ s, d i) * ∏ i ∈ s, r i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, sum_insert hi]
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    have hr : ∀ j, 0 ≤ r j := fun j => (norm_nonneg _).trans (ha j)
    have hP : ‖∏ j ∈ s, a j‖ ≤ ∏ j ∈ s, r j := by
      rw [norm_prod]; exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ha j
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hd i) hP (norm_nonneg _) ((norm_nonneg _).trans (hd i))
    have h2 := mul_le_mul (hb i) ih (norm_nonneg _) (hr i)
    linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem prod_near {p : ι → ℝ} (h : IsP p) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖∏ i, ps (p i) t - (Real.exp (-(va p) * t ^ 2 / 2) : ℝ)‖ ≤
      10 * va p * |t| ^ 3 * Real.exp (-(va p) * (2 * t ^ 2 / Real.pi ^ 2)) := by
  have hpi := Real.pi_pos
  have hv : ∀ i, 0 ≤ p i * (1 - p i) := fun i => mul_nonneg (h i).1 (by linarith [(h i).2])
  have hv4 : ∀ i, p i * (1 - p i) ≤ 1 / 4 := fun i => by nlinarith [sq_nonneg (p i - 1 / 2)]
  have e1 : ((Real.exp (-(va p) * t ^ 2 / 2) : ℝ) : ℂ) =
      ∏ i, ((Real.exp (-(p i * (1 - p i)) * t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    rw [va, ← sum_neg_distrib, sum_mul, sum_div]
  have e2 : Real.exp (-(va p) * (2 * t ^ 2 / Real.pi ^ 2)) =
      ∏ i, Real.exp (-(p i * (1 - p i)) * (2 * t ^ 2 / Real.pi ^ 2)) := by
    rw [← Real.exp_sum, va, ← sum_neg_distrib, sum_mul]
  have e3 : 10 * va p * |t| ^ 3 = ∑ i, 10 * (p i * (1 - p i)) * |t| ^ 3 := by
    rw [va, mul_sum, sum_mul]
  rw [e1, e2, e3]
  refine prod_sub_prod _ _ _ _ _ (fun i => ps_norm (h i) ht) (fun i => ?_) (fun i => ?_)
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have : 2 * t ^ 2 / Real.pi ^ 2 ≤ t ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg t, Real.pi_gt_three, mul_nonneg (sq_nonneg t) (sq_nonneg (Real.pi - 3)),
        mul_nonneg (sq_nonneg t) (sub_nonneg.2 Real.pi_gt_three.le)]
    have := mul_le_mul_of_nonneg_left this (hv i)
    linarith
  · refine (ps_near (h i) ht).trans ?_
    have h1 : 1 / 2 ≤ Real.exp (-(p i * (1 - p i)) * (2 * t ^ 2 / Real.pi ^ 2)) := by
      have h2 : 2 * t ^ 2 / Real.pi ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
        linarith
      have h3 := mul_le_mul (hv4 i) h2 (by positivity) (by norm_num)
      linarith [Real.add_one_le_exp (-(p i * (1 - p i)) * (2 * t ^ 2 / Real.pi ^ 2))]
    have h4 : 0 ≤ 10 * (p i * (1 - p i)) * |t| ^ 3 :=
      mul_nonneg (mul_nonneg (by norm_num) (hv i)) (by positivity)
    have := mul_le_mul_of_nonneg_left h1 h4
    linarith

theorem int_exp (n : ℤ) : ∫ t in (-Real.pi)..Real.pi, cexp ((n * t : ℝ) * I) =
    if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp [Complex.real_smul]; ring
  · have hc : (n * I : ℂ) ≠ 0 := by simp [h]
    have e : ∀ t : ℝ, cexp ((n * t : ℝ) * I) = cexp (n * I * t) := by
      intro t; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have : cexp (n * I * Real.pi) = cexp (n * I * (-Real.pi : ℝ)) := by
      have : (n * I * Real.pi : ℂ) = n * I * (-Real.pi : ℝ) + n * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [this, sub_self, zero_div]; simp

theorem fourier (p : ι → ℝ) (k : ℤ) :
    (2 * Real.pi * pm p k : ℂ) =
      ∫ t in (-Real.pi)..Real.pi, cexp (((me p - k) * t : ℝ) * I) * ∏ i, ps (p i) t := by
  have h1 : ∀ t : ℝ, cexp (((me p - k) * t : ℝ) * I) * ∏ i, ps (p i) t =
      ∑ ω, (wt p ω : ℂ) * cexp ((((cnt ω : ℤ) - k : ℤ) * t : ℝ) * I) := by
    intro t
    have e1 : ∏ i, ps (p i) t = cexp ((-(me p * t) : ℝ) * I) * ∏ i, (1 - (p i : ℂ) + p i * cexp (t * I)) := by
      have : cexp ((-(me p * t) : ℝ) * I) = ∏ i, cexp ((-(p i * t) : ℝ) * I) := by
        rw [← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, sum_neg_distrib, me, sum_mul]
      rw [this, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have : (((1 - p i) * t : ℝ) * I : ℂ) = (-(p i * t) : ℝ) * I + t * I := by push_cast; ring
      rw [ps, this, Complex.exp_add]; ring
    rw [e1, ← gen, mul_sum, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [← Complex.exp_nat_mul]
    have : cexp ((((cnt ω : ℤ) - k : ℤ) * t : ℝ) * I) = cexp (((me p - k) * t : ℝ) * I) *
        (cexp ((-(me p * t) : ℝ) * I) * cexp (cnt ω * (t * I))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul, int_exp]
    rw [pm, Ex, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : (cnt ω : ℤ) = k
    · simp [h]; ring
    · simp [h, sub_eq_zero]
  · intro ω _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Gaussian density with variance `v` -/
noncomputable def H (v x : ℝ) : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(x ^ 2 / (2 * v)))

theorem gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (2 * Real.pi * H v x : ℂ) = ∫ t : ℝ, cexp ((-x * t : ℝ) * I) * (Real.exp (-v * t ^ 2 / 2) : ℝ) := by
  have hpi := Real.pi_pos
  have h := fourierIntegral_gaussian (b := ((v / 2 : ℝ) : ℂ)) (by simp [hv]) (-x : ℂ)
  have e : ∀ t : ℝ, cexp ((-x * t : ℝ) * I) * (Real.exp (-v * t ^ 2 / 2) : ℝ) =
      cexp (I * -x * t) * cexp (-((v / 2 : ℝ) : ℂ) * t ^ 2) := by
    intro t
    rw [Complex.ofReal_exp]
    congr 2 <;> push_cast <;> ring
  simp_rw [e]
  rw [h]
  have e2 : ((Real.pi : ℂ) / ((v / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(Real.pi / (v / 2)) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  have e3 : cexp (-(-x : ℂ) ^ 2 / (4 * ((v / 2 : ℝ) : ℂ))) = ((Real.exp (-(x ^ 2 / (2 * v))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp; ring
  rw [e2, e3, H]
  norm_cast
  rw [← mul_assoc]
  congr 1
  have : √(Real.pi / (v / 2)) = 2 * Real.pi / √(2 * Real.pi * v) := by
    rw [eq_div_iff (by positivity), ← Real.sqrt_mul (by positivity)]
    have : Real.pi / (v / 2) * (2 * Real.pi * v) = (2 * Real.pi) ^ 2 := by field_simp; try ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [this]; rfl

theorem cube_gauss {w : ℝ} (hw : 0 < w) (t : ℝ) :
    |t| ^ 3 * Real.exp (-(2 * w) * t ^ 2) ≤ (√w ^ 3)⁻¹ * Real.exp (-w * t ^ 2) := by
  have hs := Real.sqrt_pos.2 hw
  have hs2 := Real.sq_sqrt hw.le
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have e : Real.exp (-(2 * w) * t ^ 2) = Real.exp (-w * t ^ 2) * Real.exp (-(w * t ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : (|t| * √w) ^ 3 ≤ Real.exp (w * t ^ 2) := by
    set y := |t| * √w
    have hy : 0 ≤ y := by positivity
    have : w * t ^ 2 = y ^ 2 := by simp only [y]; rw [mul_pow, hs2, sq_abs]; ring
    rw [this]
    have := Real.quadratic_le_exp_of_nonneg (sq_nonneg y)
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (y - 1)), sq_nonneg y]
  have h2 : Real.exp (w * t ^ 2) * Real.exp (-(w * t ^ 2)) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(w * t ^ 2))).le
  rw [h2] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-w * t ^ 2)).le
  rw [e]
  calc _ = Real.exp (-w * t ^ 2) * ((|t| * √w) ^ 3 * Real.exp (-(w * t ^ 2))) := by ring
    _ ≤ _ := by linarith

/-- Local limit theorem with error `O(1/variance)`. -/
theorem llt : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ), IsP p →
    1 ≤ va p → ∀ k : ℤ, |pm p k - H (va p) (k - me p)| ≤ C / va p := by
  have hpi := Real.pi_pos
  refine ⟨11 * √Real.pi * Real.pi ^ 4 / (2 * Real.pi), by positivity, ?_⟩
  intro ι _ _ p hp hv k
  have hv0 : 0 < va p := by linarith
  set v := va p
  set w := v / Real.pi ^ 2 with hw
  have hw0 : 0 < w := by positivity
  let F : ℝ → ℂ := (Set.Ioc (-Real.pi) Real.pi).indicator
    fun t => cexp (((me p - k) * t : ℝ) * I) * ∏ i, ps (p i) t
  let G : ℝ → ℂ := fun t => cexp ((-(k - me p) * t : ℝ) * I) * (Real.exp (-v * t ^ 2 / 2) : ℝ)
  have contF : Continuous fun t : ℝ => cexp (((me p - k) * t : ℝ) * I) * ∏ i, ps (p i) t := by
    unfold ps; fun_prop
  have hF : Integrable F := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (contF.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hgi : Integrable fun t : ℝ => Real.exp (-(v / 2) * t ^ 2) := integrable_exp_neg_mul_sq (by positivity)
  have hG : Integrable G := by
    refine hgi.mono' (Continuous.aestronglyMeasurable (by simp only [G]; fun_prop)) (ae_of_all _ fun t => ?_)
    simp only [G]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply le_of_eq; congr 1; ring
  have e : (2 * Real.pi * (pm p k - H v (k - me p)) : ℂ) = ∫ t, (F t - G t) := by
    rw [integral_sub hF hG, mul_sub, fourier, gauss hv0]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  have bd : ∀ t, ‖F t - G t‖ ≤ 11 * v * ((√w ^ 3)⁻¹ * Real.exp (-w * t ^ 2)) := by
    intro t
    have ee : Real.exp (-v * (2 * t ^ 2 / Real.pi ^ 2)) = Real.exp (-(2 * w) * t ^ 2) := by
      congr 1; rw [hw]; ring
    have cg := cube_gauss hw0 t
    have hX := Real.exp_pos (-(2 * w) * t ^ 2)
    by_cases ht : t ∈ Set.Ioc (-Real.pi) Real.pi
    · have e1 : F t - G t = cexp (((me p - k) * t : ℝ) * I) *
          (∏ i, ps (p i) t - (Real.exp (-v * t ^ 2 / 2) : ℝ)) := by
        simp only [F, G, Set.indicator_of_mem ht]
        rw [mul_sub]; congr 4; ring
      rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (prod_near hp (abs_le.2 ⟨ht.1.le, ht.2⟩)).trans ?_
      change 10 * v * |t| ^ 3 * Real.exp (-v * (2 * t ^ 2 / Real.pi ^ 2)) ≤ _
      rw [ee]
      have := mul_le_mul_of_nonneg_left cg (by positivity : 0 ≤ 11 * v)
      have h3 : 0 ≤ v * (|t| ^ 3 * Real.exp (-(2 * w) * t ^ 2)) := by positivity
      linarith
    · have ht' : Real.pi ≤ |t| := by
        by_contra hc
        push Not at hc
        exact ht ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2.le⟩
      simp only [F, G, Set.indicator_of_notMem ht, zero_sub, norm_neg]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : Real.exp (-v * t ^ 2 / 2) ≤ Real.exp (-(2 * w) * t ^ 2) := by
        rw [Real.exp_le_exp]
        have : 2 * w ≤ v / 2 := by
          rw [hw, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          have : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
      have h2 : 1 ≤ |t| ^ 3 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      have h3 : Real.exp (-(2 * w) * t ^ 2) ≤ |t| ^ 3 * Real.exp (-(2 * w) * t ^ 2) :=
        le_mul_of_one_le_left hX.le h2
      have h4 : 0 ≤ (√w ^ 3)⁻¹ * Real.exp (-w * t ^ 2) := by positivity
      nlinarith
  have key : ‖(2 * Real.pi * (pm p k - H v (k - me p)) : ℂ)‖ ≤
      11 * v * ((√w ^ 3)⁻¹ * √(Real.pi / w)) := by
    rw [e]
    refine (norm_integral_le_of_norm_le
      (((integrable_exp_neg_mul_sq hw0).const_mul _).const_mul _) (ae_of_all _ bd)).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_gaussian]
  have e4 : (2 * Real.pi * (pm p k - H v (k - me p)) : ℂ) =
      ((2 * Real.pi * (pm p k - H v (k - me p)) : ℝ) : ℂ) := by push_cast; ring
  rw [e4, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at key
  have e5 : 11 * v * ((√w ^ 3)⁻¹ * √(Real.pi / w)) = 11 * √Real.pi * Real.pi ^ 4 / v := by
    rw [Real.sqrt_div hpi.le]
    have : (√w ^ 3)⁻¹ * (√Real.pi / √w) = √Real.pi / (√w ^ 2) ^ 2 := by
      field_simp
    rw [this, Real.sq_sqrt hw0.le, hw]; field_simp
  rw [e5] at key
  rw [div_right_comm, le_div_iff₀ (by positivity)]
  linarith

end CF
