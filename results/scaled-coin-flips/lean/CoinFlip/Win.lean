import CoinFlip.LLT
open MeasureTheory Set Finset

namespace CF

theorem H_nonneg (v x : ℝ) : 0 ≤ H v x := by unfold H; positivity

theorem sqrt2pi {v : ℝ} (hv : 0 < v) : √v ≤ √(2 * Real.pi * v) :=
  Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

theorem H_le {v : ℝ} (hv : 0 < v) (x : ℝ) : H v x ≤ 1 / √v := by
  have h := Real.sqrt_pos.2 hv
  unfold H
  rw [one_div]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (inv_anti₀ h (sqrt2pi hv))
  rw [Real.exp_le_one_iff]; have : 0 ≤ x ^ 2 / (2 * v) := by positivity
  linarith

/-- `H` is Lipschitz in the position -/
theorem H_lip {v : ℝ} (hv : 0 < v) (x y : ℝ) : |H v x - H v y| ≤ 1 / v * |x - y| := by
  have hs := Real.sqrt_pos.2 hv
  have hd : ∀ t : ℝ, HasDerivAt (H v) (H v t * (-(t / v))) t := by
    intro t
    have := ((((hasDerivAt_pow 2 t).div_const (2 * v)).neg).exp).const_mul (√(2 * Real.pi * v))⁻¹
    refine this.congr_deriv ?_
    unfold H; simp only [Pi.neg_apply]; field_simp; norm_num
  have hb : ∀ t : ℝ, ‖H v t * (-(t / v))‖ ≤ 1 / v := by
    intro t
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (H_nonneg v t), Real.norm_eq_abs, abs_div, abs_of_pos hv,
      mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hv.le
    have hz : |t| / √v * Real.exp (-(t ^ 2 / (2 * v))) ≤ 1 := by
      set z := |t| / √v with hz
      have e : t ^ 2 / (2 * v) = z ^ 2 / 2 := by
        rw [hz, div_pow, Real.sq_sqrt hv.le, sq_abs]; field_simp
      rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (z ^ 2 / 2), sq_nonneg (z - 1)]
    unfold H
    have h1 : (√(2 * Real.pi * v))⁻¹ ≤ (√v)⁻¹ := inv_anti₀ hs (sqrt2pi hv)
    calc _ = (√(2 * Real.pi * v))⁻¹ * (Real.exp (-(t ^ 2 / (2 * v))) * |t|) := by ring
      _ ≤ (√v)⁻¹ * (Real.exp (-(t ^ 2 / (2 * v))) * |t|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = |t| / √v * Real.exp (-(t ^ 2 / (2 * v))) := by ring
      _ ≤ 1 := hz
  have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := H v)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

/-- `H` is Lipschitz in the variance -/
theorem H_var {v w : ℝ} (hv : 2 ≤ v) (hw : |w - v| ≤ 1) (x : ℝ) : |H w x - H v x| ≤ 4 / v := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => H t x)
      (-(1 / (2 * t)) * H t x + x ^ 2 / (2 * t) / t * H t x) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hp : 0 < 2 * Real.pi * t := by positivity
    have hsp := Real.sqrt_pos.2 hp
    have h2 := (h1.sqrt hp.ne').inv hsp.ne'
    have h3 : HasDerivAt (fun t => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h4 := (((hasDerivAt_const t (x ^ 2)).div h3 (by positivity)).neg).exp
    refine (h2.mul h4).congr_deriv ?_
    unfold H
    have hsq := Real.sq_sqrt hp.le
    simp only [Pi.div_apply, Pi.neg_apply, Pi.inv_apply]
    set S := √(2 * Real.pi * t)
    set X := Real.exp (-(x ^ 2 / (2 * t)))
    have e1 : -(2 * Real.pi / (2 * S)) / S ^ 2 = -(1 / (2 * t)) * S⁻¹ := by
      rw [hsq]; have := Real.pi_pos; field_simp
    rw [e1]; field_simp; ring
  have hb : ∀ t ∈ uIcc v w, ‖-(1 / (2 * t)) * H t x + x ^ 2 / (2 * t) / t * H t x‖ ≤ 4 / v := by
    intro t ht
    have ht1 : v / 2 ≤ t := by
      rw [abs_le] at hw
      rcases le_total v w with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.1]
      · rw [uIcc_of_ge h] at ht; linarith [ht.1]
    have ht0 : 1 ≤ t := by linarith
    have ht00 : 0 < t := by linarith
    have hs1 : 1 ≤ √t := Real.one_le_sqrt.2 ht0
    have hH0 := H_nonneg t x
    have hH : H t x ≤ 1 := (H_le ht00 x).trans (by rw [div_le_one (by linarith)]; exact hs1)
    have hz : x ^ 2 / (2 * t) * H t x ≤ 1 := by
      unfold H
      have h1 : (√(2 * Real.pi * t))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hs1.trans (sqrt2pi ht00))
      have h1' : 0 ≤ (√(2 * Real.pi * t))⁻¹ := by positivity
      set z := x ^ 2 / (2 * t)
      have hz0 : 0 ≤ z := by positivity
      have h2 : z * Real.exp (-z) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp z]
      calc _ = (√(2 * Real.pi * t))⁻¹ * (z * Real.exp (-z)) := by ring
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have h5 : 1 / t ≤ 2 / v := by rw [div_le_div_iff₀ ht00 (by linarith)]; linarith
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖-(1 / (2 * t)) * H t x‖ ≤ 1 / t := by
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hH0, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 / (2 * t) * 1 := mul_le_mul_of_nonneg_left hH (by positivity)
        _ ≤ 1 / t := by rw [mul_one]; exact one_div_le_one_div_of_le ht00 (by linarith)
    have a2 : ‖x ^ 2 / (2 * t) / t * H t x‖ ≤ 1 / t := by
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ = x ^ 2 / (2 * t) * H t x / t := by ring
        _ ≤ 1 / t := div_le_div_of_nonneg_right hz ht00.le
    have : 4 / v = 2 / v + 2 / v := by ring
    linarith
  have := (convex_uIcc v w).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => H t x)
    (fun t ht => (hd t (by
      rw [abs_le] at hw
      rcases le_total v w with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.1]
      · rw [uIcc_of_ge h] at ht; linarith [ht.1])).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  exact this.trans (mul_le_of_le_one_right (by positivity) hw)

theorem fl_int {f : ℤ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B) (y z : ℝ) :
    IntervalIntegrable (fun t => f ⌊t⌋) volume y z := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) ?_ (ae_of_all _ fun t => ?_)
  · exact ((measurable_from_top (f := f)).comp Int.measurable_floor).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (h0 _)]; exact hB _

theorem fl_unit (f : ℤ → ℝ) (l : ℤ) : ∫ t in (l : ℝ)..((l + 1 : ℤ) : ℝ), f ⌊t⌋ = f l := by
  rw [intervalIntegral.integral_of_le (by push_cast; linarith), ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun (g := fun _ => f l) measurableSet_Ico]
  · simp
  · intro t ht
    have : ⌊t⌋ = l := Int.floor_eq_iff.2 ⟨ht.1, by have := ht.2; push_cast at this; exact this⟩
    simp only [this]

theorem fl_sum {f : ℤ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B) (j l : ℤ) (h : j ≤ l) :
    ∫ t in (j : ℝ)..(l : ℝ), f ⌊t⌋ = ∑ k ∈ Finset.Ico j l, f k := by
  induction l, h using Int.le_induction with
  | base => simp
  | succ l hl ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (fl_int h0 hB _ (l : ℝ)) (fl_int h0 hB _ _),
      ih, fl_unit, ← Finset.insert_Ico_right_eq_Ico_add_one hl, Finset.sum_insert (by simp)]
    ring

theorem fl_bd {f : ℤ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B) {y z : ℝ} (h : y ≤ z)
    (h1 : z ≤ y + 1) : 0 ≤ ∫ t in y..z, f ⌊t⌋ ∧ ∫ t in y..z, f ⌊t⌋ ≤ B := by
  refine ⟨intervalIntegral.integral_nonneg h fun t _ => h0 _, ?_⟩
  have := intervalIntegral.integral_mono_on h (fl_int h0 hB y z) (intervalIntegrable_const (c := B))
    fun t _ => hB _
  refine this.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left ((h0 0).trans (hB 0)) (by linarith)

/-- sum over the integers in an interval against the integral of the step function -/
theorem fl_cmp {f : ℤ → ℝ} {B : ℝ} (h0 : ∀ k, 0 ≤ f k) (hB : ∀ k, f k ≤ B) {y z : ℝ} (h : y ≤ z) :
    |∑ k ∈ Finset.Icc ⌈y⌉ ⌊z⌋, f k - ∫ t in y..z, f ⌊t⌋| ≤ 2 * B := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have y1 := Int.le_ceil y
  have y2 := Int.ceil_lt_add_one y
  have z1 := Int.floor_le z
  have z2 := Int.lt_floor_add_one z
  rcases le_or_gt ⌈y⌉ ⌊z⌋ with hc | hc
  · have b1 := fl_bd h0 hB y1 y2.le
    have b2 := fl_bd h0 hB z1 z2.le
    rw [← intervalIntegral.integral_add_adjacent_intervals (fl_int h0 hB y ⌈y⌉) (fl_int h0 hB _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (fl_int h0 hB ⌈y⌉ ⌊z⌋) (fl_int h0 hB _ _),
      fl_sum h0 hB _ _ hc, ← Finset.Ico_insert_right hc, Finset.sum_insert (by simp), abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, h0 ⌊z⌋, hB ⌊z⌋]
  · rw [Finset.Icc_eq_empty (not_le.2 hc), Finset.sum_empty, zero_sub, abs_neg]
    have : (⌊z⌋ : ℝ) + 1 ≤ ⌈y⌉ := by exact_mod_cast hc
    have b := fl_bd h0 hB h (by linarith)
    rw [abs_of_nonneg b.1]; linarith [b.2]

variable {n : ℕ}

/-- probability that `α * heads + e` lies in `[y,z]` -/
noncomputable def W (p : Fin n → ℝ) (α e y z : ℝ) : ℝ :=
  Ex p fun k => if y ≤ α * k + e ∧ α * k + e ≤ z then 1 else 0

noncomputable def rho (p : Fin n → ℝ) (α e t : ℝ) : ℝ := pm p ⌊(t - e) / α⌋ / α

theorem W_cmp {p : Fin n → ℝ} (hp : IsP p) {α : ℝ} (ha : 0 < α) (e : ℝ) {B : ℝ}
    (hB : ∀ k, pm p k ≤ B) {y z : ℝ} (h : y ≤ z) :
    |W p α e y z - ∫ t in y..z, rho p α e t| ≤ 2 * B := by
  have h' : (y - e) / α ≤ (z - e) / α := by gcongr
  have := fl_cmp (pm_nonneg hp) hB h'
  convert this using 3
  · rw [W]; simp only [pm, Ex]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ ha, le_div_iff₀ ha]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · unfold rho
    rw [intervalIntegral.integral_div]
    have := intervalIntegral.integral_comp_div_sub (fun t => pm p ⌊t⌋) ha.ne' (e / α) (a := y) (b := z)
    simp_rw [← sub_div] at this
    rw [this, smul_eq_mul]; field_simp

theorem rho_int {p : Fin n → ℝ} (hp : IsP p) {B : ℝ}
    (hB : ∀ k, pm p k ≤ B) (α e y z : ℝ) : IntervalIntegrable (rho p α e) volume y z := by
  unfold rho
  refine IntervalIntegrable.div_const ?_ _
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) ?_ (ae_of_all _ fun t => ?_)
  · exact ((measurable_from_top (f := pm p)).comp
      (Int.measurable_floor.comp (by fun_prop))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (pm_nonneg hp _)]; exact hB _

/-- the step density is close to the Gaussian density -/
theorem rho_near : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → ℝ), IsP p → ∀ α e : ℝ, 0 < α → α ≤ 1 →
    1 ≤ α ^ 2 * va p →
    (∀ t, |rho p α e t - H (α ^ 2 * va p) (t - (α * me p + e))| ≤ C / (α ^ 2 * va p)) ∧
    (∀ k, pm p k ≤ C / √(α ^ 2 * va p)) := by
  obtain ⟨C, hC, h⟩ := llt
  refine ⟨C + 1, by linarith, fun n p hp α e ha ha1 hv => ?_⟩
  have hv0 := va_nonneg hp
  have hv1 : 1 ≤ va p := hv.trans (mul_le_of_le_one_left hv0 (pow_le_one₀ ha.le ha1))
  have hvp : 0 < va p := by linarith
  have L := h (Fin n) p hp hv1
  set v := va p
  have hw : 0 < α ^ 2 * v := by positivity
  have hsq : √(α ^ 2 * v) = α * √v := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
  have hsv := Real.sqrt_pos.2 hvp
  constructor
  · intro t
    set k := ⌊(t - e) / α⌋ with hk
    have k1 : (k : ℝ) * α ≤ t - e := by rw [← le_div_iff₀ ha]; exact Int.floor_le _
    have k2 : t - e < (k + 1) * α := by rw [← div_lt_iff₀ ha]; exact Int.lt_floor_add_one _
    have e1 : H v (k - me p) / α = H (α ^ 2 * v) (α * k + e - (α * me p + e)) := by
      unfold H
      have : √(2 * Real.pi * (α ^ 2 * v)) = α * √(2 * Real.pi * v) := by
        rw [show 2 * Real.pi * (α ^ 2 * v) = α ^ 2 * (2 * Real.pi * v) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
      rw [this, mul_inv]
      have : (α * k + e - (α * me p + e)) ^ 2 / (2 * (α ^ 2 * v)) = (k - me p) ^ 2 / (2 * v) := by
        field_simp; ring
      rw [this]; ring
    have h1 : |rho p α e t - H (α ^ 2 * v) (α * k + e - (α * me p + e))| ≤ C / (α ^ 2 * v) := by
      rw [← e1, rho, ← hk, ← sub_div, abs_div, abs_of_pos ha]
      calc _ ≤ C / v / α := div_le_div_of_nonneg_right (L k) ha.le
        _ = C / (α * v) := by field_simp
        _ ≤ C / (α ^ 2 * v) := by
          refine div_le_div_of_nonneg_left hC.le hw ?_
          refine mul_le_mul_of_nonneg_right ?_ hvp.le
          nlinarith
    have h2 := H_lip hw (α * k + e - (α * me p + e)) (t - (α * me p + e))
    have h3 : |α * k + e - (α * me p + e) - (t - (α * me p + e))| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (α ^ 2 * v))
    calc _ ≤ _ := abs_sub_le _ (H (α ^ 2 * v) (α * k + e - (α * me p + e))) _
      _ ≤ C / (α ^ 2 * v) + 1 / (α ^ 2 * v) := by linarith
      _ = _ := by ring
  · intro k
    have h1 := (abs_le.1 (L k)).2
    have h2 := H_le hvp (k - me p)
    have h3 : C / v ≤ C / √v := by
      refine div_le_div_of_nonneg_left hC.le hsv ?_
      rw [Real.sqrt_le_left hvp.le]; nlinarith
    have h4 : (C + 1) / √v ≤ (C + 1) / √(α ^ 2 * v) := by
      refine div_le_div_of_nonneg_left (by linarith) (by rw [hsq]; positivity) ?_
      rw [hsq]; exact mul_le_of_le_one_left hsv.le ha1
    have : (C + 1) / √v = C / √v + 1 / √v := by ring
    linarith

/-- The three window estimates. -/
theorem windows : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (q : Fin n → ℝ), IsP q → ∀ β e' : ℝ, 0 < β → β ≤ 1 →
    ∀ v, v = β ^ 2 * va q → 2 ≤ v → ∀ y s : ℝ, 0 ≤ s →
    W q β e' y (y + s) ≤ C * (s + 1) / √v ∧
    ((∀ t ∈ Icc y (y + s), |t - (β * me q + e')| ≤ 6 * √v) →
      c * s / √v - C * (s / v) - C / √v ≤ W q β e' y (y + s)) ∧
    ∀ (m : ℕ) (p : Fin m → ℝ), IsP p → ∀ α e : ℝ, 0 < α → α ≤ 1 →
      |α ^ 2 * va p - v| ≤ 1 → |(α * me p + e) - (β * me q + e')| ≤ 2 →
      |W p α e y (y + s) - W q β e' y (y + s)| ≤ C * (s / v + 1 / √v) := by
  obtain ⟨C, hC, h⟩ := rho_near
  refine ⟨6 * C + 100, Real.exp (-18) / 3, by linarith, by positivity, ?_⟩
  intro n q hq β e' hb hb1 v hv hv2 y s hs
  have hv0 : 0 < v := by linarith
  have hsv := Real.sqrt_pos.2 hv0
  have hsv1 : 1 ≤ √v := Real.one_le_sqrt.2 (by linarith)
  have hsvv : √v ≤ v := by rw [Real.sqrt_le_left hv0.le]; nlinarith
  obtain ⟨Q1, Q2⟩ := h n q hq β e' hb hb1 (by rw [← hv]; linarith)
  rw [← hv] at Q1 Q2
  have QW := W_cmp hq hb e' Q2 (by linarith : y ≤ y + s)
  have Qi := rho_int hq Q2 β e' y (y + s)
  have hCv : C / v ≤ C / √v := div_le_div_of_nonneg_left hC.le hsv hsvv
  have const : ∀ r : ℝ, ∫ _ in y..(y + s), r = s * r := by intro r; simp
  have hyy : y ≤ y + s := by linarith
  have hs1 : 0 ≤ s / √v := by positivity
  have hs2 : 0 ≤ s / v := by positivity
  have hs3 : 0 ≤ 1 / √v := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∫ t in y..(y + s), rho q β e' t ≤ s * ((C + 1) / √v) := by
      rw [← const]
      refine intervalIntegral.integral_mono_on hyy Qi intervalIntegrable_const fun t _ => ?_
      have := (abs_le.1 (Q1 t)).2
      have h2 := H_le hv0 (t - (β * me q + e'))
      have : (C + 1) / √v = C / √v + 1 / √v := by ring
      linarith
    have h2 := (abs_le.1 QW).2
    have e1 : (6 * C + 100) * (s + 1) / √v = (6 * C + 100) * (s / √v) + (6 * C + 100) * (1 / √v) := by ring
    have e2 : s * ((C + 1) / √v) = (C + 1) * (s / √v) := by ring
    have e3 : 2 * (C / √v) = 2 * C * (1 / √v) := by ring
    rw [e1]; rw [e2] at h1; rw [e3] at h2
    nlinarith [mul_nonneg hC.le hs1, mul_nonneg hC.le hs3]
  · intro hw
    have h1 : s * (Real.exp (-18) / 3 / √v - C / v) ≤ ∫ t in y..(y + s), rho q β e' t := by
      rw [← const]
      refine intervalIntegral.integral_mono_on hyy intervalIntegrable_const Qi fun t ht => ?_
      have h2 := (abs_le.1 (Q1 t)).1
      have h3 : Real.exp (-18) / 3 / √v ≤ H v (t - (β * me q + e')) := by
        have h4 := hw t ht
        have h5 : (t - (β * me q + e')) ^ 2 ≤ 36 * v := by
          rw [← sq_abs]
          calc _ ≤ (6 * √v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
            _ = 36 * v := by rw [mul_pow, Real.sq_sqrt hv0.le]; norm_num
        unfold H
        have h6 : √(2 * Real.pi * v) ≤ 3 * √v := by
          rw [Real.sqrt_mul (by positivity)]
          refine mul_le_mul_of_nonneg_right ?_ hsv.le
          rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
        have h7 : Real.exp (-18) ≤ Real.exp (-((t - (β * me q + e')) ^ 2 / (2 * v))) := by
          rw [Real.exp_le_exp, neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
        calc _ = (3 * √v)⁻¹ * Real.exp (-18) := by field_simp
          _ ≤ _ := mul_le_mul (inv_anti₀ (by positivity) h6) h7 (Real.exp_pos _).le (by positivity)
      linarith
    have h2 := (abs_le.1 QW).1
    have e1 : s * (Real.exp (-18) / 3 / √v - C / v) = Real.exp (-18) / 3 * s / √v - C * (s / v) := by ring
    have e2 : (6 * C + 100) / √v = (6 * C + 100) * (1 / √v) := by ring
    have e3 : 2 * (C / √v) = 2 * C * (1 / √v) := by ring
    rw [e1] at h1; rw [e3] at h2; rw [e2]
    nlinarith [mul_nonneg hC.le hs2, mul_nonneg hC.le hs3]
  · intro m p hp α e ha ha1 hvar hmean
    have hw := abs_le.1 hvar
    obtain ⟨P1, P2⟩ := h m p hp α e ha ha1 (by linarith)
    set w := α ^ 2 * va p
    have hw1 : v / 2 ≤ w := by linarith
    have hw0 : 0 < w := by linarith
    have PW := W_cmp hp ha e P2 hyy
    have Pi := rho_int hp P2 α e y (y + s)
    have hsw : √v ≤ 2 * √w := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hw0.le]; linarith
    have hsw0 := Real.sqrt_pos.2 hw0
    have i1 : 1 / √w ≤ 2 * (1 / √v) := by
      rw [mul_one_div, div_le_div_iff₀ hsw0 hsv]; linarith
    have i2 : 1 / w ≤ 2 * (1 / v) := by
      rw [mul_one_div, div_le_div_iff₀ hw0 hv0]; linarith
    have pt : ∀ t, |rho p α e t - rho q β e' t| ≤ (3 * C + 6) * (1 / v) := by
      intro t
      have a1 := P1 t
      have a2 := H_var hv2 hvar (t - (α * me p + e))
      have a3 := H_lip hv0 (t - (α * me p + e)) (t - (β * me q + e'))
      have a4 : |t - (α * me p + e) - (t - (β * me q + e'))| ≤ 2 := by
        rw [show t - (α * me p + e) - (t - (β * me q + e')) = -((α * me p + e) - (β * me q + e')) by ring,
          abs_neg]; exact hmean
      have a5 := mul_le_mul_of_nonneg_left a4 (by positivity : 0 ≤ 1 / v)
      have a6 := Q1 t
      have a7 : C / w ≤ 2 * C * (1 / v) := by
        have := mul_le_mul_of_nonneg_left i2 hC.le
        calc C / w = C * (1 / w) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      have a8 : 4 / v = 4 * (1 / v) := by ring
      have a9 : C / v = C * (1 / v) := by ring
      rw [a8] at a2
      rw [a9] at a6
      rw [abs_le] at a1 a2 a3 a6 ⊢
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a6.1, a6.2]
    have I : |(∫ t in y..(y + s), rho p α e t) - ∫ t in y..(y + s), rho q β e' t| ≤
        (3 * C + 6) * (1 / v) * s := by
      rw [← intervalIntegral.integral_sub Pi Qi]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + s)
        (f := fun t => rho p α e t - rho q β e' t) (C := (3 * C + 6) * (1 / v)) fun t _ => pt t
      rwa [add_sub_cancel_left, abs_of_nonneg hs] at this
    have e1 : (3 * C + 6) * (1 / v) * s = (3 * C + 6) * (s / v) := by ring
    have e2 : 2 * (C / √v) = 2 * C * (1 / √v) := by ring
    have e3 : 2 * (C / √w) ≤ 4 * C * (1 / √v) := by
      have := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 2 * C)
      calc 2 * (C / √w) = 2 * C * (1 / √w) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    rw [e1] at I; rw [e2] at QW
    have hh1 := mul_nonneg hC.le hs2
    have hh2 := mul_nonneg hC.le hs3
    rw [abs_le] at I QW PW ⊢
    constructor <;> nlinarith [I.1, I.2, QW.1, QW.2, PW.1, PW.2]

end CF
