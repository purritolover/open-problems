import CoinFlip.Basic
import CoinFlip.Bridge
open MeasureTheory Set Filter Topology

namespace CF

noncomputable def lo1 (x : ℝ) : ℝ := lo x * (1 - lo x)
noncomputable def lo2 (x : ℝ) : ℝ := lo1 x * (1 - 2 * lo x)

theorem lo_pos (x : ℝ) : 0 < lo x := by unfold lo; positivity
theorem lo_lt (x : ℝ) : lo x < 1 := by
  unfold lo; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-x)]
theorem lo1_pos (x : ℝ) : 0 < lo1 x := mul_pos (lo_pos x) (by linarith [lo_lt x])
theorem lo2_le (x : ℝ) : |lo2 x| ≤ lo1 x := by
  rw [lo2, abs_mul, abs_of_pos (lo1_pos x)]
  refine mul_le_of_le_one_right (lo1_pos x).le (abs_le.2 ⟨?_, ?_⟩) <;> linarith [lo_pos x, lo_lt x]

theorem hasDerivAt_lo (x : ℝ) : HasDerivAt lo (lo1 x) x := by
  have h := ((hasDerivAt_neg x).exp.const_add 1).inv (by positivity : 1 + Real.exp (-x) ≠ 0)
  have e : lo = fun x => (1 + Real.exp (-x))⁻¹ := by funext y; rw [lo, one_div]
  rw [e]
  refine h.congr_deriv ?_
  rw [lo1, lo]; have : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp; ring

theorem hasDerivAt_lo1 (x : ℝ) : HasDerivAt lo1 (lo2 x) x :=
  ((hasDerivAt_lo x).mul ((hasDerivAt_lo x).const_sub 1)).congr_deriv (by rw [lo2, lo1]; ring)

theorem lo_cont : Continuous lo := continuous_iff_continuousAt.2 fun x => (hasDerivAt_lo x).continuousAt
theorem lo1_cont : Continuous lo1 := lo_cont.mul (continuous_const.sub lo_cont)
theorem lo2_cont : Continuous lo2 := lo1_cont.mul (continuous_const.sub (continuous_const.mul lo_cont))

theorem lo_one_sub (x : ℝ) : 1 - lo x = lo (-x) := by
  unfold lo; rw [neg_neg, Real.exp_neg]; have := Real.exp_pos x; field_simp; ring

theorem lo_le_exp (x : ℝ) : lo x ≤ Real.exp x := by
  unfold lo; rw [Real.exp_neg, div_le_iff₀ (by positivity)]
  have := Real.exp_pos x
  rw [mul_add, mul_inv_cancel₀ this.ne']; linarith

theorem lo1_le (x : ℝ) : lo1 x ≤ Real.exp (-(1 * |x|)) := by
  rw [one_mul]
  have h1 : lo1 x ≤ lo x := mul_le_of_le_one_right (lo_pos x).le (by linarith [lo_pos x])
  have h2 : lo1 x ≤ lo (-x) := by
    rw [lo1, lo_one_sub]; exact mul_le_of_le_one_left (lo_pos _).le (lo_lt x).le
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact h2.trans (lo_le_exp _)
  · rw [abs_of_nonpos h, neg_neg]; exact h1.trans (lo_le_exp _)

theorem lo1_int : Integrable lo1 :=
  (exp_abs_int one_pos).mono' lo1_cont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (lo1_pos x).le]; exact lo1_le x)
theorem lo2_int : Integrable lo2 :=
  lo1_int.mono' lo2_cont.aestronglyMeasurable (ae_of_all _ fun x => lo2_le x)

theorem lo_bot : Tendsto lo atBot (𝓝 0) :=
  squeeze_zero (fun x => (lo_pos x).le) lo_le_exp Real.tendsto_exp_atBot
theorem lo1_bot : Tendsto lo1 atBot (𝓝 0) := by
  have := lo_bot.mul (lo_bot.const_sub 1)
  rw [zero_mul] at this; exact this

theorem lo_top : Tendsto lo atTop (𝓝 1) := by
  have h := (lo_bot.comp tendsto_neg_atTop_atBot).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp]; rw [← lo_one_sub]; ring

theorem tail1 (u s : ℝ) : ∫ r in Ioi s, lo1 (u - r) = lo (u - s) := by
  have hd : ∀ r ∈ Ici s, HasDerivAt (fun r => -lo (u - r)) (lo1 (u - r)) r := fun r _ =>
    (((hasDerivAt_lo (u - r)).comp r ((hasDerivAt_id r).const_sub u)).neg).congr_deriv (by simp)
  have ht : Tendsto (fun r => -lo (u - r)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (lo_bot.comp (tendsto_atBot_add_const_left _ u tendsto_neg_atTop_atBot)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (lo1_int.comp_sub_left u).integrableOn ht]; ring

theorem tail2 (u s : ℝ) : ∫ r in Ioi s, lo2 (u - r) = lo1 (u - s) := by
  have hd : ∀ r ∈ Ici s, HasDerivAt (fun r => -lo1 (u - r)) (lo2 (u - r)) r := fun r _ =>
    (((hasDerivAt_lo1 (u - r)).comp r ((hasDerivAt_id r).const_sub u)).neg).congr_deriv (by simp)
  have ht : Tendsto (fun r => -lo1 (u - r)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using (lo1_bot.comp (tendsto_atBot_add_const_left _ u tendsto_neg_atTop_atBot)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (lo2_int.comp_sub_left u).integrableOn ht]; ring

theorem total1 (u : ℝ) : ∫ r, lo1 (u - r) = 1 := by
  rw [integral_sub_left_eq_self (fun r => lo1 r) volume u]
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_lo lo1_int lo_bot lo_top]; ring

/-- Fubini: averaging a tail integral against a density. -/
theorem fub (D ψ : ℝ → ℝ) (hD : Integrable D) (hψ : Integrable ψ) :
    ∫ s, D s * ∫ r in Ioi s, ψ r = ∫ r, ψ r * ∫ s in Iio r, D s := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} := measurableSet_lt measurable_fst measurable_snd
  have hI : Integrable ({z : ℝ × ℝ | z.1 < z.2}.indicator fun z => D z.1 * ψ z.2)
      (volume.prod volume) := (hD.mul_prod hψ).indicator hm
  have := integral_integral_swap (f := fun s r => {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => D z.1 * ψ z.2) (s, r)) hI
  calc _ = ∫ s, ∫ r, {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => D z.1 * ψ z.2) (s, r) := by
        congr 1; funext s
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
        congr 1
    _ = _ := this
    _ = _ := by
        congr 1; funext r
        rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
        congr 1; funext s
        by_cases h : s < r
        · simp [indicator, h, mul_comm]
        · simp [indicator, h]

/-- Rounding a density to unit point masses. -/
theorem points (D : ℝ → ℝ) (hD : Integrable D) (h0 : ∀ s, 0 ≤ D s) :
    ∃ (m : ℕ) (s : ℕ → ℝ), ∀ r, |(((Finset.range m).filter fun i => s i < r).card : ℝ) -
      ∫ t in Iio r, D t| ≤ 1 := by
  set L := ∫ t, D t
  let Φ : ℝ → ℝ := fun r => ∫ t in Iio r, D t
  have mono : Monotone Φ := fun r r' h =>
    setIntegral_mono_set hD.integrableOn (ae_of_all _ h0) (Iio_subset_Iio h).eventuallyLE
  have hΦ0 : ∀ r, 0 ≤ Φ r := fun r => setIntegral_nonneg measurableSet_Iio fun t _ => h0 t
  have hΦL : ∀ r, Φ r ≤ L := fun r => setIntegral_le_integral hD (ae_of_all _ h0)
  have hIic : ∀ r, Φ r = ∫ t in Iic r, D t := fun r => (integral_Iic_eq_integral_Iio).symm
  have cont : Continuous Φ := by
    have : Φ = fun r => (∫ t in Iic (0:ℝ), D t) + ∫ t in (0:ℝ)..r, D t := by
      funext r
      rw [hIic, intervalIntegral.integral_Iic_sub_Iic hD.integrableOn hD.integrableOn |>.symm]
      ring
    rw [this]
    exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hD.intervalIntegrable) 0)
  have top : Tendsto Φ atTop (𝓝 L) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hD.integrableOn tendsto_id
    have h2 := h1.const_add (∫ t in Iic (0:ℝ), D t)
    rw [intervalIntegral.integral_Iic_add_Ioi hD.integrableOn hD.integrableOn] at h2
    refine h2.congr fun r => ?_
    rw [hIic, ← intervalIntegral.integral_Iic_sub_Iic hD.integrableOn hD.integrableOn]
    simp
  have bot : Tendsto Φ atBot (𝓝 0) := by
    have h1 := intervalIntegral_tendsto_integral_Iic 0 hD.integrableOn tendsto_id
    have h2 := h1.const_sub (∫ t in Iic (0:ℝ), D t)
    rw [sub_self] at h2
    refine h2.congr fun r => ?_
    rw [hIic, ← intervalIntegral.integral_Iic_sub_Iic hD.integrableOn hD.integrableOn]
    simp
  have ex : ∀ i : ℕ, ∃ s, (i : ℝ) + 1 / 2 < L → Φ s = i + 1 / 2 := by
    intro i
    by_cases h : (i : ℝ) + 1 / 2 < L
    · obtain ⟨x, hx⟩ := (bot.eventually_lt_const (by positivity : (0:ℝ) < i + 1 / 2)).exists
      obtain ⟨y, hy⟩ := (top.eventually_const_lt h).exists
      obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨x, hx.le⟩ ⟨y, hy.le⟩
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using ex
  refine ⟨⌈L - 1 / 2⌉₊, s, fun r => ?_⟩
  have hm : ∀ i : ℕ, i < ⌈L - 1 / 2⌉₊ ↔ (i : ℝ) + 1 / 2 < L := fun i => by
    rw [Nat.lt_ceil]; constructor <;> intro h <;> linarith
  change |_ - Φ r| ≤ 1
  rw [abs_le]
  constructor
  · have : Finset.range ⌈Φ r - 1 / 2⌉₊ ⊆ (Finset.range ⌈L - 1 / 2⌉₊).filter fun i => s i < r := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_ceil] at hi
      have hi2 : (i : ℝ) + 1 / 2 < L := by linarith [hΦL r]
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨(hm i).2 hi2, ?_⟩
      by_contra hc
      have := mono (not_lt.1 hc)
      rw [hs i hi2] at this; linarith
    have h1 := Finset.card_le_card this
    rw [Finset.card_range] at h1
    have h2 := Nat.le_ceil (Φ r - 1 / 2)
    have h3 : (⌈Φ r - 1 / 2⌉₊ : ℝ) ≤ _ := Nat.cast_le.2 h1
    linarith
  · have : ((Finset.range ⌈L - 1 / 2⌉₊).filter fun i => s i < r) ⊆ Finset.range ⌊Φ r + 1 / 2⌋₊ := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      have := mono hi.2.le
      rw [hs i ((hm i).1 hi.1)] at this
      rw [Finset.mem_range, Nat.lt_iff_add_one_le]
      refine Nat.le_floor ?_
      push_cast; linarith
    have h1 := Finset.card_le_card this
    rw [Finset.card_range] at h1
    have h2 := Nat.floor_le (by linarith [hΦ0 r] : 0 ≤ Φ r + 1 / 2)
    have h3 : _ ≤ (⌊Φ r + 1 / 2⌋₊ : ℝ) := Nat.cast_le.2 h1
    linarith

theorem round_diff (D ψ : ℝ → ℝ) (hD : Integrable D) (hψ : Integrable ψ) (m : ℕ) (s : ℕ → ℝ)
    (hs : ∀ r, |(((Finset.range m).filter fun i => s i < r).card : ℝ) - ∫ t in Iio r, D t| ≤ 1) :
    |∑ i ∈ Finset.range m, (∫ r in Ioi (s i), ψ r) - ∫ t, D t * ∫ r in Ioi t, ψ r| ≤
      ∫ r, |ψ r| := by
  rw [fub D ψ hD hψ]
  have e : ∑ i ∈ Finset.range m, (∫ r in Ioi (s i), ψ r) =
      ∫ r, ψ r * (((Finset.range m).filter fun i => s i < r).card : ℝ) := by
    simp_rw [← integral_indicator (measurableSet_Ioi (a := s _))]
    rw [← integral_finset_sum _ fun i _ => hψ.indicator measurableSet_Ioi]
    congr 1; funext r
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s i < r <;> simp [indicator, h]
  have hN : Integrable fun r => ψ r * (((Finset.range m).filter fun i => s i < r).card : ℝ) := by
    have : (fun r => ψ r * (((Finset.range m).filter fun i => s i < r).card : ℝ)) =
        fun r => ∑ i ∈ Finset.range m, (Ioi (s i)).indicator ψ r := by
      funext r
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : s i < r <;> simp [indicator, h]
    rw [this]
    exact integrable_finset_sum _ fun i _ => hψ.indicator measurableSet_Ioi
  have hP : Integrable fun r => ψ r * ∫ t in Iio r, D t := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} := measurableSet_lt measurable_fst measurable_snd
    have hI : Integrable ({z : ℝ × ℝ | z.1 < z.2}.indicator fun z => D z.1 * ψ z.2)
        (volume.prod volume) := (hD.mul_prod hψ).indicator hm
    refine hI.integral_prod_right.congr (ae_of_all _ fun r => ?_)
    simp only
    rw [← integral_const_mul, ← integral_indicator measurableSet_Iio]
    congr 1; funext s
    by_cases h : s < r
    · simp [indicator, h, mul_comm]
    · simp [indicator, h]
  rw [e, ← integral_sub hN hP]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono (hN.sub hP).abs hψ.abs fun r => ?_
  simp only
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs r)

noncomputable def od (x : ℝ) : ℝ := Real.log (x / (1 - x))

theorem tl_lo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (c : ℝ) : tl x c = lo (od x + c) := by
  have h2 : 0 < 1 - x := by linarith
  rw [tl, den, lo, neg_add, Real.exp_add, od, Real.exp_neg, Real.exp_log (by positivity),
    Real.exp_neg]
  have := Real.exp_pos c
  field_simp
  rw [add_comm]

theorem lo_tl (s u : ℝ) : tl (lo (-s)) u = lo (u - s) := by
  rw [tl_lo (lo_pos _) (lo_lt _), od, lo_one_sub, neg_neg]
  have : lo (-s) / lo s = Real.exp (-s) := by
    have hs := Real.exp_pos s
    unfold lo; rw [neg_neg, Real.exp_neg]; field_simp; rw [add_comm]
  rw [this, Real.log_exp]; congr 1; ring

variable {a : ℝ} {n : ℕ}

noncomputable def Dn (a : ℝ) (p : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, if 0 < p i ∧ p i < 1 then a * fb a (-(od (p i) / a) - s) else 0

theorem Dn_nonneg (h0 : 0 < a) (h1 : a < 1) (p : Fin n → ℝ) (s : ℝ) : 0 ≤ Dn a p s :=
  Finset.sum_nonneg fun i _ => by
    split_ifs; exacts [mul_nonneg h0.le (fb_nonneg h0 h1 _), le_rfl]

theorem Dn_int (h0 : 0 < a) (h1 : a < 1) (p : Fin n → ℝ) : Integrable (Dn a p) := by
  refine integrable_finset_sum _ fun i _ => ?_
  split_ifs
  · exact ((fb_int h0 h1).comp_sub_left _).const_mul a
  · exact integrable_zero _ _ _

theorem loD_int (h0 : 0 < a) (h1 : a < 1) (p : Fin n → ℝ) (u : ℝ) :
    Integrable fun s => Dn a p s * lo (u - s) := by
  refine (Dn_int h0 h1 p).mul_bdd (c := 1) (lo_cont.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (lo_pos _).le]; exact (lo_lt _).le

theorem Dn_mean (h0 : 0 < a) (h1 : a < 1) (p : Fin n → ℝ) (u : ℝ) :
    ∫ s, Dn a p s * lo (u - s) = ∑ i, if 0 < p i ∧ p i < 1 then a * tl (p i) (a * u) else 0 := by
  simp_rw [Dn, Finset.sum_mul]
  have hi : ∀ c : ℝ, Integrable fun s => a * fb a (c - s) * lo (u - s) := fun c => by
    refine (((fb_int h0 h1).comp_sub_left _).const_mul a).mul_bdd (c := 1)
      (lo_cont.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (lo_pos _).le]; exact (lo_lt _).le
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [tl_lo h.1 h.2]
      have e : ∀ s, a * fb a (-(od (p i) / a) - s) * lo (u - s) =
          a * (fun b => fb a b * lo (b - (-(u + od (p i) / a)))) (-(od (p i) / a) - s) := by
        intro s; simp only; rw [mul_assoc]; congr 3; ring
      simp_rw [e]
      rw [integral_const_mul, integral_sub_left_eq_self (fun b => fb a b * lo (b - (-(u + od (p i) / a))))
        volume, bridge' h0 h1, lo_one_sub]
      congr 2; field_simp; ring
    · simp
  · intro i _
    split_ifs
    · exact hi _
    · simp

theorem Dn_var (h0 : 0 < a) (h1 : a < 1) (p : Fin n → ℝ) (u : ℝ) :
    ∫ s, Dn a p s * lo1 (u - s) = ∑ i, if 0 < p i ∧ p i < 1 then
      a ^ 2 * (tl (p i) (a * u) * (1 - tl (p i) (a * u))) else 0 := by
  have d1 : HasDerivAt (fun u => ∫ s, Dn a p s * lo (u - s)) (∫ s, Dn a p s * lo1 (u - s)) u := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (bound := Dn a p)
      (F' := fun u s => Dn a p s * lo1 (u - s)) univ_mem ?_ (loD_int h0 h1 p u) ?_ ?_
      (Dn_int h0 h1 p) ?_).2
    · exact Eventually.of_forall fun u => (loD_int h0 h1 p u).aestronglyMeasurable
    · exact (Dn_int h0 h1 p).aestronglyMeasurable.mul (lo1_cont.comp (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun s u _ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Dn_nonneg h0 h1 p s) (lo1_pos _).le)]
      refine mul_le_of_le_one_right (Dn_nonneg h0 h1 p s) ?_
      exact mul_le_one₀ (lo_lt _).le (by linarith [lo_lt (u - s)]) (by linarith [lo_pos (u - s)])
    · refine ae_of_all _ fun s u _ => ?_
      have := ((hasDerivAt_lo (u - s)).comp u ((hasDerivAt_id u).sub_const s)).const_mul (Dn a p s)
      rw [mul_one] at this
      exact this
  simp_rw [Dn_mean h0 h1 p] at d1
  refine d1.unique ?_
  refine HasDerivAt.fun_sum fun i _ => ?_
  split_ifs with h
  · have := (hasDerivAt_tl ⟨h.1.le, h.2.le⟩ (a * u)).comp u ((hasDerivAt_id u).const_mul a)
    exact (this.const_mul a).congr_deriv (by simp; ring)
  · exact hasDerivAt_const _ _

/-- The approximating coins. -/
theorem round (h0 : 0 < a) (h1 : a < 1) (p : Fin n → ℝ) (hp : IsP p) :
    ∃ (m : ℕ) (q : Fin m → ℝ), IsP q ∧ ∀ u : ℝ,
      |me (tilt q u) - a * me (tilt p (a * u))| ≤ 2 ∧
      |va (tilt q u) - a ^ 2 * va (tilt p (a * u))| ≤ 1 := by
  obtain ⟨m, s, hs⟩ := points (Dn a p) (Dn_int h0 h1 p) (Dn_nonneg h0 h1 p)
  set N : ℕ := (Finset.univ.filter fun i => p i = 1).card
  set k : ℕ := ⌊a * N⌋₊
  have hk1 : (k : ℝ) ≤ a * N := Nat.floor_le (by positivity)
  have hk2 : a * N < k + 1 := Nat.lt_floor_add_one _
  have tl0 : ∀ c, tl 0 c = 0 := fun c => by simp [tl]
  have tl1 : ∀ c, tl 1 c = 1 := fun c => by simp [tl, den]
  let q : Fin (m + k) → ℝ := Fin.append (fun i : Fin m => lo (-s i)) (fun _ : Fin k => 1)
  refine ⟨m + k, q, ?_, fun u => ⟨?_, ?_⟩⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [q, Fin.append_left]; exact ⟨(lo_pos _).le, (lo_lt _).le⟩
    · simp only [q, Fin.append_right]; norm_num
  · have e1 : me (tilt q u) = ∑ i ∈ Finset.range m, lo (u - s i) + k := by
      rw [me, Fin.sum_univ_add, ← Fin.sum_univ_eq_sum_range (fun i => lo (u - s i))]
      simp [tilt, q, lo_tl, tl1]
    have e2 : a * me (tilt p (a * u)) = (∫ t, Dn a p t * lo (u - t)) + a * N := by
      have hN : a * (N : ℝ) = ∑ i, if p i = 1 then a else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Dn_mean h0 h1, hN, me, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_lt_of_le (hp i).1 with h | h
      · simp [tilt, ← h, tl0]
      · rcases eq_or_lt_of_le (hp i).2 with h' | h'
        · simp [tilt, h', tl1]
        · simp [tilt, h, h', h'.ne]
    have h3 := round_diff _ _ (Dn_int h0 h1 p) (lo1_int.comp_sub_left u) m s hs
    simp only [tail1, abs_of_pos (lo1_pos _), total1] at h3
    rw [e1, e2]
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2]
  · have e1 : va (tilt q u) = ∑ i ∈ Finset.range m, lo1 (u - s i) := by
      rw [va, Fin.sum_univ_add, ← Fin.sum_univ_eq_sum_range (fun i => lo1 (u - s i))]
      simp [tilt, q, lo_tl, tl1, lo1]
    have e2 : a ^ 2 * va (tilt p (a * u)) = ∫ t, Dn a p t * lo1 (u - t) := by
      rw [Dn_var h0 h1, va, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_lt_of_le (hp i).1 with h | h
      · simp [tilt, ← h, tl0]
      · rcases eq_or_lt_of_le (hp i).2 with h' | h'
        · simp [tilt, h', tl1]
        · simp [tilt, h, h']
    have h3 := round_diff _ _ (Dn_int h0 h1 p) (lo2_int.comp_sub_left u) m s hs
    simp only [tail2] at h3
    rw [e1, e2]
    refine h3.trans ?_
    rw [← total1 u]
    exact integral_mono (lo2_int.comp_sub_left u).abs (lo1_int.comp_sub_left u) fun r => lo2_le _

end CF
