import Mathlib

open Finset

namespace CF

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- number of heads -/
def cnt (ω : ι → Bool) : ℕ := ∑ i, if ω i then 1 else 0

/-- probability of an outcome -/
noncomputable def wt (p : ι → ℝ) (ω : ι → Bool) : ℝ := ∏ i, if ω i then p i else 1 - p i

/-- expectation of a function of the number of heads -/
noncomputable def Ex (p : ι → ℝ) (f : ℕ → ℝ) : ℝ := ∑ ω, wt p ω * f (cnt ω)

/-- all entries are probabilities -/
def IsP (p : ι → ℝ) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

noncomputable def den (x c : ℝ) : ℝ := 1 - x + x * Real.exp c
noncomputable def tl (x c : ℝ) : ℝ := x * Real.exp c / den x c
noncomputable def tilt (p : ι → ℝ) (c : ℝ) : ι → ℝ := fun i => tl (p i) c
noncomputable def me (p : ι → ℝ) : ℝ := ∑ i, p i
noncomputable def va (p : ι → ℝ) : ℝ := ∑ i, p i * (1 - p i)
noncomputable def Lg (p : ι → ℝ) (c : ℝ) : ℝ := ∑ i, Real.log (den (p i) c)

theorem den_pos {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (c : ℝ) : 0 < den x c := by
  unfold den
  rcases eq_or_lt_of_le h.1 with h0 | h0
  · rw [← h0]; norm_num
  · have := mul_pos h0 (Real.exp_pos c); linarith [h.2]

theorem tl_mem {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (c : ℝ) : 0 ≤ tl x c ∧ tl x c ≤ 1 := by
  have hd := den_pos h c
  refine ⟨div_nonneg (mul_nonneg h.1 (Real.exp_pos c).le) hd.le, ?_⟩
  rw [tl, div_le_one hd, den]; linarith [h.2]

theorem one_sub_tl {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (c : ℝ) : 1 - tl x c = (1 - x) / den x c := by
  have hd := (den_pos h c).ne'
  rw [tl, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd, den]; ring

theorem tilt_isP {p : ι → ℝ} (h : IsP p) (c : ℝ) : IsP (tilt p c) := fun i => tl_mem (h i) c

theorem tl_zero (x : ℝ) : tl x 0 = x := by simp [tl, den]
theorem tilt_zero (p : ι → ℝ) : tilt p 0 = p := by funext i; exact tl_zero _

theorem tl_tl {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (c d : ℝ) : tl (tl x c) d = tl x (c + d) := by
  have h1 := (den_pos h c).ne'
  have h2 := (den_pos h (c + d)).ne'
  have h3 := (den_pos (tl_mem h c) d).ne'
  have e : den (tl x c) d = den x (c + d) / den x c := by
    rw [den, one_sub_tl h, tl, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1, mul_right_comm,
      div_mul_cancel₀ _ h1, den, Real.exp_add]; ring
  rw [tl, e, tl, tl, Real.exp_add]; field_simp

theorem tilt_tilt {p : ι → ℝ} (h : IsP p) (c d : ℝ) : tilt (tilt p c) d = tilt p (c + d) := by
  funext i; exact tl_tl (h i) c d

theorem wt_nonneg {p : ι → ℝ} (h : IsP p) (ω : ι → Bool) : 0 ≤ wt p ω :=
  prod_nonneg fun i _ => by split_ifs; exacts [(h i).1, by linarith [(h i).2]]

theorem gen (p : ι → ℝ) (z : ℂ) :
    ∑ ω, (wt p ω : ℂ) * z ^ cnt ω = ∏ i, (1 - (p i : ℂ) + p i * z) := by
  have : ∀ i, (1 - (p i : ℂ) + p i * z) = ∑ b : Bool, if b then (p i : ℂ) * z else 1 - p i := by
    intro i; simp; ring
  simp_rw [this]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  rw [wt, cnt, Complex.ofReal_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases ω i <;> simp

theorem genR (p : ι → ℝ) (z : ℝ) : Ex p (fun k => z ^ k) = ∏ i, (1 - p i + p i * z) := by
  have := gen p (z : ℂ)
  unfold Ex
  exact_mod_cast this

theorem sum_wt (p : ι → ℝ) : ∑ ω, wt p ω = 1 := by
  have := genR p 1
  simpa [Ex] using this

theorem Lg_exp {p : ι → ℝ} (h : IsP p) (c : ℝ) : Real.exp (Lg p c) = ∏ i, den (p i) c := by
  rw [Lg, Real.exp_sum]; exact prod_congr rfl fun i _ => Real.exp_log (den_pos (h i) c)

theorem wt_tilt {p : ι → ℝ} (h : IsP p) (c : ℝ) (ω : ι → Bool) :
    wt p ω = Real.exp (Lg p c) * Real.exp (-(c * cnt ω)) * wt (tilt p c) ω := by
  have : Real.exp (-(c * cnt ω)) = ∏ i, if ω i then Real.exp (-c) else 1 := by
    rw [cnt, Nat.cast_sum, mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    cases ω i <;> simp
  rw [Lg_exp h, this, wt, wt, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hd := (den_pos (h i) c).ne'
  have he := (Real.exp_pos c).ne'
  cases ω i
  · simp only [tilt, one_sub_tl (h i)]; simp; field_simp
  · simp only [tilt, tl]; simp only [if_true]; rw [Real.exp_neg]; field_simp

theorem Ex_tilt {p : ι → ℝ} (h : IsP p) (c : ℝ) (f : ℕ → ℝ) :
    Ex p f = Real.exp (Lg p c) * Ex (tilt p c) (fun k => Real.exp (-(c * k)) * f k) := by
  rw [Ex, Ex, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [wt_tilt h c]; ring

theorem Ex_mono {p : ι → ℝ} (h : IsP p) {f g : ℕ → ℝ} (H : ∀ k, f k ≤ g k) : Ex p f ≤ Ex p g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (H _) (wt_nonneg h ω)

theorem Ex_const (p : ι → ℝ) (c : ℝ) : Ex p (fun _ => c) = c := by
  rw [Ex, ← sum_mul, sum_wt, one_mul]

theorem Ex_add (p : ι → ℝ) (f g : ℕ → ℝ) : Ex p (fun k => f k + g k) = Ex p f + Ex p g := by
  simp [Ex, mul_add, sum_add_distrib]

theorem Ex_sub (p : ι → ℝ) (f g : ℕ → ℝ) : Ex p (fun k => f k - g k) = Ex p f - Ex p g := by
  simp [Ex, mul_sub, sum_sub_distrib]

theorem Ex_mul (p : ι → ℝ) (c : ℝ) (f : ℕ → ℝ) : Ex p (fun k => c * f k) = c * Ex p f := by
  rw [Ex, Ex, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem Ex_exp {p : ι → ℝ} (h : IsP p) (c : ℝ) :
    Ex p (fun k => Real.exp (c * k)) = Real.exp (Lg p c) := by
  rw [Ex_tilt h c]
  simp only [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Ex_const, mul_one]

/-- The law of the number of heads, on `ℤ`. -/
noncomputable def pm (p : ι → ℝ) (k : ℤ) : ℝ := Ex p (fun j => if (j : ℤ) = k then 1 else 0)

theorem pm_nonneg {p : ι → ℝ} (h : IsP p) (k : ℤ) : 0 ≤ pm p k :=
  sum_nonneg fun ω _ => mul_nonneg (wt_nonneg h ω) (by dsimp only; split_ifs <;> norm_num)

theorem hasDerivAt_den (x c : ℝ) : HasDerivAt (den x) (x * Real.exp c) c :=
  ((Real.hasDerivAt_exp c).const_mul x).const_add _

theorem hasDerivAt_tl {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (c : ℝ) :
    HasDerivAt (tl x) (tl x c * (1 - tl x c)) c := by
  have hd := (den_pos h c).ne'
  have := ((Real.hasDerivAt_exp c).const_mul x).div (hasDerivAt_den x c) hd
  refine this.congr_deriv ?_
  rw [one_sub_tl h, tl, div_mul_div_comm, sq (den x c)]
  congr 1
  unfold den; ring

theorem hasDerivAt_Lg {p : ι → ℝ} (h : IsP p) (c : ℝ) :
    HasDerivAt (Lg p) (me (tilt p c)) c := by
  have : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun c => Real.log (den (p i) c)) (tl (p i) c) c :=
    fun i _ => (hasDerivAt_den _ c).log (den_pos (h i) c).ne'
  exact HasDerivAt.fun_sum this

theorem hasDerivAt_me {p : ι → ℝ} (h : IsP p) (c : ℝ) :
    HasDerivAt (fun c => me (tilt p c)) (va (tilt p c)) c :=
  HasDerivAt.fun_sum fun i _ => hasDerivAt_tl (h i) c

theorem va_nonneg {p : ι → ℝ} (h : IsP p) : 0 ≤ va p :=
  sum_nonneg fun i _ => mul_nonneg (h i).1 (by linarith [(h i).2])

theorem den_ge {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) (s : ℝ) :
    Real.exp s ≤ Real.exp |s| * den x s ^ 2 := by
  have hs := Real.exp_pos s
  rcases le_total 0 s with h0 | h0
  · rw [abs_of_nonneg h0]
    have h1 : 1 ≤ den x s := by
      unfold den; nlinarith [Real.one_le_exp h0, h.1]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 2)) hs.le]
  · rw [abs_of_nonpos h0]
    have h1 : Real.exp s ≤ den x s := by
      unfold den; nlinarith [Real.exp_le_one_iff.2 h0, h.2]
    have h2 : Real.exp s ^ 2 ≤ den x s ^ 2 := pow_le_pow_left₀ hs.le h1 2
    have h3 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp s = Real.exp (-s) * Real.exp s ^ 2 := by rw [sq, ← mul_assoc, h3, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

theorem va_tilt_le {p : ι → ℝ} (h : IsP p) (c s : ℝ) :
    va (tilt p (c + s)) ≤ Real.exp |s| * va (tilt p c) := by
  rw [← tilt_tilt h, va, va, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h' := tilt_isP h c i
  set x := tilt p c i
  change tl x s * (1 - tl x s) ≤ _
  have hd := den_pos h' s
  rw [one_sub_tl h', tl, div_mul_div_comm, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (den_ge h' s) (mul_nonneg h'.1 (sub_nonneg.2 h'.2))
  nlinarith

end CF
