import Mathlib
/-! Cosine transform on `ZMod M`, for real even functions. -/
open Finset
namespace Equi
variable {M : ℕ} [NeZero M]

/-- `co x = cos (2πx/M)`, `si x = sin (2πx/M)`. -/
noncomputable def co (x : ZMod M) : ℝ := (ZMod.stdAddChar x : ℂ).re
noncomputable def si (x : ZMod M) : ℝ := (ZMod.stdAddChar x : ℂ).im

@[simp] lemma co_zero : co (0 : ZMod M) = 1 := by simp [co]
@[simp] lemma si_zero : si (0 : ZMod M) = 0 := by simp [si]
@[simp] lemma co_neg (x : ZMod M) : co (-x) = co x := by
  simp [co, AddChar.map_neg_eq_conj]
@[simp] lemma si_neg (x : ZMod M) : si (-x) = - si x := by
  simp [si, AddChar.map_neg_eq_conj]
lemma co_add (x y : ZMod M) : co (x + y) = co x * co y - si x * si y := by
  simp [co, si, AddChar.map_add_eq_mul]
lemma si_add (x y : ZMod M) : si (x + y) = co x * si y + si x * co y := by
  simp [co, si, AddChar.map_add_eq_mul]
lemma co_sub (x y : ZMod M) : co (x - y) = co x * co y + si x * si y := by
  rw [sub_eq_add_neg, co_add]; simp
lemma co_sq_add (x : ZMod M) : co x ^ 2 + si x ^ 2 = 1 := by
  have := co_sub x x; simp at this; nlinarith
lemma abs_co_le (x : ZMod M) : |co x| ≤ 1 := by
  rw [abs_le]; constructor <;> nlinarith [co_sq_add x, sq_nonneg (si x)]
lemma co_mul (x y : ZMod M) : co x * co y = (co (x + y) + co (x - y)) / 2 := by
  rw [co_add, co_sub]; ring

lemma sum_co (k : ZMod M) : ∑ j, co (j * k) = if k = 0 then (M : ℝ) else 0 := by
  have h := AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar M)
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum] at h2
  unfold co
  rw [h2]; split_ifs <;> simp

/-- The cosine transform. -/
noncomputable def T (h : ZMod M → ℝ) (k : ZMod M) : ℝ := ∑ j, h j * co (j * k)

def Even' (h : ZMod M → ℝ) : Prop := ∀ j, h (-j) = h j

lemma T_even (h : ZMod M → ℝ) : Even' (T h) := fun k => by simp [T]
lemma T_zero (h : ZMod M → ℝ) : T h 0 = ∑ j, h j := by simp [T]
lemma T_add (f h : ZMod M → ℝ) (k) : T (fun j => f j + h j) k = T f k + T h k := by
  simp [T, add_mul, sum_add_distrib]
lemma T_sub (f h : ZMod M → ℝ) (k) : T (fun j => f j - h j) k = T f k - T h k := by
  simp [T, sub_mul, sum_sub_distrib]
lemma T_smul (a : ℝ) (h : ZMod M → ℝ) (k) : T (fun j => a * h j) k = a * T h k := by
  simp [T, mul_sum, mul_assoc]
lemma T_const (a : ℝ) (k : ZMod M) : T (fun _ => a) k = if k = 0 then a * M else 0 := by
  simp only [T, ← mul_sum, sum_co]; split_ifs <;> simp
lemma T_delta (a : ℝ) (k : ZMod M) : T (fun j => if j = 0 then a else 0) k = a := by
  simp [T]

lemma sum_co_co (k l : ZMod M) : ∑ j, co (j * l) * co (j * k)
    = ((if l = -k then (M : ℝ) else 0) + (if l = k then (M : ℝ) else 0)) / 2 := by
  have : ∀ j : ZMod M, co (j * l) * co (j * k) = (co (j * (l + k)) + co (j * (l - k))) / 2 := by
    intro j; rw [co_mul, mul_add, mul_sub]
  simp only [this, ← sum_div, sum_add_distrib, sum_co, sub_eq_zero, add_eq_zero_iff_eq_neg]

lemma T_T {a : ZMod M → ℝ} (ha : Even' a) (k : ZMod M) : T (T a) k = M * a k := by
  have h1 : T (T a) k = ∑ l, a l * ∑ j, co (j * l) * co (j * k) := by
    simp only [T, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm l j]; ring
  rw [h1]; simp only [sum_co_co]
  have : ∀ l, a l * (((if l = -k then (M : ℝ) else 0) + (if l = k then (M : ℝ) else 0)) / 2)
     = (if l = -k then a l * M / 2 else 0) + (if l = k then a l * M / 2 else 0) := by
    intro l; split_ifs <;> ring
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ha k]; ring

lemma parseval {a : ZMod M → ℝ} (ha : Even' a) : ∑ j, T a j ^ 2 = M * ∑ k, a k ^ 2 := by
  have : ∑ j, T a j ^ 2 = ∑ k, a k * T (T a) k := by
    simp only [sq]
    conv_lhs => enter [2, j, 2]; rw [T]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [T, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm k j]; ring
  rw [this, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [T_T ha]; ring

/-- Products of even functions with nonnegative transform have nonnegative transform. -/
lemma T_mul_nonneg {u v : ZMod M → ℝ} (hu : Even' u)
    (hu' : ∀ k, 0 ≤ T u k) (hv' : ∀ k, 0 ≤ T v k) (k) : 0 ≤ T (fun j => u j * v j) k := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have key : M * T (fun j => u j * v j) k = ∑ l, T u l * ((T v (l + k) + T v (l - k)) / 2) := by
    have h1 : M * T (fun j => u j * v j) k = ∑ j, T (T u) j * v j * co (j * k) := by
      rw [T, mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [T_T hu]; ring
    rw [h1]
    conv_lhs => enter [2, j]; rw [T, sum_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [T, ← sum_add_distrib, sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have := co_mul (j * l) (j * k)
    rw [← mul_add, ← mul_sub] at this
    rw [mul_comm l j]
    linear_combination (∑ x, u x * co (x * l)) * v j * this
  have : 0 ≤ M * T (fun j => u j * v j) k := by
    rw [key]; exact sum_nonneg fun l _ => mul_nonneg (hu' l) (by linarith [hv' (l + k), hv' (l - k)])
  exact nonneg_of_mul_nonneg_right this hM

lemma abs_T_le {h : ZMod M → ℝ} (hh : ∀ j, 0 ≤ h j) (k) : |T h k| ≤ ∑ j, h j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hh j)]
  exact mul_le_of_le_one_right (hh j) (abs_co_le _)

lemma continuous_T (k : ZMod M) : Continuous fun h : ZMod M → ℝ => T h k := by
  unfold T; fun_prop
end Equi
