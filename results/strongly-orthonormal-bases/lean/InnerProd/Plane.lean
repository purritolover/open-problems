import Mathlib

/-! The plane norm: parabola arcs for `|t| ≤ a`, ellipse arcs for `a ≤ |t|`, and the coefficients
of its support functionals. -/

namespace InnerProd

/-- The norm of `(a, t)`, for `a ≥ 0`. -/
noncomputable def g (a t : ℝ) : ℝ :=
  if |t| ≤ a then (a + √(a ^ 2 + 3 * t ^ 2)) / 2 else 3 * (a ^ 2 + 3 * t ^ 2) / (8 * |t|)

/-- First coefficient of the support functional at `(a, t)`, divided by `a`. -/
noncomputable def p (a t : ℝ) : ℝ :=
  if |t| ≤ a then (1 + a / √(a ^ 2 + 3 * t ^ 2)) / (2 * a) else 3 / (4 * |t|)

/-- Second coefficient. -/
noncomputable def q (a t : ℝ) : ℝ :=
  if |t| ≤ a then 3 * t / (2 * √(a ^ 2 + 3 * t ^ 2)) else 3 / 8 * (3 - a ^ 2 / t ^ 2) * (t / |t|)

lemma g_abs (a t : ℝ) : g a |t| = g a t := by simp [g]
lemma p_abs (a t : ℝ) : p a |t| = p a t := by simp [p]
lemma q_neg (a t : ℝ) : q a (-t) = -q a t := by
  unfold q; simp only [abs_neg, neg_sq]; split_ifs <;> ring

/-- Values on the parabola part. -/
lemma valA {k s : ℝ} (hk : 0 < k) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    g (k * (3 - s ^ 2)) (2 * k * s) = 3 * k ∧
    p (k * (3 - s ^ 2)) (2 * k * s) * (k * (3 - s ^ 2)) = 3 / (3 + s ^ 2) ∧
    q (k * (3 - s ^ 2)) (2 * k * s) = 3 * s / (3 + s ^ 2) := by
  have hs : 0 < 3 - s ^ 2 := by nlinarith
  have h : |2 * k * s| ≤ k * (3 - s ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    have : 0 ≤ k * ((1 - s) * (3 + s)) := by
      apply mul_nonneg hk.le; apply mul_nonneg <;> linarith
    nlinarith
  have hr : √((k * (3 - s ^ 2)) ^ 2 + 3 * (2 * k * s) ^ 2) = k * (3 + s ^ 2) := by
    rw [show (k * (3 - s ^ 2)) ^ 2 + 3 * (2 * k * s) ^ 2 = (k * (3 + s ^ 2)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [g, ite_eq_left h, hr]; ring
  · rw [p, ite_eq_left h, hr]; field_simp; ring
  · rw [q, ite_eq_left h, hr]; field_simp

/-- Values on the ellipse part (the two formulas agree on the diagonal). -/
lemma valB {k m : ℝ} (hk : 0 < k) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    g (k * m) k = 3 * k * (m ^ 2 + 3) / 8 ∧
    p (k * m) k * (k * m) = 3 / 4 * m ∧
    q (k * m) k = 3 / 8 * (3 - m ^ 2) := by
  rcases h1.eq_or_lt with rfl | h1
  · have := valA (k := k / 2) (s := 1) (by positivity) zero_le_one le_rfl
    rw [show k / 2 * (3 - 1 ^ 2) = k * 1 by ring, show 2 * (k / 2) * 1 = k by ring] at this
    obtain ⟨a, b, c⟩ := this
    exact ⟨by rw [a]; ring, by rw [b]; norm_num, by rw [c]; norm_num⟩
  · have h : ¬ |k| ≤ k * m := by rw [abs_of_pos hk]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [g, ite_eq_right h, abs_of_pos hk]; field_simp
    · rw [p, ite_eq_right h, abs_of_pos hk]; field_simp
    · rw [q, ite_eq_right h, abs_of_pos hk]; field_simp

lemma param {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : 0 < a ∨ 0 < t) :
    (∃ k s, 0 < k ∧ 0 ≤ s ∧ s ≤ 1 ∧ a = k * (3 - s ^ 2) ∧ t = 2 * k * s) ∨
    (∃ k m, 0 < k ∧ 0 ≤ m ∧ m ≤ 1 ∧ a = k * m ∧ t = k) := by
  rcases le_total t a with hta | hta
  · left
    have ha' : 0 < a := by rcases h with h | h <;> linarith
    set r := √(a ^ 2 + 3 * t ^ 2) with hr
    have hr2 : r ^ 2 = a ^ 2 + 3 * t ^ 2 := Real.sq_sqrt (by positivity)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr1 : 2 * t ≤ r := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    refine ⟨(a + r) / 6, 3 * t / (a + r), by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · field_simp; nlinarith
    · field_simp; ring
  · right
    have ht' : 0 < t := by rcases h with h | h <;> linarith
    exact ⟨t, a / t, ht', by positivity, by rwa [div_le_one ht'], by field_simp, rfl⟩

/-- The inequality behind everything, with its equality case. -/
lemma key {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (_hy : 0 ≤ y) (hy1 : y ≤ 1) :
    8 * (x + y) ≤ (3 + x ^ 2) * (3 + y ^ 2) ∧
    (8 * (x + y) = (3 + x ^ 2) * (3 + y ^ 2) → x = 1 ∧ y = 1) := by
  have h1 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have e : (3 + x ^ 2) * (3 + y ^ 2) - 8 * (x + y) =
    (1 - x) ^ 2 * (3 + y ^ 2) + 2 * (1 + x) * (1 - y) ^ 2 + 4 * ((1 - x) * (1 - y)) := by ring
  have h2 : 0 ≤ (1 - x) ^ 2 * (3 + y ^ 2) := by positivity
  have h3 : 0 ≤ 2 * (1 + x) * (1 - y) ^ 2 := by positivity
  refine ⟨by linarith, fun h => ?_⟩
  have h4 : (1 - x) ^ 2 * (3 + y ^ 2) = 0 := by linarith
  have h5 : 2 * (1 + x) * (1 - y) ^ 2 = 0 := by linarith
  constructor
  · have : (1 - x) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · nlinarith
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · have : (1 - y) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · nlinarith
      · exact h
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

lemma g_zero : g 0 0 = 0 := by simp [g]

lemma g_pos {a t : ℝ} (ha : 0 ≤ a) (h : 0 < a ∨ t ≠ 0) : 0 < g a t := by
  rw [← g_abs]
  rcases param ha (abs_nonneg t) (h.imp id abs_pos.2) with
    ⟨k, s, hk, h0, h1, e1, e2⟩ | ⟨k, s, hk, h0, h1, e1, e2⟩
  · rw [e1, e2, (valA hk h0 h1).1]; positivity
  · rw [e1, e2, (valB hk h0 h1).1]; positivity

lemma g_nonneg {a t : ℝ} (ha : 0 ≤ a) : 0 ≤ g a t := by
  by_cases h : 0 < a ∨ t ≠ 0
  · exact (g_pos ha h).le
  · push Not at h
    rw [le_antisymm h.1 ha, h.2, g_zero]

lemma g_smul {a t : ℝ} (k : ℝ) : g (|k| * a) (k * t) = |k| * g a t := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [g]
  have hk' : 0 < |k| := abs_pos.2 hk
  have h : |k * t| ≤ |k| * a ↔ |t| ≤ a := by rw [abs_mul]; exact mul_le_mul_iff_right₀ hk'
  have e : (|k| * a) ^ 2 + 3 * (k * t) ^ 2 = |k| ^ 2 * (a ^ 2 + 3 * t ^ 2) := by
    rw [mul_pow, sq_abs]; ring
  unfold g; simp only [h, e]
  split_ifs with h'
  · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk'.le]; ring
  · have : 0 < |t| ∨ |t| = 0 := (abs_nonneg t).lt_or_eq.imp id Eq.symm
    rw [abs_mul]
    rcases this with h | h
    · field_simp
    · rw [h]; simp

/-- The support functional at a point takes the value of the norm there. -/
lemma supp_self {a t : ℝ} (ha : 0 ≤ a) : p a t * a * a + q a t * t = g a t := by
  by_cases h : 0 < a ∨ t ≠ 0
  swap
  · push Not at h
    rw [le_antisymm h.1 ha, h.2, g_zero]; simp
  have main : p a |t| * a * a + q a |t| * |t| = g a |t| := by
    rcases param ha (abs_nonneg t) (h.imp id abs_pos.2) with
      ⟨k, s, hk, h0, h1, e1, e2⟩ | ⟨k, s, hk, h0, h1, e1, e2⟩
    · obtain ⟨a1, a2, a3⟩ := valA hk h0 h1
      rw [e1, e2, a1, a2, a3]; field_simp; ring
    · obtain ⟨a1, a2, a3⟩ := valB hk h0 h1
      rw [e1, e2, a1, a2, a3]; ring
  rcases abs_choice t with h | h
  · rwa [h] at main
  · rw [g_abs, p_abs, h, q_neg] at main; linarith

/-- Signs of the coefficients, for `t ≥ 0`. -/
lemma pos_coef {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (h : 0 < a ∨ 0 < t) :
    (0 < a → 0 < p a t) ∧ 0 ≤ q a t ∧ (0 < t → 0 < q a t) := by
  rcases param ha ht h with ⟨k, s, hk, h0, h1, e1, e2⟩ | ⟨k, s, hk, h0, h1, e1, e2⟩
  · obtain ⟨a1, a2, a3⟩ := valA hk h0 h1
    rw [← e1, ← e2] at a2 a3
    refine ⟨fun h => ?_, by rw [a3]; positivity, fun h => ?_⟩
    · exact pos_of_mul_pos_left (by rw [a2]; positivity) ha
    · have : 0 < s := by
        rcases h0.eq_or_lt with h' | h'
        · rw [e2, ← h'] at h; simp at h
        · exact h'
      rw [a3]; positivity
  · obtain ⟨a1, a2, a3⟩ := valB hk h0 h1
    rw [← e1, ← e2] at a2 a3
    have : 0 < q a t := by rw [a3]; nlinarith
    refine ⟨fun h => ?_, this.le, fun _ => this⟩
    have : 0 < s := by
      rcases h0.eq_or_lt with h' | h'
      · rw [e1, ← h'] at h; simp at h
      · exact h'
    exact pos_of_mul_pos_left (by rw [a2]; positivity) ha

set_option maxHeartbeats 1000000 in
-- four cases, each with several `field_simp` and `ring` calls
lemma supp_nonneg {a t c d : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 0 < a ∨ 0 < t) :
    p a t * a * c + q a t * d ≤ g c d ∧ (p a t * a * c + q a t * d = g c d → a * d = c * t) := by
  by_cases h' : 0 < c ∨ 0 < d
  swap
  · push Not at h'
    rw [le_antisymm h'.1 hc, le_antisymm h'.2 hd, g_zero]; simp
  rcases param ha ht h with ⟨k, s, hk, h0, h1, e1, e2⟩ | ⟨k, s, hk, h0, h1, e1, e2⟩ <;>
  rcases param hc hd h' with ⟨l, m, hl, m0, m1, e3, e4⟩ | ⟨l, m, hl, m0, m1, e3, e4⟩
  · obtain ⟨-, a2, a3⟩ := valA hk h0 h1
    obtain ⟨b1, -, -⟩ := valA hl m0 m1
    rw [e1, e2, e3, e4, a2, a3, b1]
    have e : 3 * l - (3 / (3 + s ^ 2) * (l * (3 - m ^ 2)) + 3 * s / (3 + s ^ 2) * (2 * l * m))
        = 3 * l * (s - m) ^ 2 / (3 + s ^ 2) := by field_simp; ring
    have e0 : 0 ≤ 3 * l * (s - m) ^ 2 / (3 + s ^ 2) := by positivity
    refine ⟨by linarith, fun h => ?_⟩
    have : 3 * l * (s - m) ^ 2 / (3 + s ^ 2) = 0 := by linarith
    have : (s - m) = 0 := by
      have h3 : (3 + s ^ 2) ≠ 0 := by positivity
      simpa [h3, hl.ne'] using this
    rw [show s = m by linarith]; ring
  · obtain ⟨-, a2, a3⟩ := valA hk h0 h1
    obtain ⟨b1, -, -⟩ := valB hl m0 m1
    obtain ⟨k1, k2⟩ := key h0 h1 m0 m1
    rw [e1, e2, e3, e4, a2, a3, b1]
    have e : 3 * l * (m ^ 2 + 3) / 8 - (3 / (3 + s ^ 2) * (l * m) + 3 * s / (3 + s ^ 2) * l)
        = 3 * l / (8 * (3 + s ^ 2)) * ((3 + s ^ 2) * (3 + m ^ 2) - 8 * (s + m)) := by
      field_simp; ring
    have e0 : 0 < 3 * l / (8 * (3 + s ^ 2)) := by positivity
    have e5 := mul_nonneg e0.le (sub_nonneg.2 k1)
    refine ⟨by linarith, fun h => ?_⟩
    have : 3 * l / (8 * (3 + s ^ 2)) * ((3 + s ^ 2) * (3 + m ^ 2) - 8 * (s + m)) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left e0.ne'
    obtain ⟨rfl, rfl⟩ := k2 (by linarith)
    ring
  · obtain ⟨-, a2, a3⟩ := valB hk h0 h1
    obtain ⟨b1, -, -⟩ := valA hl m0 m1
    obtain ⟨k1, k2⟩ := key h0 h1 m0 m1
    rw [e1, e2, e3, e4, a2, a3, b1]
    have e : 3 * l - (3 / 4 * s * (l * (3 - m ^ 2)) + 3 / 8 * (3 - s ^ 2) * (2 * l * m))
        = 3 * l / 4 * ((4 - 3 * s - 3 * m + s * m * (s + m))) := by ring
    have e6 : 0 ≤ (1 - s) * (1 - m) := mul_nonneg (by linarith) (by linarith)
    have e7 : 4 - 3 * s - 3 * m + s * m * (s + m)
      = (1 - s) * (1 - m) * (4 + s + m) + (s - m) ^ 2 := by ring
    have e0 : 0 < 3 * l / 4 := by positivity
    have e8 : 0 ≤ (1 - s) * (1 - m) * (4 + s + m) := mul_nonneg e6 (by linarith)
    have e5 := mul_nonneg e0.le (e7 ▸ add_nonneg e8 (sq_nonneg (s - m)) :
      0 ≤ 4 - 3 * s - 3 * m + s * m * (s + m))
    refine ⟨by linarith, fun h => ?_⟩
    have := (mul_eq_zero.1 (show 3 * l / 4 * (4 - 3 * s - 3 * m + s * m * (s + m)) = 0 by
      linarith)).resolve_left e0.ne'
    have h9 : (s - m) ^ 2 = 0 := by nlinarith [sq_nonneg (s - m)]
    have h10 : s = m := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h9]
    subst h10
    have h11 : (1 - s) * (1 - s) * (4 + s + s) = 0 := by nlinarith
    have h12 : (1 - s) * (1 - s) = 0 := (mul_eq_zero.1 h11).resolve_right (by positivity)
    have : s = 1 := by nlinarith [mul_self_eq_zero.1 h12]
    subst this; ring
  · obtain ⟨-, a2, a3⟩ := valB hk h0 h1
    obtain ⟨b1, -, -⟩ := valB hl m0 m1
    rw [e1, e2, e3, e4, a2, a3, b1]
    have e : 3 * l * (m ^ 2 + 3) / 8 - (3 / 4 * s * (l * m) + 3 / 8 * (3 - s ^ 2) * l)
        = 3 * l / 8 * (s - m) ^ 2 := by ring
    have e0 : 0 ≤ 3 * l / 8 * (s - m) ^ 2 := by positivity
    refine ⟨by linarith, fun h => ?_⟩
    have : 3 * l / 8 * (s - m) ^ 2 = 0 := by linarith
    have : (s - m) = 0 := by simpa [hl.ne'] using this
    rw [show s = m by linarith]; ring

/-- Support inequality in the half plane `a ≥ 0`, with its equality case. -/
lemma supp {a t c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < a ∨ t ≠ 0) :
    p a t * a * c + q a t * d ≤ g c d ∧ (p a t * a * c + q a t * d = g c d → a * d = c * t) := by
  wlog ht : 0 ≤ t generalizing t d
  · have := @this (-t) (-d) (by simpa using h) (by linarith)
    rw [q_neg, ← p_abs, abs_neg, p_abs, ← g_abs c (-d), abs_neg, g_abs] at this
    constructor
    · linarith [this.1]
    · intro e; have := this.2 (by linarith); linarith
  have h' : 0 < a ∨ 0 < t := h.imp id fun h => lt_of_le_of_ne ht h.symm
  obtain ⟨s1, s2⟩ := supp_nonneg ha ht hc (abs_nonneg d) h'
  obtain ⟨-, q0, q1⟩ := pos_coef ha ht h'
  have hd := mul_le_mul_of_nonneg_left (le_abs_self d) q0
  rw [g_abs] at s1 s2
  refine ⟨by linarith, fun e => ?_⟩
  have e1 := s2 (by linarith)
  rcases ht.eq_or_lt with h0 | h0
  · subst h0
    have : 0 < a := by simpa using h
    have : |d| = 0 := by nlinarith
    rw [abs_eq_zero.1 this]; ring
  · have : q a t * (|d| - d) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left (q1 h0).ne'
    rw [← e1]; congr 1; linarith

/-- The partner direction `(-q, p a)` of `(a, t)`: orthogonality to it is mutual.
Here `|q|` is the distance from the axis, and the sign is carried separately. -/
lemma partner {a t : ℝ} (ha : 0 ≤ a) (h : 0 < a ∨ t ≠ 0) :
    p |q a t| (p a t * a) * (-(q a t) * a) + q |q a t| (p a t * a) * t = 0 := by
  wlog ht : 0 ≤ t generalizing t
  · have := @this (-t) (by simpa using h) (by linarith)
    rw [q_neg, abs_neg, ← p_abs a (-t), abs_neg, p_abs] at this
    linarith
  have h' : 0 < a ∨ 0 < t := h.imp id fun h => lt_of_le_of_ne ht h.symm
  rcases param ha ht h' with ⟨k, s, hk, h0, h1, e1, e2⟩ | ⟨k, s, hk, h0, h1, e1, e2⟩
  · obtain ⟨-, a2, a3⟩ := valA hk h0 h1
    rw [e1, e2, a2, a3, abs_of_nonneg (by positivity)]
    obtain ⟨-, b2, b3⟩ := valB (k := 3 / (3 + s ^ 2)) (by positivity) h0 h1
    rw [show 3 * s / (3 + s ^ 2) = 3 / (3 + s ^ 2) * s by ring, b3]
    linear_combination (-(k * (3 - s ^ 2))) * b2
  · obtain ⟨-, a2, a3⟩ := valB hk h0 h1
    have : 0 < 3 - s ^ 2 := by nlinarith
    rw [e1, e2, a2, a3, abs_of_nonneg (by positivity)]
    obtain ⟨-, b2, b3⟩ := valA (k := 3 / 8) (by positivity) h0 h1
    rw [show 2 * (3 / 8) * s = 3 / 4 * s by ring] at b2 b3
    rw [b3]
    linear_combination (-(k * s)) * b2

lemma eqB {a t : ℝ} (h : a ≤ |t|) :
    p a t = 3 / (4 * |t|) ∧ q a t = 3 / 8 * (3 - a ^ 2 / t ^ 2) * (t / |t|) := by
  rcases h.eq_or_lt with h | h
  · rcases eq_or_ne t 0 with rfl | ht
    · simp at h; subst h; simp [p, q]
    have ht' : 0 < |t| := abs_pos.2 ht
    have hr : √(a ^ 2 + 3 * t ^ 2) = 2 * |t| := by
      rw [h, sq_abs, show t ^ 2 + 3 * t ^ 2 = (2 * |t|) ^ 2 by rw [mul_pow, sq_abs]; ring]
      exact Real.sqrt_sq (by positivity)
    constructor
    · rw [p, ite_eq_left h.ge, hr, h]; field_simp; norm_num
    · rw [q, ite_eq_left h.ge, hr, h, sq_abs]; field_simp; norm_num
  · exact ⟨by rw [p, ite_eq_right (not_le.2 h)], by rw [q, ite_eq_right (not_le.2 h)]⟩

lemma glue {f fA fB : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hA : ∀ y : ℝ × ℝ, |y.2| ≤ y.1 → f y = fA y) (hB : ∀ y : ℝ × ℝ, y.1 ≤ |y.2| → f y = fB y)
    (cA : |x.2| ≤ x.1 → ContinuousAt fA x) (cB : x.1 ≤ |x.2| → ContinuousAt fB x) :
    ContinuousAt f x := by
  have clA : IsClosed {y : ℝ × ℝ | |y.2| ≤ y.1} := isClosed_le (by fun_prop) (by fun_prop)
  have clB : IsClosed {y : ℝ × ℝ | y.1 ≤ |y.2|} := isClosed_le (by fun_prop) (by fun_prop)
  have hU : {y : ℝ × ℝ | |y.2| ≤ y.1} ∪ {y : ℝ × ℝ | y.1 ≤ |y.2|} = Set.univ := by
    ext y; simpa using le_total _ _
  rw [← continuousWithinAt_univ, ← hU]
  apply ContinuousWithinAt.union
  · by_cases h : |x.2| ≤ x.1
    · exact (cA h).continuousWithinAt.congr (fun y hy => hA y hy) (hA x h)
    · exact continuousWithinAt_of_notMem_closure (by rwa [clA.closure_eq])
  · by_cases h : x.1 ≤ |x.2|
    · exact (cB h).continuousWithinAt.congr (fun y hy => hB y hy) (hB x h)
    · exact continuousWithinAt_of_notMem_closure (by rwa [clB.closure_eq])

/-- The support functional depends continuously on the point. -/
lemma coef_cont {x : ℝ × ℝ} (_ha : 0 ≤ x.1) (h : 0 < x.1 ∨ x.2 ≠ 0) :
    ContinuousAt (fun x : ℝ × ℝ => p x.1 x.2) x ∧ ContinuousAt (fun x : ℝ × ℝ => q x.1 x.2) x := by
  have hA : |x.2| ≤ x.1 → x.1 ≠ 0 ∧ √(x.1 ^ 2 + 3 * x.2 ^ 2) ≠ 0 := fun h1 => by
    have : 0 < x.1 := by
      rcases h with h | h
      · exact h
      · exact (abs_pos.2 h).trans_le h1
    exact ⟨this.ne', by positivity⟩
  have hB : x.1 ≤ |x.2| → x.2 ≠ 0 := fun h1 h2 => by
    rw [h2] at h1 h; simp at h1 h; linarith
  constructor
  · refine glue (fA := fun y => (1 + y.1 / √(y.1 ^ 2 + 3 * y.2 ^ 2)) / (2 * y.1))
      (fB := fun y => 3 / (4 * |y.2|)) (fun y hy => ite_eq_left hy) (fun y hy => (eqB hy).1) ?_ ?_
    · intro h1
      obtain ⟨h2, h3⟩ := hA h1
      have h4 : 2 * x.1 ≠ 0 := by simpa using h2
      fun_prop (disch := assumption)
    · intro h1
      have h4 : 4 * |x.2| ≠ 0 := by simpa using hB h1
      fun_prop (disch := assumption)
  · refine glue (fA := fun y => 3 * y.2 / (2 * √(y.1 ^ 2 + 3 * y.2 ^ 2)))
      (fB := fun y => 3 / 8 * (3 - y.1 ^ 2 / y.2 ^ 2) * (y.2 / |y.2|))
      (fun y hy => ite_eq_left hy) (fun y hy => (eqB hy).2) ?_ ?_
    · intro h1
      have h4 : 2 * √(x.1 ^ 2 + 3 * x.2 ^ 2) ≠ 0 := by simpa using (hA h1).2
      fun_prop (disch := assumption)
    · intro h1
      have h4 : |x.2| ≠ 0 := by simpa using hB h1
      have h5 : x.2 ^ 2 ≠ 0 := by simpa using hB h1
      fun_prop (disch := assumption)

end InnerProd
