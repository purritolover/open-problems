import InnerProd.Plane

/-! The rotated norm on `H × ℝ`, for a real inner product space `H`. -/

namespace InnerProd

open Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The norm. -/
noncomputable def N (x : H × ℝ) : ℝ := g ‖x.1‖ x.2

/-- The support functional at `x`. -/
noncomputable def Φ (x : H × ℝ) : H × ℝ →ₗ[ℝ] ℝ :=
  p ‖x.1‖ x.2 • ((innerₛₗ ℝ x.1).comp (LinearMap.fst ℝ H ℝ)) + q ‖x.1‖ x.2 • LinearMap.snd ℝ H ℝ

lemma Φ_apply (x w : H × ℝ) :
    Φ x w = p ‖x.1‖ x.2 * inner ℝ x.1 w.1 + q ‖x.1‖ x.2 * w.2 := by simp [Φ]

omit [InnerProductSpace ℝ H] in
lemma ne_iff {x : H × ℝ} : x ≠ 0 ↔ 0 < ‖x.1‖ ∨ x.2 ≠ 0 := by
  rw [norm_pos_iff, Ne, Prod.ext_iff, not_and_or]; rfl

omit [InnerProductSpace ℝ H] in
lemma N_zero : N (0 : H × ℝ) = 0 := by simp [N, g_zero]
omit [InnerProductSpace ℝ H] in
lemma N_nonneg (x : H × ℝ) : 0 ≤ N x := g_nonneg (norm_nonneg _)
omit [InnerProductSpace ℝ H] in
lemma N_pos {x : H × ℝ} (h : x ≠ 0) : 0 < N x := g_pos (norm_nonneg _) (ne_iff.1 h)

lemma N_smul (k : ℝ) (x : H × ℝ) : N (k • x) = |k| * N x := by
  simp only [N, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul, g_smul]

lemma Φ_self (x : H × ℝ) : Φ x x = N x := by
  rw [Φ_apply, real_inner_self_eq_norm_sq, N, ← supp_self (norm_nonneg _)]; ring

lemma p_pos {a t : ℝ} (ha : 0 < a) : 0 < p a t := by
  rw [← p_abs]; exact (pos_coef ha.le (abs_nonneg t) (Or.inl ha)).1 ha

lemma Φ_supp (x w : H × ℝ) : Φ x w ≤ N w ∧ (Φ x w = N w → N x • w = N w • x) := by
  by_cases hx : x = 0
  · subst hx
    have : Φ (0 : H × ℝ) w = 0 := by simp [Φ_apply, q]
    rw [this]
    exact ⟨N_nonneg w, fun h => by simp [N_zero]⟩
  have hx' := ne_iff.1 hx
  obtain ⟨s1, s2⟩ := supp (d := w.2) (norm_nonneg x.1) (norm_nonneg w.1) hx'
  have hc := real_inner_le_norm x.1 w.1
  have main : ∀ c d : ℝ, c ≠ 0 → c • w = d • x → Φ x w = N w → N x • w = N w • x := by
    intro c d hc h e
    have h2 := congrArg (Φ x) h
    simp only [map_smul, Φ_self, e, smul_eq_mul] at h2
    apply smul_right_injective _ hc
    simp only
    rw [smul_comm c (N x) w, h, smul_smul, smul_smul, h2, mul_comm]
  rcases (norm_nonneg x.1).eq_or_lt with h0 | h0
  · have hx1 : x.1 = 0 := norm_eq_zero.1 h0.symm
    have ht : x.2 ≠ 0 := by simpa [hx1] using hx'
    have e : Φ x w = p ‖x.1‖ x.2 * ‖x.1‖ * ‖w.1‖ + q ‖x.1‖ x.2 * w.2 := by
      rw [Φ_apply, hx1]; simp
    rw [e]
    refine ⟨s1, fun h => main x.2 w.2 ht ?_ (e.trans h)⟩
    have h1 := s2 h
    rw [← h0, zero_mul] at h1
    have h2 : w.1 = 0 := norm_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_right ht)
    ext1
    · simp [h2, hx1]
    · simp [mul_comm]
  · have hp := p_pos (t := x.2) h0
    have h3 := mul_le_mul_of_nonneg_left hc hp.le
    rw [Φ_apply]
    refine ⟨by unfold N; linarith, fun h => ?_⟩
    have e : Φ x w = N w := by rw [Φ_apply]; exact h
    unfold N at h
    have h1 := s2 (by linarith)
    have h4 : p ‖x.1‖ x.2 * (‖x.1‖ * ‖w.1‖ - inner ℝ x.1 w.1) = 0 := by linarith
    have h5 : inner ℝ x.1 w.1 = ‖x.1‖ * ‖w.1‖ := by
      linarith [(mul_eq_zero.1 h4).resolve_left hp.ne']
    refine main ‖x.1‖ ‖w.1‖ h0.ne' ?_ e
    ext1
    · exact (inner_eq_norm_mul_iff_real.1 h5).symm
    · simpa using h1

lemma N_add (x y : H × ℝ) : N (x + y) ≤ N x + N y := by
  rw [← Φ_self, map_add]; exact add_le_add (Φ_supp _ _).1 (Φ_supp _ _).1

/-- Strict convexity: equality in the triangle inequality only for proportional vectors. -/
lemma N_add_eq {x y : H × ℝ} (h : N (x + y) = N x + N y) : N x • y = N y • x := by
  by_cases h0 : x + y = 0
  · rw [h0, N_zero] at h
    rw [show N x = 0 by linarith [N_nonneg x, N_nonneg y],
      show N y = 0 by linarith [N_nonneg x, N_nonneg y]]; simp
  have h1 := h
  rw [← Φ_self, map_add] at h1
  have a := Φ_supp (x + y) x
  have b := Φ_supp (x + y) y
  have a' := a.2 (by linarith [a.1, b.1])
  have b' := b.2 (by linarith [a.1, b.1])
  apply smul_right_injective _ (N_pos h0).ne'
  simp only
  rw [smul_comm (N (x + y)) (N x) y, b', smul_comm (N (x + y)) (N y) x, a', smul_comm]

/-- A vector is strictly shorter than its sum with a nonzero vector killed by its support
functional. -/
lemma N_lt {x w : H × ℝ} (hx : x ≠ 0) (hw : w ≠ 0) (h : Φ x w = 0) : N x < N (x + w) := by
  have h1 := Φ_supp x (x + w)
  rw [map_add, h, add_zero, Φ_self] at h1
  refine lt_of_le_of_ne h1.1 fun e => hw ?_
  have := h1.2 e
  rw [← e] at this
  simpa using smul_right_injective _ (N_pos hx).ne' this

/-- Smoothness. -/
lemma N_diff [FiniteDimensional ℝ H] {x : H × ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun x : H × ℝ => N x) x := by
  have hc := coef_cont (x := (‖x.1‖, x.2)) (norm_nonneg _) (ne_iff.1 hx)
  have hm : ContinuousAt (fun y : H × ℝ => (‖y.1‖, y.2)) x := by fun_prop
  have cp : ContinuousAt (fun y : H × ℝ => p ‖y.1‖ y.2) x :=
    ContinuousAt.comp (g := fun z : ℝ × ℝ => p z.1 z.2) (f := fun y : H × ℝ => (‖y.1‖, y.2)) hc.1 hm
  have cq : ContinuousAt (fun y : H × ℝ => q ‖y.1‖ y.2) x :=
    ContinuousAt.comp (g := fun z : ℝ × ℝ => q z.1 z.2) (f := fun y : H × ℝ => (‖y.1‖, y.2)) hc.2 hm
  have key : HasFDerivAt (fun x : H × ℝ => N x) (LinearMap.toContinuousLinearMap (Φ x)) x := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have e1 : ∀ᶠ y in 𝓝 x, ‖p ‖y.1‖ y.2 • y.1 - p ‖x.1‖ x.2 • x.1‖ < ε / 2 := by
      have : ContinuousAt (fun y : H × ℝ => p ‖y.1‖ y.2 • y.1) x := cp.smul continuousAt_fst
      simpa [dist_eq_norm] using Metric.tendsto_nhds.1 this (ε / 2) (by positivity)
    have e2 : ∀ᶠ y in 𝓝 x, |q ‖y.1‖ y.2 - q ‖x.1‖ x.2| < ε / 2 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 cq (ε / 2) (by positivity)
    filter_upwards [e1, e2] with y h1 h2
    have l1 := (Φ_supp x y).1
    have l2 := (Φ_supp y x).1
    have s1 := Φ_self x
    have s2 := Φ_self y
    have d : Φ y (y - x) - Φ x (y - x) = inner ℝ (p ‖y.1‖ y.2 • y.1 - p ‖x.1‖ x.2 • x.1) (y - x).1
        + (q ‖y.1‖ y.2 - q ‖x.1‖ x.2) * (y - x).2 := by
      rw [Φ_apply, Φ_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
    have b1 := real_inner_le_norm (p ‖y.1‖ y.2 • y.1 - p ‖x.1‖ x.2 • x.1) (y - x).1
    have b2 := le_abs_self ((q ‖y.1‖ y.2 - q ‖x.1‖ x.2) * (y - x).2)
    rw [abs_mul] at b2
    have n1 : ‖(y - x).1‖ ≤ ‖y - x‖ := norm_fst_le _
    have n2 : |(y - x).2| ≤ ‖y - x‖ := norm_snd_le (y - x)
    have c1 := mul_le_mul h1.le n1 (norm_nonneg _) (by positivity)
    have c2 := mul_le_mul h2.le n2 (abs_nonneg _) (by positivity)
    simp only [LinearMap.coe_toContinuousLinearMap']
    rw [map_sub] at d ⊢
    rw [map_sub] at d
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [norm_nonneg (y - x)]
  exact key.differentiableAt

omit [InnerProductSpace ℝ H] in
/-- The parallelogram law fails. -/
lemma no_parallelogram {e : H} (he : ‖e‖ = 1) :
    N ((e, 0) + (0, 1) : H × ℝ) ^ 2 + N ((e, 0) - (0, 1) : H × ℝ) ^ 2 ≠
      2 * (N ((e, 0) : H × ℝ) ^ 2 + N ((0, 1) : H × ℝ) ^ 2) := by
  have h : √(1 + 3 : ℝ) = 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  norm_num [N, g, he, h]

/-- Through every unit vector passes a family of unit vectors, biorthogonal to a family of
functionals `ψ i`, such that adding to `b i` any nonzero vector killed by `ψ i` increases the
norm. -/
lemma exists_family {m : ℕ} (hd : Module.finrank ℝ H = m + 1) (x : H × ℝ) (hx : N x = 1) :
    ∃ b : Option (Fin (m + 1)) → H × ℝ, ∃ ψ : Option (Fin (m + 1)) → (H × ℝ →ₗ[ℝ] ℝ),
      b (some 0) = x ∧ (∀ i, N (b i) = 1) ∧ (∀ i j, ψ i (b j) = if i = j then 1 else 0) ∧
      ∀ i w, w ≠ 0 → ψ i w = 0 → 1 < N (b i + w) := by
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial H := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hx0 : x ≠ 0 := by rintro rfl; simp [N_zero] at hx
  obtain ⟨e, he, hxe⟩ : ∃ e : H, ‖e‖ = 1 ∧ x.1 = ‖x.1‖ • e := by
    by_cases h : x.1 = 0
    · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
      exact ⟨e, he, by simp [h]⟩
    · have h' := norm_ne_zero_iff.2 h
      exact ⟨‖x.1‖⁻¹ • x.1, by rw [norm_smul]; simp [h'], by rw [smul_smul]; simp [h']⟩
  obtain ⟨f, hf⟩ : ∃ f : OrthonormalBasis (Fin (m + 1)) ℝ H, f 0 = e := by
    have ho : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict fun _ => e) := by
      constructor
      · intro i; exact he
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    obtain ⟨f, hf⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simpa using hd)
    exact ⟨f, hf 0 rfl⟩
  have fo : ∀ i j, inner ℝ (f i) (f j) = if i = j then (1 : ℝ) else 0 := f.inner_eq_ite
  set a := ‖x.1‖ with ha
  set t := x.2 with ht
  set A := p a t * a with hA
  set Q := q a t with hQ
  have hxt : x = (a • e, t) := Prod.ext hxe rfl
  have self := supp_self (t := t) (norm_nonneg x.1)
  rw [← ha, ← hA, ← hQ] at self
  have hx' : A * a + Q * t = 1 := by rw [self]; exact hx
  set z0 : H × ℝ := (-Q • e, A) with hz0
  have z0n : z0 ≠ 0 := by
    intro h
    have h1 : -Q • e = 0 := congrArg Prod.fst h
    have h2 : A = 0 := congrArg Prod.snd h
    have h3 : Q = 0 := by
      have := congrArg norm h1
      rw [norm_smul, he] at this; simpa using this
    rw [h2, h3] at hx'; simp at hx'
  have hNz := N_pos z0n
  set z : H × ℝ := (N z0)⁻¹ • z0 with hz
  have Nz : N z = 1 := by rw [hz, N_smul, abs_of_pos (inv_pos.2 hNz), inv_mul_cancel₀ hNz.ne']
  have nz0 : ‖z0.1‖ = |Q| := by rw [hz0]; simp [norm_smul, he]
  -- the functional of `x`
  have Φx : ∀ w, Φ x w = A * inner ℝ e w.1 + Q * w.2 := by
    intro w
    have h1 : inner ℝ x.1 w.1 = a * inner ℝ e w.1 := by
      conv_lhs => rw [hxe]
      exact real_inner_smul_left _ _ _
    rw [Φ_apply, h1, ← ha, ← ht]; ring
  have Φz0 : ∀ w, Φ z0 w = p |Q| A * (-Q * inner ℝ e w.1) + q |Q| A * w.2 := by
    intro w
    rw [Φ_apply, nz0, hz0]; simp only [real_inner_smul_left]
  have par : Φ z0 x = 0 := by
    have := partner (norm_nonneg x.1) (ne_iff.1 hx0)
    rw [← ha, ← ht, ← hQ, ← hA] at this
    rw [Φz0, hxt]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    linear_combination this
  have hy : ∀ i w, Φ ((f i, 0) : H × ℝ) w = inner ℝ (f i) w.1 := by
    intro i w; rw [Φ_apply]; norm_num [p, q]
  have Ny : ∀ i, N ((f i, 0) : H × ℝ) = 1 := by intro i; norm_num [N, g]
  have fe : ∀ i, i ≠ 0 → inner ℝ e (f i) = (0 : ℝ) := by
    intro i hi; rw [← hf, fo, ite_eq_right hi.symm]
  have ef : ∀ i, i ≠ 0 → inner ℝ (f i) e = (0 : ℝ) := by
    intro i hi; rw [← hf, fo, ite_eq_right hi]
  have ee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have lt_of : ∀ (v : H × ℝ), N v = 1 → ∀ w, w ≠ 0 → Φ v w = 0 → 1 < N (v + w) := by
    intro v hv w hw h
    have : v ≠ 0 := by rintro rfl; simp [N_zero] at hv
    simpa [hv] using N_lt this hw h
  refine ⟨fun i => i.elim z fun i => if i = 0 then x else (f i, 0),
    fun i => i.elim (Φ z0) fun i => if i = 0 then Φ x else Φ (f i, 0), by simp, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact Nz
    · by_cases hi : i = 0
      · simpa [hi] using hx
      · simpa [hi] using Ny i
  · rintro (_ | i) (_ | j)
    · simp [hz, Φ_self, hNz.ne']
    · by_cases hj : j = 0
      · simpa [hj] using par
      · simp [hj, Φz0, fe j hj]
    · by_cases hi : i = 0
      · have h0 : Φ x z0 = 0 := by
          rw [Φx, hz0]; simp only [real_inner_smul_right, ee]; ring
        simp [hi, hz, h0]
      · simp [hi, hy, hz, hz0, real_inner_smul_right, ef i hi]
    · by_cases hi : i = 0 <;> by_cases hj : j = 0
      · simp [hi, hj, Φ_self, hx]
      · simp [hi, hj, Φx, fe j hj, Ne.symm hj]
      · simp [hi, hj, hy, hxt, real_inner_smul_right, ef i hi]
      · simp [hi, hj, hy, fo]
  · rintro (_ | i) w hw h
    · have h1 := N_lt z0n (w := N z0 • w) (smul_ne_zero hNz.ne' hw) (by simpa using Or.inr h)
      have h2 : z + w = (N z0)⁻¹ • (z0 + N z0 • w) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hNz.ne', one_smul]
      show 1 < N (z + w)
      rw [h2, N_smul, abs_of_pos (inv_pos.2 hNz), inv_mul_eq_div, one_lt_div hNz]
      exact h1
    · by_cases hi : i = 0
      · simp only [hi, Option.elim, ite_true] at h ⊢
        exact lt_of x hx w hw h
      · simp only [hi, Option.elim, ite_false] at h ⊢
        exact lt_of _ (Ny i) w hw h

end InnerProd
