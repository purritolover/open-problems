import Heis.Model

/-! # Bounded functionals and the vanishing of the tensor product with twisted `ℓ¹` -/

set_option linter.unusedSectionVars false

universe u

namespace Twist

variable (ζ : ℂ) (hζ : ‖ζ‖ = 1)

section conv

lemma δ_norm (p : ℤ × ℤ) : ‖δ p‖ = 1 := by
  rw [δ, lp.norm_single (by simp)]; simp

lemma sum_δ (b : L1) : HasSum (fun g => b g • δ g) b := by
  have := lp.hasSum_single (p := 1) (by simp) b
  convert! this using 2 with g
  ext r
  change b g * δ g r = (lp.single 1 g (b g) : L1) r
  rw [δ_apply, lp.single_apply]
  by_cases h : r = g
  · subst h; simp
  · simp [h]

lemma conv_summable (b u : L1) : Summable fun g => b g • Lt ζ hζ g u := by
  refine Summable.of_norm ?_
  simp only [norm_smul, LinearIsometry.norm_map]
  exact ((mem1 _).1 (lp.memℓp b)).mul_right _

/-- twisted convolution `b * u` -/
noncomputable def conv : L1 →L[ℂ] L1 →L[ℂ] L1 :=
  LinearMap.mkContinuous₂
    { toFun := fun b =>
        { toFun := fun u => ∑' g, b g • Lt ζ hζ g u
          map_add' := fun u v => by
            simp only [map_add, smul_add]
            exact (conv_summable ζ hζ b u).tsum_add (conv_summable ζ hζ b v)
          map_smul' := fun c u => by
            simp only [map_smul, RingHom.id_apply, smul_comm _ c]
            exact (conv_summable ζ hζ b u).tsum_const_smul c }
      map_add' := fun b c => by
        ext1 u
        change ∑' g, (b g + c g) • Lt ζ hζ g u = ∑' g, b g • Lt ζ hζ g u + ∑' g, c g • Lt ζ hζ g u
        simp only [add_smul]
        exact (conv_summable ζ hζ b u).tsum_add (conv_summable ζ hζ c u)
      map_smul' := fun z b => by
        ext1 u
        change ∑' g, (z * b g) • Lt ζ hζ g u = z • ∑' g, b g • Lt ζ hζ g u
        simp only [mul_smul]
        exact (conv_summable ζ hζ b u).tsum_const_smul z } 1 (by
    intro b u
    change ‖∑' g, b g • Lt ζ hζ g u‖ ≤ _
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · exact (by simpa only [norm_smul, LinearIsometry.norm_map] using
        ((mem1 _).1 (lp.memℓp b)).mul_right _)
    · simp only [norm_smul, LinearIsometry.norm_map]
      rw [tsum_mul_right, ← norm1, one_mul])

lemma conv_apply (b u : L1) : conv ζ hζ b u = ∑' g, b g • Lt ζ hζ g u := rfl

lemma conv_norm (b u : L1) : ‖conv ζ hζ b u‖ ≤ ‖b‖ * ‖u‖ := by
  rw [conv_apply]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · exact (by simpa only [norm_smul, LinearIsometry.norm_map] using
      ((mem1 _).1 (lp.memℓp b)).mul_right _)
  · simp only [norm_smul, LinearIsometry.norm_map]
    rw [tsum_mul_right, ← norm1]

lemma conv_δ (b : L1) : conv ζ hζ b (δ 0) = b := by
  rw [conv_apply]
  simp only [Lt_δ, Prod.fst_zero, mul_zero, zpow_zero, one_smul, add_zero]
  exact (sum_δ b).tsum_eq

lemma conv_Rt (b u : L1) (p : ℤ × ℤ) :
    conv ζ hζ b (Rt ζ hζ p u) = Rt ζ hζ p (conv ζ hζ b u) := by
  rw [conv_apply, conv_apply,
    (Rt ζ hζ p).toContinuousLinearMap.map_tsum (f := fun g => b g • Lt ζ hζ g u)
      (conv_summable ζ hζ b u) |> fun h => (h : Rt ζ hζ p _ = _)]
  refine tsum_congr fun g => ?_
  change _ = Rt ζ hζ p (b g • Lt ζ hζ g u)
  rw [map_smul, Rt_Lt]

end conv

abbrev A0 := ℤ × ℤ →₀ ℂ

/-- `b ↦ b * a` for `a` in the twisted group algebra -/
noncomputable def ra (b : L1) : A0 →ₗ[ℂ] L1 := Finsupp.linearCombination ℂ fun p => Rt ζ hζ p b

lemma conv_ra (b c : L1) (a : A0) : conv ζ hζ c (ra ζ hζ b a) = ra ζ hζ (conv ζ hζ c b) a := by
  simp only [ra, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, conv_Rt]

/-- left translation on finitely supported elements -/
noncomputable def tr (g : ℤ × ℤ) : A0 →ₗ[ℂ] A0 :=
  Finsupp.linearCombination ℂ fun p => Finsupp.single (g + p) (ζ ^ (g.2 * p.1))

lemma ra_tr (g : ℤ × ℤ) (a : A0) : ra ζ hζ (δ 0) (tr ζ g a) = Lt ζ hζ g (ra ζ hζ (δ 0) a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p c =>
    simp only [tr, ra, Finsupp.linearCombination_single, map_smul, Rt_δ, Lt_δ]

lemma ra_dense : DenseRange (ra ζ hζ (δ 0)) := by
  intro b
  refine mem_closure_of_tendsto (sum_δ b) (Filter.Eventually.of_forall fun s => ?_)
  refine ⟨∑ g ∈ s, Finsupp.single g (b g), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun g _ => by simp [ra, Rt_δ]

section module
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
variable (M : ℤ × ℤ → V →ₗ[ℂ] V) (hM : ∀ p q v, M p (M q v) = ζ ^ (p.2 * q.1) • M (p + q) v)
  (hM0 : ∀ v, M 0 v = v)

noncomputable def ev (v : V) : A0 →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun p => M p v

include hM in
lemma ev_tr (g : ℤ × ℤ) (a : A0) (v : V) : ev M v (tr ζ g a) = M g (ev M v a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p c =>
    simp only [tr, ev, Finsupp.linearCombination_single, map_smul, hM]

include hM hM0 in
lemma bal {X Y : V ≃ₗ[ℂ] V} (hX : ∀ v, X v = M (1, 0) v) (hY : ∀ v, Y v = M (0, 1) v)
    {E : Type u} [AddCommGroup E] (β : L1 →+ V →+ E)
    (h : Balanced (Px ζ hζ) (Qy ζ hζ) X Y β) (p : ℤ × ℤ) (b : L1) (v : V) :
    β (Rt ζ hζ p b) v = β b (M p v) := by
  have hz := z0 ζ hζ
  let H : AddSubgroup (ℤ × ℤ) :=
    { carrier := {p | ∀ b v, β (Rt ζ hζ p b) v = β b (M p v)}
      zero_mem' := fun b v => by rw [Rt_zero, hM0]
      add_mem' := by
        intro p q hp hq b v
        have h1 : Rt ζ hζ (p + q) b = (ζ ^ (p.2 * q.1))⁻¹ • Rt ζ hζ q (Rt ζ hζ p b) := by
          rw [Rt_Rt, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hz), one_smul]
        rw [h1, h.smul, hq, hp, (M q).map_smul, (M p).map_smul, hM, smul_smul,
          inv_mul_cancel₀ (zpow_ne_zero _ hz), one_smul]
      neg_mem' := by
        intro p hp b v
        have h1 : v = (ζ ^ (p.2 * (-p).1))⁻¹ • M p (M (-p) v) := by
          rw [hM, add_neg_cancel, hM0, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hz), one_smul]
        have h2 : b = (ζ ^ ((-p).2 * p.1))⁻¹ • Rt ζ hζ p (Rt ζ hζ (-p) b) := by
          rw [Rt_Rt, neg_add_cancel, Rt_zero, smul_smul,
            inv_mul_cancel₀ (zpow_ne_zero _ hz), one_smul]
        have e : (-p).2 * p.1 = p.2 * (-p).1 := by simp
        conv_rhs => rw [h2, h.smul, hp, (M p).map_smul, e, ← h1] }
  have hall : p ∈ H := by
    have h1 : ((1, 0) : ℤ × ℤ) ∈ H := fun b v => by rw [← hX, ← h.x]; rfl
    have h2 : ((0, 1) : ℤ × ℤ) ∈ H := fun b v => by rw [← hY, ← h.y]; rfl
    have := H.add_mem (H.zsmul_mem h1 p.1) (H.zsmul_mem h2 p.2)
    simpa using this
  exact hall b v

include hM hM0 in
lemma bal_ev {X Y : V ≃ₗ[ℂ] V} (hX : ∀ v, X v = M (1, 0) v) (hY : ∀ v, Y v = M (0, 1) v)
    {E : Type u} [AddCommGroup E] (β : L1 →+ V →+ E)
    (h : Balanced (Px ζ hζ) (Qy ζ hζ) X Y β) (a : A0) (b : L1) (v : V) :
    β (ra ζ hζ b a) v = β b (ev M v a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a c ha hc => simp only [map_add, AddMonoidHom.add_apply, ha, hc]
  | single p c =>
    simp only [ev, ra, Finsupp.linearCombination_single]
    rw [h.smul, bal ζ hζ M hM hM0 hX hY β h, map_smul]

include hM hM0 in
/-- If `V` is finitely generated and has no nonzero functional with bounded orbits, then the
tensor product with twisted `ℓ¹` vanishes. -/
theorem null_of_no_bd {X Y : V ≃ₗ[ℂ] V} (hX : ∀ v, X v = M (1, 0) v)
    (hY : ∀ v, Y v = M (0, 1) v) {n : ℕ} (s : Fin n → V)
    (hs : Submodule.span ℂ (Set.range fun x : (ℤ × ℤ) × Fin n => M x.1 (s x.2)) = ⊤)
    (hno : ∀ ψ : V →ₗ[ℂ] ℂ, (∀ v, ∃ C : ℝ, ∀ p, ‖ψ (M p v)‖ ≤ C) → ψ = 0) :
    Null (Px ζ hζ) (Qy ζ hζ) X Y := by
  classical
  -- the presentation of `V`
  let Ψ : (Fin n → A0) →ₗ[ℂ] V := ∑ i, ev M (s i) ∘ₗ LinearMap.proj i
  have hΨ : ∀ a, Ψ a = ∑ i, ev M (s i) (a i) := fun a => by simp [Ψ]
  have hΨs : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨⟨p, i⟩, rfl⟩
    refine ⟨Pi.single i (Finsupp.single p 1), ?_⟩
    rw [hΨ, Finset.sum_eq_single i]
    · simp [ev]
    · intro j _ hj; simp [hj]
    · simp
  let J : (Fin n → A0) →ₗ[ℂ] (Fin n → L1) :=
    LinearMap.pi fun i => ra ζ hζ (δ 0) ∘ₗ LinearMap.proj i
  have hJ : ∀ a i, J a i = ra ζ hζ (δ 0) (a i) := fun _ _ => rfl
  let D : Submodule ℂ (Fin n → L1) := Submodule.span ℂ
    {d | ∃ (b : L1) (a : Fin n → A0), Ψ a = 0 ∧ d = fun i => ra ζ hζ b (a i)}
  have hJD : ∀ a, Ψ a = 0 → J a ∈ D := fun a ha => Submodule.subset_span ⟨δ 0, a, ha, rfl⟩
  -- `D` is dense
  have hdense : D.topologicalClosure = ⊤ := by
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ D.topologicalClosure := by
      by_contra h; push Not at h; exact hne (eq_top_iff.2 fun x _ => h x)
    haveI : IsClosed (D.topologicalClosure : Set (Fin n → L1)) :=
      D.isClosed_topologicalClosure
    have hx0 : (Submodule.Quotient.mk x : (Fin n → L1) ⧸ D.topologicalClosure) ≠ 0 :=
      fun h => hx ((Submodule.Quotient.mk_eq_zero _).1 h)
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.2 hx0)
    let l : (Fin n → L1) →L[ℂ] ℂ := g.comp D.topologicalClosure.mkQL
    have hlx : l x ≠ 0 := by
      change g (Submodule.Quotient.mk x) ≠ 0
      rw [hg]; simpa using hx0
    have hlD : ∀ d ∈ D, l d = 0 := fun d hd => by
      change g (Submodule.Quotient.mk d) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2 (D.le_topologicalClosure hd), map_zero]
    obtain ⟨r, hr⟩ := Ψ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hΨs)
    let ψ : V →ₗ[ℂ] ℂ := (l : (Fin n → L1) →ₗ[ℂ] ℂ) ∘ₗ J ∘ₗ r
    have hψ : ∀ a, ψ (Ψ a) = l (J a) := fun a => by
      change l (J (r (Ψ a))) = l (J a)
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      refine hlD _ (hJD _ ?_)
      rw [map_sub, ← LinearMap.comp_apply Ψ r, hr]; simp
    have hψ0 : ψ = 0 := by
      refine hno ψ fun v => ?_
      obtain ⟨a, rfl⟩ := hΨs v
      refine ⟨‖l‖ * ‖J a‖, fun p => ?_⟩
      have h1 : M p (Ψ a) = Ψ fun i => tr ζ p (a i) := by
        rw [hΨ, hΨ, map_sum]
        exact Finset.sum_congr rfl fun i _ => (ev_tr ζ M hM p (a i) (s i)).symm
      rw [h1, hψ]
      refine (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      rw [hJ, ra_tr, LinearIsometry.norm_map]
      exact norm_le_pi_norm (J a) i
    have hJdense : DenseRange J := by
      have : DenseRange (Pi.map fun _ : Fin n => ⇑(ra ζ hζ (δ 0))) :=
        DenseRange.piMap fun _ => ra_dense ζ hζ
      exact this
    have hl0 : ∀ y, l y = 0 := fun y => by
      refine congrFun (hJdense.equalizer l.continuous continuous_const (funext fun a => ?_)) y
      change l (J a) = 0
      rw [← hψ, hψ0]; rfl
    exact hlx (hl0 x)
  -- `D` is stable under left convolution
  have hstable : ∀ b, ∀ d ∈ D, (fun i => conv ζ hζ b (d i)) ∈ D := by
    intro b d hd
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨c, a, ha, rfl⟩ := hd
      exact Submodule.subset_span ⟨conv ζ hζ b c, a, ha, funext fun i => conv_ra ζ hζ _ _ _⟩
    | zero =>
      have : (fun i => conv ζ hζ b ((0 : Fin n → L1) i)) = 0 := by ext1 i; simp
      rw [this]; exact D.zero_mem
    | add x y _ _ hx hy =>
      have := D.add_mem hx hy
      convert! this using 1
      ext1 i; simp
    | smul c x _ hx =>
      have := D.smul_mem c hx
      convert! this using 1
      ext1 i; simp
  -- hence `D` is everything
  have htop : D = ⊤ := by
    have hε : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
    have happ : ∀ k : Fin n, ∃ u ∈ D, ‖u - Pi.single k (δ 0)‖ < 1 / (2 * ((n : ℝ) + 1)) := by
      intro k
      have : (Pi.single k (δ 0) : Fin n → L1) ∈ D.topologicalClosure := hdense ▸ Submodule.mem_top
      obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 this _ hε
      exact ⟨u, hu, by rwa [dist_comm, dist_eq_norm] at hd⟩
    choose w hwD hw using happ
    let Θ : (Fin n → L1) →L[ℂ] (Fin n → L1) := ContinuousLinearMap.pi fun i =>
      ∑ k, ((conv ζ hζ).flip (w k i)).comp (ContinuousLinearMap.proj k)
    have hΘ : ∀ b i, Θ b i = ∑ k, conv ζ hζ (b k) (w k i) := fun b i => by
      simp [Θ, ContinuousLinearMap.sum_apply]
    have hΘD : ∀ b, Θ b ∈ D := fun b => by
      have : Θ b = ∑ k, fun i => conv ζ hζ (b k) (w k i) := by
        ext1 i; rw [hΘ, Finset.sum_apply]
      rw [this]
      exact D.sum_mem fun k _ => hstable _ _ (hwD k)
    have hnorm : ‖(1 : (Fin n → L1) →L[ℂ] (Fin n → L1)) - Θ‖ < 1 := by
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (M := 1 / 2) (by norm_num)
        fun b => ?_) (by norm_num)
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have h1 : ((1 : (Fin n → L1) →L[ℂ] (Fin n → L1)) - Θ) b i =
          -∑ k, conv ζ hζ (b k) ((w k - (Pi.single k (δ 0) : Fin n → L1)) i) := by
        have h2 : ∑ k, conv ζ hζ (b k) ((Pi.single k (δ 0) : Fin n → L1) i) = b i := by
          rw [Finset.sum_eq_single i]
          · simp [conv_δ]
          · intro k _ hk; simp [Pi.single_eq_of_ne hk.symm]
          · simp
        change b i - Θ b i = _
        rw [hΘ, ← h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.sub_apply, map_sub, neg_sub]
      rw [h1, norm_neg]
      calc _ ≤ ∑ k : Fin n, ‖b‖ * (1 / (2 * ((n : ℝ) + 1))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            refine (conv_norm ζ hζ _ _).trans ?_
            exact mul_le_mul (norm_le_pi_norm b k) ((norm_le_pi_norm _ i).trans (hw k).le)
              (norm_nonneg _) (norm_nonneg _)
        _ = (n / (n + 1)) * (1 / 2 * ‖b‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
        _ ≤ 1 * (1 / 2 * ‖b‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    have hu : IsUnit Θ := by
      have := isUnit_one_sub_of_norm_lt_one hnorm
      rwa [sub_sub_cancel] at this
    obtain ⟨u, hu⟩ := hu
    rw [eq_top_iff]
    rintro y -
    have : Θ ((↑u⁻¹ : (Fin n → L1) →L[ℂ] (Fin n → L1)) y) = y := by
      rw [← hu, ← ContinuousLinearMap.mul_apply, Units.mul_inv]; rfl
    exact this ▸ hΘD _
  -- so every balanced map vanishes
  intro E _ β hβ
  let B : (Fin n → L1) →+ E := ∑ i, (β.flip (s i)).comp (Pi.evalAddMonoidHom _ i)
  have hB : ∀ b, B b = ∑ i, β (b i) (s i) := fun b => by simp [B, AddMonoidHom.finsetSum_apply]
  have hsm : ∀ (c : ℂ) b, B (c • b) = ∑ i, β (b i) (c • s i) := fun c b => by
    rw [hB]; exact Finset.sum_congr rfl fun i _ => hβ.smul _ _ _
  have hBD : ∀ d ∈ D, B d = 0 := by
    let D' : Submodule ℂ (Fin n → L1) :=
      { carrier := {d | ∀ c : ℂ, B (c • d) = 0}
        zero_mem' := fun c => by simp
        add_mem' := fun ha hb c => by rw [smul_add, map_add, ha, hb, add_zero]
        smul_mem' := fun z d hd c => by rw [smul_smul]; exact hd _ }
    have hle : D ≤ D' := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, a, ha, rfl⟩ c
      rw [hB]
      have h1 : ∀ i, β ((c • fun i => ra ζ hζ b (a i)) i) (s i) = β (c • b) (ev M (s i) (a i)) := by
        intro i
        rw [Pi.smul_apply, hβ.smul, bal_ev ζ hζ M hM hM0 hX hY β hβ, hβ.smul, ev, ev]
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_smul, Finset.smul_sum,
          smul_comm c]
      simp only [h1]
      rw [← map_sum, ← hΨ, ha, map_zero]
    intro d hd
    have := hle hd 1
    rwa [one_smul] at this
  have hgen : ∀ b i, β b (s i) = 0 := fun b i => by
    have := hBD (Pi.single i b) (htop ▸ Submodule.mem_top)
    rw [hB, Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  ext b v
  obtain ⟨a, rfl⟩ := hΨs v
  rw [hΨ, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← bal_ev ζ hζ M hM hM0 hX hY β hβ, hgen]

include hM hM0 in
/-- Conversely, a bounded functional gives a balanced map. -/
theorem no_bd_of_null {X Y : V ≃ₗ[ℂ] V} (hX : ∀ v, X v = M (1, 0) v)
    (hY : ∀ v, Y v = M (0, 1) v) (hN : Null (Px ζ hζ) (Qy ζ hζ) X Y)
    (φ : V →ₗ[ℂ] ℂ) (hφ : ∀ v, ∃ C : ℝ, ∀ p, ‖φ (M p v)‖ ≤ C) : φ = 0 := by
  have hsum : ∀ (b : L1) v, Summable fun p => b p * φ (M p v) := fun b v => by
    obtain ⟨C, hC⟩ := hφ v
    refine Summable.of_norm_bounded (((mem1 _).1 (lp.memℓp b)).mul_right C) fun p => ?_
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)
  let β : L1 →+ V →+ ULift.{u} ℂ :=
    { toFun := fun b =>
        { toFun := fun v => ⟨∑' p, b p * φ (M p v)⟩
          map_zero' := by simp; rfl
          map_add' := fun v w => by
            apply ULift.down_injective
            simp only [map_add, mul_add]
            exact (hsum b v).tsum_add (hsum b w) }
      map_zero' := by
        ext v; simp
      map_add' := fun b c => by
        ext v
        change ∑' p, (b p + c p) * φ (M p v) = _
        simp only [add_mul]
        exact (hsum b v).tsum_add (hsum c v) }
  have hβa : ∀ b v, (β b v).down = ∑' p, b p * φ (M p v) := fun _ _ => rfl
  have hRt : ∀ q b v, (β (Rt ζ hζ q b) v).down = (β b (M q v)).down := fun q b v => by
    rw [hβa, hβa, ← (Equiv.addRight q).tsum_eq]
    refine tsum_congr fun p => ?_
    rw [Equiv.coe_addRight, Rt_apply, add_sub_cancel_right, hM, map_smul, smul_eq_mul]
    ring
  have hβ : β = 0 := hN _ β
    { smul := fun c b v => by
        apply ULift.down_injective
        rw [hβa, hβa]
        refine tsum_congr fun p => ?_
        rw [map_smul, map_smul, smul_eq_mul]
        change c * b p * _ = _
        ring
      x := fun b v => by apply ULift.down_injective; rw [hX]; exact hRt _ b v
      y := fun b v => by apply ULift.down_injective; rw [hY]; exact hRt _ b v }
  ext v
  have h1 := hβa (δ 0) v
  rw [hβ, tsum_eq_single 0] at h1
  · simpa [δ_apply, hM0] using h1.symm
  · intro p hp; simp [δ_apply, hp]

end module
end Twist
