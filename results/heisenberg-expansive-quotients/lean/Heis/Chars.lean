import Heis.Statement

/-! # Characters separate the points of a compact abelian group -/

open MeasureTheory Topology Filter
open scoped InnerProductSpace BoundedContinuousFunction

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace Chars

section linalg
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Commuting operators on a nonzero finite-dimensional space have a common eigenvector. -/
lemma joint {ι : Type*} (u : ι → H →ₗ[ℂ] H) (hc : ∀ s t f, u s (u t f) = u t (u s f))
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] (hE : E ≠ ⊥) (hinv : ∀ t, ∀ f ∈ E, u t f ∈ E) :
    ∃ f ∈ E, f ≠ 0 ∧ ∀ t, ∃ c : ℂ, u t f = c • f := by
  classical
  let P : ℕ → Prop := fun n => ∃ V : Submodule ℂ H, V ≤ E ∧ V ≠ ⊥ ∧ (∀ t, ∀ f ∈ V, u t f ∈ V) ∧
    Module.finrank ℂ V = n
  have hP : ∃ n, P n := ⟨_, E, le_rfl, hE, hinv, rfl⟩
  obtain ⟨V, hVE, hV0, hVi, hVn⟩ := Nat.find_spec hP
  have hVf : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hVE
  have hnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hV0
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hV0
  refine ⟨f, hVE hf, hf0, fun t => ?_⟩
  let ut : Module.End ℂ V := (u t).restrict (hVi t)
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue ut
  obtain ⟨g, hg⟩ := hc'.exists_hasEigenvector
  let V' : Submodule ℂ H := V ⊓ LinearMap.ker (u t - c • LinearMap.id)
  have hgV' : (g : H) ∈ V' := by
    refine ⟨g.2, ?_⟩
    have := congrArg Subtype.val hg.apply_eq_smul
    exact sub_eq_zero.2 this
  have hV'0 : V' ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨g, hgV', by simpa using hg.2⟩
  have hV'i : ∀ s, ∀ f ∈ V', u s f ∈ V' := by
    rintro s f ⟨h1, h2⟩
    refine ⟨hVi s f h1, ?_⟩
    have h2 : u t f = c • f := sub_eq_zero.1 h2
    exact sub_eq_zero.2 (by rw [hc, h2, map_smul]; rfl)
  have h1 : Nat.find hP ≤ Module.finrank ℂ V' :=
    Nat.find_min' hP ⟨V', inf_le_left.trans hVE, hV'0, hV'i, rfl⟩
  have h2 : V' = V := Submodule.eq_of_le_of_finrank_le inf_le_left (hVn ▸ h1)
  have h3 : f ∈ V' := h2 ▸ hf
  refine ⟨c, ?_⟩
  exact sub_eq_zero.1 h3.2
end linalg

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [μ.IsAddHaarMeasure] [μ.Regular]

/-- Translation on `L²`. -/
noncomputable def U (t : X) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + t) (measurePreserving_add_right μ t)

/-- The translate of a continuous function. -/
noncomputable def shift (t : X) (k : C(X, ℂ)) : C(X, ℂ) := k.comp ⟨fun x => x + t, by fun_prop⟩

lemma U_toLp (t : X) (k : C(X, ℂ)) :
    U μ t (ContinuousMap.toLp 2 μ ℂ k) = ContinuousMap.toLp 2 μ ℂ (shift t k) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right μ t)).trans ?_
  refine EventuallyEq.trans ?_ (ContinuousMap.coeFn_toLp μ (shift t k)).symm
  exact (measurePreserving_add_right μ t).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp μ k)

lemma dense_ext {f g : Lp ℂ 2 μ → Lp ℂ 2 μ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k : C(X, ℂ), f (ContinuousMap.toLp 2 μ ℂ k) = g (ContinuousMap.toLp 2 μ ℂ k)) (x) :
    f x = g x :=
  congrFun ((ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)).equalizer hf hg
    (funext h)) x

lemma U_add (s t : X) (f : Lp ℂ 2 μ) : U μ s (U μ t f) = U μ (s + t) f := by
  refine dense_ext μ (f := fun f => U μ s (U μ t f)) (by fun_prop) (U μ (s + t)).continuous
    (fun k => ?_) f
  simp only [U_toLp]
  congr 1; ext x; simp [shift, add_assoc]

lemma U_zero (f : Lp ℂ 2 μ) : U μ 0 f = f := by
  refine dense_ext μ (U μ 0).continuous continuous_id (fun k => ?_) f
  simp only [U_toLp, id]
  congr 1; ext x; simp [shift]

lemma U_comm (s t : X) (f : Lp ℂ 2 μ) : U μ s (U μ t f) = U μ t (U μ s f) := by
  rw [U_add, U_add, add_comm]

lemma U_inner (t : X) (f g : Lp ℂ 2 μ) : ⟪f, U μ t g⟫_ℂ = ⟪U μ (-t) f, g⟫_ℂ := by
  rw [← (U μ (-t)).inner_map_map f, U_add]; simp [U_zero]

lemma U_cont (f : Lp ℂ 2 μ) : Continuous fun t => U μ t f := by
  let g : X → C(X, X) := fun t => ⟨fun x => x + t, by fun_prop⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : X × X => p.2 + p.1; fun_prop)
  exact Continuous.compMeasurePreservingLp (f := fun _ => f) (g := g) continuous_const hg
    (fun t => measurePreserving_add_right μ t) (by simp)

/-- `f ↦ (x ↦ ⟪U x k, f⟫)` -/
noncomputable def A' (k : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] (X →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.mkOfCompact
        ⟨fun x => ⟪U μ x k, f⟫_ℂ, Continuous.inner (U_cont μ k) continuous_const⟩
      map_add' := fun f g => by ext x; simp [inner_add_right]
      map_smul' := fun c f => by ext x; simp [inner_smul_right] } ‖k‖ (fun f => by
        refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
        exact (norm_inner_le_norm (𝕜 := ℂ) (U μ x k) f).trans (by rw [LinearIsometry.norm_map]))

lemma A'_apply (k f : Lp ℂ 2 μ) (x : X) : A' μ k f x = ⟪U μ x k, f⟫_ℂ := rfl

lemma A'_compact (k : Lp ℂ 2 μ) : IsCompactOperator (A' μ k) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (A' μ k : Lp ℂ 2 μ →ₗ[ℂ] (X →ᵇ ℂ)) one_pos).2 ?_
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖k‖)
    (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff] at hf ⊢
    change ‖⟪U μ x k, f⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map]
    exact mul_le_of_le_one_right (norm_nonneg _) hf
  · intro x0
    refine Metric.equicontinuousAt_of_continuity_modulus (fun x => ‖U μ x0 k - U μ x k‖) ?_ _ ?_
    · have : Continuous fun x => ‖U μ x0 k - U μ x k‖ :=
        (continuous_const.sub (U_cont μ k)).norm
      simpa using this.tendsto x0
    · refine Eventually.of_forall ?_
      rintro x ⟨_, f, hf, rfl⟩
      rw [mem_closedBall_zero_iff] at hf
      change dist ⟪U μ x0 k, f⟫_ℂ ⟪U μ x k, f⟫_ℂ ≤ _
      rw [dist_eq_norm, ← inner_sub_left]
      exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)

noncomputable def A (k : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℂ).comp (A' μ k)

lemma A_U (k f : Lp ℂ 2 μ) (t : X) : A μ k (U μ t f) = U μ (-t) (A μ k f) := by
  have h : ∀ g : X →ᵇ ℂ, BoundedContinuousFunction.toLp 2 μ ℂ g =
      ContinuousMap.toLp 2 μ ℂ g.toContinuousMap := fun g =>
    (ContinuousMap.toLp_comp_toContinuousMap μ g).symm
  simp only [A, ContinuousLinearMap.comp_apply, h, U_toLp]
  congr 1; ext x
  change ⟪U μ x k, U μ t f⟫_ℂ = ⟪U μ (x + -t) k, f⟫_ℂ
  rw [U_inner, U_add, add_comm]

lemma A_ker (k f : Lp ℂ 2 μ) (h : A μ k f = 0) (x : X) : ⟪U μ x k, f⟫_ℂ = 0 := by
  have : A' μ k f = 0 := BoundedContinuousFunction.toLp_injective (p := 2) (𝕜 := ℂ) μ
    (by rw [map_zero]; exact h)
  rw [← A'_apply, this]; rfl

noncomputable def T (k : Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.adjoint (A μ k)).comp (A μ k)

lemma T_inner (k f g : Lp ℂ 2 μ) : ⟪T μ k f, g⟫_ℂ = ⟪A μ k f, A μ k g⟫_ℂ := by
  simp [T, ContinuousLinearMap.adjoint_inner_left]

lemma T_U (k f : Lp ℂ 2 μ) (t : X) : T μ k (U μ t f) = U μ t (T μ k f) := by
  refine ext_inner_right ℂ fun g => ?_
  have h : ∀ (t : X) (a b : Lp ℂ 2 μ), ⟪U μ t a, b⟫_ℂ = ⟪a, U μ (-t) b⟫_ℂ := fun t a b => by
    rw [U_inner, neg_neg]
  rw [T_inner, A_U, h, h, T_inner, A_U]

/-- Every common eigenvector of the translations gives a character. -/
lemma char_of_eigen (f : Lp ℂ 2 μ) (hf : f ≠ 0) (h : ∀ t, ∃ c : ℂ, U μ t f = c • f) (x0 : X)
    (hx : ∀ χ : X →ₜ+ UnitAddCircle, χ x0 = 0) : U μ x0 f = f := by
  choose c hc using h
  have hn : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf
  have hc1 : ∀ t, ‖c t‖ = 1 := fun t => by
    have := congrArg norm (hc t)
    rw [LinearIsometry.norm_map, norm_smul] at this
    exact (mul_eq_right₀ hn).1 this.symm
  have hcadd : ∀ s t, c (s + t) = c s * c t := fun s t => by
    have h1 : c (s + t) • f = (c s * c t) • f := by
      rw [← hc, ← U_add, hc t, map_smul, hc s, smul_smul, mul_comm]
    exact smul_left_injective ℂ hf h1
  have hcc : Continuous c := by
    have h1 : c = fun t => ⟪f, U μ t f⟫_ℂ / ⟪f, f⟫_ℂ := by
      ext t
      rw [hc, inner_smul_right, mul_div_cancel_right₀]
      exact inner_self_ne_zero.2 hf
    rw [h1]
    exact (Continuous.inner continuous_const (U_cont μ f)).div_const _
  let C : X → Circle := fun t => ⟨c t, mem_sphere_zero_iff_norm.2 (hc1 t)⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he : ∀ z, AddCircle.toCircle (e.symm z) = z := fun z => by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]; exact e.apply_symm_apply z
  have hinj := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
  let χ : X →ₜ+ UnitAddCircle :=
    { toFun := fun t => e.symm (C t)
      map_zero' := by
        apply hinj; rw [he, AddCircle.toCircle_zero]
        ext
        have := hcadd 0 0
        simp only [add_zero] at this
        have h0 : c 0 ≠ 0 := fun h => by simpa [h] using hc1 0
        change c 0 = 1
        exact (mul_eq_left₀ h0).1 this.symm
      map_add' := fun s t => by
        apply hinj; rw [he, AddCircle.toCircle_add, he, he]
        ext; exact hcadd s t
      continuous_toFun := e.symm.continuous.comp (by
        exact Continuous.subtype_mk hcc _) }
  have h1 : C x0 = 1 := by
    rw [← he (C x0)]
    have : e.symm (C x0) = 0 := hx χ
    rw [this, AddCircle.toCircle_zero]
  have h2 : c x0 = 1 := congrArg Subtype.val h1
  rw [hc, h2, one_smul]

/-- If no character separates `x0` from `0`, translation by `x0` is the identity on `L²`. -/
lemma U_eq_self (x0 : X) (hx : ∀ χ : X →ₜ+ UnitAddCircle, χ x0 = 0) (k : Lp ℂ 2 μ) :
    U μ (-x0) k = k := by
  have hTc : IsCompactOperator (T μ k) := by
    have h1 : IsCompactOperator (A μ k) :=
      (A'_compact μ k).clm_comp (BoundedContinuousFunction.toLp 2 μ ℂ)
    exact h1.clm_comp (ContinuousLinearMap.adjoint (A μ k))
  have hTs : (T μ k).IsSymmetric := fun f g => by
    change ⟪T μ k f, g⟫_ℂ = ⟪f, T μ k g⟫_ℂ
    rw [T_inner, ← inner_conj_symm f, T_inner, inner_conj_symm]
  -- the operator `f ↦ A (U x0 f) - A f` kills all eigenspaces
  let D : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (A μ k).comp ((U μ x0).toContinuousLinearMap - .id ℂ _)
  have hD : ∀ m : ℂ, Module.End.eigenspace (T μ k : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) m ≤
      LinearMap.ker (D : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      intro f hf
      have hf' : T μ k f = 0 := by simpa using hf
      have hA : ∀ g, T μ k g = 0 → A μ k g = 0 := fun g hg => by
        rw [← inner_self_eq_zero (𝕜 := ℂ), ← T_inner, hg, inner_zero_left]
      change A μ k (U μ x0 f - f) = 0
      rw [map_sub, hA f hf', hA _ (by rw [T_U, hf', map_zero]), sub_zero]
    · let E := Module.End.eigenspace (T μ k : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) m
      have hEf : FiniteDimensional ℂ E :=
        ContinuousLinearMap.finite_dimensional_eigenspace hTc m hm
      have hEi : ∀ t, ∀ f ∈ E, U μ t f ∈ E := fun t f hf => by
        have hf' : T μ k f = m • f := by simpa [E] using hf
        have : T μ k (U μ t f) = m • U μ t f := by rw [T_U, hf', map_smul]
        simpa [E] using this
      let E1 : Submodule ℂ (Lp ℂ 2 μ) :=
        E ⊓ LinearMap.ker ((U μ x0).toLinearMap - LinearMap.id)
      have hE1f : FiniteDimensional ℂ E1 := Submodule.finiteDimensional_of_le inf_le_left
      have hE1i : ∀ t, ∀ f ∈ E1, U μ t f ∈ E1 := by
        rintro t f ⟨h1, h2⟩
        refine ⟨hEi t f h1, ?_⟩
        have h2' : U μ x0 f = f := by simpa [sub_eq_zero] using h2
        have : U μ x0 (U μ t f) = U μ t f := by rw [U_comm, h2']
        simpa [sub_eq_zero] using this
      have hbot : E ⊓ E1ᗮ = ⊥ := by
        by_contra hne
        have : FiniteDimensional ℂ (E ⊓ E1ᗮ : Submodule ℂ (Lp ℂ 2 μ)) :=
          Submodule.finiteDimensional_of_le inf_le_left
        obtain ⟨f, hf, hf0, hfe⟩ := joint (fun t => (U μ t).toLinearMap)
          (fun s t f => U_comm μ s t f) (E ⊓ E1ᗮ) hne (by
            rintro t f ⟨h1, h2⟩
            refine ⟨hEi t f h1, ?_⟩
            rw [SetLike.mem_coe, Submodule.mem_orthogonal] at h2 ⊢
            intro g hg
            change ⟪g, U μ t f⟫_ℂ = 0
            rw [U_inner]
            exact h2 _ (hE1i _ g hg))
        have h3 := char_of_eigen μ f hf0 hfe x0 hx
        have h4 : f ∈ E1 := ⟨hf.1, by simpa [sub_eq_zero] using h3⟩
        exact hf0 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hf.2 f h4))
      intro f hf
      have h5 : f - E1.starProjection f ∈ E ⊓ E1ᗮ := by
        refine ⟨E.sub_mem hf ?_, Submodule.sub_starProjection_mem_orthogonal f⟩
        exact (inf_le_left : E1 ≤ E) (Submodule.starProjection_apply_mem E1 f)
      rw [hbot, Submodule.mem_bot, sub_eq_zero] at h5
      have h6 : f ∈ E1 := h5 ▸ Submodule.starProjection_apply_mem E1 f
      have h7 : U μ x0 f - f = 0 := by simpa using h6.2
      change A μ k (U μ x0 f - f) = 0
      rw [h7, map_zero]
  have hD0 : ∀ f, D f = 0 := by
    have h1 : (⨆ m, Module.End.eigenspace (T μ k : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) m) ≤
      LinearMap.ker (D : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) := iSup_le hD
    have h2 := (Submodule.topologicalClosure_eq_top_iff).2
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs)
    have h3 := Submodule.topologicalClosure_minimal _ h1 D.isClosed_ker
    rw [h2] at h3
    exact fun f => h3 (Submodule.mem_top (x := f))
  refine ext_inner_right ℂ fun f => ?_
  have h1 := A_ker μ k _ (hD0 f) 0
  simp only [U_zero] at h1
  change ⟪k, U μ x0 f - f⟫_ℂ = 0 at h1
  rw [inner_sub_right, sub_eq_zero, U_inner] at h1
  exact h1

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Characters separate points.** -/
theorem separate (x0 : X) (hx : ∀ χ : X →ₜ+ UnitAddCircle, χ x0 = 0) : x0 = 0 := by
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  by_contra h0
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (X := X)
    (isClosed_singleton (x := (0 : X))) (isClosed_singleton (x := -x0)) (by simpa [eq_comm] using h0)
  let k : C(X, ℂ) := (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp f
  have h1 := U_eq_self μ x0 hx (ContinuousMap.toLp 2 μ ℂ k)
  rw [U_toLp] at h1
  have h2 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ h1
  have h3 := congrArg (fun g : C(X, ℂ) => g 0) h2
  have e1 : f (-x0) = 1 := hf1 rfl
  have e0 : f 0 = 0 := hf0 rfl
  simp [shift, k, e1, e0] at h3

end Chars
