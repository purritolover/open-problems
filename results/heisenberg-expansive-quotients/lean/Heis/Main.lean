import Heis.Transfer
import Heis.Algebra

/-! # Quotients of expansive actions of the discrete Heisenberg group are expansive -/

open Topology TensorProduct Bd Noeth Transfer

set_option linter.unusedSectionVars false

section
variable {k : ℕ}

/-- Factors of expansive `ℍ × ℤ^k`-actions are expansive. -/
theorem expansive_factor {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X] [DistribMulAction (HZ k) X]
    [ContinuousConstSMul (HZ k) X] [AddCommGroup Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [CompactSpace Z] [T2Space Z] [DistribMulAction (HZ k) Z]
    [ContinuousConstSMul (HZ k) Z] (π : X →ₜ+ Z) (hπ : Function.Surjective π)
    (hπg : ∀ (g : HZ k) x, π (g • x) = g • π x) (h : IsExpansive (HZ k) X) :
    IsExpansive (HZ k) Z := by
  let G := HZ k
  haveI nZ : IsNoetherianRing (MonoidAlgebra ℤ G) := hzNoeth ℤ k
  -- pulling back characters
  let f : (Z →ₜ+ UnitAddCircle) →ₗ[ℤ] (X →ₜ+ UnitAddCircle) := AddMonoidHom.toIntLinearMap
    { toFun := fun χ => χ.comp π, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Injective f := fun χ ψ hχ => by
    ext z
    obtain ⟨x, rfl⟩ := hπ z
    exact DFunLike.congr_fun hχ x
  have hfg : ∀ (g : G) χ, f (rho G Z g χ) = rho G X g (f χ) := fun g χ => by
    ext x
    change χ (g⁻¹ • π x) = χ (π (g⁻¹ • x))
    rw [hπg]
  obtain ⟨S, hS⟩ := fg_of_expansive h
  -- finite generation
  haveI fX : Module.Finite (MonoidAlgebra ℤ G) (MZ G X) := by
    refine ⟨(Submodule.fg_def).2 ⟨(eZ G X).symm '' S, S.finite_toSet.image _, ?_⟩⟩
    rw [eq_top_iff]
    rintro v -
    obtain ⟨χ, rfl⟩ := (eZ G X).symm.surjective v
    have : χ ∈ AddSubgroup.closure {ψ | ∃ g : G, ∃ χ ∈ S, ψ = rho G X g χ} := hS ▸ AddSubgroup.mem_top _
    induction this using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, χ, hχ, rfl⟩ := hx
      rw [eZ_symm_rho]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, hχ, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | neg a _ ha => rw [map_neg]; exact Submodule.neg_mem _ ha
  haveI fXC : Module.Finite (MonoidAlgebra ℂ G) (MC G X) := by
    let j : (X →ₜ+ UnitAddCircle) → MC G X := fun χ => (eC G X).symm ((1 : ℂ) ⊗ₜ[ℤ] χ)
    refine ⟨(Submodule.fg_def).2 ⟨j '' S, S.finite_toSet.image _, ?_⟩⟩
    rw [eq_top_iff]
    rintro v -
    obtain ⟨t, rfl⟩ := (eC G X).symm.surjective v
    have hj : ∀ χ, j χ ∈ Submodule.span (MonoidAlgebra ℂ G) (j '' S) := by
      intro χ
      have : χ ∈ AddSubgroup.closure {ψ | ∃ g : G, ∃ χ ∈ S, ψ = rho G X g χ} :=
        hS ▸ AddSubgroup.mem_top _
      induction this using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨g, χ, hχ, rfl⟩ := hx
        have : j (rho G X g χ) = MonoidAlgebra.of ℂ G g • j χ := by
          simp only [j]
          rw [← rhoC_tmul, eC_symm_rho]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, hχ, rfl⟩)
      | zero => simp only [j, tmul_zero, map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        simp only [j, tmul_add, map_add]; exact Submodule.add_mem _ ha hb
      | neg a _ ha => simp only [j, tmul_neg, map_neg]; exact Submodule.neg_mem _ ha
    induction t with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul z χ =>
      have h1 : z ⊗ₜ[ℤ] χ = z • ((1 : ℂ) ⊗ₜ[ℤ] χ) := by rw [smul_tmul']; simp
      rw [h1, map_smul, ← one_smul (MonoidAlgebra ℂ G) ((eC G X).symm _), ← smul_assoc]
      exact Submodule.smul_mem _ _ (hj χ)
  -- the character module of `Z` is a submodule of that of `X`
  haveI fZ : Module.Finite (MonoidAlgebra ℤ G) (MZ G Z) := by
    let F0 : MZ G Z →ₗ[ℤ] MZ G X := (eZ G X).symm.toLinearMap ∘ₗ f ∘ₗ (eZ G Z).toLinearMap
    have hF0 : ∀ v, F0 v = (eZ G X).symm (f (eZ G Z v)) := fun _ => rfl
    let F : MZ G Z →ₗ[MonoidAlgebra ℤ G] MZ G X :=
      { toFun := F0, map_add' := map_add F0
        map_smul' := fun r v => by
          rw [RingHom.id_apply]
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
          | single g c =>
            have : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℤ G g := by simp
            rw [this, smul_assoc, smul_assoc, map_smul, hF0, hF0, eZ_smul, hfg,
              eZ_symm_rho] }
    have hFi : Function.Injective F := (eZ G X).symm.injective.comp (hf.comp (eZ G Z).injective)
    exact Module.Finite.of_injective F hFi
  refine expansive_of_no_bd fun hZ => ?_
  let E0 : MC G Z →ₗ[ℂ] MC G X :=
    (eC G X).symm.toLinearMap ∘ₗ f.baseChange ℂ ∘ₗ (eC G Z).toLinearMap
  have hE0 : ∀ v, E0 v = (eC G X).symm (f.baseChange ℂ (eC G Z v)) := fun _ => rfl
  have hfC : ∀ (g : G) t, f.baseChange ℂ (rhoC G Z g t) = rhoC G X g (f.baseChange ℂ t) := by
    intro g t
    induction t with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z χ => simp [rhoC_tmul, hfg]
  let F : MC G Z →ₗ[MonoidAlgebra ℂ G] MC G X :=
    { toFun := E0, map_add' := map_add E0
      map_smul' := fun r v => by
        rw [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [add_smul, map_add, ha, hb, add_smul]
        | single g c =>
          have : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℂ G g := by simp
          rw [this, smul_assoc, smul_assoc, map_smul]
          change c • E0 (act g v) = _
          rw [hE0, hE0, eC_act, hfC, eC_symm_rho] }
  have hFi : Function.Injective F := fun a b h => by
    have h1 : Function.Injective (f.baseChange ℂ) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) f hf
    exact (eC G Z).injective (h1 ((eC G X).symm.injective h))
  refine Bd.main (MC G X) (no_bd_of_expansive h) (LinearMap.range F) ?_
  let e := LinearEquiv.ofInjective F hFi
  exact hZ.of_surj e.symm.toLinearMap e.symm.surjective

end

/-- **Theorem.** Let `Γ` contain a copy of `ℍ × ℤ^k` with finite index. Then quotients of expansive
`Γ`-actions on compact abelian groups are expansive. -/
theorem quotients_expansive {Γ : Type*} [Group Γ] (k : ℕ)
    (ι : Heis × Multiplicative (Fin k → ℤ) →* Γ) (hfin : ι.range.FiniteIndex) :
    QuotientsOfExpansiveAreExpansive Γ := by
  intro X _ _ _ _ _ _ _ hX Y hYc hY
  letI aq := quotientAction Y hY
  haveI := hYc
  haveI : ContinuousConstSMul Γ (X ⧸ Y) := ⟨fun γ => by
    refine continuous_quot_lift _ ?_
    exact continuous_quot_mk.comp (continuous_const_smul γ)⟩
  letI aX : DistribMulAction (HZ k) X := DistribMulAction.compHom X ι
  letI aZ : DistribMulAction (HZ k) (X ⧸ Y) := DistribMulAction.compHom (X ⧸ Y) ι
  haveI : ContinuousConstSMul (HZ k) X := ⟨fun g => continuous_const_smul (ι g)⟩
  haveI : ContinuousConstSMul (HZ k) (X ⧸ Y) := ⟨fun g => continuous_const_smul (ι g)⟩
  -- pass to the subgroup of finite index
  have hX' : IsExpansive (HZ k) X := by
    obtain ⟨U, hU, h⟩ := hX
    haveI : Finite (Γ ⧸ ι.range) := Subgroup.finite_quotient_of_finiteIndex
    refine ⟨⋂ q : Γ ⧸ ι.range, {x | q.out • x ∈ U}, ?_, fun x hx => h x fun γ => ?_⟩
    · rw [Filter.iInter_mem]
      intro q
      have : Filter.Tendsto (fun x : X => q.out • x) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const_smul q.out).tendsto (0 : X)
      exact this hU
    · obtain ⟨⟨_, g, rfl⟩, hg⟩ := QuotientGroup.mk_out_eq_mul ι.range γ
      have h1 := Set.mem_iInter.1 (hx g⁻¹) (γ : Γ ⧸ ι.range)
      change (γ : Γ ⧸ ι.range).out • ι g⁻¹ • x ∈ U at h1
      rwa [hg, smul_smul, map_inv, mul_inv_cancel_right] at h1
  let π : X →ₜ+ X ⧸ Y := ⟨QuotientAddGroup.mk' Y, continuous_quot_mk⟩
  obtain ⟨U, hU, h⟩ := expansive_factor (k := k) π (QuotientAddGroup.mk_surjective)
    (fun g x => rfl) hX'
  exact ⟨U, hU, fun x hx => h x fun g => hx (ι g)⟩

/-- **Answer to Problem 5.26 of Lind and Schmidt.** Quotients of expansive actions of the discrete
Heisenberg group are expansive. -/
theorem heisenberg_quotients_expansive : QuotientsOfExpansiveAreExpansive Heis := by
  refine quotients_expansive 0 (MonoidHom.fst _ _) ?_
  have : (MonoidHom.fst Heis (Multiplicative (Fin 0 → ℤ))).range = ⊤ :=
    MonoidHom.range_eq_top.2 Prod.fst_surjective
  rw [this]; infer_instance

#print axioms quotients_expansive
#print axioms heisenberg_quotients_expansive
