import Heis.Dual
import Heis.Bounded

/-! # Expansiveness in terms of bounded functionals on the character group -/

open Topology TensorProduct

set_option linter.unusedSectionVars false

namespace Transfer
open Chars Bd

variable {G : Type} [Group G]

section
variable (G) (X : Type*) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [DistribMulAction G X] [ContinuousConstSMul G X]

/-- the action of `G` on characters: `(g χ)(x) = χ (g⁻¹ x)` -/
def rho : Representation ℤ G (X →ₜ+ UnitAddCircle) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun χ =>
        { toFun := fun x => χ (g⁻¹ • x)
          map_zero' := by simp
          map_add' := fun x y => by simp
          continuous_toFun := χ.continuous_toFun.comp (continuous_const_smul g⁻¹) }
      map_zero' := rfl
      map_add' := fun χ ψ => rfl }
  map_one' := by ext χ x; change χ ((1 : G)⁻¹ • x) = χ x; simp
  map_mul' g h := by
    ext χ x; change χ ((g * h)⁻¹ • x) = χ (h⁻¹ • g⁻¹ • x); rw [mul_inv_rev, mul_smul]

lemma rho_apply (g : G) (χ : X →ₜ+ UnitAddCircle) (x : X) : rho G X g χ x = χ (g⁻¹ • x) := rfl

/-- the complexified representation -/
noncomputable def rhoC : Representation ℂ G (ℂ ⊗[ℤ] (X →ₜ+ UnitAddCircle)) where
  toFun g := (rho G X g).baseChange ℂ
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

lemma rhoC_tmul (g : G) (z : ℂ) (χ : X →ₜ+ UnitAddCircle) :
    rhoC G X g (z ⊗ₜ χ) = z ⊗ₜ rho G X g χ := rfl

abbrev MZ := (rho G X).asModule
abbrev MC := (rhoC G X).asModule

noncomputable abbrev eZ : MZ G X ≃ₗ[ℤ] (X →ₜ+ UnitAddCircle) := (rho G X).asModuleEquiv
noncomputable abbrev eC : MC G X ≃ₗ[ℂ] ℂ ⊗[ℤ] (X →ₜ+ UnitAddCircle) := (rhoC G X).asModuleEquiv

lemma eC_symm_rho (g : G) (t : ℂ ⊗[ℤ] (X →ₜ+ UnitAddCircle)) :
    (eC G X).symm (rhoC G X g t) = MonoidAlgebra.of ℂ G g • (eC G X).symm t :=
  (rhoC G X).asModuleEquiv_symm_map_rho g t

lemma eZ_symm_rho (g : G) (χ : X →ₜ+ UnitAddCircle) :
    (eZ G X).symm (rho G X g χ) = MonoidAlgebra.of ℤ G g • (eZ G X).symm χ :=
  (rho G X).asModuleEquiv_symm_map_rho g χ

lemma eC_act (g : G) (v : MC G X) : eC G X (act g v) = rhoC G X g (eC G X v) := by
  apply (eC G X).symm.injective
  rw [LinearEquiv.symm_apply_apply, eC_symm_rho, LinearEquiv.symm_apply_apply]; rfl

lemma eZ_smul (g : G) (v : MZ G X) :
    eZ G X (MonoidAlgebra.of ℤ G g • v) = rho G X g (eZ G X v) := by
  apply (eZ G X).symm.injective
  rw [LinearEquiv.symm_apply_apply, eZ_symm_rho, LinearEquiv.symm_apply_apply]

/-- bounded functionals, stated on the tensor product -/
lemma hasBd_iff : HasBd G (MC G X) ↔ ∃ ψ : ℂ ⊗[ℤ] (X →ₜ+ UnitAddCircle) →ₗ[ℂ] ℂ, ψ ≠ 0 ∧
    ∀ t, ∃ C : ℝ, ∀ g : G, ‖ψ (rhoC G X g t)‖ ≤ C := by
  constructor
  · rintro ⟨ψ, h0, h⟩
    refine ⟨ψ ∘ₗ (eC G X).symm.toLinearMap, fun hz => h0 (LinearMap.ext fun v => ?_), fun t => ?_⟩
    · have := LinearMap.congr_fun hz (eC G X v)
      simpa using this
    · obtain ⟨C, hC⟩ := h ((eC G X).symm t)
      refine ⟨C, fun g => ?_⟩
      have h1 : (eC G X).symm (rhoC G X g t) = act g ((eC G X).symm t) := by
        apply (eC G X).injective
        rw [eC_act, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change ‖ψ ((eC G X).symm (rhoC G X g t))‖ ≤ C
      rw [h1]; exact hC g
  · rintro ⟨ψ, h0, h⟩
    refine ⟨ψ ∘ₗ (eC G X).toLinearMap, fun hz => h0 (LinearMap.ext fun t => ?_), fun v => ?_⟩
    · have := LinearMap.congr_fun hz ((eC G X).symm t)
      simpa using this
    · obtain ⟨C, hC⟩ := h (eC G X v)
      refine ⟨C, fun g => ?_⟩
      change ‖ψ (eC G X (act g v))‖ ≤ C
      rw [eC_act]; exact hC g

/-- evaluation at a point -/
def evalAt (X : Type*) [AddCommGroup X] [TopologicalSpace X] (x : X) :
    (X →ₜ+ UnitAddCircle) →+ UnitAddCircle where
  toFun χ := χ x
  map_zero' := rfl
  map_add' _ _ := rfl
end

section one
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [DistribMulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [T2Space X]

/-- An expansive action has a finitely generated character group. -/
theorem fg_of_expansive (h : IsExpansive G X) : ∃ S : Finset (X →ₜ+ UnitAddCircle),
    AddSubgroup.closure {ψ | ∃ g : G, ∃ χ ∈ S, ψ = rho G X g χ} = ⊤ := by
  obtain ⟨U, hU, hexp⟩ := h
  obtain ⟨S, ε, hε, hS⟩ := nhds_chars U hU
  refine ⟨S, all_of_separates _ fun x hx => hexp x fun g => hS _ fun χ hχ => ?_⟩
  have := hx (rho G X g⁻¹ χ) (AddSubgroup.subset_closure ⟨g⁻¹, χ, hχ, rfl⟩)
  rw [rho_apply, inv_inv] at this
  rw [this, norm_zero]; exact hε

/-- An expansive action has no nonzero functional with bounded orbits. -/
theorem no_bd_of_expansive (h : IsExpansive G X) : ¬ HasBd G (MC G X) := by
  rw [hasBd_iff]
  rintro ⟨ψ, hψ0, hψ⟩
  obtain ⟨U, hU, hexp⟩ := h
  obtain ⟨S, ε, hε, hS⟩ := nhds_chars U hU
  have hψ' : ∀ χ : X →ₜ+ UnitAddCircle, ∃ C : ℝ, ∀ g : G,
      ‖ψ ((1 : ℂ) ⊗ₜ[ℤ] rho G X g χ)‖ ≤ C := fun χ => hψ ((1 : ℂ) ⊗ₜ[ℤ] χ)
  obtain ⟨m0, hm0⟩ : ∃ m0 : X →ₜ+ UnitAddCircle, ψ ((1 : ℂ) ⊗ₜ[ℤ] m0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hψ0 (LinearMap.ext fun v => ?_)
    induction v with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul z χ =>
      have h1 : z ⊗ₜ[ℤ] χ = z • ((1 : ℂ) ⊗ₜ[ℤ] χ) := by rw [smul_tmul']; simp
      rw [h1, map_smul, hcon]; simp
  -- a real functional
  obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : (X →ₜ+ UnitAddCircle) →+ ℝ, φ m0 ≠ 0 ∧
      ∀ χ, ∃ C : ℝ, ∀ g, |φ (rho G X g χ)| ≤ C := by
    let ψ1 : (X →ₜ+ UnitAddCircle) →+ ℂ :=
      { toFun := fun χ => ψ ((1 : ℂ) ⊗ₜ[ℤ] χ)
        map_zero' := by rw [tmul_zero, map_zero]
        map_add' := fun a b => by rw [tmul_add, map_add] }
    by_cases hre : (ψ1 m0).re = 0
    · refine ⟨Complex.imAddGroupHom.comp ψ1, fun him => hm0 (Complex.ext hre him), fun χ => ?_⟩
      obtain ⟨C, hC⟩ := hψ' χ
      exact ⟨C, fun g => (Complex.abs_im_le_norm _).trans (hC g)⟩
    · refine ⟨Complex.reAddGroupHom.comp ψ1, hre, fun χ => ?_⟩
      obtain ⟨C, hC⟩ := hψ' χ
      exact ⟨C, fun g => (Complex.abs_re_le_norm _).trans (hC g)⟩
  choose C hC using hφ
  have hC0 : ∀ χ, 0 ≤ C χ := fun χ => (abs_nonneg _).trans (hC χ 1)
  let D : ℝ := ∑ χ ∈ S, C χ + |φ m0| + 1
  have hsum : 0 ≤ ∑ χ ∈ S, C χ := Finset.sum_nonneg fun χ _ => hC0 χ
  have hD : 0 < D := by positivity
  let s : ℝ := min ε 1 / (2 * D)
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hs : 0 < s := by positivity
  have hsD : ∀ a, a ≤ D → s * a < min ε 1 := fun a ha => by
    calc s * a ≤ s * D := mul_le_mul_of_nonneg_left ha hs.le
      _ = min ε 1 / 2 := by simp only [s]; field_simp
      _ < min ε 1 := half_lt_self hmin
  obtain ⟨x, hx⟩ := exists_eval (X := X)
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp ((AddMonoidHom.mulLeft s).comp φ))
  have hx' : ∀ χ : X →ₜ+ UnitAddCircle, ((s * φ χ : ℝ) : UnitAddCircle) = χ x := hx
  have hx0 : x = 0 := by
    refine hexp x fun g => hS _ fun χ hχ => ?_
    have h1 : χ (g • x) = rho G X g⁻¹ χ x := by rw [rho_apply, inv_inv]
    rw [h1, ← hx']
    have h2 : ‖((s * φ (rho G X g⁻¹ χ) : ℝ) : UnitAddCircle)‖ ≤ |s * φ (rho G X g⁻¹ χ)| :=
      QuotientAddGroup.norm_mk_le_norm
    refine h2.trans_lt ?_
    rw [abs_mul, abs_of_pos hs]
    refine (hsD _ ?_).trans_le (min_le_left _ _)
    refine (hC χ g⁻¹).trans ?_
    have := Finset.single_le_sum (fun χ _ => hC0 χ) hχ
    simp only [D]
    linarith [abs_nonneg (φ m0)]
  have h3 := hx' m0
  rw [hx0, map_zero, AddCircle.coe_eq_zero_iff] at h3
  obtain ⟨n, hn⟩ := h3
  have h4 : |s * φ m0| < 1 := by
    rw [abs_mul, abs_of_pos hs]
    exact (hsD _ (by simp only [D]; linarith)).trans_le (min_le_right _ _)
  rw [← hn] at h4
  simp only [zsmul_eq_mul, mul_one] at h4 hn
  have h5 : n = 0 := by
    rw [← Int.cast_abs] at h4
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [h5] at hn
  exact (mul_ne_zero hs.ne' hφ0) (by simpa using hn.symm)

/-- integration of coefficients against `u` -/
noncomputable def L (u : G → ℝ) : MonoidAlgebra ℤ G →+ ℝ :=
  MonoidAlgebra.liftNC (Int.castAddHom ℝ) u

lemma L_single (u : G → ℝ) (g : G) (c : ℤ) : L u (MonoidAlgebra.single g c) = c * u g := by
  simp [L, MonoidAlgebra.liftNC_single]

lemma L_bound (a : MonoidAlgebra ℤ G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : G → ℝ) (ε : ℝ), 0 ≤ ε →
    (∀ g, |u g| ≤ ε) → ∀ h, |L u (MonoidAlgebra.of ℤ G h * a)| ≤ C * ε := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, le_rfl, fun u ε _ _ h => by simp⟩
  | add a b ha hb =>
    obtain ⟨C, hC, h1⟩ := ha
    obtain ⟨D, hD, h2⟩ := hb
    refine ⟨C + D, by positivity, fun u ε hε hu h => ?_⟩
    rw [mul_add, map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h1 u ε hε hu h) (h2 u ε hε hu h))
  | single g c =>
    refine ⟨|(c : ℝ)|, abs_nonneg _, fun u ε hε hu h => ?_⟩
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, L_single, abs_mul]
    exact mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)

/-- A finitely presented character group without bounded functionals gives an expansive action. -/
theorem expansive_of_no_bd [IsNoetherianRing (MonoidAlgebra ℤ G)]
    [Module.Finite (MonoidAlgebra ℤ G) (MZ G X)] (h : ¬ HasBd G (MC G X)) : IsExpansive G X := by
  classical
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' (MonoidAlgebra ℤ G) (MZ G X)
  obtain ⟨T, hT⟩ := (isNoetherian_def.1 (inferInstance :
    IsNoetherian (MonoidAlgebra ℤ G) (Fin n → MonoidAlgebra ℤ G))) (LinearMap.ker p)
  let Φ : (Fin n → G → ℝ) → (Fin n → MonoidAlgebra ℤ G) →+ ℝ := fun u =>
    ∑ i, (L (u i)).comp (Pi.evalAddMonoidHom _ i)
  have hΦ : ∀ u r, Φ u r = ∑ i, L (u i) (r i) := fun u r => by
    simp [Φ, AddMonoidHom.finsetSum_apply]
  have hbound : ∀ r : Fin n → MonoidAlgebra ℤ G, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Fin n → G → ℝ) (ε : ℝ),
      0 ≤ ε → (∀ i g, |u i g| ≤ ε) → ∀ h, |Φ u (MonoidAlgebra.of ℤ G h • r)| ≤ C * ε := by
    intro r
    choose C hC0 hC using fun i => L_bound (r i)
    refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun u ε hε hu h => ?_⟩
    rw [hΦ, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hC i (u i) ε hε (hu i) h)
  choose C hC0 hC using hbound
  let ε : ℝ := 1 / (∑ r ∈ T, C r + 1)
  have hsum : 0 ≤ ∑ r ∈ T, C r := Finset.sum_nonneg fun r _ => hC0 r
  have hε : 0 < ε := by positivity
  let χ : Fin n → (X →ₜ+ UnitAddCircle) := fun i => eZ G X (p (Pi.single i 1))
  by_contra hne
  have hU : {x : X | ∀ i, ‖χ i x‖ < ε} ∈ 𝓝 (0 : X) := by
    have : {x : X | ∀ i, ‖χ i x‖ < ε} = ⋂ i, {x | ‖χ i x‖ < ε} := by ext; simp
    rw [this, Filter.iInter_mem]
    intro i
    have hc : Continuous fun x => ‖χ i x‖ := (χ i).continuous_toFun.norm
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hε)
  obtain ⟨z, hz, hz0⟩ : ∃ z : X, (∀ g : G, g • z ∈ {x : X | ∀ i, ‖χ i x‖ < ε}) ∧ z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ⟨_, hU, hcon⟩
  -- small real lifts
  have hlift : ∀ i (g : G), ∃ u : ℝ, (u : UnitAddCircle) = rho G X g (χ i) z ∧ |u| ≤ ε := by
    intro i g
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (rho G X g (χ i) z)
    have ht' : ((t : ℝ) : UnitAddCircle) = rho G X g (χ i) z := ht
    refine ⟨t - round t, ?_, ?_⟩
    · rw [← ht', AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨round t, by simp⟩
    · rw [← UnitAddCircle.norm_eq, ht', rho_apply]
      exact (hz g⁻¹ i).le
  choose u hu1 hu2 using hlift
  let ez : MZ G X →+ UnitAddCircle := (evalAt X z).comp (eZ G X).toLinearMap.toAddMonoidHom
  have hez : ∀ m, ez m = eZ G X m z := fun _ => rfl
  have hΦz : ∀ r, ((Φ u r : ℝ) : UnitAddCircle) = ez (p r) := by
    intro r
    have h1 : ∀ (i : Fin n) (a : MonoidAlgebra ℤ G), ((L (u i) a : ℝ) : UnitAddCircle) =
        ez (p (Pi.single i a)) := by
      intro i a
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, Pi.single_zero, map_zero, map_zero]; rfl
      | add a b ha hb =>
        rw [map_add, AddCircle.coe_add, ha, hb, Pi.single_add, map_add, map_add]
      | single g c =>
        have h2 : (Pi.single i (MonoidAlgebra.single g c) : Fin n → MonoidAlgebra ℤ G) =
            c • (MonoidAlgebra.of ℤ G g • Pi.single i 1) := by
          rw [← Pi.single_smul, ← Pi.single_smul]; simp
        rw [h2, map_zsmul p, p.map_smul, L_single, map_zsmul ez, hez, eZ_smul, ← hu1,
          ← AddCircle.coe_zsmul, zsmul_eq_mul]
    have h4 : r = ∑ i, Pi.single i (r i) := (Finset.univ_sum_single r).symm
    conv_rhs => rw [h4]
    rw [map_sum, map_sum, hΦ]
    simp only [← h1]
    exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
  -- `Φ` vanishes on relations
  have hker : ∀ r ∈ LinearMap.ker p, Φ u r = 0 := by
    intro r hr
    rw [← hT] at hr
    suffices ∀ h : G, Φ u (MonoidAlgebra.of ℤ G h • r) = 0 by
      have := this 1
      rwa [map_one, one_smul] at this
    induction hr using Submodule.span_induction with
    | mem r hr =>
      intro h
      have hrk : r ∈ LinearMap.ker p := hT ▸ Submodule.subset_span hr
      have h1 : ((Φ u (MonoidAlgebra.of ℤ G h • r) : ℝ) : UnitAddCircle) = 0 := by
        rw [hΦz, map_smul, LinearMap.mem_ker.1 hrk, smul_zero, map_zero]
      obtain ⟨m, hm⟩ := AddCircle.coe_eq_zero_iff (1 : ℝ) |>.1 h1
      have h2 := hC r u ε hε.le hu2 h
      have h3 : C r * ε < 1 := by
        have h4 := Finset.single_le_sum (fun r _ => hC0 r) hr
        simp only [ε]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      simp only [zsmul_eq_mul, mul_one] at hm
      rw [← hm] at h2 ⊢
      have h4 : |(m : ℝ)| < 1 := h2.trans_lt h3
      rw [← Int.cast_abs] at h4
      have : |m| < 1 := by exact_mod_cast h4
      rw [Int.abs_lt_one_iff.1 this]; simp
    | zero => intro h; simp
    | add x y _ _ hx hy => intro h; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx =>
      intro h
      rw [smul_smul]
      generalize MonoidAlgebra.of ℤ G h * a = b
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [add_smul, map_add, ha, hb, add_zero]
      | single g c =>
        have : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℤ G g := by simp
        rw [this, smul_assoc, map_zsmul, hx, smul_zero]
  have hdesc : ∀ r s, p r = p s → Φ u r = Φ u s := fun r s hrs => by
    rw [← sub_eq_zero, ← map_sub]
    exact hker _ (by rw [LinearMap.mem_ker, map_sub, hrs, sub_self])
  choose σ hσ' using fun m : X →ₜ+ UnitAddCircle => hp ((eZ G X).symm m)
  have hσ : ∀ m, eZ G X (p (σ m)) = m := fun m => by rw [hσ', LinearEquiv.apply_symm_apply]
  let φ : (X →ₜ+ UnitAddCircle) →ₗ[ℤ] ℂ := AddMonoidHom.toIntLinearMap
    { toFun := fun m => ((Φ u (σ m) : ℝ) : ℂ)
      map_zero' := by
        rw [hdesc (σ 0) 0 (by rw [hσ', map_zero, map_zero]), map_zero, Complex.ofReal_zero]
      map_add' := fun a b => by
        rw [hdesc (σ (a + b)) (σ a + σ b) (by rw [hσ', map_add, map_add, hσ', hσ']), map_add,
          Complex.ofReal_add] }
  have hφ : ∀ m, φ m = ((Φ u (σ m) : ℝ) : ℂ) := fun r => rfl
  obtain ⟨m0, hm0⟩ : ∃ m0 : X →ₜ+ UnitAddCircle, m0 z ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hz0 (separate z hcon)
  rw [hasBd_iff] at h
  refine h ⟨φ.liftBaseChange ℂ, fun h0 => ?_, fun v => ?_⟩
  · have h1 := LinearMap.liftBaseChange_tmul ℂ φ 1 m0
    rw [h0, one_smul, hφ] at h1
    have h3 : Φ u (σ m0) = 0 := by
      have : ((Φ u (σ m0) : ℝ) : ℂ) = 0 := h1.symm
      exact_mod_cast this
    have h4 := hΦz (σ m0)
    rw [h3, hez, hσ] at h4
    exact hm0 h4.symm
  · induction v with
    | add x y hx hy =>
      obtain ⟨C, hC⟩ := hx
      obtain ⟨D, hD⟩ := hy
      refine ⟨C + D, fun g => ?_⟩
      rw [map_add, map_add]
      exact (norm_add_le _ _).trans (add_le_add (hC g) (hD g))
    | tmul c m =>
      refine ⟨‖c‖ * (C (σ m) * ε), fun g => ?_⟩
      rw [rhoC_tmul, LinearMap.liftBaseChange_tmul, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hφ, hdesc _ (MonoidAlgebra.of ℤ G g • σ m) (by
        apply (eZ G X).injective
        rw [hσ, map_smul, eZ_smul, hσ]), Complex.norm_real]
      exact hC _ u ε hε.le hu2 g
end one

end Transfer
