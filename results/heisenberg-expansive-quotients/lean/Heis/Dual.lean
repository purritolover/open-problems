import Heis.Chars

/-! # Pontryagin duality for compact abelian groups, as far as it is needed -/

open MeasureTheory Topology Filter

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Chars

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [T2Space X]

/-- Finitely many characters control a neighbourhood of `0`. -/
theorem nhds_chars (V : Set X) (hV : V ∈ 𝓝 (0 : X)) :
    ∃ (S : Finset (X →ₜ+ UnitAddCircle)) (ε : ℝ), 0 < ε ∧ ∀ x, (∀ χ ∈ S, ‖χ x‖ < ε) → x ∈ V := by
  classical
  have hK : IsCompact (interior V)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have h1 : ∀ x ∈ (interior V)ᶜ, ∃ χ : X →ₜ+ UnitAddCircle, χ x ≠ 0 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    exact hx (separate x hcon ▸ mem_interior_iff_mem_nhds.2 hV)
  choose! χ hχ using h1
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun x => {y | ‖χ x x‖ / 2 < ‖χ x y‖})
    (fun x hx => by
      have hc : Continuous fun y => ‖χ x y‖ := (χ x).continuous_toFun.norm
      refine (isOpen_lt continuous_const hc).mem_nhds ?_
      have := norm_pos_iff.2 (hχ x hx)
      change ‖χ x x‖ / 2 < ‖χ x x‖
      linarith)
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ t, ε ≤ ‖χ x x‖ / 2 := by
    by_cases hne : t.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := t.exists_min_image (fun x => ‖χ x x‖ / 2) hne
      exact ⟨_, half_pos (norm_pos_iff.2 (hχ x0 (ht x0 hx0))), hmin⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, by simp [hne]⟩
  refine ⟨t.image χ, ε, hε, fun x hx => ?_⟩
  by_contra hxV
  have hx' : x ∈ (interior V)ᶜ := fun h => hxV (interior_subset h)
  obtain ⟨z, hz, hzx⟩ := Set.mem_iUnion₂.1 (hcov hx')
  have h1 := hx (χ z) (Finset.mem_image_of_mem _ hz)
  exact absurd (hzx : ‖χ z z‖ / 2 < ‖χ z x‖) (not_lt.2 (h1.le.trans (hεt z hz)))

noncomputable def e (χ : X →ₜ+ UnitAddCircle) : C(X, ℂ) :=
  ⟨fun x => (AddCircle.toCircle (χ x) : ℂ),
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp χ.continuous_toFun)⟩

lemma e_apply (χ : X →ₜ+ UnitAddCircle) (x : X) : e χ x = (AddCircle.toCircle (χ x) : ℂ) := rfl

lemma e_zero : e (0 : X →ₜ+ UnitAddCircle) = 1 := by
  ext x; rw [e_apply]; simp

lemma e_add (χ ψ : X →ₜ+ UnitAddCircle) : e (χ + ψ) = e χ * e ψ := by
  ext x; rw [e_apply, ContinuousMap.mul_apply, e_apply, e_apply, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]; rfl

lemma e_neg (χ : X →ₜ+ UnitAddCircle) : e (-χ) = star (e χ) := by
  ext x
  change ((AddCircle.toCircle (-(χ x)) : Circle) : ℂ) = star ((AddCircle.toCircle (χ x) : ℂ))
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]; rfl

/-- A group of characters that separates points contains every character. -/
theorem all_of_separates (M0 : AddSubgroup (X →ₜ+ UnitAddCircle))
    (h : ∀ x : X, (∀ χ ∈ M0, χ x = 0) → x = 0) : M0 = ⊤ := by
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := Measure.addHaar
  have hint : ∀ χ : X →ₜ+ UnitAddCircle, χ ≠ 0 → ∫ x, e χ x ∂μ = 0 := by
    intro χ hχ
    obtain ⟨t, ht⟩ : ∃ t, χ t ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hχ (by ext x; exact hcon x)
    have h1 : ∫ x, e χ (x + t) ∂μ = ∫ x, e χ x ∂μ := integral_add_right_eq_self _ t
    have h2 : ∀ x, e χ (x + t) = e χ x * e χ t := fun x => by
      simp only [e_apply]; rw [map_add, AddCircle.toCircle_add, Circle.coe_mul]
    simp only [h2] at h1
    rw [integral_mul_const] at h1
    have h3 : e χ t ≠ 1 := by
      intro h3
      apply ht
      apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
      rw [AddCircle.toCircle_zero]
      exact Subtype.ext h3
    have h4 : (∫ x, e χ x ∂μ) * (e χ t - 1) = 0 := by rw [mul_sub, h1]; ring
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h3)
  let A0 : Subalgebra ℂ C(X, ℂ) := (Submodule.span ℂ (e '' (M0 : Set (X →ₜ+ UnitAddCircle)))).toSubalgebra
    (Submodule.subset_span ⟨0, M0.zero_mem, e_zero⟩) (by
      intro f g hf hg
      induction hf, hg using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact Submodule.subset_span ⟨a + b, M0.add_mem ha hb, e_add a b⟩
      | zero_left => simp
      | zero_right => simp
      | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
      | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul_left r x y _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1
      | smul_right r x y _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1)
  let A : StarSubalgebra ℂ C(X, ℂ) :=
    { A0 with
      star_mem' := by
        intro f hf
        change f ∈ Submodule.span ℂ (e '' (M0 : Set (X →ₜ+ UnitAddCircle))) at hf
        change star f ∈ Submodule.span ℂ (e '' (M0 : Set (X →ₜ+ UnitAddCircle)))
        induction hf using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨a, ha, rfl⟩ := hx
          exact Submodule.subset_span ⟨-a, M0.neg_mem ha, e_neg a⟩
        | zero => simp
        | add x y _ _ h1 h2 => rw [star_add]; exact Submodule.add_mem _ h1 h2
        | smul r x _ h1 => rw [star_smul]; exact Submodule.smul_mem _ _ h1 }
  have hA : A.topologicalClosure = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intro x y hxy
    by_contra hcon
    push Not at hcon
    refine hxy (sub_eq_zero.1 (h (x - y) fun χ hχ => ?_))
    have h1 := hcon (e χ) ⟨e χ, Submodule.subset_span ⟨χ, hχ, rfl⟩, rfl⟩
    have h2 : χ x = χ y := AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (Subtype.ext h1)
    rw [map_sub, h2, sub_self]
  rw [eq_top_iff]
  rintro ψ -
  by_contra hψ
  have hdense : Dense (A : Set C(X, ℂ)) := by
    intro f
    have : f ∈ A.topologicalClosure := hA ▸ StarSubalgebra.mem_top
    exact this
  have hint' : ∀ f : C(X, ℂ), Integrable f μ := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont : Continuous fun f : C(X, ℂ) => ∫ x, (e (-ψ) * f) x ∂μ := by
    have h1 : Continuous fun f : C(X, ℂ) => ∫ x, f x ∂μ := by
      refine continuous_iff_continuousAt.2 fun f0 => ?_
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (g := fun f => ‖f - f0‖ * μ.real Set.univ) (fun f => ?_) ?_)
      · rw [← integral_sub (hint' f) (hint' f0)]
        exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x =>
          (f - f0).norm_coe_le_norm x)
      · have : Continuous fun f : C(X, ℂ) => ‖f - f0‖ * μ.real Set.univ := by fun_prop
        simpa using this.tendsto f0
    exact h1.comp (continuous_const.mul continuous_id)
  have hzero : ∀ f ∈ A, ∫ x, (e (-ψ) * f) x ∂μ = 0 := by
    intro f hf
    change f ∈ Submodule.span ℂ (e '' (M0 : Set (X →ₜ+ UnitAddCircle))) at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← e_add]
      refine hint _ fun h0 => hψ ?_
      have : a = ψ := by rwa [neg_add_eq_zero, eq_comm] at h0
      exact this ▸ ha
    | zero => simp
    | add x y _ _ h1 h2 =>
      rw [mul_add]
      refine (integral_add (hint' (e (-ψ) * x)) (hint' (e (-ψ) * y))).trans ?_
      rw [h1, h2, add_zero]
    | smul r x _ h1 =>
      rw [mul_smul_comm]
      refine (integral_const_mul r (fun a => (e (-ψ) * x) a)).trans ?_
      rw [h1, mul_zero]
  have hall : ∀ f : C(X, ℂ), ∫ x, (e (-ψ) * f) x ∂μ = 0 := fun f =>
    congrFun (hcont.ext_on hdense continuous_const hzero) f
  have h1 := hall (e ψ)
  rw [← e_add, neg_add_cancel, e_zero] at h1
  simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at h1
  have h2 : μ.real Set.univ ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨(isOpen_univ.measure_pos μ ⟨0, trivial⟩).ne', measure_ne_top _ _⟩
  simp [h2] at h1

/-- Every homomorphism from the character group to the circle is an evaluation. -/
theorem exists_eval (h : (X →ₜ+ UnitAddCircle) →+ UnitAddCircle) : ∃ x : X, ∀ χ, h χ = χ x := by
  let KK := (X →ₜ+ UnitAddCircle) → UnitAddCircle
  let ev : X →+ KK :=
    { toFun := fun x χ => χ x, map_zero' := funext fun χ => map_zero χ
      map_add' := fun x y => funext fun χ => map_add χ x y }
  have hev : Continuous ev := continuous_pi fun χ => χ.continuous_toFun
  let C : AddSubgroup KK := ev.range
  have hC : IsClosed (C : Set KK) := by
    have : (C : Set KK) = Set.range ev := rfl
    rw [this]; exact (isCompact_range hev).isClosed
  by_contra hcon
  have hmem : (h : KK) ∉ C := by
    rintro ⟨x, hx⟩; exact hcon ⟨x, fun χ => (congrFun hx χ).symm⟩
  haveI : T2Space (KK ⧸ C) := by
    haveI := hC
    infer_instance
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (KK ⧸ C) →ₜ+ UnitAddCircle, ψ ((h : KK) : KK ⧸ C) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmem ((QuotientAddGroup.eq_zero_iff _).1 (separate _ hall))
  let ψ' : KK →ₜ+ UnitAddCircle :=
    { toFun := fun y => ψ (y : KK ⧸ C)
      map_zero' := by simp
      map_add' := fun x y => by simp
      continuous_toFun := ψ.continuous_toFun.comp continuous_quot_mk }
  let pr : (X →ₜ+ UnitAddCircle) → (KK →ₜ+ UnitAddCircle) := fun χ =>
    { toFun := fun y => y χ, map_zero' := rfl, map_add' := fun _ _ => rfl
      continuous_toFun := continuous_apply χ }
  have hgen : AddSubgroup.closure (Set.range pr) = ⊤ := all_of_separates _ fun y hy => by
    ext χ; exact hy (pr χ) (AddSubgroup.subset_closure ⟨χ, rfl⟩)
  have hall : ∀ ρ ∈ AddSubgroup.closure (Set.range pr), ∃ χ0 : X →ₜ+ UnitAddCircle,
      ∀ y : (X →ₜ+ UnitAddCircle) →+ UnitAddCircle, ρ (y : KK) = y χ0 := by
    intro ρ hρ
    induction hρ using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨χ, rfl⟩ := hx; exact ⟨χ, fun y => rfl⟩
    | zero => exact ⟨0, fun y => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, fun y => by rw [map_add, ← hc, ← hd]; rfl⟩
    | neg a _ ha =>
      obtain ⟨c, hc⟩ := ha
      exact ⟨-c, fun y => by rw [map_neg, ← hc]; rfl⟩
  obtain ⟨χ0, hχ0⟩ := hall ψ' (hgen ▸ AddSubgroup.mem_top _)
  have h0 : χ0 = 0 := by
    ext x
    have h1 := hχ0 { toFun := fun χ => χ x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 : ψ' (ev x) = 0 := by
      change ψ ((ev x : KK) : KK ⧸ C) = 0
      rw [(QuotientAddGroup.eq_zero_iff _).2 (show ev x ∈ C from ⟨x, rfl⟩), map_zero]
    exact h1.symm.trans h2
  apply hψ
  have := hχ0 h
  rw [h0, map_zero] at this
  exact this

end Chars
