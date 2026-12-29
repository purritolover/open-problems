import InnerProd.Statement
import InnerProd.Space

/-! The counterexample in every dimension `n ≥ 3`. -/

open Module InnerProd

/-- The space `ℝ^(m+1) × ℝ`, to carry the new norm. -/
def V (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1)) × ℝ

namespace V

variable (m : ℕ)

noncomputable instance : AddCommGroup (V m) :=
  inferInstanceAs (AddCommGroup (EuclideanSpace ℝ (Fin (m + 1)) × ℝ))
noncomputable instance : Module ℝ (V m) :=
  inferInstanceAs (Module ℝ (EuclideanSpace ℝ (Fin (m + 1)) × ℝ))

/-- The identity map to the usual product. -/
noncomputable def toProd : V m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) × ℝ := LinearEquiv.refl ℝ _

noncomputable instance : Norm (V m) := ⟨fun x => N (toProd m x)⟩

lemma norm_def (x : V m) : ‖x‖ = N (toProd m x) := rfl

lemma core : NormedSpace.Core ℝ (V m) where
  norm_nonneg x := N_nonneg _
  norm_smul c x := by rw [norm_def, norm_def, map_smul, N_smul, Real.norm_eq_abs]
  norm_triangle x y := by simp only [norm_def, map_add]; exact N_add _ _
  norm_eq_zero_iff x := by
    rw [norm_def]
    constructor
    · intro h
      by_contra hx
      exact (N_pos ((toProd m).map_ne_zero_iff.2 hx)).ne' h
    · rintro rfl; rw [map_zero, N_zero]

noncomputable instance : NormedAddCommGroup (V m) := NormedAddCommGroup.ofCore (core m)
noncomputable instance : NormedSpace ℝ (V m) := NormedSpace.ofCore (core m)

lemma finrank_eq : finrank ℝ (V m) = m + 2 := by
  rw [(toProd m).finrank_eq]; simp

instance : FiniteDimensional ℝ (V m) := Module.finite_of_finrank_pos (by rw [finrank_eq]; omega)

lemma smooth : SmoothNorm (V m) := by
  intro x hx
  have h := N_diff ((toProd m).map_ne_zero_iff.2 hx)
  have hL : DifferentiableAt ℝ (fun y => toProd m y) x :=
    (LinearMap.toContinuousLinearMap (toProd m).toLinearMap).differentiableAt
  exact h.comp x hL

instance strictConvex : StrictConvexSpace ℝ (V m) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hxy h => hxy ?_
  have : N (toProd m x + toProd m y) = N (toProd m x) + N (toProd m y) := by
    rw [← map_add, ← norm_def, ← norm_def, ← norm_def, h, hx, hy]; norm_num
  have := N_add_eq this
  rw [← norm_def, ← norm_def, hx, hy, one_smul, one_smul] at this
  exact ((toProd m).injective this).symm

lemma not_inner : ¬ Nonempty (InnerProductSpace ℝ (V m)) := by
  rintro ⟨h⟩
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (m + 1))) zero_le_one
  have h1 := parallelogram_law_with_norm ℝ ((toProd m).symm (e, 0)) ((toProd m).symm (0, 1))
  apply no_parallelogram he
  rw [← map_add, ← map_sub] at h1
  simp only [norm_def, LinearEquiv.apply_symm_apply] at h1
  exact h1

lemma strongBasis : EveryUnitVectorInStrongBasis (V m) := by
  classical
  intro x hx
  obtain ⟨b, ψ, b0, b1, b2, b3⟩ := exists_family (m := m) (by simp) (toProd m x) hx
  have card : Fintype.card (Fin (finrank ℝ (V m))) = Fintype.card (Option (Fin (m + 1))) := by
    simp [finrank_eq]
  let σ := Fintype.equivOfCardEq card
  let c : Fin (finrank ℝ (V m)) → V m := fun i => (toProd m).symm (b (σ i))
  have hc : ∀ i, toProd m (c i) = b (σ i) := fun i => (toProd m).apply_symm_apply _
  have pair : ∀ i j, ψ (σ i) (toProd m (c j)) = if i = j then 1 else 0 := by
    intro i j; rw [hc, b2]; simp [σ.injective.eq_iff]
  have li : LinearIndependent ℝ c := by
    rw [Fintype.linearIndependent_iff]
    intro r hr i
    have := congrArg (fun v => ψ (σ i) (toProd m v)) hr
    simpa [map_sum, map_smul, pair] using this
  let B := basisOfLinearIndependentOfCardEqFinrank' c li (by simp)
  have hB : ⇑B = c := coe_basisOfLinearIndependentOfCardEqFinrank' c li (by simp)
  refine ⟨B, ?_, σ.symm (some 0), ?_⟩
  · rw [hB]
    intro i
    have n1 : ‖c i‖ = 1 := by rw [norm_def, hc, b1]
    refine ⟨n1, fun r ⟨j, hj, hr⟩ => ?_⟩
    rw [n1, norm_def, map_add, hc]
    apply b3
    · intro h0
      have := congrArg (ψ (σ j)) h0
      simp only [map_sum, map_smul, pair, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq] at this
      rw [ite_eq_left (by simp [hj])] at this
      exact hr this
    · simp only [map_sum, map_smul, pair, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq]
      simp
  · rw [hB]; apply (toProd m).injective; rw [hc]; simp [b0]

end V

/-- In every dimension `n ≥ 3` there is a real normed space, smooth and strictly convex, in which
every unit vector belongs to a strongly orthonormal basis, but whose norm does not come from an
inner product. -/
theorem exists_counterexample (n : ℕ) (hn : 3 ≤ n) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      finrank ℝ E = n ∧ SmoothNorm E ∧ StrictConvexSpace ℝ E ∧
      EveryUnitVectorInStrongBasis E ∧ ¬ Nonempty (InnerProductSpace ℝ E) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨V m, inferInstance, inferInstance, V.finrank_eq m, V.smooth m, V.strictConvex m,
    V.strongBasis m, V.not_inner m⟩

/-- The conjecture is false in every dimension `n ≥ 3`. -/
theorem conjecture_false (n : ℕ) (hn : 3 ≤ n) : ¬ SainPaulDebnathConjecture n := by
  intro h
  obtain ⟨E, i1, i2, h1, h2, -, h4, h5⟩ := exists_counterexample n hn
  exact h5 ((h E h1 h2).2 h4)

#print axioms exists_counterexample
#print axioms conjecture_false
