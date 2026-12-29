import SimplexAngles.Basic

open Affine Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace SimplexAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Conjecture 3.25 of Brandts and Cihangir**, first part. If all `k`-dimensional faces of an
`n`-simplex are nonobtuse (`1 ≤ k ≤ n`), then each facet makes an obtuse dihedral angle with at most
`n - k` other facets. -/
theorem card_obtuse_le {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ n) (s : Simplex ℝ E n)
    (h : ∀ (T : Finset (Fin (n + 1))) (hT : T.card = k + 1), Nonobtuse (s.face hT))
    (i : Fin (n + 1)) :
    {j | j ≠ i ∧ π / 2 < dihedralAngle s i j}.ncard ≤ n - k := by
  classical
  by_contra hcon
  push Not at hcon
  have hcoe : {j | j ≠ i ∧ π / 2 < dihedralAngle s i j} =
      ((Finset.univ.filter fun j => j ≠ i ∧ π / 2 < dihedralAngle s i j : Finset _) : Set _) := by
    ext; simp
  rw [hcoe, Set.ncard_coe_finset] at hcon
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
  have hJ' : ∀ j ∈ J, j ≠ i ∧ 0 < ⟪grad s i, grad s j⟫ := fun j hj => by
    have := hJ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨this.1, (dihedral_gt_iff s i j).1 this.2⟩
  -- projection of `grad s i` on the span of the normals in `J`
  let W : Submodule ℝ E := Submodule.span ℝ (grad s '' (J : Set (Fin (n + 1))))
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((J.finite_toSet).image _)
  let p : E := W.starProjection (grad s i)
  have hpW : p ∈ W := Submodule.starProjection_apply_mem _ _
  have hp : ∀ x ∈ W, ⟪p, x⟫ = ⟪grad s i, x⟫ := fun x hx => by
    have := Submodule.starProjection_inner_eq_zero (K := W) (grad s i) x hx
    rw [inner_sub_left] at this
    linarith
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1) → ℝ, ∑ e ∈ J, y e • grad s e = p := by
    obtain ⟨y0, hy0⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hpW
    refine ⟨fun e => if h : e ∈ J then y0 ⟨e, h⟩ else 0, ?_⟩
    rw [← hy0, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun e _ => by simp
  have key : ∀ j ∈ J, y j ≤ 0 := by
    intro j hj
    have hT : (Finset.univ \ J.erase j).card = k + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_erase_of_mem hj, hJc]
      simp; omega
    set T := Finset.univ \ J.erase j with hTdef
    let t := s.face hT
    let f : Fin (k + 1) → Fin (n + 1) := T.orderEmbOfFin hT
    have hf : Function.Injective f := (T.orderEmbOfFin hT).injective
    have ht : ∀ a, t.points a = s.points (f a) := fun a => rfl
    have hr : ∀ e, (∃ a, f a = e) ↔ e ∈ T := fun e => by
      have := Finset.range_orderEmbOfFin T hT
      rw [← Finset.mem_coe, ← this]; rfl
    obtain ⟨a, ha⟩ := (hr j).2 (by simp [hTdef])
    obtain ⟨r, hrr⟩ := (hr i).2 (by
      simp only [hTdef, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
      exact fun hh => (hJ' i hh.2).1 rfl)
    have hra : r ≠ a := by rintro rfl; exact (hJ' j hj).1 (ha.symm.trans hrr)
    obtain ⟨h1, h2, h3⟩ := grad_face_decomp s t f hf ht hra
    have hmem : grad t a ∈ W := by
      rw [h1]
      refine Submodule.sum_mem _ fun e _ => ?_
      by_cases he : e ∈ J
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, rfl⟩)
      · obtain ⟨b, hb⟩ := (hr e).2 (by simp [hTdef, he])
        have hba : b ≠ a := by rintro rfl; exact he (by rw [← hb, ha]; exact hj)
        rw [← hb, h3 b hba, zero_smul]; exact W.zero_mem
    have e1 : ⟪p, grad t a⟫ = ⟪grad t r, grad t a⟫ := by
      rw [hp _ hmem, ← hrr, inner_grad_face s t f hf ht r (grad_mem t a)]
    have e2 : ⟪p, grad t a⟫ = y j * ⟪grad t a, grad t a⟫ := by
      rw [← hy, sum_inner, Finset.sum_eq_single_of_mem j hj]
      · rw [real_inner_smul_left, ← ha, inner_grad_face s t f hf ht a (grad_mem t a)]
      · intro e he hej
        rw [real_inner_smul_left, inner_grad_out s t f ht (e := e) _ (grad_mem t a), mul_zero]
        intro b hb
        have := (hr e).1 ⟨b, hb⟩
        simp [hTdef, he, hej] at this
    have e3 : ⟪grad t r, grad t a⟫ ≤ 0 := (nonobtuse_iff t).1 (h T hT) r a hra
    have := grad_self_pos t a
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hc this]
  have hJne : J.Nonempty := by rw [← Finset.card_pos, hJc]; omega
  have hpp : ⟪p, p⟫ ≤ 0 := by
    rw [hp p hpW, ← hy, inner_sum]
    refine Finset.sum_nonpos fun j hj => ?_
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonpos_of_nonneg (key j hj) (hJ' j hj).2.le
  have hp0 : p = 0 := real_inner_self_nonpos.1 hpp
  obtain ⟨j, hj⟩ := hJne
  have := hp (grad s j) (Submodule.subset_span ⟨j, hj, rfl⟩)
  rw [hp0, inner_zero_left] at this
  exact absurd (hJ' j hj).2 (by rw [← this]; simp)

lemma dihedralAngle_comm {n : ℕ} [NeZero n] (s : Simplex ℝ E n) (i j) :
    dihedralAngle s i j = dihedralAngle s j i := by
  rw [dihedralAngle, dihedralAngle, angle_comm]

/-- **Conjecture 3.25**, second part: the simplex has at most `⌊(n + 1)(n - k) / 2⌋` obtuse
dihedral angles. -/
theorem card_obtuse_total_le {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ n) (s : Simplex ℝ E n)
    (h : ∀ (T : Finset (Fin (n + 1))) (hT : T.card = k + 1), Nonobtuse (s.face hT)) :
    {p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2 ∧ π / 2 < dihedralAngle s p.1 p.2}.ncard
      ≤ (n + 1) * (n - k) / 2 := by
  classical
  let D : Fin (n + 1) → Finset (Fin (n + 1)) := fun i =>
    Finset.univ.filter fun j => j ≠ i ∧ π / 2 < dihedralAngle s i j
  have hD : ∀ i, (D i).card ≤ n - k := fun i => by
    have := card_obtuse_le hk s h i
    rwa [show {j | j ≠ i ∧ π / 2 < dihedralAngle s i j} = (D i : Set _) by ext; simp [D],
      Set.ncard_coe_finset] at this
  let L : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ π / 2 < dihedralAngle s p.1 p.2
  rw [show {p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2 ∧ π / 2 < dihedralAngle s p.1 p.2}
    = (L : Set _) by ext; simp [L], Set.ncard_coe_finset]
  let L' := L.map (Equiv.prodComm _ _).toEmbedding
  have hdis : Disjoint L L' := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [L, L', Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd h1.1 (not_lt.2 h2.1.le)
  have hsub : L ∪ L' ⊆ Finset.univ.biUnion fun i => (D i).map ⟨fun j => (i, j), fun _ _ h => by
      simpa using h⟩ := by
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_union, Finset.mem_map_equiv] at hab
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk] at hab
    refine Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_map.2 ⟨b, ?_, rfl⟩⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hab with hab | hab
    · exact ⟨hab.1.ne', hab.2⟩
    · exact ⟨hab.1.ne, by rw [dihedralAngle_comm]; exact hab.2⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map] at h1
  have h2 : ∑ i, ((D i).map ⟨fun j => (i, j), fun _ _ h => by simpa using h⟩ :
      Finset (Fin (n + 1) × Fin (n + 1))).card ≤ (n + 1) * (n - k) := by
    refine (Finset.sum_le_card_nsmul _ _ (n - k) fun i _ => ?_).trans (by simp)
    rw [Finset.card_map]; exact hD i
  rw [Nat.le_div_iff_mul_le two_pos]
  omega

/-! ### The matrix form -/

lemma solve_gramian {n : ℕ} [NeZero n] (s : Simplex ℝ E n) (l : Fin (n + 1)) (x c : Fin n → ℝ)
    (hx : (vertexGramian s l).mulVec x = c) {z : E} (hz : z ∈ dir s)
    (hzc : ∀ a, ⟪z, s.points (l.succAbove a) - s.points l⟫ = c a) (a : Fin n) :
    x a = ⟪grad s (l.succAbove a), z⟫ := by
  have : z = ∑ b, x b • (s.points (l.succAbove b) - s.points l) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_inner s l (Submodule.sub_mem _ hz (Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (sub_mem_dir s _ _))) fun e => ?_
    rcases Fin.eq_self_or_eq_succAbove l e with rfl | ⟨e, rfl⟩
    · simp
    · rw [inner_sub_left, hzc, ← hx, sum_inner, sub_eq_zero]
      simp only [Matrix.mulVec, dotProduct, vertexGramian, Matrix.of_apply, real_inner_smul_left]
      exact Finset.sum_congr rfl fun b _ => by rw [mul_comm, real_inner_comm]
  rw [this, inner_sum, Finset.sum_eq_single a]
  · rw [real_inner_smul_right, inner_grad]; simp [Fin.ne_succAbove]
  · intro b _ hb
    rw [real_inner_smul_right, inner_grad]; simp [Fin.ne_succAbove, hb]
  · simp

/-- **Conjecture 3.25, matrix form**, first claim: the solution of `G x = e` has at most `n - k`
negative entries. -/
theorem card_neg_le {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ n) (s : Simplex ℝ E n)
    (h : ∀ (T : Finset (Fin (n + 1))) (hT : T.card = k + 1), Nonobtuse (s.face hT))
    (l : Fin (n + 1)) (x : Fin n → ℝ) (hx : (vertexGramian s l).mulVec x = fun _ => 1) :
    {a | x a < 0}.ncard ≤ n - k := by
  refine le_trans ?_ (card_obtuse_le hk s h l)
  rw [← Set.ncard_image_of_injective _ (Fin.succAbove_right_injective (p := l))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨Fin.succAbove_ne l a, (dihedral_gt_iff _ _ _).2 ?_⟩
  have := solve_gramian s l x _ hx (z := -grad s l) (Submodule.neg_mem _ (grad_mem s l))
    (fun a => by rw [inner_neg_left, inner_grad]; simp) a
  rw [inner_neg_right, real_inner_comm] at this
  simp only [Set.mem_ofPred_eq] at ha
  linarith

/-- **Conjecture 3.25, matrix form**, second claim, with `n - k + 1` in place of the misprinted
`k + 1`: the solution of `G y = e_j` has at most `n - k + 1` positive entries. -/
theorem card_pos_le {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ n) (s : Simplex ℝ E n)
    (h : ∀ (T : Finset (Fin (n + 1))) (hT : T.card = k + 1), Nonobtuse (s.face hT))
    (l : Fin (n + 1)) (j : Fin n) (y : Fin n → ℝ)
    (hy : (vertexGramian s l).mulVec y = Pi.single j 1) :
    {a | 0 < y a}.ncard ≤ n - k + 1 := by
  refine le_trans ?_ (Nat.succ_le_succ (card_obtuse_le hk s h (l.succAbove j)))
  rw [← Set.ncard_image_of_injective _ (Fin.succAbove_right_injective (p := l))]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (Set.ncard_insert_le (l.succAbove j) _)
  rintro _ ⟨a, ha, rfl⟩
  by_cases haj : a = j
  · exact Or.inl (by rw [haj])
  refine Or.inr ⟨fun hh => haj (Fin.succAbove_right_injective hh), (dihedral_gt_iff _ _ _).2 ?_⟩
  have := solve_gramian s l y _ hy (z := grad s (l.succAbove j)) (grad_mem s _)
    (fun a => by rw [inner_grad]; simp [Fin.ne_succAbove, Pi.single_apply]) a
  rw [real_inner_comm, ← this]
  exact ha

end SimplexAngles
