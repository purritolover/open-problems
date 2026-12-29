import SimplexAngles.Basic

open Affine Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace SimplexAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- barycentric coordinate `i` -/
noncomputable def coord (s : Simplex ℝ E n) (i : Fin (n + 1)) (x : E) : ℝ :=
  1 + ⟪grad s i, x - s.points i⟫

lemma coord_sub (s : Simplex ℝ E n) (i) (x y : E) :
    coord s i x - coord s i y = ⟪grad s i, x - y⟫ := by
  rw [coord, coord, add_sub_add_left_eq_sub, ← inner_sub_right]; congr 1; abel

lemma coord_point (s : Simplex ℝ E n) (i a) : coord s i (s.points a) = if a = i then 1 else 0 := by
  rw [coord, inner_grad]; simp

lemma coord_combination (s : Simplex ℝ E n) (i) (w : Fin (n + 1) → ℝ) (hw : ∑ a, w a = 1) :
    coord s i (Finset.univ.affineCombination ℝ s.points w) = w i := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, coord]
  have : ∑ a, w a • s.points a - s.points i = ∑ a, w a • (s.points a - s.points i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [this, inner_sum]
  simp only [real_inner_smul_right, inner_grad, if_true, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, hw]
  ring

lemma exists_weights (s : Simplex ℝ E n) {x : E} (hx : x ∈ affineSpan ℝ (Set.range s.points)) :
    ∑ a, coord s a x = 1 ∧
      Finset.univ.affineCombination ℝ s.points (fun a => coord s a x) = x := by
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  have : (fun a => coord s a (Finset.univ.affineCombination ℝ s.points w)) = w := by
    ext a; exact coord_combination s a w hw
  rw [this]; exact ⟨hw, rfl⟩

lemma mem_closedInterior_iff (s : Simplex ℝ E n) {x : E}
    (hx : x ∈ affineSpan ℝ (Set.range s.points)) :
    x ∈ s.closedInterior ↔ ∀ a, 0 ≤ coord s a x := by
  obtain ⟨h1, h2⟩ := exists_weights s hx
  conv_lhs => rw [← h2]
  rw [Simplex.affineCombination_mem_closedInterior_iff h1]
  refine ⟨fun h a => (h a).1, fun h a => ⟨h a, ?_⟩⟩
  rw [← h1]
  exact Finset.single_le_sum (f := fun a => coord s a x) (fun b _ => h b) (Finset.mem_univ a)

lemma pos_of_mem_interior (s : Simplex ℝ E n) {x : E} (hx : x ∈ s.interior) (a) :
    0 < coord s a x := by
  have hx' := s.closedInterior_subset_affineSpan (s.interior_subset_closedInterior hx)
  obtain ⟨h1, h2⟩ := exists_weights s hx'
  rw [← h2, Simplex.affineCombination_mem_interior_iff h1] at hx
  exact (hx a).1

lemma height_eq (s : Simplex ℝ E n) (i) :
    s.altitudeFoot i = s.points i - (⟪grad s i, grad s i⟫)⁻¹ • grad s i := by
  have hh := s.height_pos i
  have h2 : ⟪s.points i - s.altitudeFoot i, s.points i - s.altitudeFoot i⟫ = s.height i ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Simplex.height, dist_eq_norm]
  have : (⟪grad s i, grad s i⟫)⁻¹ = s.height i ^ 2 := by
    rw [grad, real_inner_smul_left, real_inner_smul_right, h2]
    field_simp
  rw [this, grad, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  abel

lemma coord_foot (s : Simplex ℝ E n) (i a) :
    coord s a (s.altitudeFoot i) =
      (if i = a then 1 else 0) - ⟪grad s a, grad s i⟫ / ⟪grad s i, grad s i⟫ := by
  have := coord_sub s a (s.altitudeFoot i) (s.points i)
  rw [coord_point, height_eq] at this
  rw [height_eq, sub_eq_iff_eq_add.1 this, sub_sub_cancel_left, inner_neg_right,
    real_inner_smul_right]
  ring

lemma coord_foot_self (s : Simplex ℝ E n) (i) : coord s i (s.altitudeFoot i) = 0 := by
  rw [coord_foot, div_self (grad_self_pos s i).ne']; simp

lemma coord_foot_ne (s : Simplex ℝ E n) {i a} (h : a ≠ i) :
    coord s a (s.altitudeFoot i) = -⟪grad s a, grad s i⟫ / ⟪grad s i, grad s i⟫ := by
  rw [coord_foot, if_neg h.symm]; ring

/-! ### Facets -/

section facet
variable (s : Simplex ℝ E (n + 1)) (F : Simplex ℝ E n) (k : Fin (n + 2))
  (hF : ∀ a, F.points a = s.points (k.succAbove a))
include hF

lemma coord_facet (a) {x : E} (hx : x ∈ affineSpan ℝ (Set.range F.points)) :
    coord F a x = coord s (k.succAbove a) x := by
  rw [coord, coord, hF, inner_grad_face s F k.succAbove Fin.succAbove_right_injective hF]
  rw [← hF]
  exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx
    (mem_affineSpan _ (Set.mem_range_self a))

lemma coord_facet_self {x : E} (hx : x ∈ affineSpan ℝ (Set.range F.points)) :
    coord s k x = 0 := by
  have h1 : coord s k (F.points 0) = 0 := by
    rw [hF, coord_point]; simp [Fin.succAbove_ne]
  have h2 := coord_sub s k x (F.points 0)
  have h3 := inner_grad_out s F k.succAbove hF (fun a => Fin.succAbove_ne k a)
    (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx
      (mem_affineSpan _ (Set.mem_range_self 0)))
  rw [vsub_eq_sub] at h3
  rw [h3] at h2
  linarith

/-- Eliminating a vertex: the Schur complement formula. -/
lemma inner_grad_facet (a b) :
    ⟪grad F a, grad F b⟫ = ⟪grad s (k.succAbove a), grad s (k.succAbove b)⟫ -
      ⟪grad s (k.succAbove a), grad s k⟫ * ⟪grad s (k.succAbove b), grad s k⟫ /
        ⟪grad s k, grad s k⟫ := by
  have hinj : Function.Injective k.succAbove := Fin.succAbove_right_injective
  obtain ⟨r, hr⟩ : ∃ r, r ≠ b := by
    have : Nontrivial (Fin (n + 1)) :=
      Fin.nontrivial_iff_two_le.2 (by have := NeZero.pos n; omega)
    exact exists_ne b
  obtain ⟨h1, h2, h3⟩ := grad_face_decomp s F k.succAbove hinj hF hr
  set c := ⟪grad F b, s.points k - s.points (k.succAbove r)⟫
  have hg : grad F b = c • grad s k + grad s (k.succAbove b) := by
    rw [h1, Fin.sum_univ_succAbove _ k, Finset.sum_eq_single b]
    · rw [h2, one_smul]
    · intro e _ he; rw [h3 e he, zero_smul]
    · simp
  have h0 : ⟪grad s k, grad F b⟫ = 0 :=
    inner_grad_out s F k.succAbove hF (fun a => Fin.succAbove_ne k a) (grad_mem F b)
  have hk := grad_self_pos s k
  rw [hg, inner_add_right, real_inner_smul_right] at h0
  have hc : c = -⟪grad s (k.succAbove b), grad s k⟫ / ⟪grad s k, grad s k⟫ := by
    rw [eq_div_iff hk.ne', real_inner_comm (grad s k) (grad s (k.succAbove b))]; linarith
  rw [← inner_grad_face s F k.succAbove hinj hF a (grad_mem F b), hg, inner_add_right,
    real_inner_smul_right, hc]
  ring

end facet

/-! ### Relative interiors -/

lemma pos_of_mem_relInterior (s : Simplex ℝ E n) {X : Set E} (u : E) (c : ℝ)
    (hX : ∀ y ∈ X, 0 ≤ c + ⟪u, y⟫) {z q : E} (hz : z ∈ relInterior s X)
    (hq : q ∈ affineSpan ℝ (Set.range s.points)) (hzq : c + ⟪u, z⟫ < c + ⟪u, q⟫) :
    0 < c + ⟪u, z⟫ := by
  obtain ⟨hzs, ε, hε, h⟩ := hz
  have hne : 0 < ‖q - z‖ := by
    rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact lt_irrefl _ hzq
  set t := ε / (2 * ‖q - z‖)
  have ht : 0 < t := by positivity
  have hy : z - t • (q - z) ∈ affineSpan ℝ (Set.range s.points) := by
    have := AffineMap.lineMap_mem (-t) hzs hq
    rw [AffineMap.lineMap_apply] at this
    convert this using 1
    simp only [vsub_eq_sub, vadd_eq_add, neg_smul]; abel
  have := hX _ (h _ hy (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    simp only [t]; field_simp; linarith))
  rw [inner_sub_right, real_inner_smul_right, inner_sub_right] at this
  nlinarith [mul_pos ht (sub_pos.2 hzq)]

lemma nonneg_on_hull (u : E) (c : ℝ) {X : Set E} (hX : ∀ y ∈ X, 0 ≤ c + ⟪u, y⟫) :
    ∀ y ∈ convexHull ℝ X, 0 ≤ c + ⟪u, y⟫ := by
  have : convexHull ℝ X ⊆ {y | 0 ≤ c + ⟪u, y⟫} := by
    refine convexHull_min hX ?_
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith [mul_nonneg ha hy, mul_nonneg hb hz]
  exact this

lemma coord_affine (s : Simplex ℝ E n) (i) (x : E) :
    coord s i x = (1 - ⟪grad s i, s.points i⟫) + ⟪grad s i, x⟫ := by
  rw [coord, inner_sub_right]; ring

/-- Main step: a point in the interior of `S_l` satisfies strict inequalities, and if `S_l` has
nonempty interior then the feet have positive `l`-th coordinate. -/
lemma innerPart_spec (s : Simplex ℝ E n) {l j : Fin (n + 1)} (hj : j ≠ l)
    (hnn : ∀ a, 0 ≤ coord s a (s.altitudeFoot j)) {z : E}
    (hz : z ∈ relInterior s (innerPart s l)) :
    0 < coord s l (s.altitudeFoot j) ∧
    ∀ i ≠ l, coord s i (s.altitudeFoot j) * coord s l z < coord s l (s.altitudeFoot j) * coord s i z
    := by
  have hz' : z ∈ relInterior s (convexHull ℝ (insert (s.altitudeFoot j) (s.points '' {l}ᶜ))) := by
    obtain ⟨h1, ε, hε, h⟩ := hz
    exact ⟨h1, ε, hε, fun y hy hd => by
      have := h y hy hd
      rw [innerPart, Set.mem_iInter₂] at this
      exact this j hj⟩
  have hzmem : z ∈ convexHull ℝ (insert (s.altitudeFoot j) (s.points '' {l}ᶜ)) := by
    obtain ⟨h1, ε, hε, h⟩ := hz'
    exact h z h1 (by simpa using hε)
  have key : ∀ α β : ℝ, ∀ i, i ≠ l → 0 ≤ α →
      0 ≤ α * coord s i (s.altitudeFoot j) + β * coord s l (s.altitudeFoot j) →
      (α * coord s i z + β * coord s l z < α ∨ α * coord s i z + β * coord s l z < β) →
      0 < α * coord s i z + β * coord s l z := by
    intro α β i hi hα h1 h2
    have e : ∀ x, α * coord s i x + β * coord s l x =
        (α * (1 - ⟪grad s i, s.points i⟫) + β * (1 - ⟪grad s l, s.points l⟫)) +
          ⟪α • grad s i + β • grad s l, x⟫ := fun x => by
      rw [coord_affine, coord_affine, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      ring
    have hX : ∀ y ∈ insert (s.altitudeFoot j) (s.points '' {l}ᶜ),
        0 ≤ (α * (1 - ⟪grad s i, s.points i⟫) + β * (1 - ⟪grad s l, s.points l⟫)) +
          ⟪α • grad s i + β • grad s l, y⟫ := by
      rintro y (rfl | ⟨a, ha, rfl⟩)
      · rw [← e]; exact h1
      · have : a ≠ l := ha
        rw [← e, coord_point, coord_point, if_neg this]
        split_ifs <;> simp [hα]
    have mem := fun a => mem_affineSpan ℝ (Set.mem_range_self (f := s.points) a)
    rcases h2 with h2 | h2
    · have := pos_of_mem_relInterior s _ _ (nonneg_on_hull _ _ hX) hz' (mem i)
        (by rw [← e, ← e, coord_point, coord_point, if_pos rfl, if_neg hi]; simpa using h2)
      rwa [← e] at this
    · have := pos_of_mem_relInterior s _ _ (nonneg_on_hull _ _ hX) hz' (mem l)
        (by rw [← e, ← e, coord_point, coord_point, if_pos rfl, if_neg hi.symm]; simpa using h2)
      rwa [← e] at this
  have hl : 0 < coord s l (s.altitudeFoot j) := by
    by_contra hcon
    have h0 : coord s l (s.altitudeFoot j) = 0 := le_antisymm (not_lt.1 hcon) (hnn l)
    have hzl : coord s l z ≤ 0 := by
      have := nonneg_on_hull (-grad s l) (-(1 - ⟪grad s l, s.points l⟫))
        (X := insert (s.altitudeFoot j) (s.points '' {l}ᶜ)) (by
          rintro y (rfl | ⟨a, ha, rfl⟩)
          · rw [inner_neg_left, ← neg_add, ← coord_affine, h0, neg_zero]
          · have : a ≠ l := ha
            rw [inner_neg_left, ← neg_add, ← coord_affine, coord_point, if_neg this, neg_zero])
        z hzmem
      rw [inner_neg_left, ← neg_add, ← coord_affine] at this
      linarith
    have := key 0 1 j hj le_rfl (by rw [h0]; simp) (Or.inr (by linarith))
    linarith
  refine ⟨hl, fun i hi => ?_⟩
  by_contra hcon
  push Not at hcon
  have := key (coord s l (s.altitudeFoot j)) (-coord s i (s.altitudeFoot j)) i hi hl.le
    (by linarith) (Or.inl (by linarith))
  linarith

/-- A criterion for sub-orthocentricity in terms of the inner products of the normals. -/
theorem subOrthocentric_of {n : ℕ} [NeZero n] (s : Simplex ℝ E (n + 2))
    (h0 : ∀ i j, i ≠ j → ⟪grad s i, grad s j⟫ ≤ 0)
    (hgood : ∀ v l, v ≠ l → ∃ i j, i ≠ j ∧ i ≠ v ∧ i ≠ l ∧ j ≠ v ∧ j ≠ l ∧
      ⟪grad s v, grad s i⟫ * ⟪grad s l, grad s j⟫ ≤ ⟪grad s v, grad s l⟫ * ⟪grad s i, grad s j⟫) :
    SubOrthocentric s := by
  have hF : ∀ v a, (facet s v).points a = s.points (v.succAbove a) := fun v a =>
    s.faceOpposite_point_eq_point_succAbove v a
  have hW : ∀ v a b, a ≠ b → ⟪grad (facet s v) a, grad (facet s v) b⟫ ≤ 0 := fun v a b hab => by
    rw [inner_grad_facet s (facet s v) v (hF v)]
    have h1 := h0 _ _ (fun h => hab (Fin.succAbove_right_injective (p := v) h))
    have h2 := div_nonneg (mul_nonneg_of_nonpos_of_nonpos (h0 _ _ (Fin.succAbove_ne v a))
      (h0 _ _ (Fin.succAbove_ne v b))) (grad_self_pos s v).le
    linarith
  refine ⟨fun v => (nonobtuse_iff _).2 (hW v), fun v => ?_⟩
  set F := facet s v with hFdef
  set x := s.altitudeFoot v
  have hxF : x ∈ affineSpan ℝ (Set.range F.points) := s.altitudeFoot_mem_affineSpan_faceOpposite v
  have hv := grad_self_pos s v
  have hb : ∀ a, coord F a x = -⟪grad s (v.succAbove a), grad s v⟫ / ⟪grad s v, grad s v⟫ :=
    fun a => by rw [coord_facet s F v (hF v) a hxF, coord_foot_ne s (Fin.succAbove_ne v a)]
  have hfoot : ∀ j a, 0 ≤ coord F a (F.altitudeFoot j) := fun j a => by
    by_cases h : a = j
    · rw [h, coord_foot_self]
    · rw [coord_foot_ne F h]
      exact div_nonneg (neg_nonneg.2 (hW v a j h)) (grad_self_pos F j).le
  refine ⟨(mem_closedInterior_iff F hxF).2 fun a => ?_, ?_⟩
  · rw [hb]
    exact div_nonneg (neg_nonneg.2 (h0 _ _ (Fin.succAbove_ne v a))) hv.le
  rw [Set.mem_iUnion₂]
  rintro ⟨l, ⟨z, hz⟩, hx⟩
  obtain ⟨i', j', hij, hiv, hil, hjv, hjl, hle⟩ := hgood v (v.succAbove l) (Fin.succAbove_ne v l).symm
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hiv
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjv
  have hij' : i ≠ j := fun h => hij (by rw [h])
  have hil' : i ≠ l := fun h => hil (by rw [h])
  have hjl' : j ≠ l := fun h => hjl (by rw [h])
  have hFj := grad_self_pos F j
  have f1 := coord_foot_ne F hjl'.symm
  have f2 := coord_foot_ne F hij'
  have w1 := inner_grad_facet s F v (hF v) l j
  have w2 := inner_grad_facet s F v (hF v) i j
  have hpos := (innerPart_spec F hjl' (hfoot j) hz).1
  have b1 := hb i
  have b2 := hb l
  have cvi := real_inner_comm (grad s v) (grad s (v.succAbove i))
  have cvl := real_inner_comm (grad s v) (grad s (v.succAbove l))
  have n1 := h0 _ _ (Fin.succAbove_ne v i)
  have n2 := h0 _ _ (Fin.succAbove_ne v l)
  have n3 := h0 _ _ (Fin.succAbove_ne v j)
  have hcancel : ∀ {p q r : ℝ}, 0 < r → -p / r = q → p = -(q * r) := by
    intro p q r hr h; rw [← h]; field_simp
  rcases hx with hx | hx
  · have hlt := (innerPart_spec F hjl' (hfoot j) hx).2 i hil'
    rw [f1, f2, b1, b2, w1, w2] at hlt
    generalize ⟪grad s v, grad s v⟫ = r at *
    generalize ⟪grad F j, grad F j⟫ = r' at *
    generalize ⟪grad s (v.succAbove i), grad s v⟫ = A at *
    generalize ⟪grad s (v.succAbove l), grad s v⟫ = B at *
    generalize ⟪grad s (v.succAbove j), grad s v⟫ = C at *
    generalize ⟪grad s (v.succAbove l), grad s (v.succAbove j)⟫ = D at *
    generalize ⟪grad s (v.succAbove i), grad s (v.succAbove j)⟫ = G at *
    rw [← cvi, ← cvl] at hle
    have e1 : -(G - A * C / r) / r' * (-B / r) = (B * G - A * B * C / r) / (r * r') := by
      field_simp
    have e2 : -(D - B * C / r) / r' * (-A / r) = (A * D - A * B * C / r) / (r * r') := by
      field_simp
    rw [e1, e2, div_lt_div_iff_of_pos_right (mul_pos hv hFj)] at hlt
    linarith
  · have : NeZero (n + 1 - 1) := ⟨by have := NeZero.pos n; omega⟩
    have hG : ∀ a, (F.faceOpposite l).points a = F.points (l.succAbove a) := fun a =>
      F.faceOpposite_point_eq_point_succAbove l a
    have hxG := (F.faceOpposite l).closedInterior_subset_affineSpan
      ((F.faceOpposite l).interior_subset_closedInterior hx)
    have hl0 : coord F l x = 0 := coord_facet_self F (F.faceOpposite l) l hG hxG
    obtain ⟨i0, hi0⟩ := Fin.exists_succAbove_eq hil'
    have hi : 0 < coord F i x := by
      rw [← hi0, ← coord_facet F (F.faceOpposite l) l hG i0 hxG]
      exact pos_of_mem_interior (F.faceOpposite l) hx i0
    rw [b2] at hl0
    rw [b1] at hi
    rw [f1, w1] at hpos
    generalize ⟪grad s v, grad s v⟫ = r at *
    generalize ⟪grad F j, grad F j⟫ = r' at *
    generalize ⟪grad s (v.succAbove i), grad s v⟫ = A at *
    generalize ⟪grad s (v.succAbove l), grad s v⟫ = B at *
    generalize ⟪grad s (v.succAbove j), grad s v⟫ = C at *
    generalize ⟪grad s (v.succAbove l), grad s (v.succAbove j)⟫ = D at *
    generalize ⟪grad s (v.succAbove i), grad s (v.succAbove j)⟫ = G at *
    have hB : B = 0 := by simpa using hcancel hv hl0
    subst hB
    have hA : A < 0 := by
      by_contra h; push Not at h
      exact absurd hi (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le))
    have hD : D < 0 := by
      by_contra h; push Not at h
      exact absurd hpos (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by simp; linarith) hFj.le))
    rw [← cvi, ← cvl] at hle
    nlinarith [mul_pos_of_neg_of_neg hA hD]

end SimplexAngles
