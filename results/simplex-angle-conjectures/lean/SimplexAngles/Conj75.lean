import SimplexAngles.Criterion
import SimplexAngles.Existence
import SimplexAngles.Network

open Affine Real
open scoped RealInnerProductSpace

namespace SimplexAngles

/-! ### The concrete network on `N + 6` nodes -/

section
variable (N : ℕ)

/-- cluster `true` is `{0, 1}`, cluster `false` is the rest -/
def cl (i : Fin (N + 4)) : Bool := decide (i.val < 2)
def ty (i : Fin (N + 4)) : Bool := decide (i.val % 2 = 0)
def ex (b t : Bool) : Fin (N + 4) :=
  ⟨(if b then 0 else 2) + (if t then 0 else 1), by cases b <;> cases t <;> simp <;> omega⟩

lemma cl_ex (b t) : cl N (ex N b t) = b := by cases b <;> cases t <;> simp [cl, ex]
lemma ty_ex (b t) : ty N (ex N b t) = t := by cases b <;> cases t <;> simp [ty, ex]

noncomputable def X : ℝ := 4 * (N + 6)
noncomputable def M : ℝ := 2 * X N ^ 2
noncomputable def D : ℝ := 1 / M N

lemma X_ge : 24 ≤ X N := by
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [X]; linarith
lemma M_ge : 4 ≤ M N := by rw [M]; nlinarith [X_ge N]
lemma D_pos : 0 < D N := by have := M_ge N; rw [D]; positivity
lemma D_le : D N ≤ 1 / 2 := by
  rw [D]; exact one_div_le_one_div_of_le two_pos (by linarith [M_ge N])
lemma D_le' : D N ≤ 1 / 4 := by
  rw [D]; exact one_div_le_one_div_of_le (by norm_num) (M_ge N)

noncomputable abbrev W : Bool ⊕ Fin (N + 4) → Bool ⊕ Fin (N + 4) → ℝ :=
  wt (cl N) (ty N) (X N) (M N) (D N)

lemma W_diag (i) : W N i i = 0 := by rcases i with a | i <;> simp [wt]

lemma total_hub (a : Bool) : X N ≤ ∑ j, W N (.inl a) j := by
  have hx := X_ge N
  have hD := D_le N
  have hD0 := D_pos N
  have hb := fun i => hub_bounds (ty N) (X N) (by linarith) a i
  rw [Fintype.sum_sum_type]
  have h1 : -D N ≤ ∑ b, W N (.inl a) (.inl b) := by
    rw [Fintype.sum_bool]; cases a <;> simp [wt]
  have h2 : X N + 1 ≤ ∑ i, W N (.inl a) (.inr i) := by
    have hne : ex N true (!a) ≠ ex N true a := fun h => by
      have := congrArg (ty N) h; simp [ty_ex] at this
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => W N (.inl a) (.inr i)) (Finset.subset_univ {ex N true (!a), ex N true a})
      (fun i _ _ => by simp only [wt]; linarith [(hb i).1])
    rw [Finset.sum_pair hne] at this
    refine le_trans (le_of_eq ?_) this
    simp [wt, ty_ex]
  linarith

lemma total_cluster (k : Fin (N + 4)) :
    0 < ∑ j, W N (.inr k) j ∧ ∑ j, W N (.inr k) j ≤ (N + 5) * M N := by
  have hx := X_ge N
  have hM := M_ge N
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
  rw [Fintype.sum_sum_type]
  have h1 : ∑ b, W N (.inr k) (.inl b) = 1 + X N := by
    rw [Fintype.sum_bool]; simp only [wt]; cases ty N k <;> simp [add_comm]
  have h2 : ∀ i, 0 ≤ W N (.inr k) (.inr i) ∧ W N (.inr k) (.inr i) ≤ M N := fun i => by
    simp only [wt]; split_ifs <;> constructor <;> linarith
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (h2 i).1
  have h4 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (h2 i).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at h4
  have h5 : 1 + X N ≤ M N := by rw [M]; nlinarith
  rw [h1]
  constructor <;> linarith

lemma total_cluster' (k : Fin (N + 4)) :
    ∑ j, W N (.inr k) j ≤ M N * (X N - D N * ∑ j, W N (.inr k) j) := by
  have hM := M_ge N
  have h := (total_cluster N k).2
  have : M N * D N = 1 := by rw [D]; field_simp
  rw [mul_sub, ← mul_assoc, this, one_mul]
  have : M N * X N = 4 * (N + 6) * M N := by rw [X]; ring
  nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]

lemma energy_pos (Y : Bool ⊕ Fin (N + 4) → ℝ) (z : Bool ⊕ Fin (N + 4)) (hY : ∃ i, Y i ≠ Y z) :
    0 < ∑ i, ∑ j, W N i j * (Y i - Y j) ^ 2 := by
  have hx := X_ge N
  have hM := M_ge N
  have hD := D_le N
  have hD0 := D_pos N
  have hb := fun a i => hub_bounds (ty N) (X N) (by linarith) a i
  let Q : Fin (N + 4) → ℝ := fun i => (Y (.inl true) - Y (.inr i)) ^ 2 +
    (Y (.inl false) - Y (.inr i)) ^ 2
  have hQ : ∀ i, 0 ≤ Q i := fun i => by positivity
  have hQ0 : (Y (.inl true) - Y (.inl false)) ^ 2 ≤ 2 * Q (ex N true true) := by
    simp only [Q]
    nlinarith [sq_nonneg ((Y (.inl true) - Y (.inr (ex N true true))) +
      (Y (.inl false) - Y (.inr (ex N true true))))]
  have hQs : Q (ex N true true) ≤ ∑ i, Q i :=
    Finset.single_le_sum (fun i _ => hQ i) (Finset.mem_univ _)
  have hQpos : 0 < ∑ i, Q i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hQ i) fun h => ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hQ i).1 h.symm
    have h1 : ∀ i, Y (.inr i) = Y (.inl true) ∧ Y (.inr i) = Y (.inl false) := fun i => by
      have := h0 i (Finset.mem_univ _)
      simp only [Q] at this
      constructor <;> nlinarith [sq_nonneg (Y (.inl true) - Y (.inr i)),
        sq_nonneg (Y (.inl false) - Y (.inr i))]
    have h2 : ∀ i, Y i = Y (.inl true) := by
      rintro ((_ | _) | i)
      · rw [← (h1 (ex N true true)).2, (h1 _).1]
      · rfl
      · exact (h1 i).1
    obtain ⟨i, hi⟩ := hY
    exact hi (by rw [h2 i, h2 z])
  have key : 2 * ∑ i, Q i - 2 * D N * (Y (.inl true) - Y (.inl false)) ^ 2 ≤
      ∑ i, ∑ j, W N i j * (Y i - Y j) ^ 2 := by
    have e1 : ∑ i, Q i ≤ ∑ a, ∑ i, W N (.inl a) (.inr i) * (Y (.inl a) - Y (.inr i)) ^ 2 := by
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Q, wt]
      nlinarith [mul_le_mul_of_nonneg_right (hb true i).1 (sq_nonneg (Y (.inl true) - Y (.inr i))),
        mul_le_mul_of_nonneg_right (hb false i).1 (sq_nonneg (Y (.inl false) - Y (.inr i)))]
    have e2 : ∑ i, ∑ a, W N (.inr i) (.inl a) * (Y (.inr i) - Y (.inl a)) ^ 2 =
        ∑ a, ∑ i, W N (.inl a) (.inr i) * (Y (.inl a) - Y (.inr i)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [wt]; ring
    have e3 : 0 ≤ ∑ i, ∑ j, W N (.inr i) (.inr j) * (Y (.inr i) - Y (.inr j)) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by simp only [wt]; split_ifs <;> linarith) (sq_nonneg _)
    have e4 : ∑ a, ∑ b, W N (.inl a) (.inl b) * (Y (.inl a) - Y (.inl b)) ^ 2 =
        -2 * D N * (Y (.inl true) - Y (.inl false)) ^ 2 := by
      simp [wt]; ring
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [e2, e4]
    linarith
  have h1 := mul_le_mul (D_le' N) (hQ0.trans (mul_le_mul_of_nonneg_left hQs two_pos.le))
    (sq_nonneg _) (by norm_num)
  linarith

end

/-- **Conjecture 7.5 of Brandts and Cihangir is false in every dimension `n = N + 5 ≥ 5`.** There is
an `n`-simplex in `ℝⁿ` all of whose facets are sub-orthocentric, and which has an obtuse dihedral
angle and is not sub-orthocentric. -/
theorem exists_counterexample (N : ℕ) :
    ∃ s : Simplex ℝ (EuclideanSpace ℝ (Fin (N + 5))) (N + 5),
      (∀ k, SubOrthocentric (n := N + 2) (facet (n := N + 3) s k)) ∧
      ¬ Nonobtuse s ∧ ¬ SubOrthocentric (n := N + 3) s := by
  have hx := X_ge N
  let e : Fin (N + 5 + 1) ≃ Bool ⊕ Fin (N + 4) :=
    Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨s, hs, hss⟩ := exists_simplex (n := N + 5) (fun i j => W N (e i) (e j))
    (fun i j => wt_comm _ _ _ _ _ _ _) (fun i => W_diag N _) (fun Y hY => by
      have := energy_pos N (Y ∘ e.symm) (e 0) (by
        obtain ⟨i, hi⟩ := hY; exact ⟨e i, by simpa using hi⟩)
      rw [← e.sum_comp] at this
      simp only [← e.sum_comp (fun j => W N (e _) j * _), Function.comp_apply,
        Equiv.symm_apply_apply] at this
      exact this)
  have hss' : ∀ i, ⟪grad s i, grad s i⟫ = ∑ j, W N (e i) j := fun i => by
    rw [hss, e.sum_comp (fun j => W N (e i) j)]
  -- the obtuse angle
  have hab : e.symm (.inl true) ≠ e.symm (.inl false) := by simp
  have hneg : 0 < ⟪grad s (e.symm (.inl true)), grad s (e.symm (.inl false))⟫ := by
    rw [hs _ _ hab]; simpa [wt] using D_pos N
  refine ⟨s, fun k => ?_, fun h => ?_, fun h => ?_⟩
  · have hF : ∀ a, (facet (n := N + 3) s k).points a = s.points (k.succAbove a) := fun a =>
      s.faceOpposite_point_eq_point_succAbove k a
    have hk := grad_self_pos s k
    -- normals of the facet in terms of the reduced network
    have hred : ∀ a b, a ≠ b → ⟪grad (facet (n := N + 3) s k) a, grad (facet (n := N + 3) s k) b⟫ =
        -red (W N) ⟪grad s k, grad s k⟫ (e k) (e (k.succAbove a)) (e (k.succAbove b)) /
          ⟪grad s k, grad s k⟫ := fun a b hab => by
      rw [inner_grad_facet (n := N + 4) s (facet (n := N + 3) s k) k hF,
        hs _ _ (fun h => hab (Fin.succAbove_right_injective (p := k) h)),
        hs _ _ (Fin.succAbove_ne k a), hs _ _ (Fin.succAbove_ne k b), red]
      field_simp
      ring
    have hnn : ∀ i j, i ≠ e k → j ≠ e k → i ≠ j → 0 ≤ red (W N) ⟪grad s k, grad s k⟫ (e k) i j ∧
        Good (W N) ⟪grad s k, grad s k⟫ (e k) i j := by
      intro i j hi hj hij
      rw [hss'] at hk ⊢
      generalize e k = K at *
      rcases K with a | K
      · exact ⟨red_nonneg_hub _ _ _ _ _ (by linarith) rfl (D_pos N) (D_le N) (total_hub N a) a
          hi hj hij, good_hub _ _ _ _ _ _ (cl_ex N) (ty_ex N) (by linarith) rfl (D_pos N) (D_le N)
          (total_hub N a) a hi hj hij⟩
      · exact ⟨red_nonneg_cluster _ _ _ _ _ (by linarith) rfl (D_pos N) hk (total_cluster' N K) K
          hij, good_cluster _ _ _ _ _ _ (cl_ex N) (ty_ex N) (by linarith) rfl (D_pos N) hk
          (total_cluster' N K) K hi hj hij⟩
    have hne : ∀ a, e (k.succAbove a) ≠ e k := fun a h => Fin.succAbove_ne k a (e.injective h)
    have hinj : ∀ a b, a ≠ b → e (k.succAbove a) ≠ e (k.succAbove b) := fun a b hab h =>
      hab (Fin.succAbove_right_injective (e.injective h))
    refine subOrthocentric_of (n := N + 2) _ (fun a b hab => ?_) fun v l hvl => ?_
    · rw [hred a b hab, neg_div]
      exact neg_nonpos.2 (div_nonneg (hnn _ _ (hne a) (hne b) (hinj a b hab)).1 hk.le)
    · obtain ⟨i, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := (hnn _ _ (hne v) (hne l) (hinj v l hvl)).2
      have ex : ∀ i, i ≠ e k → ∃ a, e (k.succAbove a) = i := fun i hi => by
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (x := e.symm i) (y := k)
          (fun h => hi (by rw [← h]; simp))
        exact ⟨a, by rw [ha]; simp⟩
      obtain ⟨a, rfl⟩ := ex i h2
      obtain ⟨b, rfl⟩ := ex j h3
      have ne : ∀ {a b}, e (k.succAbove a) ≠ e (k.succAbove b) → a ≠ b := fun h h' => h (by rw [h'])
      refine ⟨a, b, ne h1, ne h4, ne h5, ne h6, ne h7, ?_⟩
      rw [hred _ _ (ne h4).symm, hred _ _ (ne h7).symm, hred _ _ hvl, hred _ _ (ne h1),
        div_mul_div_comm, div_mul_div_comm, neg_mul_neg, neg_mul_neg]
      exact div_le_div_of_nonneg_right h8 (by positivity)
  · exact absurd ((nonobtuse_iff s).1 h _ _ hab) (not_le.2 hneg)
  · -- a vertex projects outside its opposite facet
    obtain ⟨-, h⟩ := h
    have h1 := (h (e.symm (.inl false))).1
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hab
    have hF : ∀ a, (facet (n := N + 3) s (e.symm (.inl false))).points a =
        s.points ((e.symm (.inl false)).succAbove a) := fun a =>
      s.faceOpposite_point_eq_point_succAbove _ a
    have hmem := s.altitudeFoot_mem_affineSpan_faceOpposite (e.symm (.inl false))
    have h2 := (mem_closedInterior_iff (facet (n := N + 3) s (e.symm (.inl false))) hmem).1 h1 a
    rw [coord_facet (n := N + 4) s _ _ hF a hmem, ha, coord_foot_ne s hab] at h2
    have := div_neg_of_neg_of_pos (neg_neg_of_pos hneg) (grad_self_pos s (e.symm (.inl false)))
    linarith

end SimplexAngles
