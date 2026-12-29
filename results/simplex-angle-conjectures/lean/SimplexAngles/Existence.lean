import SimplexAngles.Basic

open Affine
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped RealInnerProductSpace

namespace SimplexAngles

lemma sum_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]
    (s : Simplex ℝ E n) : ∑ i, grad s i = 0 := by
  refine eq_zero_of_inner s 0 (Submodule.sum_mem _ fun i _ => grad_mem s i) fun a => ?_
  rw [sum_inner]
  simp [inner_grad]

/-- Every symmetric network whose energy form is positive on nonconstant vectors is the network of
a simplex. -/
theorem exists_simplex {n : ℕ} [NeZero n] (w : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hdiag : ∀ i, w i i = 0)
    (hpos : ∀ X : Fin (n + 1) → ℝ, (∃ i, X i ≠ X 0) → 0 < ∑ i, ∑ j, w i j * (X i - X j) ^ 2) :
    ∃ s : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      (∀ i j, i ≠ j → ⟪grad s i, grad s j⟫ = -w i j) ∧ ∀ i, ⟪grad s i, grad s i⟫ = ∑ j, w i j := by
  classical
  let L0 : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j => (if i = j then ∑ k, w i k else 0) - w i j
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => L0 a.succ b.succ
  have hL0s : ∀ i j, L0 i j = L0 j i := fun i j => by
    by_cases h : i = j
    · rw [h]
    · simp [L0, h, Ne.symm h, hsymm i j]
  have hL0row : ∀ i, ∑ j, L0 i j = 0 := fun i => by simp [L0]
  have hL : L.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext a b; simp [L, hL0s a.succ b.succ]
    · intro x hx
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
      let X : Fin (n + 1) → ℝ := Fin.cons 0 x
      have h1 := hpos X ⟨a.succ, by simpa [X] using ha⟩
      have h2 : ∑ i, ∑ j, w i j * (X i - X j) ^ 2 = 2 * ∑ i, ∑ j, X i * (L0 i j * X j) := by
        have e1 : ∑ i, ∑ j, X i * (L0 i j * X j) =
            ∑ i, ∑ j, w i j * X i ^ 2 - ∑ i, ∑ j, w i j * (X i * X j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          simp only [L0, sub_mul, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero,
            Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
        have e2 : ∑ i, ∑ j, w i j * X j ^ 2 = ∑ i, ∑ j, w i j * X i ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm]
        have e3 : ∑ i, ∑ j, w i j * (X i - X j) ^ 2 = ∑ i, ∑ j, w i j * X i ^ 2
            + ∑ i, ∑ j, w i j * X j ^ 2 - 2 * ∑ i, ∑ j, w i j * (X i * X j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [e3, e2, e1]; ring
      have h3 : ∑ i, ∑ j, X i * (L0 i j * X j) = star x ⬝ᵥ L.mulVec x := by
        rw [Fin.sum_univ_succ]
        simp only [X, Fin.cons_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.cons_succ,
          Fin.sum_univ_succ, mul_zero, dotProduct, Matrix.mulVec, L, Matrix.of_apply,
          Finset.mul_sum, star_trivial]
      rw [← h3]; linarith
  -- vectors with Gram matrix `L`
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hL.posSemidef.nonneg
  let q : Fin n → EuclideanSpace ℝ (Fin n) := fun a => WithLp.toLp 2 fun c => B c a
  have hq : ∀ a b, ⟪q a, q b⟫ = L a b := fun a b => by
    rw [hB]
    simp [q, PiLp.inner_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply, mul_comm]
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).1 hL.isUnit
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun b => ∑ c, L⁻¹ c b • q c
  have hqv : ∀ a b, ⟪q a, v b⟫ = if a = b then 1 else 0 := fun a b => by
    have : (L * L⁻¹) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
      rw [Matrix.mul_nonsing_inv _ hdet]
    rw [Matrix.one_apply, Matrix.mul_apply] at this
    rw [← this, inner_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [real_inner_smul_right, hq, mul_comm]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have := congrArg (fun y => ⟪q a, y⟫) hg
    simpa [inner_sum, real_inner_smul_right, hqv] using this
  let p : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons 0 v
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
    let e : Fin n ≃ {x : Fin (n + 1) // x ≠ 0} :=
      finSuccAboveEquiv (0 : Fin (n + 1))
    rw [← linearIndependent_equiv e]
    convert hv using 1
    ext1 a
    simp [e, p, finSuccAboveEquiv_apply]
  let s : Simplex ℝ (EuclideanSpace ℝ (Fin n)) n := ⟨p, hp⟩
  have htop : dir s = ⊤ := by
    have := hp.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp)
    exact this
  have hg : ∀ a, grad s a.succ = q a := fun a => by
    rw [← sub_eq_zero]
    refine eq_zero_of_inner s 0 (by rw [htop]; trivial) fun b => ?_
    rw [inner_sub_left, inner_grad]
    refine Fin.cases ?_ (fun b => ?_) b
    · simp
    · have : s.points b.succ - s.points 0 = v b := by simp [s, p]
      rw [this, hqv]
      simp [Fin.succ_ne_zero, eq_comm]
  have hg0 : grad s 0 = -∑ a, q a := by
    have := sum_grad s
    rw [Fin.sum_univ_succ] at this
    simp only [hg] at this
    exact eq_neg_of_add_eq_zero_left this
  have hqq : ∀ a (b : Fin n), ⟪grad s a, q b⟫ = L0 a b.succ := fun a b => by
    refine Fin.cases ?_ (fun a => ?_) a
    · have := hL0row b.succ
      rw [Fin.sum_univ_succ] at this
      rw [hg0, inner_neg_left, sum_inner, hL0s 0]
      simp only [hq, L, Matrix.of_apply]
      rw [Finset.sum_congr rfl fun a _ => hL0s (Fin.succ a) b.succ]
      linarith
    · rw [hg, hq]; rfl
  have hall : ∀ a b, ⟪grad s a, grad s b⟫ = L0 a b := fun a b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · have := hL0row a
      rw [Fin.sum_univ_succ] at this
      rw [hg0, inner_neg_right, inner_sum]
      simp only [hqq]
      linarith
    · rw [hg, hqq]
  refine ⟨s, fun i j hij => ?_, fun i => ?_⟩
  · rw [hall]; simp [L0, hij]
  · rw [hall]; simp [L0, hdiag]

end SimplexAngles
