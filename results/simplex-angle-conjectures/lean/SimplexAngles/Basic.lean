import SimplexAngles.Defs

open Affine Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace SimplexAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- gradient of the `i`-th barycentric coordinate -/
noncomputable def grad (s : Simplex ℝ E n) (i : Fin (n + 1)) : E :=
  (s.height i ^ 2)⁻¹ • (s.points i - s.altitudeFoot i)

abbrev dir (s : Simplex ℝ E n) : Submodule ℝ E := vectorSpan ℝ (Set.range s.points)

lemma sub_mem_dir (s : Simplex ℝ E n) (a b) : s.points a - s.points b ∈ dir s :=
  vsub_mem_vectorSpan ℝ (Set.mem_range_self a) (Set.mem_range_self b)

lemma grad_mem (s : Simplex ℝ E n) (i) : grad s i ∈ dir s := by
  refine Submodule.smul_mem _ _ ?_
  exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
    (mem_affineSpan _ (Set.mem_range_self i)) (s.altitudeFoot_mem_affineSpan i)

lemma inner_grad_self (s : Simplex ℝ E n) {i a : Fin (n + 1)} (h : i ≠ a) :
    ⟪grad s i, s.points i - s.points a⟫ = 1 := by
  have := s.inner_vsub_vsub_altitudeFoot_eq_height_sq h
  simp only [vsub_eq_sub] at this
  rw [grad, real_inner_smul_left, real_inner_comm, this, inv_mul_cancel₀]
  have := s.height_pos i
  positivity

lemma inner_grad (s : Simplex ℝ E n) (i a b : Fin (n + 1)) :
    ⟪grad s i, s.points a - s.points b⟫ = (if a = i then 1 else 0) - (if b = i then 1 else 0) := by
  by_cases ha : a = i <;> by_cases hb : b = i
  · subst ha; subst hb; simp
  · subst ha; simp [hb, inner_grad_self s (Ne.symm hb)]
  · subst hb
    rw [← neg_sub, inner_neg_right, inner_grad_self s (Ne.symm ha)]; simp [ha]
  · have h1 := inner_grad_self s (Ne.symm ha)
    have h2 := inner_grad_self s (Ne.symm hb)
    have : s.points a - s.points b = (s.points i - s.points b) - (s.points i - s.points a) := by
      abel
    rw [this, inner_sub_right, h1, h2]; simp [ha, hb]

lemma eq_zero_of_inner (s : Simplex ℝ E n) (r) {x : E} (hx : x ∈ dir s)
    (h : ∀ a, ⟪x, s.points a - s.points r⟫ = 0) : x = 0 := by
  have hx' := hx
  rw [dir, vectorSpan_range_eq_span_range_vsub_right ℝ s.points r] at hx'
  have : ∀ y ∈ Submodule.span ℝ (Set.range fun a => s.points a -ᵥ s.points r), ⟪x, y⟫ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨a, rfl⟩ := hy; exact h a
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
  exact inner_self_eq_zero.1 (this x hx')

lemma decomp (s : Simplex ℝ E n) (r) {x : E} (hx : x ∈ dir s) :
    x = ∑ i, ⟪x, s.points i - s.points r⟫ • grad s i := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner s r (Submodule.sub_mem _ hx
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (grad_mem s i))) fun a => ?_
  rw [inner_sub_left, sum_inner]
  simp only [real_inner_smul_left, inner_grad, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self, inner_zero_right,
    sub_zero]

lemma grad_ne_zero (s : Simplex ℝ E n) (i) : grad s i ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, i ≠ a := by
    haveI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by have := NeZero.pos n; omega)
    obtain ⟨a, ha⟩ := exists_ne i; exact ⟨a, ha.symm⟩
  intro h
  have := inner_grad_self s ha
  simp [h] at this

lemma grad_self_pos (s : Simplex ℝ E n) (i) : 0 < ⟪grad s i, grad s i⟫ :=
  real_inner_self_pos.2 (grad_ne_zero s i)

lemma dihedral_gt_iff (s : Simplex ℝ E n) (i j) :
    π / 2 < dihedralAngle s i j ↔ 0 < ⟪grad s i, grad s j⟫ := by
  have hi : 0 < (s.height i ^ 2)⁻¹ := by have := s.height_pos i; positivity
  have hj : 0 < (s.height j ^ 2)⁻¹ := by have := s.height_pos j; positivity
  rw [grad, grad, real_inner_smul_left, real_inner_smul_right, mul_pos_iff_of_pos_left hi,
    mul_pos_iff_of_pos_left hj, ← not_iff_not, not_lt, not_lt, inner_nonpos_iff_pi_div_two_le_angle,
    dihedralAngle]
  constructor <;> intro h <;> linarith

lemma nonobtuse_iff (s : Simplex ℝ E n) :
    Nonobtuse s ↔ ∀ i j, i ≠ j → ⟪grad s i, grad s j⟫ ≤ 0 := by
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [← not_lt, dihedral_gt_iff, not_lt]

/-! ### Faces -/

section face
variable (s : Simplex ℝ E n) (t : Simplex ℝ E m) (f : Fin (m + 1) → Fin (n + 1))
  (hf : Function.Injective f) (ht : ∀ a, t.points a = s.points (f a))
include hf ht

lemma inner_grad_face (a) {x : E} (hx : x ∈ dir t) : ⟪grad s (f a), x⟫ = ⟪grad t a, x⟫ := by
  rw [decomp t 0 hx, ← sub_eq_zero, ← inner_sub_left]
  rw [← decomp t 0 hx]
  rw [dir, vectorSpan_range_eq_span_range_vsub_right ℝ t.points 0] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    simp only [vsub_eq_sub]
    rw [inner_sub_left, inner_grad t, ht, ht, inner_grad s]
    simp [hf.eq_iff]
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]

omit hf in
lemma inner_grad_out {e} (he : ∀ a, f a ≠ e) {x : E} (hx : x ∈ dir t) : ⟪grad s e, x⟫ = 0 := by
  rw [dir, vectorSpan_range_eq_span_range_vsub_right ℝ t.points 0] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, rfl⟩ := hy
    simp only [vsub_eq_sub]
    rw [ht, ht, inner_grad s]
    simp [he]
  | zero => simp
  | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
  | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]

omit hf in
lemma dir_face_le : dir t ≤ dir s := by
  refine vectorSpan_mono ℝ ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨f a, (ht a).symm⟩

lemma grad_face_decomp {a r : Fin (m + 1)} (har : r ≠ a) :
    grad t a = ∑ i, ⟪grad t a, s.points i - s.points (f r)⟫ • grad s i ∧
    ⟪grad t a, s.points (f a) - s.points (f r)⟫ = 1 ∧
    ∀ b ≠ a, ⟪grad t a, s.points (f b) - s.points (f r)⟫ = 0 := by
  refine ⟨decomp s (f r) (dir_face_le s t f ht (grad_mem t a)), ?_, fun b hb => ?_⟩
  · rw [← ht, ← ht, inner_grad]; simp [har]
  · rw [← ht, ← ht, inner_grad]; simp [har, hb]

end face

end SimplexAngles
