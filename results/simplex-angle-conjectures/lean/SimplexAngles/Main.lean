import SimplexAngles.Conj325
import SimplexAngles.Conj75

/-!
# The results, restated with their proofs

The definitions are in `SimplexAngles/Defs.lean`.
-/

open Affine Real SimplexAngles

/-- Conjecture 3.25 of Brandts and Cihangir (arXiv 1512.02940) is true. The bound on the positive
entries of `y` is `n - k + 1`, where the paper prints `k + 1`. -/
theorem conjecture_3_25 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} [NeZero n] [NeZero k] (hk : k ≤ n) (s : Simplex ℝ E n)
    (h : ∀ (T : Finset (Fin (n + 1))) (hT : T.card = k + 1), Nonobtuse (s.face hT)) :
    (∀ i, {j | j ≠ i ∧ π / 2 < dihedralAngle s i j}.ncard ≤ n - k) ∧
    {p : Fin (n + 1) × Fin (n + 1) | p.1 < p.2 ∧ π / 2 < dihedralAngle s p.1 p.2}.ncard
      ≤ (n + 1) * (n - k) / 2 ∧
    (∀ l x, (vertexGramian s l).mulVec x = (fun _ => 1) → {a | x a < 0}.ncard ≤ n - k) ∧
    (∀ l j y, (vertexGramian s l).mulVec y = Pi.single j 1 → {a | 0 < y a}.ncard ≤ n - k + 1) :=
  ⟨card_obtuse_le hk s h, card_obtuse_total_le hk s h, card_neg_le hk s h, card_pos_le hk s h⟩

/-- Conjecture 7.5 of Brandts and Cihangir is false in every dimension `n = N + 5 ≥ 5`: there is an
`n`-simplex in `ℝⁿ` whose facets are all sub-orthocentric, but which is not sub-orthocentric. It even
has an obtuse dihedral angle. -/
theorem conjecture_7_5_false (N : ℕ) :
    ∃ s : Simplex ℝ (EuclideanSpace ℝ (Fin (N + 5))) (N + 5),
      (∀ k, SubOrthocentric (n := N + 2) (facet (n := N + 3) s k)) ∧
      ¬ Nonobtuse s ∧ ¬ SubOrthocentric (n := N + 3) s :=
  exists_counterexample N

#print axioms conjecture_3_25
#print axioms conjecture_7_5_false
