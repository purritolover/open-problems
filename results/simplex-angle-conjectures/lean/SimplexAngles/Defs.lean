import Mathlib

/-!
# Definitions, following Brandts and Cihangir, arXiv 1512.02940

`Affine.Simplex ℝ E n` is Mathlib's type of (nondegenerate) `n`-simplices, with vertices
`s.points 0, …, s.points n`. `s.faceOpposite i` is the facet opposite vertex `i`,
`s.altitudeFoot i` is the orthogonal projection of vertex `i` on that facet, and `s.face h` is the
face spanned by a set of vertices. `s.interior` and `s.closedInterior` are the points whose
barycentric coordinates are all in `(0,1)`, respectively `[0,1]`.
-/

open Affine Real InnerProductGeometry

namespace SimplexAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dihedral angle between the facets opposite vertices `i` and `j`. The altitude vector
`s.points i - s.altitudeFoot i` is an inward normal of the facet opposite `i`, and the dihedral
angle is `π` minus the angle between the two inward normals. -/
noncomputable def dihedralAngle {n : ℕ} [NeZero n] (s : Simplex ℝ E n) (i j : Fin (n + 1)) : ℝ :=
  π - angle (s.points i - s.altitudeFoot i) (s.points j - s.altitudeFoot j)

/-- A simplex is nonobtuse if no dihedral angle between two of its facets is obtuse. -/
def Nonobtuse {n : ℕ} [NeZero n] (s : Simplex ℝ E n) : Prop :=
  ∀ i j, i ≠ j → dihedralAngle s i j ≤ π / 2

/-- The vertex Gramian (Definition 1.1 of the paper) of `s` at the vertex `l`. -/
noncomputable def vertexGramian {n : ℕ} (s : Simplex ℝ E n) (l : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => inner ℝ (s.points (l.succAbove a) - s.points l) (s.points (l.succAbove b) - s.points l)

/-- The interior of `X` relative to the affine span of the simplex `s`. -/
def relInterior {n : ℕ} (s : Simplex ℝ E n) (X : Set E) : Set E :=
  {x | x ∈ affineSpan ℝ (Set.range s.points) ∧
    ∃ ε > 0, ∀ y ∈ affineSpan ℝ (Set.range s.points), dist y x < ε → y ∈ X}

/-- The set `S_l` of the paper (Section 7): the intersection over all `j ≠ l` of the convex hulls
of the projection `π_j` of vertex `j` on its opposite facet and the facet `F_l` opposite `l`. -/
def innerPart {n : ℕ} [NeZero n] (s : Simplex ℝ E n) (l : Fin (n + 1)) : Set E :=
  ⋂ j ∈ {j | j ≠ l}, convexHull ℝ (insert (s.altitudeFoot j) (s.points '' {l}ᶜ))

/-- The sub-orthocentric set (Definition 7.3): from the simplex, remove the interior of `S_l` and
the (relative) interior of the facet `F_l`, for every `l` for which `S_l` has nonempty interior. -/
def subOrthocentricSet {n : ℕ} [NeZero n] (s : Simplex ℝ E n) : Set E :=
  s.closedInterior \ ⋃ l ∈ {l | (relInterior s (innerPart s l)).Nonempty},
    (relInterior s (innerPart s l) ∪ (s.faceOpposite l).interior)

/-- The facet of `s` opposite vertex `i`, for a simplex of dimension at least 2. -/
abbrev facet {n : ℕ} (s : Simplex ℝ E (n + 2)) (i : Fin (n + 3)) : Simplex ℝ E (n + 1) :=
  s.faceOpposite i

/-- Sub-orthocentric simplices (Definition 7.4): all facets are nonobtuse, and every vertex
projects in the sub-orthocentric set of its opposite facet. -/
def SubOrthocentric {n : ℕ} (s : Simplex ℝ E (n + 2)) : Prop :=
  (∀ i, Nonobtuse (facet s i)) ∧ ∀ i, s.altitudeFoot i ∈ subOrthocentricSet (facet s i)

end SimplexAngles
