import Mathlib

/-!
# Splitting the real line into pieces that are isomorphic in every open interval

Question (G. Ervin, "Decomposing the real line into everywhere isomorphic suborders",
arXiv 2303.11532): is there a partition `ℝ = A ∪ B ∪ C` such that `A ∩ I`, `B ∩ I` and `C ∩ I`
are order-isomorphic for every open interval `I`?
-/

namespace RealSplit

/-- The sets `A i` partition the real line, and inside every open interval `I`, bounded or not,
any two of them are isomorphic as linear orders. An open interval is an open set that contains
every point between two of its points. -/
structure EverywhereIsomorphicPartition {ι : Type} (A : ι → Set ℝ) : Prop where
  cover : ∀ x : ℝ, ∃ i, x ∈ A i
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  iso : ∀ I : Set ℝ, IsOpen I → I.OrdConnected → ∀ i j,
    Nonempty (↥(A i ∩ I) ≃o ↥(A j ∩ I))

/-- For every `n ≥ 3` the real line splits into `n` everywhere isomorphic pieces. -/
def MainStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ A : Fin n → Set ℝ, EverywhereIsomorphicPartition A

end RealSplit
