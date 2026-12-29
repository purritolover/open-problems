import RealSplit.Main

/-! The final theorems, with every definition of this project unfolded, and their axioms. -/

/-- Ervin's question, for `A`, `B`, `C` and each kind of open interval. -/
theorem ervin_three : ∃ A B C : Set ℝ,
    A ∪ B ∪ C = Set.univ ∧ Disjoint A B ∧ Disjoint B C ∧ Disjoint A C ∧
    ∀ I : Set ℝ, ((∃ a b, I = Set.Ioo a b) ∨ (∃ a, I = Set.Ioi a) ∨ (∃ b, I = Set.Iio b) ∨
        I = Set.univ) →
      Nonempty (↥(A ∩ I) ≃o ↥(B ∩ I)) ∧ Nonempty (↥(B ∩ I) ≃o ↥(C ∩ I)) := by
  obtain ⟨A, h⟩ := RealSplit.main 3 le_rfl
  refine ⟨A 0, A 1, A 2, ?_, h.disjoint _ _ (by decide), h.disjoint _ _ (by decide),
    h.disjoint _ _ (by decide), ?_⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := h.cover x
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · intro I hI
    have h2 : IsOpen I ∧ I.OrdConnected := by
      rcases hI with ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl
      · exact ⟨isOpen_Ioo, Set.ordConnected_Ioo⟩
      · exact ⟨isOpen_Ioi, Set.ordConnected_Ioi⟩
      · exact ⟨isOpen_Iio, Set.ordConnected_Iio⟩
      · exact ⟨isOpen_univ, Set.ordConnected_univ⟩
    exact ⟨h.iso I h2.1 h2.2 0 1, h.iso I h2.1 h2.2 1 2⟩

/-- The same for every finite number of pieces from three on. -/
theorem ervin_n (n : ℕ) (hn : 3 ≤ n) : ∃ A : Fin n → Set ℝ,
    (∀ x, ∃ i, x ∈ A i) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    ∀ I : Set ℝ, IsOpen I → I.OrdConnected → ∀ i j, Nonempty (↥(A i ∩ I) ≃o ↥(A j ∩ I)) := by
  obtain ⟨A, h⟩ := RealSplit.main n hn
  exact ⟨A, h.cover, h.disjoint, h.iso⟩

#print axioms ervin_three
#print axioms ervin_n
