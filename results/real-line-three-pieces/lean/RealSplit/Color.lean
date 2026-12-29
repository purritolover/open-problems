import Mathlib

/-! Colouring: a system of constraints `f (s e) = a e ↔ f (t e) = b e` can be solved with three or
more colours as soon as every constraint owns one of its two ends, and no point is owned twice. -/

namespace RealSplit
open Function

variable {V C : Type*}

theorem color_finset [DecidableEq V] [DecidableEq C] (hC : ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b)
    (f0 : V → C) : ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ (p : V → V) (a b : V → C),
    ∃ f : V → C, (∀ v, v ∉ S → f v = f0 v) ∧ ∀ v ∈ S, (f v = a v ↔ f (p v) = b v) := by
  intro n
  induction n with
  | zero =>
    intro S hS p a b
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨f0, by simp, by simp⟩
  | succ n ih =>
    intro S hS p a b
    by_cases h : ∃ v ∈ S, ∀ u ∈ S, p u ≠ v
    · obtain ⟨v, hv, hu⟩ := h
      obtain ⟨f, hf0, hf⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; rfl) p a b
      obtain ⟨c, hc, -⟩ := hC (a v) (a v)
      refine ⟨update f v (if f (p v) = b v then a v else c), ?_, ?_⟩
      · intro w hw
        have : w ≠ v := fun h => hw (h ▸ hv)
        rw [update_of_ne this]
        exact hf0 w (fun h => hw (Finset.mem_of_mem_erase h))
      · intro w hw
        rw [update_of_ne (hu w hw)]
        by_cases hwv : w = v
        · subst hwv
          rw [update_self]
          split_ifs with h1 <;> simp [h1, hc]
        · rw [update_of_ne hwv]
          exact hf w (Finset.mem_erase.2 ⟨hwv, hw⟩)
    · push Not at h
      have hsub : S ⊆ S.image p := fun v hv => by
        obtain ⟨u, hu, hp⟩ := h v hv
        exact Finset.mem_image.2 ⟨u, hu, hp⟩
      have hinj : Set.InjOn p S := Finset.card_image_iff.1
        (le_antisymm Finset.card_image_le (Finset.card_le_card hsub))
      obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hcard : (S.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hS]; rfl
      by_cases hpv : p v = v
      · obtain ⟨f, hf0, hf⟩ := ih (S.erase v) hcard p a b
        obtain ⟨c, hca, hcb⟩ := hC (a v) (b v)
        refine ⟨update f v c, ?_, ?_⟩
        · intro w hw
          have : w ≠ v := fun h => hw (h ▸ hv)
          rw [update_of_ne this]
          exact hf0 w (fun h => hw (Finset.mem_of_mem_erase h))
        · intro w hw
          by_cases hwv : w = v
          · subst hwv
            rw [hpv, update_self]
            simp [hca, hcb]
          · have : p w ≠ v := fun h => hwv (hinj hw hv (h.trans hpv.symm))
            rw [update_of_ne hwv, update_of_ne this]
            exact hf w (Finset.mem_erase.2 ⟨hwv, hw⟩)
      · obtain ⟨u, hu, hpu⟩ := h v hv
        have huv : u ≠ v := fun h => hpv (h ▸ hpu)
        obtain ⟨y0, hy0, -⟩ := hC (b v) (b v)
        obtain ⟨c, hcb, hca⟩ := hC (b u) (a v)
        obtain ⟨f, hf0, hf⟩ := ih (S.erase v) hcard (update p u (p v)) a
          (update b u (if b u = a v then b v else y0))
        have hfu := hf u (Finset.mem_erase.2 ⟨huv, hu⟩)
        rw [update_self, update_self] at hfu
        refine ⟨update f v (if f u = a u then b u else if f (p v) = b v then a v else c), ?_, ?_⟩
        · intro w hw
          have : w ≠ v := fun h => hw (h ▸ hv)
          rw [update_of_ne this]
          exact hf0 w (fun h => hw (Finset.mem_of_mem_erase h))
        · intro w hw
          by_cases hwv : w = v
          · subst hwv
            rw [update_self, update_of_ne hpv]
            by_cases h1 : f u = a u
            · have h2 := hfu.1 h1
              by_cases h3 : b u = a w
              · simp_all
              · simp_all
            · have h2 := fun h => h1 (hfu.2 h)
              by_cases h3 : b u = a w <;> by_cases h4 : f (p w) = b w <;> simp_all
          · by_cases hwu : w = u
            · subst hwu
              rw [hpu, update_self, update_of_ne hwv]
              by_cases h1 : f w = a w
              · simp [h1]
              · have h2 := fun h => h1 (hfu.2 h)
                by_cases h3 : b w = a v
                · have h4 : f (p v) ≠ b v := by simpa [h3] using h2
                  simp [h1, h4, hcb]
                · by_cases h4 : f (p v) = b v
                  · simp [h1, h4, Ne.symm h3]
                  · simp [h1, h4, hcb]
            · have h1 : p w ≠ v := fun h => hwu (hinj hw hu (h.trans hpu.symm))
              have h2 := hf w (Finset.mem_erase.2 ⟨hwv, hw⟩)
              rw [update_of_ne hwu, update_of_ne hwu] at h2
              rwa [update_of_ne hwv, update_of_ne h1]

theorem exists_coloring {E : Type*} [Finite C] (hC : ∀ a b : C, ∃ c, c ≠ a ∧ c ≠ b)
    (D : Set V) (f0 : V → C) (s t : E → V) (a b : E → C) (m : E → V) (hm : Injective m)
    (hst : ∀ e, m e = s e ∨ m e = t e) (hD : ∀ e, m e ∉ D) :
    ∃ f : V → C, (∀ d ∈ D, f d = f0 d) ∧ ∀ e, (f (s e) = a e ↔ f (t e) = b e) := by
  classical
  let _ : TopologicalSpace C := ⊥
  have _ : DiscreteTopology C := ⟨rfl⟩
  let T : Option E → Set (V → C) := fun o => match o with
    | none => {f | ∀ d ∈ D, f d = f0 d}
    | some e => {f | f (s e) = a e ↔ f (t e) = b e}
  have hcl : ∀ o, IsClosed (T o) := by
    rintro (_ | e)
    · have : T none = ⋂ d ∈ D, {f : V → C | f d = f0 d} := by ext; simp [T]
      rw [this]
      exact isClosed_biInter fun d _ => isClosed_eq (continuous_apply d) continuous_const
    · have : T (some e) = (fun f : V → C => (f (s e), f (t e))) ⁻¹'
          {q | q.1 = a e ↔ q.2 = b e} := rfl
      rw [this]
      exact (isClosed_discrete _).preimage
        ((continuous_apply (s e)).prodMk (continuous_apply (t e)))
  obtain ⟨f, hf⟩ := CompactSpace.iInter_nonempty hcl (by
    intro S
    rcases isEmpty_or_nonempty E with hE | hE
    · refine ⟨f0, ?_⟩
      simp only [Set.mem_iInter]
      rintro (_ | e) -
      · exact fun _ _ => rfl
      · exact (hE.false e).elim
    let S' : Finset E := S.eraseNone
    let k : V → E := invFun m
    have hk : ∀ e, k (m e) = e := leftInverse_invFun hm
    obtain ⟨f, h1, h2⟩ := color_finset hC f0 _ (S'.image m) rfl
      (fun v => if m (k v) = s (k v) then t (k v) else s (k v))
      (fun v => if m (k v) = s (k v) then a (k v) else b (k v))
      (fun v => if m (k v) = s (k v) then b (k v) else a (k v))
    refine ⟨f, ?_⟩
    simp only [Set.mem_iInter]
    rintro (_ | e) he
    · intro d hd
      refine h1 d fun h => ?_
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
      exact hD e hd
    · have := h2 (m e) (Finset.mem_image_of_mem m (by simpa [S'] using he))
      simp only [hk] at this
      show f (s e) = a e ↔ f (t e) = b e
      by_cases h : m e = s e
      · simpa [h] using this
      · have h' := (hst e).resolve_left h
        simp only [h, ite_false] at this
        rw [h'] at this
        exact this.symm)
  simp only [Set.mem_iInter] at hf
  exact ⟨f, hf none, fun e => hf (some e)⟩

end RealSplit
