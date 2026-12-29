import Mathlib
open MeasureTheory Set

namespace CF

/-- A finite probability distribution, sorted along `f`, can be realised on `[0,1)` by intervals. -/
theorem layout {S : Type} [Fintype S] [DecidableEq S] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (h1 : ∑ s, w s = 1) (f : S → ℝ) :
    ∃ c : S → ℝ, (∀ x ∈ Ico (0 : ℝ) 1, ∃ s, x ∈ Ico (c s) (c s + w s)) ∧
      (∀ s t, s ≠ t → Disjoint (Ico (c s) (c s + w s)) (Ico (c t) (c t + w t))) ∧
      (∀ s, 0 ≤ c s ∧ c s + w s ≤ 1) ∧
      (∀ s, c s + w s ≤ ∑ t, if f t ≤ f s then w t else 0) ∧
      (∀ s, ∑ t, (if f t < f s then w t else 0) ≤ c s) := by
  classical
  -- a strict linear order refining `f`
  obtain ⟨e⟩ : Nonempty (S ≃ Fin (Fintype.card S)) := ⟨Fintype.equivFin S⟩
  let r : S → S → Prop := fun s t => f s < f t ∨ (f s = f t ∧ e s < e t)
  have rtri : ∀ s t, s ≠ t → r s t ∨ r t s := by
    intro s t h
    rcases lt_trichotomy (f s) (f t) with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy (e s) (e t) with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact absurd (e.injective h2) h
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)
  have rtrans : ∀ s t u, r s t → r t u → r s u := by
    rintro s t u (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inl (k ▸ h)
    · exact Or.inl (h ▸ k)
    · exact Or.inr ⟨h.trans k, h'.trans k'⟩
  have rirr : ∀ s, ¬ r s s := by rintro s (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  let c : S → ℝ := fun s => ∑ t, if r t s then w t else 0
  have hstep : ∀ s, c s + w s = ∑ t, if r t s ∨ t = s then w t else 0 := by
    intro s
    have : w s = ∑ t, if t = s then w t else 0 := by simp
    conv_lhs => rw [this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t = s
    · subst h; simp [rirr]
    · simp [h]
  have mono : ∀ (A B : S → Prop) [DecidablePred A] [DecidablePred B], (∀ t, A t → B t) →
      ∑ t, (if A t then w t else 0) ≤ ∑ t, if B t then w t else 0 := by
    intro A B _ _ h
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases ha : A t
    · simp [ha, h t ha]
    · simp only [ha, if_false]; split_ifs; exacts [hw t, le_rfl]
  have hle : ∀ s t, r s t → c s + w s ≤ c t := by
    intro s t h
    rw [hstep]
    refine mono _ _ ?_
    rintro u (hu | rfl)
    · exact rtrans _ _ _ hu h
    · exact h
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hcon
    push Not at hcon
    -- the set of s with c s ≤ x is nonempty; take the r-largest
    have key : ∀ s, c s ≤ x → c s + w s ≤ x := by
      intro s h; by_contra h'; exact hcon s ⟨h, not_lt.1 (fun h'' => h' h''.le) |> fun _ => lt_of_not_ge h'⟩
    have all : ∀ n : ℕ, ∀ s, (Finset.univ.filter fun t => r t s).card = n → c s ≤ x := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hs
        by_cases hem : (Finset.univ.filter fun t => r t s).Nonempty
        · obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image _
            (fun t => (Finset.univ.filter fun u => r u t).card) hem
          have hts : r t s := (Finset.mem_filter.1 ht).2
          have sub : ∀ a b, r a b → (Finset.univ.filter fun u => r u a).card <
              (Finset.univ.filter fun u => r u b).card := by
            intro a b hab
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact rtrans _ _ _ hu hab
            · intro h
              have : a ∈ Finset.univ.filter fun u => r u a := by rw [h]; simp [hab]
              simp [rirr] at this
          have h1 := key t (ih _ (hs ▸ sub t s hts) t rfl)
          refine le_trans ?_ h1
          rw [hstep]
          refine mono _ _ ?_
          intro u hu
          by_cases hut : u = t
          · exact Or.inr hut
          · rcases rtri u t hut with h | h
            · exact Or.inl h
            · exact absurd (hmax u (by simp [hu])) (not_le.2 (sub t u h))
        · have : c s = 0 := by
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [if_neg]; intro h; exact hem ⟨t, by simp [h]⟩
          rw [this]; exact hx.1
    have hne : (Finset.univ : Finset S).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.1 h] at h1; simp at h1
    obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ
      (fun t => (Finset.univ.filter fun u => r u t).card) hne
    have h2 := key s (all _ s rfl)
    have : c s + w s = 1 := by
      rw [hstep, ← h1]
      refine Finset.sum_congr rfl fun t _ => if_pos ?_
      by_cases hts : t = s
      · exact Or.inr hts
      · rcases rtri t s hts with h | h
        · exact Or.inl h
        · refine absurd (hs t (Finset.mem_univ _)) (not_le.2 (Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)))
          · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact rtrans _ _ _ hu h
          · intro h'
            have : s ∈ Finset.univ.filter fun u => r u s := by rw [h']; simp [h]
            simp [rirr] at this
    linarith [hx.2]
  · intro s t hst
    rw [Set.disjoint_left]
    intro x hx hy
    rcases rtri s t hst with h | h
    · linarith [hle _ _ h, hx.2, hy.1]
    · linarith [hle _ _ h, hx.1, hy.2]
  · intro s
    refine ⟨Finset.sum_nonneg fun t _ => by split_ifs; exacts [hw t, le_rfl], ?_⟩
    rw [hstep, ← h1]
    exact Finset.sum_le_sum fun t _ => by split_ifs; exacts [le_rfl, hw t]
  · intro s
    rw [hstep]
    refine mono _ _ ?_
    rintro t ((h | h) | rfl)
    exacts [h.le, h.1.le, le_rfl]
  · intro s
    exact mono _ _ fun t h => Or.inl h

/-- Quantile coupling of two finite distributions. -/
theorem couple {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (hw1 : ∑ s, w s = 1)
    (v : T → ℝ) (hv : ∀ s, 0 ≤ v s) (hv1 : ∑ s, v s = 1) (f : S → ℝ) (g : T → ℝ) (C : ℝ)
    (h1 : ∀ x, ∑ s, (if x + C ≤ f s then w s else 0) ≤ ∑ t, if x ≤ g t then v t else 0)
    (h2 : ∀ x, ∑ t, (if x + C ≤ g t then v t else 0) ≤ ∑ s, if x ≤ f s then w s else 0) :
    ∃ π : S → T → ℝ, (∀ s t, 0 ≤ π s t) ∧ (∀ s, ∑ t, π s t = w s) ∧ (∀ t, ∑ s, π s t = v t) ∧
      ∀ s t, π s t ≠ 0 → |f s - g t| ≤ C := by
  classical
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := layout w hw hw1 f
  obtain ⟨d, d1, d2, d3, d4, d5⟩ := layout v hv hv1 g
  have marg : ∀ {A B : Type} [Fintype A] [Fintype B] (I : A → Set ℝ) (J : B → Set ℝ),
      (∀ a, MeasurableSet (I a)) → (∀ b, MeasurableSet (J b)) →
      (∀ a, I a ⊆ Ico (0:ℝ) 1) → (∀ x ∈ Ico (0:ℝ) 1, ∃ b, x ∈ J b) →
      (∀ b b', b ≠ b' → Disjoint (J b) (J b')) → ∀ a,
      ∑ b, (volume (I a ∩ J b)).toReal = (volume (I a)).toReal := by
    intro A B _ _ I J hI hJ hsub hcov hdis a
    have fin : ∀ b, volume (I a ∩ J b) ≠ ⊤ := fun b =>
      ne_top_of_le_ne_top (by simp : volume (Ico (0:ℝ) 1) ≠ ⊤)
        (measure_mono (inter_subset_left.trans (hsub a)))
    rw [← ENNReal.toReal_sum fun b _ => fin b]
    congr 1
    rw [← measure_biUnion_finset]
    · congr 1
      ext x
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
      constructor
      · rintro ⟨b, h, _⟩; exact h
      · intro h; obtain ⟨b, hb⟩ := hcov x (hsub a h); exact ⟨b, h, hb⟩
    · intro b _ b' _ hbb
      exact (hdis b b' hbb).mono inter_subset_right inter_subset_right
    · intro b _; exact (hI a).inter (hJ b)
  let I : S → Set ℝ := fun s => Ico (c s) (c s + w s)
  let J : T → Set ℝ := fun t => Ico (d t) (d t + v t)
  have hI : ∀ s, I s ⊆ Ico (0:ℝ) 1 := fun s => Ico_subset_Ico (c3 s).1 (c3 s).2
  have hJ : ∀ s, J s ⊆ Ico (0:ℝ) 1 := fun s => Ico_subset_Ico (d3 s).1 (d3 s).2
  have vI : ∀ s, (volume (I s)).toReal = w s := fun s => by simp [I, hw s]
  have vJ : ∀ s, (volume (J s)).toReal = v s := fun s => by simp [J, hv s]
  refine ⟨fun s t => (volume (I s ∩ J t)).toReal, fun _ _ => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · intro s; rw [← vI s]
    exact marg I J (fun _ => measurableSet_Ico) (fun _ => measurableSet_Ico) hI d1 d2 s
  · intro t; rw [← vJ t]
    simp_rw [inter_comm (I _) (J t)]
    exact marg J I (fun _ => measurableSet_Ico) (fun _ => measurableSet_Ico) hJ c1 c2 t
  · -- two overlapping intervals
    have gap : ∀ {A B : Type} [Fintype A] [Fintype B] (w : A → ℝ) (v : B → ℝ) (f : A → ℝ)
        (g : B → ℝ), (∀ a, 0 ≤ w a) → ∑ a, w a = 1 → ∑ b, v b = 1 →
        (∀ x, ∑ b, (if x + C ≤ g b then v b else 0) ≤ ∑ s, if x ≤ f s then w s else 0) →
        ∀ s t x, x < ∑ a, (if f a ≤ f s then w a else 0) →
          ∑ b, (if g b < g t then v b else 0) ≤ x → g t - f s ≤ C := by
      intro A B _ _ w v f g hw hw1 hv1 h s t x hx1 hx2
      by_contra hc
      push Not at hc
      have h3 := h (g t - C)
      have e1 : ∑ b, (if g t - C + C ≤ g b then v b else 0) =
          1 - ∑ b, (if g b < g t then v b else 0) := by
        rw [← hv1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sub_add_cancel]
        by_cases hb : g b < g t
        · simp [hb, not_le.2 hb]
        · simp [hb, not_lt.1 hb]
      have e2 : ∑ a, (if g t - C ≤ f a then w a else 0) ≤
          1 - ∑ a, (if f a ≤ f s then w a else 0) := by
        rw [← hw1, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : f a ≤ f s
        · rw [if_neg (by linarith), if_pos ha]; simp
        · rw [if_neg ha]; split_ifs; exacts [by simp, by simpa using hw a]
      linarith
    intro s t hst
    have hne : (I s ∩ J t).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; simp [h] at hst
    obtain ⟨x, hx, hy⟩ := hne
    rw [abs_le]
    have a1 := gap w v f g hw hw1 hv1 h2 s t x (hx.2.trans_le (c4 s)) ((d5 t).trans hy.1)
    have a2 := gap v w g f hv hv1 hw1 h1 t s x (hy.2.trans_le (d4 t)) ((c5 s).trans hx.1)
    constructor <;> linarith

end CF
