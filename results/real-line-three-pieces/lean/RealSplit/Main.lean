import RealSplit.Statement
import RealSplit.Color
import RealSplit.Generic
import RealSplit.Glue

/-! The main theorem. -/

namespace RealSplit
open Set Filter Topology

/-- Disjoint countable dense sets, one for each colour: `ℚ + z√2`. -/
noncomputable def pt {n : ℕ} (a : ℚ × Fin n) : ℝ := a.1 + (a.2 : ℕ) * √2

theorem pt_injective {n : ℕ} : Function.Injective (pt (n := n)) := by
  rintro ⟨q, i⟩ ⟨r, j⟩ h
  simp only [pt] at h
  have hij : i = j := by
    by_contra hne
    have h0 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := fun h => hne (Fin.ext (by omega))
    refine (irrational_sqrt_two.intCast_mul h0) ⟨r - q, ?_⟩
    push_cast
    linarith
  subst hij
  have : (q : ℝ) = r := by linarith
  rw [Rat.cast_injective this]

theorem dense_pt {n : ℕ} (i : Fin n) : Dense (range fun q : ℚ => pt (q, i)) := by
  have := (Homeomorph.addRight (((i : ℕ) : ℝ) * √2)).surjective.denseRange.comp
    Rat.denseRange_cast (Homeomorph.addRight (((i : ℕ) : ℝ) * √2)).continuous
  exact this

theorem main : MainStatement := by
  classical
  intro n hn
  have hC : ∀ a b : Fin n, ∃ c, c ≠ a ∧ c ≠ b := by
    intro a b
    have : ({a, b} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (this.trans_eq Finset.card_univ.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact ⟨c, hc.2⟩
  choose Z hZ1 hZ2 using hC
  -- labels: two colours and two rationals
  let κ := Fin n × Fin n × ℚ × ℚ
  let c : κ → ℝ := fun k => pt (k.2.2.1, Z k.1 k.2.1)
  let c' : κ → ℝ := fun k => pt (k.2.2.2, Z k.1 k.2.1)
  let D : Set ℝ := range (pt (n := n))
  obtain ⟨u, hu, hgen⟩ := exists_generic (c := c) (c' := c') (countable_range (pt (n := n)))
  -- the constraints
  let E := {e : κ × ℝ // e.2 ∈ Ioo (c e.1) (c' e.1)}
  let s : E → ℝ := fun e => e.1.2
  let t : E → ℝ := fun e => e.1.2 + u e.1.1 e.1.2
  -- Hall's theorem
  obtain ⟨m, hm, hmt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun e : E => ({s e, t e} : Finset ℝ).filter (· ∉ D))).1 (by
    intro S
    have h1 := hgen (S.map (Function.Embedding.subtype _)) (by
      intro e he
      obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
      exact e'.2)
    rw [Finset.card_map] at h1
    refine h1.trans (Finset.card_le_card ?_)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_map] at hx
    obtain ⟨hx, hxD⟩ := hx
    rw [Finset.mem_biUnion]
    rcases hx with ⟨_, ⟨e, he, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · exact ⟨e, he, Finset.mem_filter.2 ⟨by simp [s], hxD⟩⟩
    · exact ⟨e, he, Finset.mem_filter.2 ⟨by simp [t], hxD⟩⟩)
  have h0 : Fin n := ⟨0, by omega⟩
  obtain ⟨f, hfD, hf⟩ := exists_coloring (fun a b => ⟨Z a b, hZ1 a b, hZ2 a b⟩) D
    (fun x => if h : ∃ a : ℚ × Fin n, pt a = x then h.choose.2 else h0) s t
    (fun e => e.1.1.1) (fun e => e.1.1.2.1) m hm
    (fun e => by simpa using (Finset.mem_filter.1 (hmt e)).1)
    (fun e => (Finset.mem_filter.1 (hmt e)).2)
  have hfpt : ∀ a : ℚ × Fin n, f (pt a) = a.2 := by
    intro a
    rw [hfD _ ⟨a, rfl⟩]
    have h : ∃ b : ℚ × Fin n, pt b = pt a := ⟨a, rfl⟩
    rw [dite_eq_left h, pt_injective h.choose_spec]
  refine ⟨fun i => {x | f x = i}, fun x => ⟨f x, rfl⟩, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.2 fun x hx hy => hij (hx.symm.trans hy)
  intro I hI hIc i j
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have : ∀ X : Set ℝ, IsEmpty ↥(X ∩ (∅ : Set ℝ)) := fun X => ⟨fun x => x.2.2⟩
    exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => (IsEmpty.false a).elim⟩⟩
  obtain ⟨z, hz, hzS, hcov⟩ := exists_int_seq hI hne (dense_pt (Z i j)) (countable_range _)
  choose r hr using fun k => (hzS k).1
  have hzf : ∀ k, f (z k) = Z i j := fun k => by rw [← hr k, hfpt]
  let l : ℤ → κ := fun k => (i, j, r k, r (k + 1))
  have hc : ∀ k, c (l k) = z k := fun k => hr k
  have hc' : ∀ k, c' (l k) = z (k + 1) := fun k => hr (k + 1)
  refine glue hIc hz (fun k => (hzS k).2) hcov (g := fun k x => x + u (l k) x) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k x y hxy
    have := (abs_le.1 ((hu (l k)).1 x y)).2
    rw [abs_of_neg (sub_neg.2 hxy)] at this
    show x + u (l k) x < y + u (l k) y
    linarith
  · intro k
    have : LipschitzWith 1 (u (l k)) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      have h1 := (hu (l k)).1 x y
      have h2 := abs_nonneg (x - y)
      simp only [NNReal.coe_one, one_mul]
      linarith
    exact continuous_id.add this.continuous
  · intro k
    show z k + u (l k) (z k) = z k
    rw [(hu (l k)).2 (z k) (fun h => (hc k ▸ h.1).false), add_zero]
  · intro k
    show z (k + 1) + u (l k) (z (k + 1)) = z (k + 1)
    rw [(hu (l k)).2 (z (k + 1)) (fun h => (hc' k ▸ h.2).false), add_zero]
  · intro k h
    exact hZ1 i j ((hzf k).symm.trans h)
  · intro k h
    exact hZ2 i j ((hzf k).symm.trans h)
  · intro k x hx
    exact hf ⟨(l k, x), by rw [hc, hc']; exact hx⟩

end RealSplit
