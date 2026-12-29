import Heis.Statement

/-! # Summable twisted sequences are torsion-free over the twisted group algebra of `ℤ²` -/

open scoped InnerProductSpace

namespace Twist

section bound
variable {F : Type*} [Fintype F]

lemma schur (A : F → F → ℂ) (C : ℝ) (hC : 0 ≤ C) (hr : ∀ g, ∑ h, ‖A g h‖ ≤ C)
    (hc : ∀ h, ∑ g, ‖A g h‖ ≤ C) (u : EuclideanSpace ℂ F) :
    ∑ g, ‖⟪u, WithLp.toLp 2 (A g)⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
  have h1 : ∀ g, ‖⟪u, WithLp.toLp 2 (A g)⟫_ℂ‖ ^ 2 ≤ C * ∑ h, ‖A g h‖ * ‖u h‖ ^ 2 := by
    intro g
    have h2 : ‖⟪u, WithLp.toLp 2 (A g)⟫_ℂ‖ ≤ ∑ h, ‖A g h‖ * ‖u h‖ := by
      rw [PiLp.inner_apply]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h _ => ?_))
      simp
    calc _ ≤ (∑ h, ‖A g h‖ * ‖u h‖) ^ 2 := by gcongr
      _ ≤ (∑ h, ‖A g h‖) * ∑ h, ‖A g h‖ * ‖u h‖ ^ 2 :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
          (fun _ _ => by positivity) (fun _ _ => le_of_eq (by ring))
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (hr g) (Finset.sum_nonneg fun _ _ => by positivity)
  calc _ ≤ ∑ g, C * ∑ h, ‖A g h‖ * ‖u h‖ ^ 2 := Finset.sum_le_sum fun g _ => h1 g
    _ = C * ∑ h, (∑ g, ‖A g h‖) * ‖u h‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ C * ∑ h, C * ‖u h‖ ^ 2 := by
      gcongr with h; exact hc h
    _ = _ := by rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]; ring

lemma rank_bound (A : F → F → ℂ) (ε C : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hd : ∀ g, ε ≤ ‖A g g‖)
    (hr : ∀ g, ∑ h, ‖A g h‖ ≤ C) (hc : ∀ h, ∑ g, ‖A g h‖ ≤ C) :
    ε ^ 2 * Fintype.card F ≤ C ^ 2 * Module.finrank ℂ (Submodule.span ℂ (Set.range A)) := by
  let e := (WithLp.linearEquiv 2 ℂ (F → ℂ)).symm
  let U : Submodule ℂ (EuclideanSpace ℂ F) := (Submodule.span ℂ (Set.range A)).map e.toLinearMap
  have hU : Module.finrank ℂ U = Module.finrank ℂ (Submodule.span ℂ (Set.range A)) :=
    LinearEquiv.finrank_map_eq e _
  rw [← hU]
  let b := stdOrthonormalBasis ℂ U
  have hw : ∀ g, WithLp.toLp 2 (A g) ∈ U := fun g => ⟨A g, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
  have h1 : ∀ g, ε ^ 2 ≤ ∑ i, ‖⟪(b i : EuclideanSpace ℂ F), WithLp.toLp 2 (A g)⟫_ℂ‖ ^ 2 := by
    intro g
    have := b.sum_sq_norm_inner_right ⟨_, hw g⟩
    simp only [Submodule.coe_inner] at this
    rw [this]
    have h2 : ‖A g g‖ ≤ ‖(WithLp.toLp 2 (A g) : EuclideanSpace ℂ F)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (A g) : EuclideanSpace ℂ F) g
    have h3 := (hd g).trans h2
    change ε ^ 2 ≤ ‖(WithLp.toLp 2 (A g) : EuclideanSpace ℂ F)‖ ^ 2
    gcongr
  calc _ = ∑ _g : F, ε ^ 2 := by simp [mul_comm]
    _ ≤ ∑ g, ∑ i, ‖⟪(b i : EuclideanSpace ℂ F), WithLp.toLp 2 (A g)⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum fun g _ => h1 g
    _ = ∑ i, ∑ g, ‖⟪(b i : EuclideanSpace ℂ F), WithLp.toLp 2 (A g)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, C ^ 2 * ‖(b i : EuclideanSpace ℂ F)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => schur A C hC hr hc _
    _ = _ := by
      have : ∀ i, ‖(b i : EuclideanSpace ℂ F)‖ = 1 := fun i => by
        rw [Submodule.norm_coe]; exact b.orthonormal.1 i
      simp [this, mul_comm]

lemma exists_kernel (A : F → F → ℂ) (ε C : ℝ) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hd : ∀ g, ε ≤ ‖A g g‖)
    (hr : ∀ g, ∑ h, ‖A g h‖ ≤ C) (hc : ∀ h, ∑ g, ‖A g h‖ ≤ C) {D : Type*} [Fintype D]
    (hD : C ^ 2 * Fintype.card D < ε ^ 2 * Fintype.card F) (L : (F → ℂ) →ₗ[ℂ] (D → ℂ)) :
    ∃ w ∈ Submodule.span ℂ (Set.range A), w ≠ 0 ∧ L w = 0 := by
  have h1 := hD.trans_le (rank_bound A ε C hε hC hd hr hc)
  have h2 : Fintype.card D < Module.finrank ℂ (Submodule.span ℂ (Set.range A)) := by
    by_contra h
    push Not at h
    have : (Module.finrank ℂ (Submodule.span ℂ (Set.range A)) : ℝ) ≤ Fintype.card D := by
      exact_mod_cast h
    nlinarith [sq_nonneg C, mul_le_mul_of_nonneg_left this (sq_nonneg C)]
  have h3 := LinearMap.ker_ne_bot_of_finrank_lt
    (f := L ∘ₗ (Submodule.span ℂ (Set.range A)).subtype) (by simpa using h2)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h3
  exact ⟨w, w.2, by simpa using hw0, by simpa using hw⟩
end bound

/-- Right multiplication by `∑ a(i,j) x^i y^j` on functions on `ℤ²`. -/
noncomputable def R (ζ : ℂ) (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    (ℤ × ℤ → ℂ) →ₗ[ℂ] (ℤ × ℤ → ℂ) where
  toFun f p := ∑ s ∈ S, a s * ζ ^ (s.1 * p.2) * f (p - s)
  map_add' f g := by ext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma R_apply (ζ : ℂ) (S : Finset (ℤ × ℤ)) (a f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    R ζ S a f p = ∑ s ∈ S, a s * ζ ^ (s.1 * p.2) * f (p - s) := rfl

/-- The twisted group algebra has no zero divisors. -/
lemma domain (ζ : ℂ) (hζ : ζ ≠ 0) (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) (a : ℤ × ℤ → ℂ)
    (ha : ∀ s ∈ S, a s ≠ 0) (f : ℤ × ℤ → ℂ) (T : Finset (ℤ × ℤ)) (hT : ∀ p, p ∉ T → f p = 0)
    (h : R ζ S a f = 0) : f = 0 := by
  classical
  by_contra hf
  let T' := T.filter fun p => f p ≠ 0
  have hT' : T'.Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hf
    exact ⟨p, Finset.mem_filter.2 ⟨by by_contra h; exact hp (hT p h), hp⟩⟩
  obtain ⟨s0, hs0, hsm⟩ := S.exists_max_image (fun p => toLex p) hS
  obtain ⟨t0, ht0, htm⟩ := T'.exists_max_image (fun p => toLex p) hT'
  have h1 := congrFun h (t0 + s0)
  rw [R_apply, Finset.sum_eq_single s0] at h1
  · simp only [add_sub_cancel_right, Pi.zero_apply] at h1
    exact mul_ne_zero (mul_ne_zero (ha _ hs0) (zpow_ne_zero _ hζ)) (Finset.mem_filter.1 ht0).2 h1
  · intro s hs hne
    have hlt : toLex s < toLex s0 := lt_of_le_of_ne (hsm s hs) (by simpa using hne)
    suffices f (t0 + s0 - s) = 0 by rw [this, mul_zero]
    by_contra hne0
    have hmem : t0 + s0 - s ∈ T' :=
      Finset.mem_filter.2 ⟨by by_contra h; exact hne0 (hT _ h), hne0⟩
    have h2 := htm _ hmem
    have h3 : toLex (t0 + s0 - s) = toLex t0 + (toLex s0 - toLex s) := by
      rw [← toLex_sub, ← toLex_add, add_sub_assoc]
    rw [h3] at h2
    have h4 : 0 < toLex s0 - toLex s := sub_pos.2 hlt
    exact absurd h2 (not_le.2 (lt_add_of_pos_right _ h4))
  · intro h; exact absurd hs0 h

/-- Left translation. -/
noncomputable def lam (ζ : ℂ) (g : ℤ × ℤ) (v : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => ζ ^ (g.2 * (p.1 - g.1)) * v (p - g)

lemma R_lam (ζ : ℂ) (hζ : ζ ≠ 0) (S : Finset (ℤ × ℤ)) (a v : ℤ × ℤ → ℂ) (g : ℤ × ℤ)
    (h : R ζ S a v = 0) : R ζ S a (lam ζ g v) = 0 := by
  ext p
  have h1 := congrFun h (p - g)
  rw [R_apply] at h1 ⊢
  calc _ = ζ ^ (g.2 * (p.1 - g.1)) * ∑ s ∈ S, a s * ζ ^ (s.1 * (p - g).2) * v (p - g - s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have e1 : p - s - g = p - g - s := by abel
        have e2 : ζ ^ (s.1 * p.2) * ζ ^ (g.2 * ((p - s).1 - g.1)) =
            ζ ^ (g.2 * (p.1 - g.1)) * ζ ^ (s.1 * (p - g).2) := by
          rw [← zpow_add₀ hζ, ← zpow_add₀ hζ]; congr 1; simp; ring
        simp only [lam, e1]
        linear_combination a s * v (p - g - s) * e2
    _ = 0 := by rw [h1]; simp

theorem torsionFree (ζ : ℂ) (hζ : ‖ζ‖ = 1) (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    (a : ℤ × ℤ → ℂ) (ha : ∀ s ∈ S, a s ≠ 0) (v : ℤ × ℤ → ℂ) (hv : Summable fun p => ‖v p‖)
    (h : R ζ S a v = 0) : v = 0 := by
  classical
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  by_contra hv0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hv0
  simp only [Pi.zero_apply] at hs
  -- a bound for the support of `a`
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ s ∈ S, |s.1| ≤ r ∧ |s.2| ≤ r := by
    refine ⟨S.sup fun s => max s.1.natAbs s.2.natAbs, fun s hs => ?_⟩
    have := Finset.le_sup (f := fun s : ℤ × ℤ => max s.1.natAbs s.2.natAbs) hs
    simp only [max_le_iff, Int.abs_eq_natAbs] at this ⊢
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  set C := ∑' p, ‖v p‖ with hCdef
  have hC : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  set ε := ‖v s‖ with hεdef
  have hε : 0 < ε := norm_pos_iff.2 hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C ^ 2 * (8 * r) < ε ^ 2 * N ∧ 2 * r ≤ N ∧ 0 < N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 * (8 * r) / ε ^ 2)
    refine ⟨N + 2 * r + 1, ?_, by omega, by omega⟩
    rw [div_lt_iff₀ (by positivity)] at hN
    push_cast
    nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (Nat.cast_nonneg (α := ℝ) r)]
  let F : Finset (ℤ × ℤ) := Finset.Ico 0 (N : ℤ) ×ˢ Finset.Ico 0 (N : ℤ)
  let D1 : Finset (ℤ × ℤ) := Finset.Ico (-r : ℤ) (N + r) ×ˢ Finset.Ico (-r : ℤ) (N + r)
  let D2 : Finset (ℤ × ℤ) := Finset.Ico (r : ℤ) (N - r) ×ˢ Finset.Ico (r : ℤ) (N - r)
  let D := D1 \ D2
  have hDc : (Fintype.card D : ℝ) = 8 * r * N := by
    have hsub : D2 ⊆ D1 := by
      intro p hp
      simp only [D1, D2, Finset.mem_product, Finset.mem_Ico] at hp ⊢
      omega
    rw [Fintype.card_coe, Finset.cast_card_sdiff hsub]
    simp only [D1, D2, Finset.card_product, Int.card_Ico]
    have e1 : ((N : ℤ) + r - -r).toNat = N + 2 * r := by omega
    have e2 : ((N : ℤ) - r - r).toNat = N - 2 * r := by omega
    rw [e1, e2]
    push_cast [Nat.cast_sub hN.2.1]
    ring
  have hFc : (Fintype.card F : ℝ) = N * N := by
    rw [Fintype.card_coe]; simp [F]
  let A : F → F → ℂ := fun g h => lam ζ (g - s) v h
  have hA : ∀ g h : F, ‖A g h‖ = ‖v (h - (g - s))‖ := fun g h => by
    simp [A, lam, norm_zpow, hζ]
  let ext0 : (F → ℂ) →ₗ[ℂ] (ℤ × ℤ → ℂ) :=
    { toFun := fun w p => if h : p ∈ F then w ⟨p, h⟩ else 0
      map_add' := fun x y => by ext p; by_cases h : p ∈ F <;> simp [h]
      map_smul' := fun c x => by ext p; by_cases h : p ∈ F <;> simp [h] }
  have hext : ∀ w p (h : p ∈ F), ext0 w p = w ⟨p, h⟩ := fun w p h => by simp [ext0, h]
  have hext' : ∀ w p, p ∉ F → ext0 w p = 0 := fun w p h => by simp [ext0, h]
  let res : (ℤ × ℤ → ℂ) →ₗ[ℂ] (D → ℂ) := LinearMap.funLeft ℂ ℂ (fun d : D => (d : ℤ × ℤ))
  obtain ⟨w, hw, hw0, hwL⟩ := exists_kernel A ε C hε.le hC
    (fun g => by rw [hA]; simp [hεdef])
    (fun g => by
      simp only [hA]
      refine (Finset.sum_coe_sort F fun h => ‖v (h - (g - s))‖).trans_le ?_
      have hi : Function.Injective fun h : ℤ × ℤ => h - ((g : ℤ × ℤ) - s) := sub_left_injective
      rw [← Finset.sum_image (f := fun p => ‖v p‖) (hi.injOn)]
      exact hv.sum_le_tsum _ fun _ _ => norm_nonneg _)
    (fun h => by
      simp only [hA]
      refine (Finset.sum_coe_sort F fun g => ‖v (h - (g - s))‖).trans_le ?_
      have hi : Function.Injective fun g : ℤ × ℤ => (h : ℤ × ℤ) - (g - s) :=
        fun a b hab => by simpa using hab
      rw [← Finset.sum_image (f := fun p => ‖v p‖) (hi.injOn)]
      exact hv.sum_le_tsum _ fun _ _ => norm_nonneg _)
    (D := D) (by
      rw [hDc, hFc]
      have : (0 : ℝ) < N := by exact_mod_cast hN.2.2
      nlinarith [hN.1])
    (res ∘ₗ R ζ S a ∘ₗ ext0)
  -- `w` is the restriction of an element of the kernel of `R`
  obtain ⟨u, hu, huw⟩ : ∃ u, R ζ S a u = 0 ∧ ∀ p : F, w p = u p := by
    clear hwL hw0
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨lam ζ (g - s) v, R_lam ζ hζ0 S a v _ h, fun p => rfl⟩
    | zero => exact ⟨0, map_zero _, fun _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, hu'⟩ := hx
      obtain ⟨u2, hu2, hu2'⟩ := hy
      exact ⟨u + u2, by rw [map_add, hu, hu2, add_zero], fun p => by simp [hu', hu2']⟩
    | smul c x _ hx =>
      obtain ⟨u, hu, hu'⟩ := hx
      exact ⟨c • u, by rw [map_smul, hu, smul_zero], fun p => by simp [hu']⟩
  have hR : R ζ S a (ext0 w) = 0 := by
    ext p
    by_cases hp1 : p ∈ D
    · exact congrFun hwL ⟨p, hp1⟩
    by_cases hp2 : p ∈ D2
    · rw [← congrFun hu p, R_apply, R_apply]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hm : p - t ∈ F := by
        have := hr t ht
        simp only [D2, F, Finset.mem_product, Finset.mem_Ico, Prod.fst_sub, Prod.snd_sub,
          abs_le] at hp2 this ⊢
        omega
      rw [hext _ _ hm, huw]
    · rw [R_apply]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hp3 : p ∉ D1 := fun h => hp1 (Finset.mem_sdiff.2 ⟨h, hp2⟩)
      have hm : p - t ∉ F := by
        have := hr t ht
        simp only [D1, F, Finset.mem_product, Finset.mem_Ico, Prod.fst_sub, Prod.snd_sub,
          abs_le] at hp3 this ⊢
        omega
      rw [hext' _ _ hm, mul_zero]
  have h0 := domain ζ hζ0 S hS a ha (ext0 w) F (hext' w) hR
  refine hw0 (funext fun p => ?_)
  rw [← hext w p p.2, h0]; rfl

end Twist
