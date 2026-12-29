import Heis.Rank
import Heis.Step

/-! # The twisted `ℓ¹` algebra of `ℤ²` as a space with left and right translations -/

open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Twist

noncomputable abbrev L1 := lp (fun _ : ℤ × ℤ => ℂ) 1

lemma mem1 (f : ℤ × ℤ → ℂ) : Memℓp f 1 ↔ Summable fun p => ‖f p‖ := by
  rw [memℓp_gen_iff (by simp)]; simp

lemma norm1 (b : L1) : ‖b‖ = ∑' p, ‖b p‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

/-- weighted shift -/
noncomputable def ws (w : ℤ × ℤ → ℂ) (hw : ∀ p, ‖w p‖ = 1) (e : Equiv.Perm (ℤ × ℤ)) :
    L1 →ₗᵢ[ℂ] L1 where
  toFun b := ⟨fun p => w p * b (e p), (mem1 _).2 (by
    simp only [norm_mul, hw, one_mul]
    exact (e.summable_iff (f := fun p => ‖b p‖)).2 ((mem1 _).1 (lp.memℓp b)))⟩
  map_add' a b := by ext p; exact mul_add _ _ _
  map_smul' c b := by ext p; exact mul_left_comm _ _ _
  norm_map' b := by
    rw [norm1, norm1]
    change ∑' p, ‖w p * b (e p)‖ = _
    simp only [norm_mul, hw, one_mul]
    exact e.tsum_eq (fun p => ‖b p‖)

variable (ζ : ℂ) (hζ : ‖ζ‖ = 1)

/-- right multiplication by `x^p₁ y^p₂` -/
noncomputable def Rt (p : ℤ × ℤ) : L1 →ₗᵢ[ℂ] L1 :=
  ws (fun r => ζ ^ ((r - p).2 * p.1)) (fun r => by rw [norm_zpow, hζ, one_zpow])
    (Equiv.subRight p)

/-- left multiplication by `x^p₁ y^p₂` -/
noncomputable def Lt (g : ℤ × ℤ) : L1 →ₗᵢ[ℂ] L1 :=
  ws (fun r => ζ ^ (g.2 * (r - g).1)) (fun r => by rw [norm_zpow, hζ, one_zpow])
    (Equiv.subRight g)

lemma Rt_apply (p : ℤ × ℤ) (b : L1) (r : ℤ × ℤ) :
    Rt ζ hζ p b r = ζ ^ ((r - p).2 * p.1) * b (r - p) := rfl

lemma Lt_apply (p : ℤ × ℤ) (b : L1) (r : ℤ × ℤ) :
    Lt ζ hζ p b r = ζ ^ (p.2 * (r - p).1) * b (r - p) := rfl

include hζ in
lemma z0 : ζ ≠ 0 := by rintro rfl; simp at hζ

lemma Rt_Rt (p q : ℤ × ℤ) (b : L1) :
    Rt ζ hζ q (Rt ζ hζ p b) = ζ ^ (p.2 * q.1) • Rt ζ hζ (p + q) b := by
  ext r
  change ζ ^ ((r - q).2 * q.1) * (ζ ^ ((r - q - p).2 * p.1) * b (r - q - p)) =
    ζ ^ (p.2 * q.1) * (ζ ^ ((r - (p + q)).2 * (p + q).1) * b (r - (p + q)))
  have e : r - q - p = r - (p + q) := by abel
  rw [e, ← mul_assoc, ← mul_assoc, ← zpow_add₀ (z0 ζ hζ), ← zpow_add₀ (z0 ζ hζ)]
  congr 2; simp; ring

lemma Rt_Lt (p g : ℤ × ℤ) (b : L1) : Rt ζ hζ p (Lt ζ hζ g b) = Lt ζ hζ g (Rt ζ hζ p b) := by
  ext r
  change ζ ^ ((r - p).2 * p.1) * (ζ ^ (g.2 * (r - p - g).1) * b (r - p - g)) =
    ζ ^ (g.2 * (r - g).1) * (ζ ^ ((r - g - p).2 * p.1) * b (r - g - p))
  have e : r - p - g = r - g - p := by abel
  rw [e, ← mul_assoc, ← mul_assoc, ← zpow_add₀ (z0 ζ hζ), ← zpow_add₀ (z0 ζ hζ)]
  congr 2; simp; ring

lemma Rt_zero (b : L1) : Rt ζ hζ 0 b = b := by ext r; simp [Rt_apply]

noncomputable def δ (p : ℤ × ℤ) : L1 := lp.single 1 p (1 : ℂ)

lemma δ_apply (p r : ℤ × ℤ) : δ p r = if r = p then 1 else 0 := by
  rw [δ, lp.single_apply]; simp [Pi.single_apply]

lemma Rt_δ (p : ℤ × ℤ) : Rt ζ hζ p (δ 0) = δ p := by
  ext r
  rw [Rt_apply, δ_apply, δ_apply]
  by_cases h : r = p
  · simp [h]
  · simp [h, sub_eq_zero]

lemma Lt_δ (g p : ℤ × ℤ) : Lt ζ hζ g (δ p) = ζ ^ (g.2 * p.1) • δ (g + p) := by
  ext r
  change _ = ζ ^ (g.2 * p.1) * δ (g + p) r
  rw [Lt_apply, δ_apply, δ_apply]
  by_cases h : r = g + p
  · simp [h]
  · have : r - g ≠ p := fun h' => h (by rw [← h']; abel)
    simp [h, this]

/-- right multiplication as a linear automorphism -/
noncomputable def RtE (p : ℤ × ℤ) (hp : p.1 = 0 ∨ p.2 = 0) : L1 ≃ₗ[ℂ] L1 :=
  LinearEquiv.ofLinear (Rt ζ hζ p).toLinearMap (Rt ζ hζ (-p)).toLinearMap
    (by
      ext1 b
      change Rt ζ hζ p (Rt ζ hζ (-p) b) = b
      rw [Rt_Rt, neg_add_cancel, Rt_zero]
      rcases hp with h | h <;> simp [h])
    (by
      ext1 b
      change Rt ζ hζ (-p) (Rt ζ hζ p b) = b
      rw [Rt_Rt, add_neg_cancel, Rt_zero]
      rcases hp with h | h <;> simp [h])

noncomputable def Px : L1 ≃ₗ[ℂ] L1 := RtE ζ hζ (1, 0) (.inr rfl)
noncomputable def Qy : L1 ≃ₗ[ℂ] L1 := RtE ζ hζ (0, 1) (.inl rfl)

lemma Px_apply (b : L1) : Px ζ hζ b = Rt ζ hζ (1, 0) b := rfl
lemma Qy_apply (b : L1) : Qy ζ hζ b = Rt ζ hζ (0, 1) b := rfl

lemma PQ (b : L1) : Px ζ hζ (Qy ζ hζ b) = ζ • Qy ζ hζ (Px ζ hζ b) := by
  rw [Px_apply, Qy_apply, Px_apply, Qy_apply, Rt_Rt, Rt_Rt, add_comm]; simp

theorem TF_L1 : TF (Px ζ hζ) (Qy ζ hζ) := by
  classical
  intro S a hS ha b hb
  have hQ : ∀ (j : ℕ) (b : L1) r, (Qy ζ hζ)^[j] b r = b (r - (0, (j : ℤ))) := by
    intro j b r
    induction j generalizing b with
    | zero => exact congrArg b (by ext <;> simp)
    | succ j ih =>
      rw [Function.iterate_succ_apply, ih, Qy_apply, Rt_apply]
      simp only [mul_zero, zpow_zero, one_mul]
      exact congrArg b (by ext <;> simp; ring)
  have hP : ∀ (i : ℕ) (b : L1) r, (Px ζ hζ)^[i] b r = ζ ^ ((i : ℤ) * r.2) * b (r - ((i : ℤ), 0)) := by
    intro i b r
    induction i generalizing b with
    | zero =>
      simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, zpow_zero, one_mul]
      exact congrArg b (by ext <;> simp)
    | succ i ih =>
      rw [Function.iterate_succ_apply, ih, Px_apply, Rt_apply, ← mul_assoc,
        ← zpow_add₀ (z0 ζ hζ)]
      congr 1
      · congr 1; simp; ring
      · exact congrArg b (by ext <;> simp; ring)
  let c : ℕ × ℕ → ℤ × ℤ := fun s => (s.1, s.2)
  have hc : Function.Injective c := fun s t h => by
    simp only [c, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
  have h0 := torsionFree ζ hζ (S.image c) (hS.image _) (fun s => a (s.1.toNat, s.2.toNat))
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      simpa [c] using ha t ht) (b : ℤ × ℤ → ℂ) ((mem1 _).1 (lp.memℓp b)) (by
      ext r
      have h1 := congrArg (fun u : L1 => u r) hb
      rw [R_apply, Finset.sum_image (fun _ _ _ _ h => hc h)]
      refine Eq.trans ?_ h1
      change _ = (↑(∑ s ∈ S, a s • (Px ζ hζ)^[s.1] ((Qy ζ hζ)^[s.2] b)) : ∀ _ : ℤ × ℤ, ℂ) r
      rw [lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = a s * ((Px ζ hζ)^[s.1] ((Qy ζ hζ)^[s.2] b) r)
      rw [hP, hQ]
      simp only [c, Int.toNat_natCast, Prod.mk.eta]
      rw [mul_assoc]
      refine congrArg _ (congrArg _ (congrArg b ?_))
      ext <;> simp)
  exact lp.ext h0

end Twist
