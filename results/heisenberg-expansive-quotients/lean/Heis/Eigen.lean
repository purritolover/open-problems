import Heis.Bounded
import Heis.Approx

/-! # Bounded functionals that are eigenvectors of a central element -/

open Topology Filter

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace Bd

variable {G : Type*} [Group G]

section eigen
variable {V : Type*} [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] [Module ℂ V]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) V]

/-- a nonzero functional with bounded orbits can be made an eigenvector of `c` -/
theorem eigen [Module.Finite (MonoidAlgebra ℂ G) V] (c : G)
    (hc : ∀ (g : G) (v : V), act c (act g v) = act g (act c v)) (h : HasBd G V) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ φ : V →ₗ[ℂ] ℂ, φ ≠ 0 ∧ Bounded (G := G) φ ∧
      ∀ v, φ (act c v) = ζ * φ v := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := MonoidAlgebra ℂ G) (M := V)
  have ind := fun (P : V → Prop) h0 h1 h2 h3 h4 =>
    span_ind (G := G) (V := V) (s := Set.range s) P h0 h1 h2 h3 h4 hs
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  let I := G × Fin n
  let actL : G → V →ₗ[ℂ] V := fun g =>
    { toFun := act g, map_add' := act_add g, map_smul' := fun c v => act_smul g c v }
  let Sol : Submodule ℂ (BoundedContinuousFunction I ℂ) :=
    { carrier := {u | ∃ φ : V →ₗ[ℂ] ℂ, ∀ p : I, u p = φ (act p.1 (s p.2))}
      zero_mem' := ⟨0, fun _ => rfl⟩
      add_mem' := by
        rintro u v ⟨φ, h1⟩ ⟨ψ, h2⟩
        exact ⟨φ + ψ, fun p => by simp [h1, h2]⟩
      smul_mem' := by
        rintro z u ⟨φ, h1⟩
        exact ⟨z • φ, fun p => by simp [h1]⟩ }
  -- control by the generators
  have ctrl : ∀ v : V, ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : V →ₗ[ℂ] ℂ) (B : ℝ), 0 ≤ B →
      (∀ (g : G) i, ‖φ (act g (s i))‖ ≤ B) → ∀ g : G, ‖φ (act g v)‖ ≤ C * B := by
    refine ind _ ?_ ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun φ B _ _ g => by simp [act_zero]⟩
    · rintro x y ⟨C, hC, h1⟩ ⟨D, hD, h2⟩
      refine ⟨C + D, by positivity, fun φ B hB h g => ?_⟩
      rw [act_add, map_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h1 φ B hB h g) (h2 φ B hB h g))
    · rintro z x ⟨C, hC, h1⟩
      refine ⟨‖z‖ * C, by positivity, fun φ B hB h g => ?_⟩
      rw [act_smul, map_smul, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 φ B hB h g) (norm_nonneg _)
    · rintro g' x ⟨C, hC, h1⟩
      exact ⟨C, hC, fun φ B hB h g => by rw [← act_mul]; exact h1 φ B hB h _⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨1, zero_le_one, fun φ B hB h g => by rw [one_mul]; exact h g i⟩
  have hclosed : IsClosed (Sol : Set (BoundedContinuousFunction I ℂ)) := by
    refine isSeqClosed_iff_isClosed.1 ?_
    intro u u0 hu hlim
    choose φ hφ using hu
    have hpt : ∀ p, Tendsto (fun k => u k p) atTop (𝓝 (u0 p)) := fun p =>
      ((BoundedContinuousFunction.evalCLM ℂ p).continuous.tendsto u0).comp hlim
    have hconv : ∀ v : V, ∀ g : G, ∃ l, Tendsto (fun k => φ k (act g v)) atTop (𝓝 l) := by
      refine ind _ ?_ ?_ ?_ ?_ ?_
      · exact fun g => ⟨0, by simp [act_zero]⟩
      · intro x y h1 h2 g
        obtain ⟨l, hl⟩ := h1 g
        obtain ⟨m, hm⟩ := h2 g
        exact ⟨l + m, by simpa [act_add] using hl.add hm⟩
      · intro z x h1 g
        obtain ⟨l, hl⟩ := h1 g
        exact ⟨z * l, by simpa [act_smul] using hl.const_mul z⟩
      · intro g' x h1 g
        simpa [← act_mul] using h1 (g * g')
      · rintro _ ⟨i, rfl⟩ g
        exact ⟨u0 (g, i), by simpa only [hφ] using hpt (g, i)⟩
    choose L hL using fun v => hconv v 1
    simp only [act_one] at hL
    refine ⟨linearMapOfTendsto L φ (tendsto_pi_nhds.2 hL), fun p => ?_⟩
    exact tendsto_nhds_unique (by simpa only [hφ] using hpt p) (hL (act p.1 (s p.2)))
  haveI : CompleteSpace Sol := hclosed.completeSpace_coe
  let sh : G → BoundedContinuousFunction I ℂ → BoundedContinuousFunction I ℂ := fun g u =>
    u.compContinuous ⟨fun p => (g * p.1, p.2), continuous_of_discreteTopology⟩
  have hshm : ∀ g, ∀ u ∈ Sol, sh g u ∈ Sol := by
    rintro g u ⟨φ, hφ⟩
    refine ⟨φ ∘ₗ actL g, fun p => ?_⟩
    change u (g * p.1, p.2) = φ (act g (act p.1 (s p.2)))
    rw [hφ, act_mul]
  have hshn : ∀ g u, ‖sh g u‖ ≤ ‖u‖ := fun g u =>
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun p => u.norm_coe_le_norm _
  have hshi : ∀ g u, sh g⁻¹ (sh g u) = u := fun g u => by
    ext p; simp [sh, BoundedContinuousFunction.compContinuous_apply]
  have hshi' : ∀ g u, sh g (sh g⁻¹ u) = u := fun g u => by
    ext p; simp [sh, BoundedContinuousFunction.compContinuous_apply]
  let T : Sol ≃ₗᵢ[ℂ] Sol :=
    { toFun := fun u => ⟨sh c u, hshm c u u.2⟩
      invFun := fun u => ⟨sh c⁻¹ u, hshm _ u u.2⟩
      map_add' := fun u v => rfl
      map_smul' := fun z u => rfl
      left_inv := fun u => Subtype.ext (hshi _ _)
      right_inv := fun u => Subtype.ext (hshi' _ _)
      norm_map' := fun u => le_antisymm (hshn c u) (by
        change ‖(u : BoundedContinuousFunction I ℂ)‖ ≤ ‖sh c u‖
        conv_lhs => rw [← hshi c u]
        exact hshn _ _) }
  haveI : Nontrivial Sol := by
    obtain ⟨φ, hφ0, hφb⟩ := h
    choose C hC using hφb
    let u : BoundedContinuousFunction I ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => φ (act p.1 (s p.2))) continuous_of_discreteTopology (∑ i, |C (s i)|) (fun p =>
        (hC (s p.2) p.1).trans ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |C (s i)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ p.2))))
    refine ⟨⟨⟨u, φ, fun _ => rfl⟩, 0, fun h0 => hφ0 ?_⟩⟩
    have h1 : ∀ p : I, φ (act p.1 (s p.2)) = 0 := fun p =>
      congrArg (fun w : Sol => (w : BoundedContinuousFunction I ℂ) p) h0
    ext v
    obtain ⟨D, -, hD⟩ := ctrl v
    have := hD φ 0 le_rfl (fun g i => by rw [h1 (g, i), norm_zero]) 1
    simpa [act_one] using this
  obtain ⟨ζ, hζ, happ⟩ := approx_eigen T
  refine ⟨ζ, hζ, ?_⟩
  choose u hu1 hu2 using fun k : ℕ => happ (1 / ((k : ℝ) + 1)) (by positivity)
  choose φ hφ using fun k => (u k).2
  have hpk : ∀ k, ∃ p : I, 1 / 2 ≤ ‖φ k (act p.1 (s p.2))‖ := by
    intro k
    by_contra hcon
    push Not at hcon
    have : ‖(u k : BoundedContinuousFunction I ℂ)‖ ≤ 1 / 2 :=
      (BoundedContinuousFunction.norm_le (by norm_num)).2 fun p => by
        rw [hφ]; exact (hcon p).le
    have h2 : ‖(u k : BoundedContinuousFunction I ℂ)‖ = 1 := hu1 k
    linarith
  choose p hp using hpk
  choose C hC0 hC using ctrl
  have hφ1 : ∀ k (g : G) i, ‖φ k (act g (s i))‖ ≤ 1 := fun k g i => by
    rw [← hφ k (g, i), ← (hu1 k : ‖(u k : BoundedContinuousFunction I ℂ)‖ = 1)]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  let ψ : ℕ → V →ₗ[ℂ] ℂ := fun k => φ k ∘ₗ actL (p k).1
  have hψ : ∀ k v, ψ k v = φ k (act (p k).1 v) := fun _ _ => rfl
  have hψb : ∀ k v (g : G), ‖ψ k (act g v)‖ ≤ C v := fun k v g => by
    rw [hψ, ← act_mul]; simpa using hC v (φ k) 1 zero_le_one (hφ1 k) _
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hconv : ∀ v, ∃ l, Tendsto (fun k => ψ k v) F (𝓝 l) := by
    intro v
    obtain ⟨l, -, hl⟩ := (isCompact_closedBall (0 : ℂ) (C v)).ultrafilter_le_nhds
      (F.map fun k => ψ k v) (by
        rw [le_principal_iff]
        refine Filter.mem_map.2 (Filter.univ_mem' fun k => ?_)
        have := hψb k v 1
        rw [act_one] at this
        simpa using this)
    exact ⟨l, hl⟩
  choose L hL using hconv
  refine ⟨linearMapOfTendsto L ψ (tendsto_pi_nhds.2 hL), ?_, ?_, ?_⟩
  · intro h0
    have hL0 : ∀ v, L v = 0 := fun v => LinearMap.congr_fun h0 v
    have h1 : ∀ᶠ k in (F : Filter ℕ), ∀ i, ‖ψ k (s i)‖ < 1 / 2 := by
      rw [eventually_all]
      intro i
      have := (hL (s i)).norm
      rw [hL0, norm_zero] at this
      exact this.eventually_lt_const (by norm_num)
    obtain ⟨k, hk⟩ := h1.exists
    exact absurd (hp k) (not_le.2 (hk (p k).2))
  · intro v
    exact ⟨C v, fun g => le_of_tendsto (hL (act g v)).norm
      (Eventually.of_forall fun k => hψb k v g)⟩
  · intro v
    change L (act c v) = ζ * L v
    have h1 : Tendsto (fun k => ψ k (act c v) - ζ * ψ k v) F (𝓝 (L (act c v) - ζ * L v)) :=
      (hL _).sub ((hL v).const_mul ζ)
    have h2 : Tendsto (fun k => ψ k (act c v) - ζ * ψ k v) F (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k : ℕ => C v * (1 / ((k : ℝ) + 1))) (fun k => ?_) ?_
      · have h3 := hC v (φ k ∘ₗ actL c - ζ • φ k) (1 / ((k : ℝ) + 1)) (by positivity)
          (fun g i => by
            have h4 : ‖(T (u k) - ζ • u k : Sol)‖ ≤ 1 / ((k : ℝ) + 1) := (hu2 k).le
            have h5 := ((T (u k) - ζ • u k : Sol) :
              BoundedContinuousFunction I ℂ).norm_coe_le_norm (g, i)
            refine le_trans (le_of_eq ?_) (h5.trans h4)
            change ‖φ k (act c (act g (s i))) - ζ * φ k (act g (s i))‖ =
              ‖(u k : BoundedContinuousFunction I ℂ) (c * g, i) -
                ζ * (u k : BoundedContinuousFunction I ℂ) (g, i)‖
            rw [hφ, hφ, act_mul]) (p k).1
        refine le_trans (le_of_eq ?_) h3
        change ‖φ k (act (p k).1 (act c v)) - ζ * φ k (act (p k).1 v)‖ =
          ‖φ k (act c (act (p k).1 v)) - ζ * φ k (act (p k).1 v)‖
        rw [hc]
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C v)
        rw [mul_zero] at this
        exact this.mono_left hF
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

end eigen
end Bd
