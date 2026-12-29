import Heis.Statement

/-! # Approximate eigenvectors of isometries -/

open Topology Filter

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace Bd

/-- An isometry of a nonzero complex Banach space has approximate eigenvectors. -/
theorem approx_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (T : E ≃ₗᵢ[ℂ] E) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ ε > 0, ∃ u : E, ‖u‖ = 1 ∧ ‖T u - ζ • u‖ < ε := by
  let S : E →L[ℂ] E := T.toContinuousLinearEquiv
  let S' : E →L[ℂ] E := T.symm.toContinuousLinearEquiv
  have hS : S * S' = 1 := by ext; simp [S, S']
  have hS' : S' * S = 1 := by ext; simp [S, S']
  have hSn : ‖S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [S])
  have hSn' : ‖S'‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by simp [S'])
  obtain ⟨ζ, hζ⟩ := spectrum.nonempty S
  have h1 : ‖ζ‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hζ).trans hSn
  let Su : (E →L[ℂ] E)ˣ := ⟨S, S', hS, hS'⟩
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact (spectrum.zero_notMem_iff ℂ).2 Su.isUnit hζ
  have h2 : ‖ζ‖⁻¹ ≤ 1 := by
    have : ζ⁻¹ ∈ spectrum ℂ (S' : E →L[ℂ] E) := by
      exact (spectrum.inv_mem_iff (r := Units.mk0 ζ hζ0) (a := Su)).1 hζ
    rw [← norm_inv]
    exact (spectrum.norm_le_norm_of_mem this).trans hSn'
  have h3 : ‖ζ‖ = 1 := le_antisymm h1 (by
    rwa [inv_le_one₀ (norm_pos_iff.2 hζ0)] at h2)
  refine ⟨ζ, h3, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hb⟩ := hcon
  have hb' : ∀ v : E, δ * ‖v‖ ≤ ‖T v - ζ • v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have := hb ((‖v‖⁻¹ : ℂ) • v) (by rw [norm_smul]; simp [hvn])
    rw [map_smul, smul_comm, ← smul_sub, norm_smul] at this
    simp only [norm_inv, Complex.norm_real, norm_norm] at this
    rwa [← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
  -- a nearby point outside the spectrum
  let s : ℝ := δ / 4
  have hs : 0 < s := by positivity
  let z : ℂ := (1 + s : ℝ) * ζ
  have hz : ‖z - ζ‖ = s := by
    have : z - ζ = (s : ℂ) * ζ := by simp [z]; ring
    rw [this, norm_mul, h3, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hzn : z ∉ spectrum ℂ S := fun h => by
    have := (spectrum.norm_le_norm_of_mem h).trans hSn
    rw [norm_mul, h3, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith
  rw [spectrum.notMem_iff] at hzn
  obtain ⟨W, hW⟩ := hzn
  have hWv : ∀ v, (W : E →L[ℂ] E) v = z • v - T v := fun v => by
    rw [hW]; simp [S, Algebra.algebraMap_eq_smul_one]
  have hWb : ∀ v, 2 * s * ‖v‖ ≤ ‖(W : E →L[ℂ] E) v‖ := by
    intro v
    have e : T v - ζ • v = (z - ζ) • v - (W : E →L[ℂ] E) v := by rw [hWv, sub_smul]; abel
    have h4 := hb' v
    rw [e] at h4
    have h5 := h4.trans (norm_sub_le _ _)
    rw [norm_smul, hz] at h5
    have : δ = 4 * s := by simp [s]; ring
    rw [this] at h5
    linarith [mul_nonneg hs.le (norm_nonneg v)]
  have hWi : ‖(↑W⁻¹ : E →L[ℂ] E)‖ ≤ (2 * s)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h6 := hWb ((↑W⁻¹ : E →L[ℂ] E) v)
    have h7 : (W : E →L[ℂ] E) ((↑W⁻¹ : E →L[ℂ] E) v) = v := by
      rw [← ContinuousLinearMap.mul_apply, Units.mul_inv]; rfl
    rw [h7] at h6
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    linarith
  apply hζ
  change IsUnit (algebraMap ℂ (E →L[ℂ] E) ζ - S)
  have h8 : algebraMap ℂ (E →L[ℂ] E) ζ - S =
      W * (1 - (↑W⁻¹ : E →L[ℂ] E) * algebraMap ℂ (E →L[ℂ] E) (z - ζ)) := by
    rw [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hW, map_sub]; abel
  rw [h8]
  refine W.isUnit.mul (isUnit_one_sub_of_norm_lt_one ?_)
  refine (norm_mul_le _ _).trans_lt ?_
  rw [norm_algebraMap', hz]
  calc _ ≤ (2 * s)⁻¹ * s := by gcongr
    _ < 1 := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs.ne']; norm_num

end Bd
