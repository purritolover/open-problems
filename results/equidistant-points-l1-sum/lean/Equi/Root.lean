import Equi.Fourier
/-! Square roots of functions of negative type (replaces Schoenberg's integral formula). -/
open Finset Filter Topology
namespace Equi
variable {M : ℕ} [NeZero M]

/-- `it v n` increases to `1 - √(1 - v)` for `0 ≤ v ≤ 1`. -/
noncomputable def it (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (v + it v n ^ 2) / 2

lemma it_bounds {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (n) : 0 ≤ it v n ∧ it v n ≤ 1 := by
  induction n with
  | zero => simp [it]
  | succ n ih => simp only [it]; constructor <;> nlinarith [ih.1, ih.2]

lemma it_mono {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : Monotone (it v) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => simp only [it]; nlinarith
  | succ n ih =>
    have a := it_bounds h0 h1 n
    have : it v n ^ 2 ≤ it v (n+1) ^ 2 := pow_le_pow_left₀ a.1 ih 2
    calc it v (n+1) = (v + it v n ^ 2) / 2 := rfl
      _ ≤ (v + it v (n+1) ^ 2) / 2 := by linarith
      _ = it v (n+1+1) := rfl

lemma it_tendsto {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Tendsto (it v) atTop (𝓝 (1 - √(1 - v))) := by
  have hb : BddAbove (Set.range (it v)) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (it_bounds h0 h1 n).2⟩
  have hl := tendsto_atTop_ciSup (it_mono h0 h1) hb
  set L := ⨆ n, it v n
  have hL1 : L ≤ 1 := le_of_tendsto' hl fun n => (it_bounds h0 h1 n).2
  have h2 : Tendsto (fun n => it v (n+1)) atTop (𝓝 ((v + L ^ 2) / 2)) :=
    ((hl.pow 2).const_add v).div_const 2
  have h3 := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hl) h2
  have : √(1 - v) = 1 - L := by
    rw [show 1 - v = (1 - L) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
  rw [this, sub_sub_cancel]; exact hl

/-- If `u ≥ 0` and `u²` is of negative type, then `u^(k) < 0` wherever `(u²)^(k) < 0`. -/
lemma T_neg_of_sq {u : ZMod M → ℝ} (hu : ∀ j, 0 ≤ u j) (he : Even' u)
    (hn : ∀ k, k ≠ 0 → T (fun j => u j ^ 2) k ≤ 0) {k : ZMod M} (hk : k ≠ 0)
    (hlt : T (fun j => u j ^ 2) k < 0) : T u k < 0 := by
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ j, u j ≤ m := by
    refine ⟨1 + ∑ j, u j, by have := sum_nonneg fun j (_ : j ∈ univ) => hu j; linarith, fun j => ?_⟩
    have := single_le_sum (fun j _ => hu j) (mem_univ j); linarith
  let v : ZMod M → ℝ := fun j => 1 - (m⁻¹ ^ 2) * u j ^ 2
  have hc : 0 < m⁻¹ ^ 2 := by positivity
  have hr : ∀ j, 0 ≤ m⁻¹ * u j ∧ m⁻¹ * u j ≤ 1 := fun j =>
    ⟨mul_nonneg (by positivity) (hu j), by rw [inv_mul_le_iff₀ hm0]; simpa using hm j⟩
  have hv0 : ∀ j, 0 ≤ v j := fun j => by have := hr j; simp only [v]; nlinarith
  have hv1 : ∀ j, v j ≤ 1 := fun j => by have := hr j; simp only [v]; nlinarith
  have hve : Even' v := fun j => by simp only [v, he j]
  have hTv : ∀ l, l ≠ 0 → T v l = - (m⁻¹ ^ 2 * T (fun j => u j ^ 2) l) := by
    intro l hl; simp only [v]; rw [T_sub, T_const, T_smul]; simp [hl]
  have hTv0 : ∀ l, 0 ≤ T v l := by
    intro l; by_cases hl : l = 0
    · subst hl; rw [T_zero]; exact sum_nonneg fun j _ => hv0 j
    · rw [hTv l hl]; nlinarith [hn l hl]
  have hit : ∀ n, Even' (fun j => it (v j) n) ∧ ∀ l, 0 ≤ T (fun j => it (v j) n) l := by
    intro n
    refine ⟨fun j => by simp only [hve j], ?_⟩
    induction n with
    | zero => intro l; simp [it, T]
    | succ n ih =>
      intro l
      have e : Even' (fun j => it (v j) n) := fun j => by simp only [hve j]
      have h1 := T_mul_nonneg e ih ih l
      have : T (fun j => it (v j) (n+1)) l
          = 2⁻¹ * (T v l + T (fun j => it (v j) n * it (v j) n) l) := by
        rw [← T_add, ← T_smul]; congr 1; ext j; simp only [it]; ring
      rw [this]; have := hTv0 l; positivity
  have hstep : ∀ n, 2⁻¹ * T v k ≤ T (fun j => it (v j) (n+1)) k := by
    intro n
    have h1 := T_mul_nonneg (hit n).1 (hit n).2 (hit n).2 k
    have : T (fun j => it (v j) (n+1)) k
          = 2⁻¹ * (T v k + T (fun j => it (v j) n * it (v j) n) k) := by
        rw [← T_add, ← T_smul]; congr 1; ext j; simp only [it]; ring
    rw [this]; linarith
  have hlim : Tendsto (fun n => T (fun j => it (v j) (n+1)) k) atTop
      (𝓝 (T (fun j => 1 - m⁻¹ * u j) k)) := by
    refine ((continuous_T k).tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
    have := (tendsto_add_atTop_iff_nat 1).2 (it_tendsto (hv0 j) (hv1 j))
    have e : √(1 - v j) = m⁻¹ * u j := by
      rw [show 1 - v j = (m⁻¹ * u j) ^ 2 by simp only [v]; ring, Real.sqrt_sq (hr j).1]
    rwa [e] at this
  have h := ge_of_tendsto' hlim hstep
  rw [hTv k hk, T_sub, T_const, T_smul, ite_eq_right hk] at h
  have h5 : 0 < m⁻¹ := by positivity
  have h6 : m⁻¹ * T u k < 0 := by nlinarith
  exact neg_of_mul_neg_right h6 h5.le
end Equi
