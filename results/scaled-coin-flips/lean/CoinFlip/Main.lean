import CoinFlip.Statement
import CoinFlip.Round
import CoinFlip.Both
import CoinFlip.Couple
open Finset MeasureTheory ProbabilityTheory

namespace CF

/-- the measure on a finite space with given weights -/
noncomputable def fm {Z : Type} [Fintype Z] [MeasurableSpace Z] (π : Z → ℝ) : Measure Z :=
  ∑ z, ENNReal.ofReal (π z) • Measure.dirac z

section
variable {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] {π : Z → ℝ}

theorem fm_apply (h0 : ∀ z, 0 ≤ π z) (A : Set Z) [DecidablePred (· ∈ A)] :
    fm π A = ENNReal.ofReal (∑ z, if z ∈ A then π z else 0) := by
  rw [fm, Measure.finset_sum_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun z _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
    by_cases h : z ∈ A <;> simp [h]
  · intro z _; split_ifs; exacts [h0 z, le_rfl]

theorem fm_real (h0 : ∀ z, 0 ≤ π z) (A : Set Z) [DecidablePred (· ∈ A)] :
    (fm π).real A = ∑ z, if z ∈ A then π z else 0 := by
  rw [Measure.real, fm_apply h0, ENNReal.toReal_ofReal]
  exact sum_nonneg fun z _ => by split_ifs; exacts [h0 z, le_rfl]

theorem fm_prob (h0 : ∀ z, 0 ≤ π z) (h1 : ∑ z, π z = 1) : IsProbabilityMeasure (fm π) := by
  classical
  exact ⟨by rw [fm_apply h0]; simp [h1]⟩

theorem sum_box {n : ℕ} (p : Fin n → ℝ) (A : Fin n → Bool → Prop) [∀ i, DecidablePred (A i)] :
    ∑ ω : Fin n → Bool, (if ∀ i, A i (ω i) then wt p ω else 0) =
      ∏ i, ∑ b : Bool, if A i b then (if b then p i else 1 - p i) else 0 := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · exact prod_congr rfl fun i _ => by rw [if_pos (h i)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

/-- A map to `{0,1}^n` with the product law gives independent coins. -/
theorem coins_of_law (hZ : ∀ s : Set Z, MeasurableSet s) (h0 : ∀ z, 0 ≤ π z) (h1 : ∑ z, π z = 1)
    {n : ℕ} (p : Fin n → ℝ) (F : Z → Fin n → Bool)
    (hF : ∀ ω, ∑ z, (if F z = ω then π z else 0) = wt p ω) :
    IsCoins (fm π) p fun i z => if F z i then 1 else 0 := by
  classical
  have := fm_prob h0 h1
  have law : ∀ E : Set (Fin n → Bool), (fm π).real (F ⁻¹' E) = ∑ ω, if ω ∈ E then wt p ω else 0 := by
    intro E
    rw [fm_real h0]
    simp_rw [← hF, Set.mem_preimage]
    have : ∀ ω, (if ω ∈ E then ∑ z, (if F z = ω then π z else 0) else 0) =
        ∑ z, if F z = ω then (if F z ∈ E then π z else 0) else 0 := by
      intro ω
      split_ifs with h
      · refine sum_congr rfl fun z _ => ?_
        by_cases h2 : F z = ω
        · rw [if_pos h2, if_pos h2, if_pos (h2 ▸ h)]
        · rw [if_neg h2, if_neg h2]
      · refine (sum_eq_zero fun z _ => ?_).symm
        by_cases h2 : F z = ω
        · rw [if_pos h2, if_neg (h2 ▸ h)]
        · rw [if_neg h2]
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp
  have box : ∀ A : Fin n → Bool → Prop, (fm π).real {z | ∀ i, A i (F z i)} =
      ∏ i, ∑ b : Bool, if A i b then (if b then p i else 1 - p i) else 0 := by
    intro A
    rw [← sum_box]
    exact (law {ω | ∀ i, A i (ω i)}).trans (sum_congr rfl fun ω _ => by congr)
  have one : ∀ i, ∑ b : Bool, (if True then (if b then p i else 1 - p i) else 0) = 1 := by
    intro i; simp
  have single : ∀ (j : Fin n) (B : Bool → Prop), (fm π).real {z | B (F z j)} =
      ∑ b : Bool, if B b then (if b then p j else 1 - p j) else 0 := by
    intro j B
    have := box fun i b => i = j → B b
    rw [prod_eq_single j] at this
    · simpa using this
    · intro i _ hij; simp [hij]
    · simp
  refine ⟨fun i s _ => hZ _, ?_, fun i z => ?_, fun i => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun i _ => measure_ne_top _ _), ENNReal.toReal_prod]
    have e1 : (⋂ i ∈ S, (fun z => if F z i then 1 else 0) ⁻¹' sets i) =
        {z | ∀ i, i ∈ S → (if F z i then 1 else 0) ∈ sets i} := by ext z; simp
    have e2 := box fun i b => i ∈ S → (if b then 1 else 0) ∈ sets i
    rw [e1]
    refine e2.trans ?_
    rw [← prod_subset (subset_univ S)]
    · refine prod_congr rfl fun i hi => ?_
      have := single i fun b => (if b then 1 else 0) ∈ sets i
      refine Eq.trans ?_ this.symm
      simp [hi]
    · intro i _ hi; simp [hi]
  · by_cases h : F z i <;> simp [h]
  · have := single i fun b => (if b then 1 else 0) = 1
    simpa using this
end

/-- The coupling of outcomes. -/
theorem realise {n m : ℕ} {p : Fin n → ℝ} (hp : IsP p) {q : Fin m → ℝ} (hq : IsP q) {a C : ℝ}
    (h1 : ∀ x, U p a 0 (x + C) ≤ U q 1 0 x) (h2 : ∀ x, U q 1 0 (x + C) ≤ U p a 0 x) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℕ) (Y : Fin m → Ω → ℕ),
      IsCoins P p X ∧ IsCoins P q Y ∧
      ∀ ω, |((∑ i, Y i ω : ℕ) : ℝ) - a * ((∑ i, X i ω : ℕ) : ℝ)| ≤ C := by
  classical
  obtain ⟨π, k0, k1, k2, k3⟩ := couple (wt p) (wt_nonneg hp) (sum_wt p) (wt q) (wt_nonneg hq) (sum_wt q)
    (fun ω => a * cnt ω) (fun ω => cnt ω) C
    (fun x => by simpa [U, Ex] using h1 x) (fun x => by simpa [U, Ex] using h2 x)
  let good : (Fin n → Bool) × (Fin m → Bool) → Prop := fun z => |a * (cnt z.1 : ℝ) - cnt z.2| ≤ C
  let Z := {z // good z}
  let _ : MeasurableSpace Z := ⊤
  let ρ : Z → ℝ := fun z => π z.1.1 z.1.2
  have r0 : ∀ z, 0 ≤ ρ z := fun z => k0 _ _
  have tot : ∀ g : (Fin n → Bool) × (Fin m → Bool) → ℝ,
      (∀ z, ¬ good z → g z = 0) → ∑ z : Z, g z.1 = ∑ s, ∑ t, g (s, t) := by
    intro g hg
    rw [← Fintype.sum_prod_type]
    rw [← Finset.sum_filter_of_ne (p := good) fun z _ hz => by_contra fun h => hz (hg z h)]
    exact (Finset.sum_subtype _ (by simp) _).symm
  have bad : ∀ z : (Fin n → Bool) × (Fin m → Bool), ¬ good z → π z.1 z.2 = 0 := by
    intro z hz; by_contra h; exact hz (k3 _ _ h)
  have r1 : ∑ z, ρ z = 1 := by
    have := tot (fun z => π z.1 z.2) bad
    refine this.trans ?_
    simp_rw [k1, sum_wt]
  refine ⟨Z, ⊤, fm ρ, fm_prob r0 r1, fun i z => if z.1.1 i then 1 else 0,
    fun i z => if z.1.2 i then 1 else 0, ?_, ?_, ?_⟩
  · refine coins_of_law (fun _ => MeasurableSpace.measurableSet_top) r0 r1 p (fun z => z.1.1) fun ω => ?_
    refine (tot (fun z => if z.1 = ω then π z.1 z.2 else 0) fun z hz => by simp [bad z hz]).trans ?_
    rw [sum_eq_single ω]
    · simp [k1]
    · intro s _ hs; simp [hs]
    · simp
  · refine coins_of_law (fun _ => MeasurableSpace.measurableSet_top) r0 r1 q (fun z => z.1.2) fun ω => ?_
    refine (tot (fun z => if z.2 = ω then π z.1 z.2 else 0) fun z hz => by simp [bad z hz]).trans ?_
    rw [sum_comm, sum_eq_single ω]
    · simp [k2]
    · intro s _ hs; simp [hs]
    · simp
  · intro z
    have := z.2
    rw [abs_sub_comm]
    exact this

end CF

open CF in
/-- Question 3 of Ghosh, Liggett and Pemantle, for every ratio between 0 and 1. -/
theorem coin_flip : CoinFlipStatement := by
  obtain ⟨C, hC, H⟩ := both
  refine ⟨C, fun a ha n p hp => ?_⟩
  have hp' : IsP p := fun i => ⟨(hp i).1, (hp i).2⟩
  rcases eq_or_lt_of_le ha.1 with h | h
  · subst h
    refine ⟨0, Fin.elim0, realise hp' (fun i => i.elim0) (fun x => ?_) (fun x => ?_)⟩
    all_goals
      unfold U
      simp only [zero_mul, zero_add, cnt, Ex, one_mul]
      simp only [univ_eq_empty, sum_empty, Nat.cast_zero, add_zero, ← sum_mul, sum_wt]
      split_ifs <;> first | (exfalso; linarith) | norm_num
  · have : ∃ (m : ℕ) (q : Fin m → ℝ), Close p a 0 q 1 0 := by
      rcases eq_or_lt_of_le ha.2 with h1 | h1
      · subst h1
        exact ⟨n, p, hp', hp', one_pos, le_rfl, one_pos, le_rfl, fun u => by simp, fun u => by simp⟩
      · obtain ⟨m, q, hq, hh⟩ := round h h1 p hp'
        refine ⟨m, q, hp', hq, h, ha.2, one_pos, le_rfl, fun u => ?_, fun u => ?_⟩
        · rw [abs_sub_comm]; simpa [mu] using (hh u).1
        · rw [abs_sub_comm]; simpa [vv] using (hh u).2
    obtain ⟨m, q, hcl⟩ := this
    exact ⟨m, q, realise hp' hcl.2.1 (H hcl) (H hcl.symm)⟩

#print axioms coin_flip
