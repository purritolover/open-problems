import CoinFlip.Main
open Finset MeasureTheory ProbabilityTheory Polynomial

namespace CF

noncomputable def gp {n : ℕ} (p : Fin n → ℝ) : ℝ[X] := ∏ i, (C (1 - p i) + C (p i) * X)

theorem gp_stable {n : ℕ} {p : Fin n → ℝ} (hp : IsP p) : IsStableGen (gp p) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold gp
    refine Finset.prod_induction _ (fun f : ℝ[X] => ∀ k, 0 ≤ f.coeff k) ?_ ?_ ?_
    · intro f g hf hg k
      rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hf _) (hg _)
    · intro k; rw [coeff_one]; split_ifs <;> norm_num
    · intro i _ k
      rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
      have := hp i
      refine add_nonneg ?_ (mul_nonneg this.1 ?_)
      · split_ifs; exacts [by linarith [this.2], le_rfl]
      · split_ifs <;> norm_num
  · rw [gp, eval_prod]; simp
  · intro z hz h
    rw [gp, map_prod, prod_eq_zero_iff] at h
    obtain ⟨i, _, h⟩ := h
    simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2; norm_num at h2
    · exact hz.ne' h1

theorem factor : ∀ (n : ℕ) (f : ℝ[X]), f.natDegree = n → f.eval 1 = 1 →
    (∀ z : ℂ, aeval z f = 0 → z.im = 0 ∧ z.re ≤ 0) → ∃ p : Fin n → ℝ, IsP p ∧ f = gp p := by
  intro n
  induction n with
  | zero =>
    intro f hd h1 _
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd] at h1 ⊢
    simp only [eval_C] at h1
    simp [gp, h1]
  | succ n ih =>
    intro f hd h1 hr
    have hf0 : f ≠ 0 := by rintro rfl; simp at h1
    have hdeg : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf0, hd]; exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f hdeg
    obtain ⟨z1, z2⟩ := hr z hz
    set r := z.re with hrdef
    have hzr : z = (r : ℂ) := Complex.ext (by simp [hrdef]) (by simp [z1])
    have hroot : f.IsRoot r := by
      rw [hzr] at hz
      have : aeval ((algebraMap ℝ ℂ) r) f = algebraMap ℝ ℂ (f.eval r) := by
        rw [aeval_algebraMap_apply]; simp
      rw [Complex.coe_algebraMap] at this
      rw [this] at hz
      exact_mod_cast hz
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 hroot
    have hr1 : 0 < 1 - r := by linarith
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf0 hg
    obtain ⟨p, hp, hgp⟩ := ih (C (1 - r) * g) (by
        rw [natDegree_C_mul hr1.ne']
        rw [hg, natDegree_mul (X_sub_C_ne_zero r) hg0, natDegree_X_sub_C] at hd; omega) (by
        rw [hg] at h1; simpa using h1) (by
        intro w hw
        refine hr w ?_
        rw [map_mul, mul_eq_zero] at hw
        rcases hw with hw | hw
        · rw [aeval_C, Complex.coe_algebraMap] at hw
          exact absurd (by exact_mod_cast hw) hr1.ne'
        · rw [hg, map_mul, hw, mul_zero])
    refine ⟨Fin.cons (1 / (1 - r)) p, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]; exact ⟨by positivity, by rw [div_le_one hr1]; linarith⟩
      · rw [Fin.cons_succ]; exact hp i
    · rw [gp, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change f = _ * gp p
      rw [← hgp, hg, ← mul_assoc]
      congr 1
      rw [add_mul, ← C_mul, mul_right_comm, ← C_mul]
      have e1 : (1 - 1 / (1 - r)) * (1 - r) = -r := by field_simp; ring
      have e2 : 1 / (1 - r) * (1 - r) = 1 := by field_simp
      rw [e1, e2]; simp; ring

theorem stable_factor {f : ℝ[X]} (h : IsStableGen f) :
    ∃ (n : ℕ) (p : Fin n → ℝ), IsP p ∧ f = gp p := by
  refine ⟨_, factor _ f rfl h.total fun z hz => ?_⟩
  have him : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · refine absurd ?_ (h.stable (starRingEnd ℂ z) (by simpa using h1))
      rw [aeval_conj, hz, map_zero]
    · exact h1
    · exact absurd hz (h.stable z h1)
  refine ⟨him, ?_⟩
  by_contra hc
  push Not at hc
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hev : f.eval z.re = 0 := by
    rw [hzr] at hz
    have : aeval ((algebraMap ℝ ℂ) z.re) f = algebraMap ℝ ℂ (f.eval z.re) := by
      rw [aeval_algebraMap_apply]; simp
    rw [Complex.coe_algebraMap] at this
    rw [this] at hz
    exact_mod_cast hz
  rw [eval_eq_sum_range] at hev
  have hall := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (h.nonneg k) (pow_pos hc k).le).1 hev
  have h1 := h.total
  rw [eval_eq_sum_range, sum_eq_zero] at h1
  · norm_num at h1
  · intro k hk
    rcases mul_eq_zero.1 (hall k hk) with h2 | h2
    · rw [h2, zero_mul]
    · exact absurd h2 (pow_pos hc k).ne'

theorem gp_coeff {n : ℕ} (p : Fin n → ℝ) (k : ℕ) :
    (gp p).coeff k = ∑ b : Fin n → Bool, if cnt b = k then wt p b else 0 := by
  have : gp p = ∑ b : Fin n → Bool, C (wt p b) * X ^ cnt b := by
    have : ∀ i, (C (1 - p i) + C (p i) * X : ℝ[X]) =
        ∑ b : Bool, if b then C (p i) * X else C (1 - p i) := by intro i; simp [add_comm]
    unfold gp
    simp_rw [this]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun ω _ => ?_
    rw [wt, cnt, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases ω i <;> simp
  rw [this, finset_sum_coeff]
  refine sum_congr rfl fun b _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : cnt b = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem coins_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {p : Fin n → ℝ} {X : Fin n → Ω → ℕ} (h : IsCoins P p X) (k : ℕ) :
    P.real {ω | ∑ i, X i ω = k} = (gp p).coeff k := by
  classical
  let v : (Fin n → Bool) → Fin n → ℕ := fun b i => if b i then 1 else 0
  let A : (Fin n → Bool) → Set Ω := fun b => ⋂ i ∈ (univ : Finset (Fin n)), X i ⁻¹' {v b i}
  have mA : ∀ b, MeasurableSet (A b) := fun b =>
    Finset.measurableSet_biInter _ fun i _ => h.measurable i (measurableSet_singleton _)
  have m1 : ∀ i, MeasurableSet {ω | X i ω = 1} := fun i => h.measurable i (measurableSet_singleton 1)
  have pA : ∀ b, P.real (A b) = wt p b := by
    intro b
    rw [Measure.real, h.indep.measure_inter_preimage_eq_mul univ fun i _ => measurableSet_singleton _,
      ENNReal.toReal_prod, wt]
    refine prod_congr rfl fun i _ => ?_
    change P.real _ = _
    cases hb : b i
    · have : X i ⁻¹' {v b i} = {ω | X i ω = 1}ᶜ := by
        ext ω
        simp only [v, hb, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_setOf_eq]
        rcases h.zero_or_one i ω with h2 | h2 <;> simp [h2]
      rw [this, probReal_compl_eq_one_sub (m1 i), h.prob]; simp
    · have : X i ⁻¹' {v b i} = {ω | X i ω = 1} := by ext ω; simp [v, hb]
      rw [this, h.prob]; simp
  have cover : {ω | ∑ i, X i ω = k} = ⋃ b ∈ univ.filter fun b : Fin n → Bool => cnt b = k, A b := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, A,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, forall_true_left, exists_prop]
    constructor
    · intro hk
      have e : ∀ i, X i ω = if decide (X i ω = 1) then 1 else 0 := by
        intro i; rcases h.zero_or_one i ω with h2 | h2 <;> simp [h2]
      refine ⟨fun i => decide (X i ω = 1), ?_, fun i => e i⟩
      rw [← hk, cnt]; exact sum_congr rfl fun i _ => (e i).symm
    · rintro ⟨b, hb, hX⟩
      rw [← hb, cnt]; exact sum_congr rfl fun i _ => hX i
  rw [cover, measureReal_biUnion_finset, gp_coeff, sum_filter]
  · refine sum_congr rfl fun b _ => ?_
    rw [pA]
  · intro b _ b' _ hbb
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hbb
    funext i
    simp only [A, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    have := (h1 i (mem_univ i)).symm.trans (h2 i (mem_univ i))
    simp only [v] at this
    cases h3 : b i <;> cases h4 : b' i <;> simp [h3, h4] at this ⊢
  · intro b _; exact mA b

end CF

open CF in
/-- `O(1)` stable multiplication by every `a` in `[0,1]`, with one constant. -/
theorem stable_multiplication : StableMultiplicationStatement := by
  obtain ⟨K, H⟩ := coin_flip
  refine ⟨K, fun a ha f hf => ?_⟩
  obtain ⟨n, p, hp, rfl⟩ := stable_factor hf
  obtain ⟨m, q, Ω, mΩ, P, hP, X, Y, hX, hY, hd⟩ := H a ha n p hp
  have hq : IsP q := fun i => by
    rw [← hY.prob i]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact ⟨gp q, gp_stable hq, Ω, mΩ, P, hP, fun ω => ∑ i, X i ω, fun ω => ∑ i, Y i ω,
    Finset.measurable_sum _ fun i _ => hX.measurable i,
    Finset.measurable_sum _ fun i _ => hY.measurable i, coins_law hX, coins_law hY, hd⟩

/-- The case `a = 2/3`, as asked. -/
theorem question3 : ∃ C : ℝ, ∀ f : ℝ[X], IsStableGen f → ∃ g : ℝ[X], IsStableGen g ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℕ), Measurable X ∧ Measurable Y ∧
      (∀ k, P.real {ω | X ω = k} = f.coeff k) ∧ (∀ k, P.real {ω | Y ω = k} = g.coeff k) ∧
      ∀ ω, |(Y ω : ℝ) - 2 / 3 * (X ω : ℝ)| ≤ C := by
  obtain ⟨K, H⟩ := stable_multiplication
  exact ⟨K, H (2 / 3) ⟨by norm_num, by norm_num⟩⟩

#print axioms coin_flip
#print axioms stable_multiplication
#print axioms question3
