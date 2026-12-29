import Equi.Root
/-! The fixed point argument. Brouwer's theorem enters as the hypothesis `Brouwer`. -/
open Finset
namespace Equi

/-- Brouwer's fixed point theorem, as a statement. -/
def Brouwer : Prop := ∀ (ι : Type) [Fintype ι] (s : Set (ι → ℝ)), Convex ℝ s → IsCompact s →
  s.Nonempty → ∀ f : (ι → ℝ) → (ι → ℝ), ContinuousOn f s → Set.MapsTo f s s → ∃ x ∈ s, f x = x

variable {M : ℕ} [NeZero M]

/-- What the fixed point argument delivers for a split of the nonzero indices into `X` and the rest. -/
structure Split (X : Finset (ZMod M)) (p q : ZMod M → ℝ) : Prop where
  p0 : p 0 = 0
  q0 : q 0 = 0
  pn : ∀ j, 0 ≤ p j
  qn : ∀ j, 0 ≤ q j
  pe : Even' p
  qe : Even' q
  sum : ∀ j, j ≠ 0 → p j + q j = 1
  pT : ∀ k, k ≠ 0 → T (fun j => p j ^ 2) k ≤ 0
  qT : ∀ k, k ≠ 0 → T (fun j => q j ^ 2) k ≤ 0
  pY : ∀ k, k ≠ 0 → k ∉ X → T (fun j => p j ^ 2) k = 0
  qX : ∀ k ∈ X, T (fun j => q j ^ 2) k = 0

noncomputable def P (g : ZMod M → ℝ) (j : ZMod M) : ℝ := (M : ℝ)⁻¹ * (∑ k, g k - T g j)
noncomputable def Q (g : ZMod M → ℝ) (j : ZMod M) : ℝ := (if j = 0 then 0 else 1) - P g j
noncomputable def mean (g : ZMod M → ℝ) : ℝ := (∑ k, g k) / (M - 1)
noncomputable def A (g : ZMod M → ℝ) (k : ZMod M) : ℝ := T (fun j => P g j ^ 2) k

lemma Mpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)

lemma P_even (g : ZMod M → ℝ) : Even' (P g) := fun j => by simp only [P, T_even g j]
lemma P_zero (g : ZMod M → ℝ) : P g 0 = 0 := by simp [P, T_zero]
lemma P_eq (g : ZMod M → ℝ) (j) : P g j = (M : ℝ)⁻¹ * ∑ k, g k * (1 - co (k * j)) := by
  simp [P, T, mul_sub, sum_sub_distrib]
lemma P_nonneg {g : ZMod M → ℝ} (hg : ∀ k, 0 ≤ g k) (j) : 0 ≤ P g j := by
  rw [P_eq]
  exact mul_nonneg (inv_nonneg.2 Mpos.le) (sum_nonneg fun k _ => mul_nonneg (hg k)
    (by linarith [(abs_le.1 (abs_co_le (k * j))).2]))
lemma T_P {g : ZMod M → ℝ} (he : Even' g) (k) (hk : k ≠ 0) : T (P g) k = - g k := by
  have : T (P g) k = (M : ℝ)⁻¹ * T (fun j => ∑ k, g k - T g j) k := by rw [← T_smul]; rfl
  have hM := (Mpos (M := M)).ne'
  rw [this, T_sub, T_const, T_T he, ite_eq_right hk]; field_simp; ring
lemma sum_P {g : ZMod M → ℝ} (he : Even' g) (h0 : g 0 = 0) : ∑ j, P g j = ∑ k, g k := by
  have hM := (Mpos (M := M)).ne'
  have h := T_T he 0
  rw [T_zero, h0] at h
  simp only [P, ← mul_sum, sum_sub_distrib, h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp; ring
lemma sum_P_sq {g : ZMod M → ℝ} (he : Even' g) (h0 : g 0 = 0) :
    ∑ j, P g j ^ 2 = (M : ℝ)⁻¹ * ((∑ k, g k) ^ 2 + ∑ k, g k ^ 2) := by
  have hM := (Mpos (M := M)).ne'
  have h := T_T he 0
  rw [T_zero, h0] at h
  have h2 := parseval he
  have : ∀ j, P g j ^ 2 = (M : ℝ)⁻¹ ^ 2 * ((∑ k, g k) ^ 2 - 2 * (∑ k, g k) * T g j + T g j ^ 2) := by
    intro j; simp only [P]; ring
  simp only [this, ← mul_sum, sum_add_distrib, sum_sub_distrib, h, h2, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  field_simp; ring

/-- The key bound. -/
lemma bound {g : ZMod M → ℝ} (he : Even' g) (h0 : g 0 = 0) (hg : ∀ k, 0 ≤ g k)
    (hg1 : ∀ k, g k ≤ 1) (hM : 1 < M) (hc0 : 0 < mean g) (hc1 : mean g < 1) {k : ZMod M}
    (hk : k ≠ 0) : |A g k - mean g ^ 2 + 2 * mean g * g k| < mean g * (1 - mean g) := by
  set c := mean g with hc
  have hM1 : (0 : ℝ) < M - 1 := by have : (1 : ℝ) < M := by exact_mod_cast hM
                                   linarith
  have hM0 := (Mpos (M := M))
  have hG : ∑ k, g k = c * (M - 1) := by rw [hc, mean]; field_simp
  let e : ZMod M → ℝ := fun j => (P g j ^ 2 - 2 * c * P g j + c ^ 2) - if j = 0 then c ^ 2 else 0
  have hen : ∀ j, 0 ≤ e j := by
    intro j; simp only [e]; split_ifs with hj
    · subst hj; rw [P_zero]; simp
    · nlinarith [sq_nonneg (P g j - c)]
  have hT : T e k = A g k - c ^ 2 + 2 * c * g k := by
    simp only [e]; rw [T_sub, T_add, T_sub, T_smul, T_const, T_delta, T_P he k hk, ite_eq_right hk, A]
    ring
  have hs : ∑ j, e j = (M : ℝ)⁻¹ * (∑ k, g k ^ 2 - (M - 1) * c ^ 2) := by
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_P he h0, sum_P_sq he h0, hG,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
    field_simp; ring
  have hsq : ∑ k, g k ^ 2 ≤ c * (M - 1) := by
    rw [← hG]; exact sum_le_sum fun k _ => by nlinarith [hg k, hg1 k]
  have hle := abs_T_le hen k
  rw [hT, hs] at hle
  refine hle.trans_lt ?_
  rw [inv_mul_lt_iff₀ hM0]
  nlinarith [mul_pos hc0 (sub_pos.2 hc1)]

/-- The transform of `q²`. -/
lemma T_Q_sq {g : ZMod M → ℝ} (he : Even' g) {k : ZMod M} (hk : k ≠ 0) :
    T (fun j => Q g j ^ 2) k = A g k + 2 * g k - 1 := by
  have : (fun j => Q g j ^ 2) = fun j => ((1 - 2 * P g j) + P g j ^ 2) - if j = 0 then 1 else 0 := by
    ext j; simp only [Q]; split_ifs with hj
    · subst hj; rw [P_zero]; norm_num
    · ring
  rw [this, T_sub, T_add, T_sub, T_smul, T_const, T_delta, T_P he k hk, ite_eq_right hk, A]; ring

lemma P_add {g : ZMod M → ℝ} (h0 : g 0 = 0) (j : ZMod M) (hj : j ≠ 0) :
    P g j + P (fun k => if k = 0 then 0 else 1 - g k) j = 1 := by
  have h1 : ∀ k, g k * (1 - co (k * j)) + (if k = 0 then 0 else 1 - g k) * (1 - co (k * j))
      = 1 - co (k * j) := by
    intro k; split_ifs with hk
    · subst hk; simp
    · ring
  rw [P_eq, P_eq, ← mul_add, ← sum_add_distrib]
  simp only [h1, sum_sub_distrib, sum_co, hj, ite_false, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul]
  have := (Mpos (M := M)).ne'
  field_simp; ring

noncomputable def step (X : Finset (ZMod M)) (g : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  if k = 0 then 0 else if k ∈ X then min 1 ((1 - A g k - 2 * mean g * g k) / (2 * (1 - mean g)))
  else max 0 ((A g k + 2 * mean g * g k) / (2 * mean g))

def Dom (X : Finset (ZMod M)) : Set (ZMod M → ℝ) :=
  {g | g 0 = 0 ∧ Even' g ∧ ∀ k, k ≠ 0 → (k ∈ X → 1/2 ≤ g k ∧ g k ≤ 1) ∧ (k ∉ X → 0 ≤ g k ∧ g k ≤ 1/2)}

lemma Dom_range {X : Finset (ZMod M)} {g} (hg : g ∈ Dom X) (k) : 0 ≤ g k ∧ g k ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; rw [hg.1]; norm_num
  by_cases hX : k ∈ X
  · have := (hg.2.2 k hk).1 hX; constructor <;> linarith
  · have := (hg.2.2 k hk).2 hX; constructor <;> linarith

lemma Dom_convex (X : Finset (ZMod M)) : Convex ℝ (Dom X) := by
  intro g hg h hh a b ha hb hab
  refine ⟨by simp [hg.1, hh.1], fun j => by simp [hg.2.1 j, hh.2.1 j], fun k hk => ⟨fun hX => ?_, fun hX => ?_⟩⟩
  · have h1 := (hg.2.2 k hk).1 hX; have h2 := (hh.2.2 k hk).1 hX
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · have h1 := (hg.2.2 k hk).2 hX; have h2 := (hh.2.2 k hk).2 hX
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith

lemma Dom_compact (X : Finset (ZMod M)) : IsCompact (Dom X) := by
  have hc : IsClosed (Dom X) := by
    have : Dom X = {g | g 0 = 0} ∩ (⋂ j, {g | g (-j) = g j}) ∩ ⋂ k, {g | k ≠ 0 →
        (k ∈ X → 1/2 ≤ g k ∧ g k ≤ 1) ∧ (k ∉ X → 0 ≤ g k ∧ g k ≤ 1/2)} := by
      ext g; simp only [Dom, Even', Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    rw [this]
    refine ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop))).inter
      (isClosed_iInter fun k => ?_)
    by_cases hk : k = 0
    · simp only [hk, ne_eq, not_true_eq_false, false_imp_iff]; exact isClosed_univ
    by_cases hX : k ∈ X
    · simp only [hk, hX, ne_eq, not_false_eq_true, forall_const, not_true_eq_false, false_imp_iff, and_true]
      exact (isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_le (continuous_apply k) continuous_const)
    · simp only [hk, hX, ne_eq, not_false_eq_true, forall_const, false_imp_iff, true_and]
      exact (isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_le (continuous_apply k) continuous_const)
  refine (isCompact_univ_pi fun _ : ZMod M => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro g hg k _
  exact Dom_range hg k

lemma Dom_mean {X : Finset (ZMod M)} (hM : 1 < M) (hX : ∃ k ∈ X, k ≠ 0) (hY : ∃ k, k ≠ 0 ∧ k ∉ X)
    {g} (hg : g ∈ Dom X) : 0 < mean g ∧ mean g < 1 := by
  have hM1 : (0 : ℝ) < M - 1 := by have : (1 : ℝ) < M := by exact_mod_cast hM
                                   linarith
  obtain ⟨x, hx, hx0⟩ := hX
  obtain ⟨y, hy0, hy⟩ := hY
  constructor
  · refine div_pos ?_ hM1
    have := single_le_sum (fun j _ => (Dom_range hg j).1) (mem_univ x)
    have := ((hg.2.2 x hx0).1 hx).1
    linarith
  · rw [mean, div_lt_one hM1]
    have h1 : ∑ k : ZMod M, (if k = 0 then (0:ℝ) else 1) = M - 1 := by
      have : ∀ k : ZMod M, (if k = 0 then (0:ℝ) else 1) = 1 - if k = 0 then 1 else 0 := by
        intro k; split_ifs <;> simp
      simp [this, sum_sub_distrib, ZMod.card]
    rw [← h1]
    refine sum_lt_sum (fun k _ => ?_) ⟨y, mem_univ y, ?_⟩
    · split_ifs with hk
      · rw [hk, hg.1]
      · exact (Dom_range hg k).2
    · have := ((hg.2.2 y hy0).2 hy).2
      simp only [hy0, ite_false]; linarith

theorem exists_split (br : Brouwer) (X : Finset (ZMod M)) (hM : 1 < M) (h0X : 0 ∉ X)
    (hs : ∀ k, k ∈ X → -k ∈ X) (hX : X.Nonempty) (hY : ∃ k, k ≠ 0 ∧ k ∉ X) :
    ∃ p q, Split X p q := by
  have hs' : ∀ k, -k ∈ X ↔ k ∈ X := fun k => ⟨fun h => by simpa using hs _ h, hs k⟩
  have hX' : ∃ k ∈ X, k ≠ 0 := by
    obtain ⟨x, hx⟩ := hX; exact ⟨x, hx, fun h => h0X (h ▸ hx)⟩
  have hmaps : Set.MapsTo (step X) (Dom X) (Dom X) := by
    intro g hg
    obtain ⟨hc0, hc1⟩ := Dom_mean hM hX' hY hg
    refine ⟨by simp [step], fun j => ?_, fun k hk => ?_⟩
    · have : A g (-j) = A g j := T_even _ j
      simp only [step, neg_eq_zero, hs', this, hg.2.1 j]
    · have hb := abs_lt.1 (bound hg.2.1 hg.1 (fun k => (Dom_range hg k).1)
        (fun k => (Dom_range hg k).2) hM hc0 hc1 hk)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [step, hk, h, ite_false, ite_true]
        refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
        rw [le_div_iff₀ (by linarith)]; nlinarith
      · simp only [step, hk, h, ite_false]
        refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
        rw [div_le_iff₀ (by linarith)]; nlinarith
  have hcm : Continuous (mean : (ZMod M → ℝ) → ℝ) := by unfold mean; fun_prop
  have hcA : ∀ k, Continuous fun g : ZMod M → ℝ => A g k := by
    intro k; unfold A P T; fun_prop
  have hcont : ContinuousOn (step X) (Dom X) := by
    refine continuousOn_pi.2 fun k => ?_
    by_cases hk : k = 0
    · simp only [step, hk, ite_true]; exact continuousOn_const
    have := hcA k
    by_cases h : k ∈ X
    · simp only [step, hk, h, ite_false, ite_true]
      refine ContinuousOn.inf continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) fun g hg => ?_)
      have := (Dom_mean hM hX' hY hg).2; exact (by linarith : 0 < 2 * (1 - mean g)).ne'
    · simp only [step, hk, h, ite_false]
      refine ContinuousOn.sup continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop) fun g hg => ?_)
      have := (Dom_mean hM hX' hY hg).1; exact (by linarith : 0 < 2 * mean g).ne'
  have hne : (Dom X).Nonempty := by
    refine ⟨fun k => if k = 0 then 0 else 1/2, by simp, fun j => by simp, fun k hk => ?_⟩
    simp only [hk, ite_false]; norm_num
  obtain ⟨g, hg, hfix⟩ := br (ZMod M) (Dom X) (Dom_convex X) (Dom_compact X) hne _ hcont hmaps
  obtain ⟨hc0, hc1⟩ := Dom_mean hM hX' hY hg
  have he := hg.2.1
  have hr := Dom_range hg
  have hPn := P_nonneg fun k => (hr k).1
  have hQ : ∀ j, j ≠ 0 → Q g j = P (fun k => if k = 0 then 0 else 1 - g k) j := by
    intro j hj; have := P_add hg.1 j hj; simp only [Q, hj, ite_false]; linarith
  have hQ0 : Q g 0 = 0 := by simp [Q, P_zero]
  have hQn : ∀ j, 0 ≤ Q g j := by
    intro j; by_cases hj : j = 0
    · rw [hj, hQ0]
    · rw [hQ j hj]; exact P_nonneg (fun k => by split_ifs; exacts [le_rfl, by linarith [(hr k).2]]) j
  have hQe : Even' (Q g) := fun j => by simp only [Q, neg_eq_zero, P_even g j]
  have hTQ : ∀ k, k ≠ 0 → T (Q g) k = g k - 1 := by
    intro k hk
    have : Q g = fun j => (1 - (if j = 0 then 1 else 0)) - P g j := by
      ext j; simp only [Q]; split_ifs <;> ring
    rw [this, T_sub, T_sub, T_const, T_delta, T_P he k hk, ite_eq_right hk]; ring
  have cases : ∀ k, k ≠ 0 → (A g k ≤ 0 ∧ A g k + 2 * g k - 1 ≤ 0) ∧
      (k ∉ X → A g k = 0 ∨ g k = 0) ∧ (k ∈ X → A g k + 2 * g k - 1 = 0 ∨ g k = 1) := by
    intro k hk
    have hf := congrFun hfix k
    by_cases h : k ∈ X
    · simp only [step, hk, h, ite_false, ite_true] at hf
      have hd := ((hg.2.2 k hk).1 h).1
      have h2 : 0 < 2 * (1 - mean g) := by linarith
      rcases min_choice 1 ((1 - A g k - 2 * mean g * g k) / (2 * (1 - mean g))) with h1 | h1
      · have h3 := min_eq_left_iff.1 h1
        rw [h1] at hf
        rw [le_div_iff₀ h2, ← hf] at h3
        refine ⟨⟨?_, ?_⟩, fun h' => absurd h h', fun _ => Or.inr hf.symm⟩ <;> linarith
      · rw [h1, div_eq_iff h2.ne'] at hf
        have : A g k + 2 * g k - 1 = 0 := by linarith
        exact ⟨⟨by linarith, this.le⟩, fun h' => absurd h h', fun _ => Or.inl this⟩
    · simp only [step, hk, h, ite_false] at hf
      have hd := ((hg.2.2 k hk).2 h).2
      have h2 : 0 < 2 * mean g := by linarith
      rcases max_choice 0 ((A g k + 2 * mean g * g k) / (2 * mean g)) with h1 | h1
      · have h3 := max_eq_left_iff.1 h1
        rw [h1] at hf
        rw [div_le_iff₀ h2, ← hf] at h3
        refine ⟨⟨?_, ?_⟩, fun _ => Or.inr hf.symm, fun h' => absurd h' h⟩ <;> try rw [← hf]
        all_goals linarith
      · rw [h1, div_eq_iff h2.ne'] at hf
        have : A g k = 0 := by linarith
        exact ⟨⟨this.le, by linarith⟩, fun _ => Or.inl this, fun h' => absurd h' h⟩
  have hpT : ∀ k, k ≠ 0 → T (fun j => P g j ^ 2) k ≤ 0 := fun k hk => (cases k hk).1.1
  have hqT : ∀ k, k ≠ 0 → T (fun j => Q g j ^ 2) k ≤ 0 := fun k hk => by
    rw [T_Q_sq he hk]; exact (cases k hk).1.2
  refine ⟨P g, Q g, P_zero g, hQ0, hPn, hQn, P_even g, hQe,
    fun j hj => by simp [Q, hj], hpT, hqT, fun k hk h => ?_, fun k h => ?_⟩
  · rcases (cases k hk).2.1 h with h1 | h1
    · exact h1
    · by_contra hn
      have := T_neg_of_sq hPn (P_even g) hpT hk (lt_of_le_of_ne (hpT k hk) hn)
      rw [T_P he k hk, h1] at this; simp at this
  · have hk : k ≠ 0 := fun h' => h0X (h' ▸ h)
    rcases (cases k hk).2.2 h with h1 | h1
    · rw [T_Q_sq he hk]; exact h1
    · by_contra hn
      have := T_neg_of_sq hQn hQe hqT hk (lt_of_le_of_ne (hqT k hk) hn)
      rw [hTQ k hk, h1] at this; simp at this

/-- The case `X = ∅`: all distances in the second factor. -/
lemma split_empty : Split (∅ : Finset (ZMod M)) (fun _ => 0) (fun j => if j = 0 then 0 else 1) := by
  have h : ∀ k : ZMod M, k ≠ 0 → T (fun j => (if j = 0 then (0:ℝ) else 1) ^ 2) k = -1 := by
    intro k hk
    have : (fun j : ZMod M => (if j = 0 then (0:ℝ) else 1) ^ 2) = fun j => 1 - if j = 0 then 1 else 0 := by
      ext j; split_ifs <;> simp
    rw [this, T_sub, T_const, T_delta, ite_eq_right hk]; ring
  refine ⟨rfl, by simp, fun _ => le_rfl, fun j => by positivity, fun _ => rfl, fun j => by simp,
    fun j hj => by simp [hj], fun k _ => by simp [T], fun k hk => by rw [h k hk]; norm_num,
    fun k _ _ => by simp [T], fun k hk => by simp at hk⟩
end Equi
