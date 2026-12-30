import FairT.Grid

/-! The rule for five or more players. -/

open scoped BigOperators

namespace FairT
namespace Many
variable {n : ℕ}

/-- `a` and `b` tied, and both beat everybody outside `{a, b, c}`. -/
def Pair (B : Table n) (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B a b = false ∧ B b a = false ∧
    ∀ k, k ≠ a → k ≠ b → k ≠ c → B a k = true ∧ B b k = true

/-- `c` beats everybody outside `{a, b, c}`. -/
def Full (B : Table n) (a b c : Fin n) : Prop :=
  ∀ k, k ≠ a → k ≠ b → k ≠ c → B c k = true

/-- `j` beat everybody else, except that `j` may have tied with one player. -/
def Top (B : Table n) (j : Fin n) : Prop :=
  ∃ l, l ≠ j ∧ B l j = false ∧ ∀ k, k ≠ j → k ≠ l → B j k = true

open Classical in
/-- The share of `a` when `Pair B a b c`. -/
noncomputable def part (B : Table n) (a b c : Fin n) : ℝ :=
  if B b c = true then 0
  else if B a c = true then 2 / 3
  else if B c a = true then
    (if B c b = true then (if Top B c then 0 else 1 / n)
      else if Full B a b c then 1 / 3 else 1 / n)
  else if B c b = true then (if Full B a b c then 0 else 2 / 3 - 1 / n)
  else 1 / 3

open Classical in
/-- The share of `c` when `Pair B a b c`. -/
noncomputable def third (B : Table n) (a b c : Fin n) : ℝ :=
  if B a c = true ∧ B b c = true then 1 / ((n : ℝ) - 2)
  else if B c a = true ∧ B c b = true then (if Top B c then 1 else 1 - 2 / n)
  else if Full B a b c ∧ ((B c a = true ∧ B b c = false) ∨ (B c b = true ∧ B a c = false)) then
    2 / 3
  else 1 / 3

/-- The win probabilities when `Pair B a b c`. -/
noncomputable def V (B : Table n) (a b c k : Fin n) : ℝ :=
  if k = a then part B a b c
  else if k = b then part B b a c
  else if k = c then third B a b c
  else if B a c = true ∧ B b c = true then 1 / ((n : ℝ) - 2) else 0

open Classical in
/-- The rule. -/
noncomputable def f (B : Table n) (k : Fin n) : ℝ :=
  if h : ∃ p : Fin n × Fin n × Fin n, Pair B p.1 p.2.1 p.2.2 then
    V B h.choose.1 h.choose.2.1 h.choose.2.2 k
  else if ∃ j, Top B j then (if Top B k then 1 else 0)
  else 1 / n

lemma Pair.swap {B : Table n} {a b c} (h : Pair B a b c) : Pair B b a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1.symm, h3, h2, h5, h4, fun k ka kb kc => (h6 k kb ka kc).symm⟩

lemma Full.swap {B : Table n} {a b c} : Full B a b c ↔ Full B b a c :=
  ⟨fun h k h1 h2 h3 => h k h2 h1 h3, fun h k h1 h2 h3 => h k h2 h1 h3⟩

lemma V_swap {B : Table n} {a b c} (h : Pair B a b c) (k) : V B a b c k = V B b a c k := by
  have h1 := h.1
  have e : third B a b c = third B b a c := by
    have hF := Full.swap (B := B) (a := a) (b := b) (c := c)
    unfold third
    by_cases u : Full B a b c
    · have u' := hF.1 u
      cases B a c <;> cases B b c <;> cases B c a <;> cases B c b <;> simp [u, u']
    · have u' : ¬Full B b a c := fun h => u (hF.2 h)
      cases B a c <;> cases B b c <;> cases B c a <;> cases B c b <;> simp [u, u']
  simp only [V, e, and_comm (a := B a c = true)]
  split_ifs <;> simp_all

lemma V_rot {B : Table n} (hB : Asym B) {a b c} (h : Pair B a b c) (h' : Pair B a c b) (k) :
    V B a b c k = V B a c b k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  have F1 : Full B a b c := fun k ka kb kc => (g6 k ka kc kb).2
  have F2 : Full B a c b := fun k ka kc kb => (h6 k ka kb kc).2
  have F3 : Full B b a c := fun k ka kb kc => (g6 k kb kc ka.symm.symm |> fun h => h).2
  have F4 : Full B c a b := fun k ka kb kc => (h6 k kb kc ka).2
  have := hB b c
  simp only [V, part, third, F1, F2, F3, F4, g4, g5, h4, h5]
  cases hbc : B b c <;> cases hcb : B c b <;> simp_all <;> split_ifs <;> simp_all

lemma V_unique {B : Table n} (hB : Asym B) {a b c a' b' c'} (h : Pair B a b c)
    (h' : Pair B a' b' c') (k) : V B a b c k = V B a' b' c' k := by
  have key : ∀ {a b c a' b' c' : Fin n}, Pair B a b c → Pair B a' b' c' →
      a' = a ∨ a' = b ∨ a' = c := by
    rintro a b c a' b' c' ⟨h1, h2, h3, h4, h5, h6⟩ ⟨g1, g2, g3, g4, g5, g6⟩
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    obtain ⟨r1, r2⟩ := h6 a' c1 c2 c3
    have s1 := hB _ _ r1
    have s2 := hB _ _ r2
    have t1 := g6 a (Ne.symm c1)
    have t2 := g6 b (Ne.symm c2)
    by_cases u : a = b'
    · subst u; simp_all
    · by_cases u' : b = b'
      · subst u'; simp_all
      · by_cases v : a = c'
        · subst v; have := t2 u' (Ne.symm h1); simp_all
        · have := t1 u v; simp_all
  have ka := key h h'
  have kb := key h h'.swap
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id h'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id h
  rcases ka with rfl | rfl | rfl <;> rcases kb with rfl | rfl | rfl <;>
    first
    | exact absurd rfl g1
    | skip
  -- `{a', b'} = {a, b}`
  · by_cases hc : c' = c
    · subst hc; rfl
    · have q := g6 c h2.symm h3.symm (Ne.symm hc)
      have q' := h6 c' g2.symm g3.symm hc
      by_cases k1 : k = a' <;> by_cases k2 : k = b' <;> by_cases k3 : k = c <;>
        by_cases k4 : k = c' <;>
        simp_all [V, part, third]
  · obtain rfl : c' = b := by
      by_contra hc
      have := g6 b h1.symm h3 (Ne.symm hc); simp_all
    exact V_rot hB h h' k
  · by_cases hc : c' = c
    · subst hc; exact V_swap h k
    · have q := g6 c h3.symm h2.symm (Ne.symm hc)
      have q' := h6 c' g3.symm g2.symm hc
      by_cases k1 : k = a' <;> by_cases k2 : k = b' <;> by_cases k3 : k = c <;>
        by_cases k4 : k = c' <;>
        simp_all [V, part, third]
  · obtain rfl : c' = a := by
      by_contra hc
      have := g6 a h1 h2 (Ne.symm hc); simp_all
    rw [V_swap h]; exact V_rot hB h.swap h' k
  · obtain rfl : c' = b := by
      by_contra hc
      have := g6 b h3 h1.symm (Ne.symm hc); simp_all
    rw [V_swap h']; exact V_rot hB h h'.swap k
  · obtain rfl : c' = a := by
      by_contra hc
      have := g6 a h2 h1 (Ne.symm hc); simp_all
    rw [V_swap h, V_swap h']; exact V_rot hB h.swap h'.swap k

lemma f_pair {B : Table n} (hB : Asym B) {a b c} (h : Pair B a b c) (k) :
    f B k = V B a b c k := by
  have h' : ∃ p : Fin n × Fin n × Fin n, Pair B p.1 p.2.1 p.2.2 := ⟨(a, b, c), h⟩
  rw [f, dif_pos h']
  exact V_unique hB h'.choose_spec h k

lemma f_top {k} {B : Table n} (h : ∀ a b c, ¬Pair B a b c) {j} (hj : Top B j) (hk : Top B k) :
    f B k = 1 := by
  rw [f, dif_neg (by rintro ⟨p, hp⟩; exact h _ _ _ hp), if_pos ⟨j, hj⟩, if_pos hk]

lemma f_not_top {k} {B : Table n} (h : ∀ a b c, ¬Pair B a b c) {j} (hj : Top B j)
    (hk : ¬Top B k) : f B k = 0 := by
  rw [f, dif_neg (by rintro ⟨p, hp⟩; exact h _ _ _ hp), if_pos ⟨j, hj⟩, if_neg hk]

lemma f_base {B : Table n} (h : ∀ a b c, ¬Pair B a b c) (hj : ∀ j, ¬Top B j) (k) :
    f B k = 1 / n := by
  rw [f, dif_neg (by rintro ⟨p, hp⟩; exact h _ _ _ hp), if_neg (by rintro ⟨j, h⟩; exact hj j h)]

lemma recip (hn : 5 ≤ n) : (0 : ℝ) < 1 / n ∧ (1 : ℝ) / n ≤ 1 / 5 ∧
    (1 : ℝ) / n ≤ 1 / ((n : ℝ) - 2) ∧ 1 / ((n : ℝ) - 2) ≤ 1 / 3 := by
  have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) h
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma two_div : (2 : ℝ) / n = 2 * (1 / n) := by ring

lemma part_nonneg (hn : 5 ≤ n) (B : Table n) (a b c) : 0 ≤ part B a b c := by
  have := recip hn
  unfold part; split_ifs <;> linarith

lemma third_ge (hn : 5 ≤ n) (B : Table n) (a b c) : 1 / ((n : ℝ) - 2) ≤ third B a b c := by
  have := recip hn
  unfold third; rw [two_div]; split_ifs <;> linarith

lemma f_nonneg (hn : 5 ≤ n) {B : Table n} (hB : Asym B) (k) : 0 ≤ f B k := by
  have := recip hn
  by_cases h : ∃ a b c, Pair B a b c
  · obtain ⟨a, b, c, h⟩ := h
    rw [f_pair hB h, V]
    have := part_nonneg hn B a b c
    have := part_nonneg hn B b a c
    have := third_ge hn B a b c
    split_ifs <;> linarith
  · push Not at h
    by_cases hj : ∃ j, Top B j
    · obtain ⟨j, hj⟩ := hj
      by_cases hk : Top B k
      · rw [f_top h hj hk]; norm_num
      · rw [f_not_top h hj hk]
    · push Not at hj; rw [f_base h hj]; linarith

lemma top_unique (hn : 5 ≤ n) {B : Table n} (hB : Asym B) (h : ∀ a b c, ¬Pair B a b c)
    {i j} (hi : Top B i) (hj : Top B j) : i = j := by
  by_contra hij
  obtain ⟨l, l1, l2, l3⟩ := hi
  obtain ⟨m, m1, m2, m3⟩ := hj
  have e1 : l = j := by
    by_contra hc
    have h1 := l3 j (Ne.symm hij) (Ne.symm hc)
    have h2 := hB _ _ h1
    by_cases hm : i = m
    · subst hm; simp_all
    · have := m3 i hij hm; simp_all
  subst e1
  have e2 : m = i := by
    by_contra hc
    have := m3 i hij (Ne.symm hc); simp_all
  subst e2
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c ∉ ({m, l} : Finset (Fin n)) := by
    by_contra hc
    push Not at hc
    have : (Finset.univ : Finset (Fin n)) ⊆ {m, l} := fun x _ => hc x
    have := Finset.card_le_card this
    have h2 := Finset.card_le_two (a := m) (b := l)
    simp at this; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact h m l c ⟨hij, Ne.symm hc.1, Ne.symm hc.2, m2, l2,
    fun k h1 h2 _ => ⟨l3 k h1 h2, m3 k h2 h1⟩⟩

lemma f_sum (hn : 5 ≤ n) {B : Table n} (hB : Asym B) : ∑ k, f B k = 1 := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : ∃ a b c, Pair B a b c
  · obtain ⟨a, b, c, h⟩ := h
    simp only [f_pair hB h]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    let r : ℝ := if B a c = true ∧ B b c = true then 1 / ((n : ℝ) - 2) else 0
    have e : ∀ k, V B a b c k = r + (if k = a then part B a b c - r else 0) +
        (if k = b then part B b a c - r else 0) + (if k = c then third B a b c - r else 0) := by
      intro k
      by_cases k1 : k = a
      · subst k1; simp [V, h1, h2]
      · by_cases k2 : k = b
        · subst k2; simp [V, h1.symm, h3]
        · by_cases k3 : k = c
          · subst k3; simp [V, h2.symm, h3.symm]
          · simp [V, k1, k2, k3, r]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have q1 := hB a c
    have q2 := hB b c
    have hF := Full.swap (B := B) (a := a) (b := b) (c := c)
    have hT : B c a = true → B c b = true → Full B a b c → Top B c := fun g1 g2 g3 =>
      ⟨a, h2, hB _ _ g1, fun k k1 k2 => by
        by_cases k3 : k = b
        · subst k3; exact g2
        · exact g3 k k2 k3 k1⟩
    have h0 : (n : ℝ) - 2 ≠ 0 := by linarith
    simp only [r, part, third, ← hF]
    cases x1 : B a c <;> cases x2 : B b c <;> cases x3 : B c a <;> cases x4 : B c b <;>
      simp_all <;> (try split_ifs) <;> (try field_simp) <;> (try ring1) <;> (try simp_all)
  · push Not at h
    by_cases hj : ∃ j, Top B j
    · obtain ⟨j, hj⟩ := hj
      have e : ∀ k, f B k = if k = j then 1 else 0 := by
        intro k
        split_ifs with hk
        · subst hk; exact f_top h hj hj
        · exact f_not_top h hj fun h' => hk (top_unique hn hB h h' hj)
      simp [e]
    · push Not at hj
      simp only [f_base h hj]
      simp
      field_simp

/-! ### Relabelling -/

lemma pair_relabel (B : Table n) (τ : Equiv.Perm (Fin n)) (a b c) :
    Pair (fun x y => B (τ x) (τ y)) a b c ↔ Pair B (τ a) (τ b) (τ c) := by
  simp only [Pair, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  rw [← τ.forall_congr_right (q := fun k => ¬k = τ a → ¬k = τ b → ¬k = τ c → _)]
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma full_relabel (B : Table n) (τ : Equiv.Perm (Fin n)) (a b c) :
    Full (fun x y => B (τ x) (τ y)) a b c ↔ Full B (τ a) (τ b) (τ c) := by
  simp only [Full, ne_eq]
  rw [← τ.forall_congr_right (q := fun k => ¬k = τ a → ¬k = τ b → ¬k = τ c → _)]
  simp only [EmbeddingLike.apply_eq_iff_eq]

lemma top_relabel (B : Table n) (τ : Equiv.Perm (Fin n)) (j) :
    Top (fun x y => B (τ x) (τ y)) j ↔ Top B (τ j) := by
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨τ l, by simpa using h1, h2, fun k k1 k2 => ?_⟩
    have := h3 (τ.symm k) (by rintro rfl; simp at k1) (by rintro rfl; simp at k2)
    simpa using this
  · rintro ⟨l, h1, h2, h3⟩
    refine ⟨τ.symm l, by rintro rfl; simp at h1, by simpa using h2, fun k k1 k2 => ?_⟩
    exact h3 (τ k) (by simpa using k1) (by rintro rfl; simp at k2)

lemma f_relabel {B : Table n} (hB : Asym B) (τ : Equiv.Perm (Fin n)) (k) :
    f (fun x y => B (τ x) (τ y)) k = f B (τ k) := by
  have hB' : Asym (fun x y => B (τ x) (τ y)) := fun i j h => hB _ _ h
  by_cases h : ∃ a b c, Pair (fun x y => B (τ x) (τ y)) a b c
  · obtain ⟨a, b, c, h⟩ := h
    rw [f_pair hB' h, f_pair hB ((pair_relabel B τ a b c).1 h)]
    have hT := top_relabel B τ c
    have h1 := full_relabel B τ a b c
    have h2 := full_relabel B τ b a c
    simp only [V, part, third, EmbeddingLike.apply_eq_iff_eq]
    by_cases t : Top B (τ c) <;> by_cases u : Full B (τ a) (τ b) (τ c) <;>
      by_cases v : Full B (τ b) (τ a) (τ c) <;>
      simp only [t, u, v, iff_true, iff_false] at hT h1 h2 <;>
      simp only [t, u, v, hT, h1, h2]
  · push Not at h
    have h' : ∀ a b c, ¬Pair B a b c := by
      intro a b c hp
      apply h (τ.symm a) (τ.symm b) (τ.symm c)
      rw [pair_relabel]; simpa using hp
    by_cases hj : ∃ j, Top (fun x y => B (τ x) (τ y)) j
    · obtain ⟨j, hj⟩ := hj
      have hj' := (top_relabel B τ j).1 hj
      by_cases hk : Top B (τ k)
      · rw [f_top h' hj' hk, f_top h hj ((top_relabel B τ k).2 hk)]
      · rw [f_not_top h' hj' hk, f_not_top h hj fun h => hk ((top_relabel B τ k).1 h)]
    · push Not at hj
      rw [f_base h hj, f_base h']
      intro j hj'
      apply hj (τ.symm j)
      rw [top_relabel]; simpa using hj'

end Many
end FairT
