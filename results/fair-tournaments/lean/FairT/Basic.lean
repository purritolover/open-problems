import FairT.Statement

/-! Basic facts, and the upper bounds for four players (from the paper). -/

open scoped BigOperators

namespace FairT
open Tournament
variable {n : ℕ}

lemma winProb_nonneg (T : Tournament n) (hT : T.Valid) {P} (hP : P ∈ Matrices n) (k) :
    0 ≤ T.winProb P k := by
  induction T with
  | winner k' => simp only [winProb]; split_ifs <;> norm_num
  | draw m w next ih =>
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hT.1 x) (ih x (hT.2.2 x))
  | play i j a b iha ihb =>
    exact add_nonneg (mul_nonneg (hP i j).1 (iha hT.2.1)) (mul_nonneg (hP j i).1 (ihb hT.2.2))

lemma winProb_sum (T : Tournament n) (hT : T.Valid) {P} (hP : P ∈ Matrices n) :
    ∑ k, T.winProb P k = 1 := by
  induction T with
  | winner k' => simp [winProb]
  | draw m w next ih =>
    simp only [winProb]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [← hT.2.1]
    exact Finset.sum_congr rfl fun x _ => by rw [ih x (hT.2.2 x), mul_one]
  | play i j a b iha ihb =>
    simp only [winProb, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [iha hT.2.1, ihb hT.2.2, mul_one, mul_one, (hP i j).2.2]

/-- Lemma 3.2 of the paper: in an honest tournament, raising the match-winning probabilities of
`k` cannot hurt `k`. -/
lemma winProb_mono (T : Tournament n) (hT : T.Valid) (hh : T.Honest) {P Q}
    (hP : P ∈ Matrices n) (hQ : Q ∈ Matrices n) (k : Fin n)
    (h1 : ∀ l, l ≠ k → P k l ≤ Q k l) (h2 : ∀ x y, x ≠ k → y ≠ k → P x y = Q x y) :
    T.winProb P k ≤ T.winProb Q k := by
  induction T with
  | winner k' => simp [winProb]
  | draw m w next ih =>
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ih x (hT.2.2 x) (hh x)) (hT.1 x)
  | play i j a b iha ihb =>
    have ha := iha hT.2.1 hh.2.1
    have hb := ihb hT.2.2 hh.2.2
    have hQ' := hh.1 Q hQ
    have p1 := hP i j
    have p2 := hP j i
    have q1 := hQ i j
    have q2 := hQ j i
    simp only [winProb]
    have key : (P i j - Q i j) * (a.winProb Q k - b.winProb Q k) ≤ 0 := by
      by_cases hi : i = k
      · subst hi
        have := h1 j (Ne.symm hT.1)
        nlinarith [hQ'.1]
      · by_cases hj : j = k
        · subst hj
          have := h1 i hi
          nlinarith [hQ'.2]
        · rw [h2 i j hi hj]; simp
    have e1 : P j i = 1 - P i j := by linarith [p1.2.2]
    have e2 : Q j i = 1 - Q i j := by linarith [q1.2.2]
    have m1 := mul_le_mul_of_nonneg_left ha p1.1
    have m2 := mul_le_mul_of_nonneg_left hb p2.1
    rw [e1] at m2 ⊢
    rw [e2]
    nlinarith

section Four

variable (P : Fin n → Fin n → ℝ)

/-- The matrix in which player `x` plays like player `φ x`. -/
def playAs (φ : Fin n → Fin n) : Fin n → Fin n → ℝ := fun x y => P (φ x) (φ y)

variable {P}

lemma playAs_mem (hP : P ∈ Matrices n) (φ) : playAs P φ ∈ Matrices n := fun i j => hP _ _

lemma playAs_mono {T : Tournament n} (hT : T.Valid) (hh : T.Honest) (hP : P ∈ Matrices n)
    (hD : DoublyMonotonic P) (φ ψ : Fin n → Fin n) (k : Fin n) (hk : ψ k ≤ φ k)
    (h : ∀ x, x ≠ k → φ x = ψ x) :
    T.winProb (playAs P φ) k ≤ T.winProb (playAs P ψ) k := by
  refine winProb_mono T hT hh (playAs_mem hP _) (playAs_mem hP _) k (fun l hl => ?_)
    (fun x y hx hy => ?_)
  · simp only [playAs, h l hl]; exact hD.1 _ _ _ hk
  · simp only [playAs, h x hx, h y hy]

lemma playAs_eq {T : Tournament n} (hs : T.Symmetric) (hP : P ∈ Matrices n)
    (φ : Fin n → Fin n) (i j : Fin n) (h : φ i = φ j) :
    T.winProb (playAs P φ) i = T.winProb (playAs P φ) j := by
  have := hs _ (playAs_mem hP φ) (Equiv.swap i j) (playAs P φ) ?_ i
  · simpa using this
  · have e : ∀ x, φ (Equiv.swap i j x) = φ x := by
      intro x
      rcases eq_or_ne x i with rfl | h1
      · simp [h]
      · rcases eq_or_ne x j with rfl | h2
        · simp [h]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    intro x y
    simp [playAs, e]

lemma achievable_four_worst {x : Fin 4 → ℝ} (hx : x ∈ Achievable 4) : x 3 ≤ 3 / 8 := by
  obtain ⟨T, hT, hs, hh, P, hP, hD, rfl⟩ := hx
  have a1 := playAs_mono hT hh hP hD ![0,1,2,3] ![0,1,2,1] 3 (by decide) (by decide)
  have e0 : playAs P ![0,1,2,3] = P := by
    funext x y; fin_cases x <;> fin_cases y <;> rfl
  rw [e0] at a1
  have a2 := playAs_eq hs hP ![0,1,2,1] 1 3 rfl
  have s2 := winProb_sum T hT (playAs_mem hP ![0,1,2,1])
  have n2 := winProb_nonneg T hT (playAs_mem hP ![0,1,2,1]) 2
  have a3 := playAs_mono hT hh hP hD ![1,1,2,1] ![0,1,2,1] 0 (by decide) (by decide)
  have b1 := playAs_eq hs hP ![1,1,2,1] 0 1 rfl
  have b2 := playAs_eq hs hP ![1,1,2,1] 0 3 rfl
  have s3 := winProb_sum T hT (playAs_mem hP ![1,1,2,1])
  have a4 := playAs_mono hT hh hP hD ![1,1,2,1] ![1,1,1,1] 2 (by decide) (by decide)
  have c1 := playAs_eq hs hP ![1,1,1,1] 2 0 rfl
  have c2 := playAs_eq hs hP ![1,1,1,1] 2 1 rfl
  have c3 := playAs_eq hs hP ![1,1,1,1] 2 3 rfl
  have s4 := winProb_sum T hT (playAs_mem hP ![1,1,1,1])
  rw [Fin.sum_univ_four] at s2 s3 s4
  linarith

lemma achievable_four_best {x : Fin 4 → ℝ} (hx : x ∈ Achievable 4) : 1 / 6 ≤ x 0 := by
  obtain ⟨T, hT, hs, hh, P, hP, hD, rfl⟩ := hx
  have a1 := playAs_mono hT hh hP hD ![1,1,2,3] ![0,1,2,3] 0 (by decide) (by decide)
  have e0 : playAs P ![0,1,2,3] = P := by
    funext x y; fin_cases x <;> fin_cases y <;> rfl
  rw [e0] at a1
  have a2 := playAs_eq hs hP ![1,1,2,3] 0 1 rfl
  have s2 := winProb_sum T hT (playAs_mem hP ![1,1,2,3])
  have a3 := playAs_mono hT hh hP hD ![1,1,2,3] ![1,1,1,3] 2 (by decide) (by decide)
  have b1 := playAs_eq hs hP ![1,1,1,3] 2 0 rfl
  have b2 := playAs_eq hs hP ![1,1,1,3] 2 1 rfl
  have s3 := winProb_sum T hT (playAs_mem hP ![1,1,1,3])
  have n3 := winProb_nonneg T hT (playAs_mem hP ![1,1,1,3]) 3
  have a4 := playAs_mono hT hh hP hD ![1,1,2,3] ![1,1,2,1] 3 (by decide) (by decide)
  have c1 := playAs_eq hs hP ![1,1,2,1] 3 0 rfl
  have c2 := playAs_eq hs hP ![1,1,2,1] 3 1 rfl
  have s4 := winProb_sum T hT (playAs_mem hP ![1,1,2,1])
  have n4 := winProb_nonneg T hT (playAs_mem hP ![1,1,2,1]) 2
  rw [Fin.sum_univ_four] at s2 s3 s4
  linarith

end Four

/-- In `𝒜*_n` the best player has at least `1/n` and the worst at most `1/n`. -/
lemma astar_first {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ AStar n) :
    1 / (n : ℝ) ≤ x ⟨0, hn⟩ := by
  have hc : Convex ℝ {x : Fin n → ℝ | 1 / (n : ℝ) ≤ x ⟨0, hn⟩} :=
    convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨0, hn⟩).isLinear _
  refine convexHull_min ?_ hc hx
  rintro _ ⟨G, hG, rfl⟩
  have hsub : ({(⟨0, hn⟩, 0), (⟨0, hn⟩, 1)} : Finset (Fin n × Fin 2)) ⊆
      Finset.univ.filter fun p : Fin n × Fin 2 => G p.1 p.2 = ⟨0, hn⟩ := by
    intro p hp
    have h0 : ∀ e, G ⟨0, hn⟩ e = ⟨0, hn⟩ := fun e =>
      Fin.ext (Nat.le_zero.mp (Fin.le_def.mp (hG.1 ⟨0, hn⟩ e)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [h0]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair (by simp)] at hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc' : (2 : ℝ) ≤ ((Finset.univ.filter
    fun p : Fin n × Fin 2 => G p.1 p.2 = ⟨0, hn⟩).card : ℝ) := by exact_mod_cast hc
  simp only [Set.mem_setOf_eq, graphVector]
  rw [div_le_div_iff₀ hn' (by positivity)]
  nlinarith

end FairT
