import FairT.Basic

/-! From a rule on finished "who beat whom" tables to an actual tournament. -/

open scoped BigOperators

namespace FairT
open Tournament
variable {n : ℕ}

/-- `B i j = true` means that `i` beat `j`. If neither beat the other, they tied. -/
abbrev Table (n : ℕ) := Fin n → Fin n → Bool

def Asym (B : Table n) : Prop := ∀ i j, B i j = true → B j i = false

/-- `B'` is `B` with the result of `i` against `j` improved for `i` (or unchanged). -/
structure Raise (B B' : Table n) (i j : Fin n) : Prop where
  ne : i ≠ j
  up : B i j = true → B' i j = true
  down : B' j i = true → B j i = true
  same : ∀ x y, ¬(x = i ∧ y = j) → ¬(x = j ∧ y = i) → B' x y = B x y

/-- A symmetric and honest rule for choosing a winner from a table of results. -/
structure Rule (n : ℕ) where
  f : Table n → Fin n → ℝ
  nonneg : ∀ B, Asym B → ∀ k, 0 ≤ f B k
  sum : ∀ B, Asym B → ∑ k, f B k = 1
  relabel : ∀ B, Asym B → ∀ (τ : Equiv.Perm (Fin n)) k,
    f (fun x y => B (τ x) (τ y)) k = f B (τ k)
  mono : ∀ B B', Asym B → Asym B' → ∀ i j, Raise B B' i j → f B i ≤ f B' i

/-- `D i j` records that `i` has never lost to `j`. `i` beats `j` overall if `i` never lost to
`j` and `j` did lose to `i`. -/
def toTable (D : Table n) : Table n := fun i j => D i j && !D j i

lemma toTable_asym (D : Table n) : Asym (toTable D) := by
  intro i j; simp only [toTable]; cases D i j <;> cases D j i <;> simp

/-- Record that `x` lost to `y`. -/
def lose (D : Table n) (x y : Fin n) : Table n :=
  fun u v => if u = x ∧ v = y then false else D u v

/-- Play the matches in the list, then draw the winner from the rule. -/
noncomputable def build (R : Rule n) : List (Fin n × Fin n) → Table n → Tournament n
  | [], D => draw n (R.f (toTable D)) winner
  | p :: L, D => play p.1 p.2 (build R L (lose D p.2 p.1)) (build R L (lose D p.1 p.2))

lemma build_nil (R : Rule n) (D : Table n) (P k) :
    (build R [] D).winProb P k = R.f (toTable D) k := by
  simp [build, winProb]

lemma build_valid (R : Rule n) (L : List (Fin n × Fin n)) (hL : ∀ p ∈ L, p.1 ≠ p.2) (D) :
    (build R L D).Valid := by
  induction L generalizing D with
  | nil => exact ⟨R.nonneg _ (toTable_asym D), R.sum _ (toTable_asym D), fun _ => trivial⟩
  | cons p L ih =>
    exact ⟨hL p (by simp), ih (fun q hq => hL q (by simp [hq])) _,
      ih (fun q hq => hL q (by simp [hq])) _⟩

/-- `D'` is at least as good for `i` as `D`, and differs from it only between `i` and `j`. -/
structure Better (D D' : Table n) (i j : Fin n) : Prop where
  ne : i ≠ j
  up : D i j = true → D' i j = true
  down : D' j i = true → D j i = true
  same : ∀ x y, ¬(x = i ∧ y = j) → ¬(x = j ∧ y = i) → D' x y = D x y

lemma Better.raise {D D' : Table n} {i j} (h : Better D D' i j) :
    Raise (toTable D) (toTable D') i j := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, ?_, ?_, ?_⟩
  · simp only [toTable]
    cases hx : D i j <;> cases hy : D j i <;> cases hz : D' i j <;> cases hw : D' j i <;>
      simp_all
  · simp only [toTable]
    cases hx : D i j <;> cases hy : D j i <;> cases hz : D' i j <;> cases hw : D' j i <;>
      simp_all
  · intro x y hx hy
    simp only [toTable]
    rw [h3 x y hx hy, h3 y x (fun h => hy ⟨h.2, h.1⟩) (fun h => hx ⟨h.2, h.1⟩)]

lemma Better.lose {D D' : Table n} {i j} (h : Better D D' i j) (x y) :
    Better (lose D x y) (lose D' x y) i j := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, ?_, ?_, ?_⟩ <;> simp only [FairT.lose]
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · intro u v hu hv
    split_ifs
    · rfl
    · exact h3 u v hu hv

lemma build_better (R : Rule n) (L : List (Fin n × Fin n)) {D D' : Table n} {i j}
    (h : Better D D' i j) {P} (hP : P ∈ Matrices n) :
    (build R L D).winProb P i ≤ (build R L D').winProb P i := by
  induction L generalizing D D' with
  | nil =>
    rw [build_nil, build_nil]
    exact R.mono _ _ (toTable_asym _) (toTable_asym _) i j h.raise
  | cons p L ih =>
    simp only [build, winProb]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (h.lose _ _)) (hP _ _).1)
      (mul_le_mul_of_nonneg_left (ih (h.lose _ _)) (hP _ _).1)

lemma better_win (D : Table n) {i j : Fin n} (h : i ≠ j) :
    Better (lose D i j) (lose D j i) i j := by
  refine ⟨h, ?_, ?_, ?_⟩ <;> simp only [lose]
  · simp
  · simp
  · intro x y hx hy
    rw [if_neg hx, if_neg hy]

lemma build_honest (R : Rule n) (L : List (Fin n × Fin n)) (hL : ∀ p ∈ L, p.1 ≠ p.2) (D) :
    (build R L D).Honest := by
  induction L generalizing D with
  | nil => exact fun _ => trivial
  | cons p L ih =>
    have hp := hL p (by simp)
    exact ⟨fun P hP => ⟨build_better R L (better_win D hp) hP,
      build_better R L (better_win D hp.symm) hP⟩,
      ih (fun q hq => hL q (by simp [hq])) _, ih (fun q hq => hL q (by simp [hq])) _⟩

lemma lose_comm (D : Table n) (x y u v) : lose (lose D x y) u v = lose (lose D u v) x y := by
  funext a b; simp only [lose]; split_ifs <;> rfl

lemma build_perm (R : Rule n) {L L' : List (Fin n × Fin n)} (h : L.Perm L') (D) (P k) :
    (build R L D).winProb P k = (build R L' D).winProb P k := by
  induction h generalizing D with
  | nil => rfl
  | cons p _ ih => simp only [build, winProb, ih]
  | swap p q L =>
    simp only [build, winProb]
    rw [lose_comm D p.2 p.1 q.2 q.1, lose_comm D p.1 p.2 q.2 q.1,
      lose_comm D p.2 p.1 q.1 q.2, lose_comm D p.1 p.2 q.1 q.2]
    ring
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma build_relabel (R : Rule n) (L : List (Fin n × Fin n)) (σ : Equiv.Perm (Fin n))
    (D : Table n) (P Q : Fin n → Fin n → ℝ) (h : ∀ i j, Q (σ i) (σ j) = P i j) (k) :
    (build R L (fun x y => D (σ x) (σ y))).winProb P k =
      (build R (L.map fun p => (σ p.1, σ p.2)) D).winProb Q (σ k) := by
  induction L generalizing D with
  | nil =>
    simp only [List.map_nil, build_nil]
    exact R.relabel (toTable D) (toTable_asym D) σ k
  | cons p L ih =>
    have e : ∀ x y, lose (fun u v => D (σ u) (σ v)) x y =
        fun u v => (lose D (σ x) (σ y)) (σ u) (σ v) := by
      intro x y; funext u v; simp [lose]
    simp only [List.map_cons, build, winProb, h, e, ih]

/-- All ordered pairs of different players. -/
def allPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2

/-- `N` double round-robins. -/
noncomputable def schedule (n N : ℕ) : List (Fin n × Fin n) :=
  (List.replicate N (allPairs n).toList).flatten

lemma mem_schedule {N : ℕ} {p : Fin n × Fin n} (h : p ∈ schedule n N) : p.1 ≠ p.2 := by
  simp only [schedule, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨_, rfl⟩, h⟩ := h
  simpa [allPairs] using h

lemma schedule_perm (N : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((schedule n N).map fun p => (σ p.1, σ p.2)).Perm (schedule n N) := by
  have h1 : ((allPairs n).toList.map fun p => (σ p.1, σ p.2)).Perm (allPairs n).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 ?_
    · refine (Finset.nodup_toList _).map ?_
      rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa using h
    · rintro ⟨a, b⟩
      simp only [List.mem_map, Finset.mem_toList, allPairs, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨c, d, h, rfl, rfl⟩; simpa using h
      · intro h; exact ⟨σ.symm a, σ.symm b, by simpa using h, by simp, by simp⟩
  unfold schedule
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append]
    exact h1.append ih

/-- The tournament: `N` double round-robins, then the rule applied to the table in which `i`
beats `j` if `i` won all matches between them. -/
noncomputable def theTournament (R : Rule n) (N : ℕ) : Tournament n :=
  build R (schedule n N) fun _ _ => true

lemma theTournament_symmetric (R : Rule n) (N : ℕ) : (theTournament R N).Symmetric := by
  intro P _ σ Q h i
  have := build_relabel R (schedule n N) σ (fun _ _ => true) P Q h i
  rw [theTournament, this]
  exact build_perm R (schedule_perm N σ) _ _ _

/-- The matrix in which the table `B` is the typical result. -/
noncomputable def toMatrix (B : Table n) : Fin n → Fin n → ℝ :=
  fun i j => if B i j then 1 else if B j i then 0 else 1 / 2

lemma toMatrix_mem {B : Table n} (hB : Asym B) : toMatrix B ∈ Matrices n := by
  intro i j
  have h1 := hB i j
  simp only [toMatrix]
  cases h : B i j <;> cases h' : B j i <;> simp_all <;> norm_num

/-- The number of matches between `x` and `y`. -/
def count (L : List (Fin n × Fin n)) (x y : Fin n) : ℕ :=
  L.countP fun p => decide (p = (x, y) ∨ p = (y, x))

/-- An upper bound for the probability that a tied pair looks decisive at the end. -/
noncomputable def risk (B : Table n) (L : List (Fin n × Fin n)) (D : Table n) : ℝ :=
  ∑ p ∈ allPairs n, if B p.1 p.2 = false ∧ B p.2 p.1 = false ∧ D p.1 p.2 = true then
    (1 / 2 : ℝ) ^ count L p.1 p.2 else 0

lemma risk_term_le (B : Table n) (D : Table n) (L) (p : Fin n × Fin n) :
    (0 : ℝ) ≤ if B p.1 p.2 = false ∧ B p.2 p.1 = false ∧ D p.1 p.2 = true then
    (1 / 2 : ℝ) ^ count L p.1 p.2 else 0 := by split_ifs <;> positivity

/-- What has to hold on the way for `B` to be the typical result. -/
def OnTrack (B : Table n) (L : List (Fin n × Fin n)) (D : Table n) : Prop :=
  ∀ x y, B x y = true → D x y = true ∧ (D y x = true → 0 < count L x y)

lemma count_cons (p : Fin n × Fin n) (L) (x y) :
    count (p :: L) x y = count L x y + if p = (x, y) ∨ p = (y, x) then 1 else 0 := by
  simp only [count, List.countP_cons, decide_eq_true_eq]

lemma winProb_ge (R : Rule n) {B : Table n} (hB : Asym B) (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, p.1 ≠ p.2) (D : Table n) (hD : OnTrack B L D) (k : Fin n) :
    R.f B k * (1 - risk B L D) ≤ (build R L D).winProb (toMatrix B) k := by
  have hf := R.nonneg B hB k
  induction L generalizing D with
  | nil =>
    rw [build_nil]
    by_cases h : ∃ p ∈ allPairs n, B p.1 p.2 = false ∧ B p.2 p.1 = false ∧ D p.1 p.2 = true
    · obtain ⟨p, hp, hh⟩ := h
      have h1 : 1 ≤ risk B [] D := by
        have := Finset.single_le_sum (f := fun p : Fin n × Fin n =>
          if B p.1 p.2 = false ∧ B p.2 p.1 = false ∧ D p.1 p.2 = true then
            (1 / 2 : ℝ) ^ count ([] : List (Fin n × Fin n)) p.1 p.2 else 0)
          (fun p _ => risk_term_le B D [] p) hp
        simp only [if_pos hh] at this
        simpa [count, risk] using this
      have h2 := R.nonneg _ (toTable_asym D) k
      nlinarith
    · push Not at h
      have h1 : 0 ≤ risk B [] D := Finset.sum_nonneg fun p _ => risk_term_le B D [] p
      have h2 : toTable D = B := by
        funext x y
        simp only [toTable]
        cases hxy : B x y with
        | true =>
          have := hD x y hxy
          have h3 : D y x = false := by
            by_contra hc
            simpa [count] using this.2 (by simpa using hc)
          simp [this.1, h3]
        | false =>
          cases hyx : B y x with
          | true =>
            have := hD y x hyx
            simp [this.1]
          | false =>
            by_cases e : x = y
            · subst e; cases D x x <;> rfl
            · have := h (x, y) (by simp [allPairs, e]) hxy hyx
              simp only [ne_eq, Bool.not_eq_true] at this
              simp [this]
      rw [h2]; nlinarith
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    have hab : a ≠ b := hL (a, b) (by simp)
    have ih' := fun D hD => ih (fun q hq => hL q (by simp [hq])) D hD
    simp only [build, winProb]
    -- a decided pair
    have decided : ∀ u v, B u v = true → ((a, b) = (u, v) ∨ (a, b) = (v, u)) →
        R.f B k * (1 - risk B ((a, b) :: L) D) ≤
          (build R L (lose D v u)).winProb (toMatrix B) k := by
      intro u v huv hp
      have hvu := hB u v huv
      have huv' : u ≠ v := by rintro rfl; simp_all
      refine le_trans ?_ (ih' (lose D v u) ?_)
      · refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) hf
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨x, y⟩ := q
        by_cases hc : B x y = false ∧ B y x = false
        · have e1 : ¬(x = v ∧ y = u) := by rintro ⟨rfl, rfl⟩; simp_all
          have e2 : ¬(x = u ∧ y = v) := by rintro ⟨rfl, rfl⟩; simp_all
          have e3 : count ((a, b) :: L) x y = count L x y := by
            rw [count_cons, if_neg, add_zero]
            simp only [Prod.mk.injEq] at hp ⊢
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp_all
          simp only [e3, lose, if_neg e1, le_refl]
        · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
      · intro x y hxy
        obtain ⟨h1, h2⟩ := hD x y hxy
        have e1 : ¬(x = v ∧ y = u) := by rintro ⟨rfl, rfl⟩; simp_all
        refine ⟨by simp only [lose, if_neg e1, h1], fun h => ?_⟩
        by_cases e2 : y = v ∧ x = u
        · simp [lose, e2] at h
        · simp only [lose, if_neg e2] at h
          have := h2 h
          rw [count_cons, if_neg, add_zero] at this
          · exact this
          · simp only [Prod.mk.injEq] at hp ⊢
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp_all
    cases h1 : B a b with
    | true =>
      have h2 := hB a b h1
      have := decided a b h1 (Or.inl rfl)
      simpa [toMatrix, h1, h2] using this
    | false =>
      cases h2 : B b a with
      | true =>
        have := decided b a h2 (Or.inr rfl)
        simpa [toMatrix, h1, h2] using this
      | false =>
        have tr : ∀ u v, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → OnTrack B L (lose D u v) := by
          intro u v huv x y hxy
          obtain ⟨h3, h4⟩ := hD x y hxy
          have e1 : ¬((a, b) = (x, y) ∨ (a, b) = (y, x)) := by
            simp only [Prod.mk.injEq]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all
          have e2 : ¬(x = u ∧ y = v) := by
            rintro ⟨rfl, rfl⟩; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          have e3 : ¬(y = u ∧ x = v) := by
            rintro ⟨rfl, rfl⟩; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          rw [count_cons, if_neg e1, add_zero] at h4
          exact ⟨by simp only [lose, if_neg e2, h3],
            fun h => h4 (by simpa only [lose, if_neg e3] using h)⟩
        have i1 := ih' (lose D b a) (tr b a (Or.inr ⟨rfl, rfl⟩))
        have i2 := ih' (lose D a b) (tr a b (Or.inl ⟨rfl, rfl⟩))
        have hr : risk B L (lose D b a) + risk B L (lose D a b) ≤
            2 * risk B ((a, b) :: L) D := by
          simp only [risk, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨x, y⟩ := q
          by_cases c1 : x = a ∧ y = b
          · obtain ⟨rfl, rfl⟩ := c1
            have : ¬(x = y ∧ y = x) := fun h => hab h.1
            simp only [lose, h1, h2, count_cons, this, true_or, ite_true, and_self, ite_false,
              pow_succ, true_and]
            split_ifs <;> simp_all <;> linarith
          · by_cases c2 : x = b ∧ y = a
            · obtain ⟨rfl, rfl⟩ := c2
              have : ¬(x = y ∧ y = x) := fun h => hab h.2
              simp only [lose, h1, h2, count_cons, this, or_true, ite_true, and_self, ite_false,
                pow_succ, true_and]
              split_ifs <;> simp_all <;> linarith
            · have e1 : ¬((a, b) = (x, y) ∨ (a, b) = (y, x)) := by
                simp only [Prod.mk.injEq]
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all
              simp only [lose, count_cons, if_neg c1, if_neg c2, if_neg e1, add_zero]
              linarith
        simp only [toMatrix, h1, h2, Bool.false_eq_true, ite_false]
        nlinarith

lemma count_append (L L' : List (Fin n × Fin n)) (x y) :
    count (L ++ L') x y = count L x y + count L' x y := by simp [count]

lemma count_schedule (N : ℕ) {x y : Fin n} (h : x ≠ y) : N ≤ count (schedule n N) x y := by
  unfold schedule
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, count_append]
    have : 0 < count (allPairs n).toList x y := by
      rw [count, List.countP_pos_iff]
      exact ⟨(x, y), by simp [allPairs, h], by simp⟩
    omega

lemma risk_schedule (B : Table n) (N : ℕ) :
    risk B (schedule n N) (fun _ _ => true) ≤ (allPairs n).card * (1 / 2 : ℝ) ^ N := by
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
  split_ifs
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (count_schedule N (by simpa [allPairs] using hp))
  · positivity

/-- The bridge: the value of a symmetric honest rule at a doubly monotonic table is a limit of
win vectors of symmetric honest tournaments. -/
theorem rule_mem_A (R : Rule n) {B : Table n} (hB : Asym B) (hD : DoublyMonotonic (toMatrix B)) :
    R.f B ∈ A n := by
  have hM := toMatrix_mem hB
  let e : ℕ → ℝ := fun N => (allPairs n).card * (1 / 2 : ℝ) ^ N
  have he : Filter.Tendsto e Filter.atTop (nhds 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul ((allPairs n).card : ℝ)
  have hval : ∀ N, (theTournament R N).Valid := fun N => build_valid R _ (fun p => mem_schedule) _
  have low : ∀ N, 1 ≤ N → ∀ k, R.f B k - e N ≤ (theTournament R N).winProb (toMatrix B) k := by
    intro N hN k
    have h := winProb_ge R hB (schedule n N) (fun p => mem_schedule) (fun _ _ => true) (by
      intro x y hxy
      refine ⟨rfl, fun _ => lt_of_lt_of_le hN (count_schedule N ?_)⟩
      rintro rfl
      have := hB x x hxy
      simp_all) k
    have h1 := risk_schedule B N
    have h2 := R.nonneg B hB k
    have h3 : R.f B k ≤ 1 := by
      rw [← R.sum B hB]
      exact Finset.single_le_sum (fun k _ => R.nonneg B hB k) (Finset.mem_univ k)
    have h4 : 0 ≤ risk B (schedule n N) fun _ _ => true :=
      Finset.sum_nonneg fun p _ => risk_term_le B (fun _ _ => true) (schedule n N) p
    refine le_trans ?_ h
    have : R.f B k * risk B (schedule n N) (fun _ _ => true) ≤ e N := by
      calc _ ≤ 1 * risk B (schedule n N) (fun _ _ => true) :=
            mul_le_mul_of_nonneg_right h3 h4
        _ ≤ e N := by rw [one_mul]; exact h1
    linarith
  have up : ∀ N, 1 ≤ N → ∀ k,
      (theTournament R N).winProb (toMatrix B) k ≤ R.f B k + n * e N := by
    intro N hN k
    have s1 := winProb_sum _ (hval N) hM
    have s2 := R.sum B hB
    have h : ∑ j, ((theTournament R N).winProb (toMatrix B) j - (R.f B j - e N)) = n * e N := by
      simp only [Finset.sum_sub_distrib, s1, s2]
      simp
    have := Finset.single_le_sum (f := fun j =>
      (theTournament R N).winProb (toMatrix B) j - (R.f B j - e N))
      (fun j _ => sub_nonneg.2 (low N hN j)) (Finset.mem_univ k)
    rw [h] at this
    have he0 : 0 ≤ e N := by positivity
    linarith
  refine mem_closure_of_tendsto (f := fun N => (theTournament R N).winProb (toMatrix B))
    (b := Filter.atTop) ?_ ?_
  · rw [tendsto_pi_nhds]
    intro k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N => R.f B k - e N)
      (h := fun N => R.f B k + n * e N) ?_ ?_ ?_ ?_
    · simpa using he.const_sub (R.f B k)
    · simpa using (he.const_mul (n : ℝ)).const_add (R.f B k)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN using low N hN k
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN using up N hN k
  · exact Filter.Eventually.of_forall fun N => ⟨theTournament R N, hval N,
      theTournament_symmetric R N, build_honest R _ (fun p => mem_schedule) _,
      toMatrix B, hM, hD, rfl⟩

end FairT
