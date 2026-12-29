import Mathlib

/-! The weights of the counterexample: two hubs and two clusters. -/

namespace SimplexAngles

variable {ι : Type*} [DecidableEq ι]

/-- Weights on the nodes `Bool ⊕ ι` (two hubs, and the cluster nodes). -/
def wt (cl ty : ι → Bool) (x M d : ℝ) : Bool ⊕ ι → Bool ⊕ ι → ℝ
  | .inl a, .inl b => if a = b then 0 else -d
  | .inl a, .inr i => if ty i = a then 1 else x
  | .inr i, .inl a => if ty i = a then 1 else x
  | .inr i, .inr j => if i = j then 0 else if cl i = cl j then M else 0

/-- (scaled) weights after eliminating node `k` with total weight `s` -/
def red (w : Bool ⊕ ι → Bool ⊕ ι → ℝ) (s : ℝ) (k i j : Bool ⊕ ι) : ℝ := s * w i j + w i k * w j k

variable (cl ty : ι → Bool) (x M d : ℝ)

lemma wt_comm (i j) : wt cl ty x M d i j = wt cl ty x M d j i := by
  rcases i with a | i <;> rcases j with b | j <;> simp [wt, eq_comm]

lemma red_comm (s : ℝ) (k i j) :
    red (wt cl ty x M d) s k i j = red (wt cl ty x M d) s k j i := by
  rw [red, red, wt_comm cl ty x M d i j]; ring

variable (e : Bool → Bool → ι) (hcl : ∀ b t, cl (e b t) = b) (hty : ∀ b t, ty (e b t) = t)
  (hx : 1 ≤ x) (hM : M = 2 * x ^ 2) (hd : 0 < d) (hdx : d ≤ 1 / 2)

include hcl hty in
lemma exists_fresh (u v w : ι) : ∃ b t, e b t ≠ u ∧ e b t ≠ v ∧ e b t ≠ w := by
  have hinj : Function.Injective fun p : Bool × Bool => e p.1 p.2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 := congrArg cl h
    have h2 := congrArg ty h
    simp only [hcl, hty] at h1 h2
    rw [h1, h2]
  have hc : ({u, v, w} : Finset ι).card < (Finset.univ.image fun p : Bool × Bool => e p.1 p.2).card := by
    rw [Finset.card_image_of_injective _ hinj]
    exact lt_of_le_of_lt Finset.card_le_three (by decide)
  obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hr
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
  exact ⟨p.1, p.2, hr'.1, hr'.2.1, hr'.2.2⟩

include hcl hty in
lemma exists_in_cluster (b : Bool) (u : ι) : ∃ p, cl p = b ∧ p ≠ u := by
  by_cases h : e b true = u
  · refine ⟨e b false, hcl _ _, fun h' => ?_⟩
    have := congrArg ty (h.trans h'.symm)
    simp [hty] at this
  · exact ⟨_, hcl _ _, h⟩

include hx in
lemma hub_bounds (a : Bool) (i : ι) :
    1 ≤ (if ty i = a then 1 else x) ∧ (if ty i = a then 1 else x) ≤ x := by
  split_ifs <;> constructor <;> linarith

include hx hM hd hdx in
lemma red_nonneg_hub {s : ℝ} (hs : x ≤ s) (a : Bool) {i j : Bool ⊕ ι} (hi : i ≠ .inl a)
    (hj : j ≠ .inl a) (hij : i ≠ j) : 0 ≤ red (wt cl ty x M d) s (.inl a) i j := by
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  rcases i with b | i <;> rcases j with c | j
  · exfalso; cases a <;> cases b <;> cases c <;> simp_all
  · have hb : b ≠ a := fun h => hi (by rw [h])
    have h1 := hub_bounds ty x hx b j
    have h2 := hub_bounds ty x hx a j
    simp only [red, wt, ite_eq_right hb]
    nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left h2.2 hd.le]
  · have hb : c ≠ a := fun h => hj (by rw [h])
    have h1 := hub_bounds ty x hx c i
    have h2 := hub_bounds ty x hx a i
    simp only [red, wt, ite_eq_right hb]
    nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left h2.2 hd.le]
  · have h1 := hub_bounds ty x hx a i
    have h2 := hub_bounds ty x hx a j
    simp only [red, wt]
    have : 0 ≤ (if i = j then 0 else if cl i = cl j then M else 0) := by split_ifs <;> linarith
    have := mul_nonneg hs0.le this
    have := mul_nonneg (zero_le_one.trans h1.1) (zero_le_one.trans h2.1)
    linarith

include hx hM hd in
lemma red_nonneg_cluster {s : ℝ} (hs : 0 < s) (hsU : s ≤ M * (x - d * s)) (k : ι) {i j : Bool ⊕ ι}
    (hij : i ≠ j) : 0 ≤ red (wt cl ty x M d) s (.inr k) i j := by
  have hM0 : 0 < M := by rw [hM]; positivity
  have hxd : 0 < x - d * s := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hM0.le (neg_nonneg.2 h)]
  have hc : ∀ i j : ι, 0 ≤ (if i = j then 0 else if cl i = cl j then M else 0) := by
    intro i j; split_ifs <;> linarith
  have hb := fun a i => hub_bounds ty x hx a i
  rcases i with b | i <;> rcases j with c | j
  · have hbc : b ≠ c := fun h => hij (by rw [h])
    simp only [red, wt, ite_eq_right hbc]
    cases b <;> cases c <;> cases ty k <;> simp_all <;> nlinarith
  · simp only [red, wt]
    exact add_nonneg (mul_nonneg hs.le (by linarith [(hb b j).1]))
      (mul_nonneg (by linarith [(hb b k).1]) (hc _ _))
  · simp only [red, wt]
    exact add_nonneg (mul_nonneg hs.le (by linarith [(hb c i).1]))
      (mul_nonneg (hc _ _) (by linarith [(hb c k).1]))
  · simp only [red, wt]
    exact add_nonneg (mul_nonneg hs.le (hc _ _)) (mul_nonneg (hc _ _) (hc _ _))

/-- The pair `v, l` is not "bad" in the network with node `k` eliminated. -/
def Good (w : Bool ⊕ ι → Bool ⊕ ι → ℝ) (s : ℝ) (k v l : Bool ⊕ ι) : Prop :=
  ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ≠ v ∧ i ≠ l ∧ j ≠ v ∧ j ≠ l ∧
    red w s k v i * red w s k l j ≤ red w s k v l * red w s k i j

lemma Good.symm {s : ℝ} {k v l} (h : Good (wt cl ty x M d) s k v l) :
    Good (wt cl ty x M d) s k l v := by
  obtain ⟨i, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨j, i, h1.symm, h3, h2, h7, h6, h5, h4, ?_⟩
  rw [red_comm cl ty x M d s k l v, red_comm cl ty x M d s k j i]
  linarith

include hcl hty hx hM hd hdx in
lemma good_hub {s : ℝ} (hs : x ≤ s) (a : Bool) {v l : Bool ⊕ ι} (hv : v ≠ .inl a)
    (hl : l ≠ .inl a) (hvl : v ≠ l) : Good (wt cl ty x M d) s (.inl a) v l := by
  have hs0 : 0 < s := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  have hb := fun a i => hub_bounds ty x hx a i
  -- one hub, one cluster node
  have main : ∀ (b : Bool) (l : ι), b ≠ a → Good (wt cl ty x M d) s (.inl a) (.inl b) (.inr l) := by
    intro b l hba
    have hne : ∀ t, e (!cl l) t ≠ l := fun t h => by
      have := congrArg cl h; simp [hcl] at this
    have hpq : e (!cl l) true ≠ e (!cl l) false := fun h => by
      have := congrArg ty h; simp [hty] at this
    refine ⟨.inr (e (!cl l) true), .inr (e (!cl l) false), by simpa using hpq, by simp, by simp,
      by simp, by simpa using hne true, by simp, by simpa using hne false, ?_⟩
    set p := e (!cl l) true
    set q := e (!cl l) false
    have hlq : l ≠ q := (hne false).symm
    have hclq : cl l ≠ cl q := by simp [q, hcl]
    have hclpq : cl p = cl q := by simp [p, q, hcl]
    simp only [red, wt, ite_eq_right hba, ite_eq_right hlq, ite_eq_right hclq, ite_eq_right hpq, ite_eq_left hclpq]
    obtain ⟨a1, a2⟩ := hb b p
    obtain ⟨b1, b2⟩ := hb a p
    obtain ⟨c1, c2⟩ := hb a l
    obtain ⟨d1, d2⟩ := hb a q
    obtain ⟨e1, e2⟩ := hb b l
    generalize (if ty p = b then (1:ℝ) else x) = A at *
    generalize (if ty p = a then (1:ℝ) else x) = B at *
    generalize (if ty l = a then (1:ℝ) else x) = C at *
    generalize (if ty q = a then (1:ℝ) else x) = D at *
    generalize (if ty l = b then (1:ℝ) else x) = F at *
    have h1 : s * A + -d * B ≤ s * x := by nlinarith
    have h2 : s * 0 + C * D ≤ x * x := by nlinarith
    have h2' : 0 ≤ s * 0 + C * D := by nlinarith
    have h3 : s / 2 ≤ s * F + -d * C := by nlinarith
    have h4 : s * M ≤ s * M + B * D := by nlinarith
    calc (s * A + -d * B) * (s * 0 + C * D) ≤ (s * x) * (x * x) := by
          apply mul_le_mul h1 h2 h2' (by positivity)
      _ ≤ (s / 2) * (s * M) := by
          rw [hM]
          have : 0 ≤ s * x ^ 2 * (s - x) := mul_nonneg (by positivity) (by linarith)
          nlinarith
      _ ≤ _ := mul_le_mul h3 h4 (by positivity) (by linarith)
  rcases v with b | v <;> rcases l with c | l
  · exfalso; cases a <;> cases b <;> cases c <;> simp_all
  · exact main b l fun h => hv (by rw [h])
  · exact (main c v fun h => hl (by rw [h])).symm
  · have hvl' : v ≠ l := fun h => hvl (by rw [h])
    by_cases hc : cl v = cl l
    · have hnl : ∀ t, e (!cl l) t ≠ l := fun t h => by
        have := congrArg cl h; simp [hcl] at this
      have hnv : ∀ t, e (!cl l) t ≠ v := fun t h => by
        have := congrArg cl h; simp [hcl, hc] at this
      have hpq : e (!cl l) true ≠ e (!cl l) false := fun h => by
        have := congrArg ty h; simp [hty] at this
      refine ⟨.inr (e (!cl l) true), .inr (e (!cl l) false), by simpa using hpq, by simp, by simp,
        by simpa using hnv true, by simpa using hnl true, by simpa using hnv false,
        by simpa using hnl false, ?_⟩
      set p := e (!cl l) true
      set q := e (!cl l) false
      have hlq : cl l ≠ cl q := by simp [q, hcl]
      have hvp : cl v ≠ cl p := by simp [p, hcl, hc]
      have hclpq : cl p = cl q := by simp [p, q, hcl]
      simp only [red, wt, ite_eq_right (hnl false).symm, ite_eq_right (hnv true).symm, ite_eq_right hlq, ite_eq_right hvp,
        ite_eq_right hpq, ite_eq_right hvl', ite_eq_left hc, ite_eq_left hclpq, ite_self]
      obtain ⟨a1, a2⟩ := hb a p
      obtain ⟨b1, b2⟩ := hb a q
      obtain ⟨c1, c2⟩ := hb a l
      obtain ⟨d1, d2⟩ := hb a v
      generalize (if ty p = a then (1:ℝ) else x) = A at *
      generalize (if ty q = a then (1:ℝ) else x) = B at *
      generalize (if ty l = a then (1:ℝ) else x) = C at *
      generalize (if ty v = a then (1:ℝ) else x) = D at *
      have hsM : 0 ≤ s * M := by positivity
      have p1 : 0 ≤ A * B := by positivity
      have p2 : 0 ≤ D * C := by positivity
      have p3 : 0 ≤ s * M * (D * C) := mul_nonneg hsM p2
      have p4 : 0 ≤ s * M * (A * B) := mul_nonneg hsM p1
      refine sub_nonneg.1 (le_of_le_of_eq
        (add_nonneg (add_nonneg (mul_nonneg hsM hsM) p3) p4) ?_)
      ring
    · obtain ⟨p, hp, hpv⟩ := exists_in_cluster cl ty e hcl hty (cl v) v
      obtain ⟨q, hq, hql⟩ := exists_in_cluster cl ty e hcl hty (cl l) l
      have hvq : cl v ≠ cl q := by rw [hq]; exact hc
      have hlp : cl l ≠ cl p := by rw [hp]; exact fun h => hc h.symm
      have hqp : cl q ≠ cl p := by rw [hp, hq]; exact fun h => hc h.symm
      have n1 : v ≠ q := fun h => hvq (by rw [h])
      have n2 : l ≠ p := fun h => hlp (by rw [h])
      have n3 : q ≠ p := fun h => hqp (by rw [h])
      refine ⟨.inr q, .inr p, by simpa using n3, by simp, by simp, by simpa using n1.symm,
        by simpa using hql, by simpa using hpv, by simpa using n2.symm, ?_⟩
      simp only [red, wt, ite_eq_right hvq, ite_eq_right hlp, ite_eq_right hqp, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3,
        ite_eq_right hc, ite_eq_right hvl']
      apply le_of_eq; ring

include hcl hty hx hM hd in
lemma good_cluster {s : ℝ} (hs : 0 < s) (hsU : s ≤ M * (x - d * s)) (k : ι) {v l : Bool ⊕ ι}
    (hv : v ≠ .inr k) (hl : l ≠ .inr k) (hvl : v ≠ l) : Good (wt cl ty x M d) s (.inr k) v l := by
  have hnn := fun {i j} (h : i ≠ j) => red_nonneg_cluster cl ty x M d hx hM hd hs hsU k (i := i) (j := j) h
  -- weights between different clusters stay zero
  have hz : ∀ i j : ι, cl i ≠ cl j → red (wt cl ty x M d) s (.inr k) (.inr i) (.inr j) = 0 := by
    intro i j hij
    have n : i ≠ j := fun h => hij (by rw [h])
    simp only [red, wt, ite_eq_right n, ite_eq_right hij]
    by_cases h1 : cl i = cl k
    · have : cl j ≠ cl k := fun h => hij (h1.trans h.symm)
      simp [this]
    · simp [h1]
  have main : ∀ (b : Bool) (l : ι), l ≠ k → Good (wt cl ty x M d) s (.inr k) (.inl b) (.inr l) := by
    intro b l hlk
    obtain ⟨j, hj, hjk⟩ := exists_in_cluster cl ty e hcl hty (!cl l) k
    have hlj : cl l ≠ cl j := by simp [hj]
    have n : l ≠ j := fun h => hlj (by rw [h])
    obtain ⟨c, t, h1, h2, h3⟩ := exists_fresh cl ty e hcl hty k l j
    refine ⟨.inr (e c t), .inr j, by simpa using h3, by simpa using h1, by simpa using hjk, by simp,
      by simpa using h2, by simp, by simpa using n.symm, ?_⟩
    rw [hz l j hlj, mul_zero]
    exact mul_nonneg (hnn (by simp)) (hnn (by simpa using h3))
  rcases v with b | v <;> rcases l with c | l
  · have hbc : b ≠ c := fun h => hvl (by rw [h])
    have hck : ∀ t, cl (e (!cl k) t) ≠ cl k := fun t => by simp [hcl]
    have hnk : ∀ t, e (!cl k) t ≠ k := fun t h => hck t (by rw [h])
    have hpq : e (!cl k) b ≠ e (!cl k) c := fun h => by
      have := congrArg ty h; simp [hty] at this; exact hbc this
    have hcc : cl (e (!cl k) b) = cl (e (!cl k) c) := by simp [hcl]
    refine ⟨.inr (e (!cl k) b), .inr (e (!cl k) c), by simpa using hpq, by simpa using hnk b,
      by simpa using hnk c, by simp, by simp, by simp, by simp, ?_⟩
    simp only [red, wt, ite_eq_right (hnk _), ite_eq_right (hck _), ite_eq_right hbc, ite_eq_right hpq, ite_eq_left hcc, hty,
      ite_true]
    have hxx : (if ty k = b then (1:ℝ) else x) * (if ty k = c then 1 else x) = x := by
      cases b <;> cases c <;> cases ty k <;> simp_all
    rw [hxx]
    nlinarith [mul_le_mul_of_nonneg_left hsU hs.le]
  · exact main b l fun h => hl (by rw [h])
  · exact (main c v fun h => hv (by rw [h])).symm
  · have hvk : v ≠ k := fun h => hv (by rw [h])
    have hlk : l ≠ k := fun h => hl (by rw [h])
    by_cases hc : cl v = cl l
    · obtain ⟨q, hq, hqk⟩ := exists_in_cluster cl ty e hcl hty (!cl l) k
      have hlq : cl l ≠ cl q := by simp [hq]
      have n : l ≠ q := fun h => hlq (by rw [h])
      have n' : v ≠ q := fun h => hlq (by rw [← hc, h])
      refine ⟨.inl true, .inr q, by simp, by simp, by simpa using hqk, by simp, by simp,
        by simpa using n'.symm, by simpa using n.symm, ?_⟩
      rw [hz l q hlq, mul_zero]
      exact mul_nonneg (hnn hvl) (hnn (by simp))
    · obtain ⟨c, t, h1, h2, h3⟩ := exists_fresh cl ty e hcl hty k v l
      by_cases hr : cl (e c t) = cl v
      · refine ⟨.inl true, .inr (e c t), by simp, by simp, by simpa using h1, by simp, by simp,
          by simpa using h2, by simpa using h3, ?_⟩
        rw [hz l (e c t) (by rw [hr]; exact fun h => hc h.symm), mul_zero]
        exact mul_nonneg (hnn hvl) (hnn (by simp))
      · refine ⟨.inr (e c t), .inl true, by simp, by simpa using h1, by simp, by simpa using h2,
          by simpa using h3, by simp, by simp, ?_⟩
        rw [hz v (e c t) (fun h => hr h.symm), zero_mul]
        exact mul_nonneg (hnn hvl) (hnn (by simp))

end SimplexAngles
