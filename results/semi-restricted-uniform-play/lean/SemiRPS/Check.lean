import SemiRPS.Basic

/-! # A check on whole numbers that proves a uniform start is not optimal

Vectors `r` with `r v < d v` are numbered by `∑ v, r v * pw v`, where `pw v` is the product of
the earlier `d`. -/

open scoped BigOperators

namespace SemiRPS

/-- `f 0 + ... + f (n-1)` -/
def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.add (sumN n f) (f n)

/-- `p` holds for `0, ..., n-1` -/
def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => bif p n then allN n p else false

lemma sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp [sumN, ih]

lemma allN_iff (n : ℕ) (p : ℕ → Bool) : allN n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    simp only [allN, cond_eq_ite, Nat.lt_succ_iff_lt_or_eq]
    split_ifs with h
    · rw [ih]; constructor
      · rintro H i (hi | rfl); exacts [H i hi, h]
      · exact fun H i hi => H i (.inl hi)
    · simp only [false_iff]; exact fun H => h (H n (.inr rfl))

/-- Entry `i` of a packed table of 32-bit numbers. -/
def tab (T i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul 32 i)) 4294967296

/-- One unit of the tables is `1/unit`. -/
def unit : ℕ := 67108864

/-- The data of a certificate: `beats u v`, the number `d v` of possible uses left of `v`, the
place values `pw`, the bounds `U` and `L`, and the strategies `P` of Rei and `Q` of Norman. -/
structure Cert where
  n : ℕ
  N : ℕ
  rows : List (List ℕ)
  ds : List ℕ
  pws : List ℕ
  U : ℕ
  L : ℕ
  P : ℕ
  Q : ℕ

namespace Cert
variable (c : Cert)

def beats (u v : ℕ) : Bool := Nat.beq ((c.rows.getD u []).getD v 0) 1
def d (v : ℕ) : ℕ := c.ds.getD v 1
def pw (v : ℕ) : ℕ := c.pws.getD v 0
def digit (i v : ℕ) : ℕ := Nat.mod (Nat.div i (c.pw v)) (c.d v)
def p (i v : ℕ) : ℕ := tab c.P (Nat.add (Nat.mul i c.n) v)
def q (i u : ℕ) : ℕ := tab c.Q (Nat.add (Nat.mul i c.n) u)

/-- One more than the points of a round, in units. -/
def gain (u v : ℕ) : ℕ :=
  bif c.beats u v then 134217728 else bif c.beats v u then 0 else 67108864

def okUpper (i : ℕ) : Bool :=
  Nat.beq (sumN c.n (c.p i)) 67108864 &&
  (allN c.n (fun v => bif Nat.beq (c.digit i v) 0 then Nat.beq (c.p i v) 0 else true) &&
  allN c.n (fun u => Nat.ble
    (sumN c.n fun v => Nat.mul (c.p i v) (Nat.add (c.gain u v) (tab c.U (Nat.sub i (c.pw v)))))
    (Nat.mul 67108864 (Nat.add (tab c.U i) 67108864))))

def okLower (i : ℕ) : Bool :=
  Nat.beq (sumN c.n (c.q i)) 67108864 &&
  allN c.n (fun v => bif Nat.beq (c.digit i v) 0 then true else Nat.ble
    (Nat.mul 67108864 (Nat.add (tab c.L i) 67108864))
    (sumN c.n fun u => Nat.mul (c.q i u) (Nat.add (c.gain u v) (tab c.L (Nat.sub i (c.pw v))))))

def okAll : Bool := allN c.N fun i => bif Nat.beq i 0 then true else c.okUpper i && c.okLower i

/-- The option `u` of Norman beats a uniform start from the last vector by more than `a/10000`. -/
def okStart (u a : ℕ) : Bool :=
  Nat.blt
    (Nat.mul c.n (Nat.add (Nat.mul 10000 (Nat.add (tab c.U (c.N - 1)) 67108864))
      (Nat.mul a 67108864)))
    (Nat.mul 10000 (sumN c.n fun v =>
      Nat.add (c.gain u v) (tab c.L (Nat.sub (c.N - 1) (c.pw v)))))

/-- The chart as a relation on `Fin n`. -/
def D (u v : Fin c.n) : Prop := c.beats u v = true

/-- The starting vector. -/
def start (v : Fin c.n) : ℕ := c.d v - 1

/-- The number of a vector. -/
def enc (r : Fin c.n → ℕ) : ℕ := ∑ v, r v * c.pw v

/-- Vectors that the tables cover. -/
def Below (r : Fin c.n → ℕ) : Prop := ∀ v, r v < c.d v

/-- Small facts about the data. -/
structure Good : Prop where
  pw_eq : ∀ v : Fin c.n, c.pw v = ∏ j : Fin v, c.d (Fin.castLE v.2.le j)
  N_eq : c.N = ∏ v : Fin c.n, c.d v
  d_pos : ∀ v : Fin c.n, 1 < c.d v
  L0 : tab c.L 0 = 0

variable {c}

lemma enc_eq (g : c.Good) {r : Fin c.n → ℕ} (h : c.Below r) :
    c.enc r = (finPiFinEquiv (n := fun v : Fin c.n => c.d v) fun v => ⟨r v, h v⟩ : ℕ) := by
  rw [finPiFinEquiv_apply]
  exact Finset.sum_congr rfl fun v _ => by rw [g.pw_eq v]

lemma enc_lt (g : c.Good) {r : Fin c.n → ℕ} (h : c.Below r) : c.enc r < c.N := by
  rw [enc_eq g h, g.N_eq]; exact Fin.is_lt _

lemma digit_enc (g : c.Good) {r : Fin c.n → ℕ} (h : c.Below r) (v : Fin c.n) :
    c.digit (c.enc r) v = r v := by
  have := congrArg Fin.val (congrFun ((finPiFinEquiv (n := fun v : Fin c.n => c.d v)).symm_apply_apply
    fun v => ⟨r v, h v⟩) v)
  rw [enc_eq g h]
  refine Eq.trans ?_ this
  show _ / c.pw v % c.d v = _
  rw [g.pw_eq v]; rfl

lemma enc_sub {r : Fin c.n → ℕ} {v : Fin c.n} (hv : r v ≠ 0) :
    c.enc (r - Pi.single v 1) = c.enc r - c.pw v := by
  have : c.enc r = c.enc (r - Pi.single v 1) + c.pw v := by
    have h1 : ∀ w, r w * c.pw w = (r - Pi.single v 1 : Fin c.n → ℕ) w * c.pw w +
        (Pi.single v (c.pw v) : Fin c.n → ℕ) w := by
      intro w
      by_cases hw : w = v
      · subst hw
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv
        simp [hk, Nat.succ_mul]
      · simp [hw]
    unfold enc
    rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_add_distrib]
    simp
  omega

lemma below_sub {r : Fin c.n → ℕ} (v : Fin c.n) (h : c.Below r) :
    c.Below (r - Pi.single v 1) := fun w => lt_of_le_of_lt (Nat.sub_le _ _) (h w)

lemma enc_ne_zero (g : c.Good) {r : Fin c.n → ℕ} (h : c.Below r) (hr : r ≠ 0) :
    c.enc r ≠ 0 := by
  intro h0
  refine hr (funext fun v => ?_)
  rw [← digit_enc g h v, h0]
  show 0 / _ % _ = 0
  simp

lemma gain_eq (u v : Fin c.n) :
    (c.gain u v : ℝ) = 67108864 * (pay c.D u v + 1) := by
  unfold gain pay D
  cases h1 : c.beats u v <;> cases h2 : c.beats v u <;> simp <;> norm_num

open Classical in
/-- Rei's strategy from the table. -/
noncomputable def rei (c : Cert) (r : Fin c.n → ℕ) (v : Fin c.n) : ℝ :=
  if c.Below r then (c.p (c.enc r) v : ℝ) / 67108864
  else if h : ∃ w, r w ≠ 0 then (Pi.single h.choose 1 : Fin c.n → ℝ) v else 0

open Classical in
/-- Norman's strategy from the table, with the option `u₀` at the start. -/
noncomputable def norman (c : Cert) (u₀ : Fin c.n) (r : Fin c.n → ℕ) (u : Fin c.n) : ℝ :=
  if c.Below r ∧ r ≠ 0 ∧ r ≠ c.start then (c.q (c.enc r) u : ℝ) / 67108864
  else (Pi.single u₀ 1 : Fin c.n → ℝ) u

open Classical in
/-- Norman's strategy from the table. -/
noncomputable def norman' (c : Cert) (u₀ : Fin c.n) (r : Fin c.n → ℕ) (u : Fin c.n) : ℝ :=
  if c.Below r ∧ r ≠ 0 then (c.q (c.enc r) u : ℝ) / 67108864
  else (Pi.single u₀ 1 : Fin c.n → ℝ) u

lemma single_dist {n : ℕ} (w : Fin n) :
    (∀ v, 0 ≤ (Pi.single w 1 : Fin n → ℝ) v) ∧ ∑ v, (Pi.single w 1 : Fin n → ℝ) v = 1 :=
  ⟨fun v => by by_cases h : v = w <;> simp [h], by simp⟩

lemma table_dist {n : ℕ} {f : ℕ → ℕ} (h : sumN n f = 67108864) :
    (∀ v : Fin n, 0 ≤ (f v : ℝ) / 67108864) ∧ ∑ v : Fin n, (f v : ℝ) / 67108864 = 1 := by
  refine ⟨fun v => by positivity, ?_⟩
  rw [sumN_eq] at h
  rw [← Finset.sum_div, ← Nat.cast_sum, h]; norm_num

lemma ok_of (h : c.okAll = true) {i : ℕ} (hi : i < c.N) (h0 : i ≠ 0) :
    c.okUpper i = true ∧ c.okLower i = true := by
  have := (allN_iff _ _).mp h i hi
  have hb : Nat.beq i 0 = false := by
    rw [Bool.eq_false_iff]; intro hh; exact h0 (Nat.eq_of_beq_eq_true hh)
  simpa [hb] using this

lemma isRei (g : c.Good) (h : c.okAll = true) : IsRei c.rei := by
  classical
  intro r hr
  unfold rei
  by_cases hb : c.Below r
  · have hu := (ok_of h (enc_lt g hb) (enc_ne_zero g hb hr)).1
    simp only [okUpper, Bool.and_eq_true] at hu
    obtain ⟨h1, h2, -⟩ := hu
    simp only [hb, ite_true]
    obtain ⟨a, b⟩ := table_dist (Nat.eq_of_beq_eq_true h1)
    refine ⟨a, b, fun v hv => ?_⟩
    have := (allN_iff _ _).mp h2 v v.2
    rw [digit_enc g hb, hv] at this
    have := Nat.eq_of_beq_eq_true (by simpa using this : Nat.beq (c.p (c.enc r) v) 0 = true)
    simp [this]
  · have he : ∃ w, r w ≠ 0 := by
      by_contra hh; push Not at hh; exact hr (funext hh)
    simp only [hb, ite_false, he, dite_eq_left]
    refine ⟨(single_dist _).1, (single_dist _).2, fun v hv => ?_⟩
    have : v ≠ he.choose := fun e => he.choose_spec (e ▸ hv)
    simp [this]

lemma isNorman (g : c.Good) (h : c.okAll = true) (u₀ : Fin c.n) : IsNorman (c.norman u₀) := by
  classical
  intro r
  unfold norman
  by_cases hb : c.Below r ∧ r ≠ 0 ∧ r ≠ c.start
  · have hu := (ok_of h (enc_lt g hb.1) (enc_ne_zero g hb.1 hb.2.1)).2
    simp only [okLower, Bool.and_eq_true] at hu
    simp only [hb, ite_true, ne_eq, not_false_eq_true, and_self]
    exact table_dist (Nat.eq_of_beq_eq_true hu.1)
  · simp only [hb, ite_false]; exact single_dist _

lemma isNorman' (g : c.Good) (h : c.okAll = true) (u₀ : Fin c.n) : IsNorman (c.norman' u₀) := by
  classical
  intro r
  unfold norman'
  by_cases hb : c.Below r ∧ r ≠ 0
  · have hu := (ok_of h (enc_lt g hb.1) (enc_ne_zero g hb.1 hb.2)).2
    simp only [okLower, Bool.and_eq_true] at hu
    simp only [hb, ite_true, ne_eq, not_false_eq_true, and_self]
    exact table_dist (Nat.eq_of_beq_eq_true hu.1)
  · simp only [hb, ite_false]; exact single_dist _

lemma upper (g : c.Good) (h : c.okAll = true) {N : (Fin c.n → ℕ) → Fin c.n → ℝ}
    (hN : IsNorman N) {r : Fin c.n → ℕ} (hr : c.Below r) :
    score c.D r N c.rei ≤ (tab c.U (c.enc r) : ℝ) / 67108864 := by
  refine scoreAux_le hN (isRei g h) c.Below (fun r v => below_sub v)
    (fun r => (tab c.U (c.enc r) : ℝ) / 67108864) (fun r => by positivity) ?_ _ r rfl hr
  intro r hr0 hb u
  obtain ⟨-, r1, rs⟩ := isRei g h r hr0
  have hu := (ok_of h (enc_lt g hb) (enc_ne_zero g hb hr0)).1
  simp only [okUpper, Bool.and_eq_true] at hu
  have h3 := Nat.le_of_ble_eq_true ((allN_iff _ _).mp hu.2.2 u u.2)
  rw [sumN_eq] at h3
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h3
  have h4 : ∑ v : Fin c.n, (c.p (c.enc r) v : ℝ) *
      (c.gain u v + tab c.U (c.enc r - c.pw v)) ≤
      67108864 * (tab c.U (c.enc r) + 67108864) := by exact_mod_cast h3
  have h5 : ∑ v, c.rei r v * (pay c.D u v + (tab c.U (c.enc (r - Pi.single v 1)) : ℝ) / 67108864)
      + ∑ v, c.rei r v = (∑ v : Fin c.n, (c.p (c.enc r) v : ℝ) *
      (c.gain u v + tab c.U (c.enc r - c.pw v))) / 67108864 / 67108864 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hp : c.rei r v = (c.p (c.enc r) v : ℝ) / 67108864 := by simp [rei, hb]
    by_cases hv : r v = 0
    · have h0 := rs v hv
      have : (c.p (c.enc r) v : ℝ) = 0 := by rw [hp] at h0; linarith
      simp [h0, this]
    · rw [enc_sub hv, hp, gain_eq]; ring
  rw [r1] at h5
  linarith

lemma lower (g : c.Good) (h : c.okAll = true) (u₀ : Fin c.n)
    {R : (Fin c.n → ℕ) → Fin c.n → ℝ} (hR : IsRei R) {r : Fin c.n → ℕ} (hr : c.Below r) :
    (tab c.L (c.enc r) : ℝ) / 67108864 ≤ score c.D r (c.norman' u₀) R := by
  refine le_scoreAux (isNorman' g h u₀) hR c.Below (fun r v => below_sub v)
    (fun r => (tab c.L (c.enc r) : ℝ) / 67108864) (by simp [enc, g.L0]) ?_ _ r rfl hr
  intro r hb v hv
  have hr0 : r ≠ 0 := fun e => hv (by simp [e])
  have r1 := (isNorman' g h u₀ r).2
  have hu := (ok_of h (enc_lt g hb) (enc_ne_zero g hb hr0)).2
  simp only [okLower, Bool.and_eq_true] at hu
  have h3 := (allN_iff _ _).mp hu.2 v v.2
  have hd : Nat.beq (c.digit (c.enc r) v) 0 = false := by
    rw [digit_enc g hb, Bool.eq_false_iff]; exact fun hh => hv (Nat.eq_of_beq_eq_true hh)
  rw [hd, Bool.cond_false] at h3
  have h3 := Nat.le_of_ble_eq_true h3
  rw [sumN_eq] at h3
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq] at h3
  have h4 : (67108864 : ℝ) * (tab c.L (c.enc r) + 67108864) ≤ ∑ u : Fin c.n,
      (c.q (c.enc r) u : ℝ) * (c.gain u v + tab c.L (c.enc r - c.pw v)) := by exact_mod_cast h3
  have h5 : ∑ u, c.norman' u₀ r u *
      (pay c.D u v + (tab c.L (c.enc (r - Pi.single v 1)) : ℝ) / 67108864)
      + ∑ u, c.norman' u₀ r u = (∑ u : Fin c.n, (c.q (c.enc r) u : ℝ) *
      (c.gain u v + tab c.L (c.enc r - c.pw v))) / 67108864 / 67108864 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hp : c.norman' u₀ r u = (c.q (c.enc r) u : ℝ) / 67108864 := by simp [norman', hb, hr0]
    rw [enc_sub hv, hp, gain_eq]; ring
  rw [r1] at h5
  linarith

lemma below_start (g : c.Good) : c.Below c.start := fun v => by
  have := g.d_pos v; unfold start; omega

lemma start_pos (g : c.Good) (v : Fin c.n) : 0 < c.start v := by
  have := g.d_pos v; unfold start; omega

/-- If the checks pass, a uniform start costs Rei more than `a/10000`. -/
theorem uniform_costs (g : c.Good) (h : c.okAll = true) (henc : c.enc c.start = c.N - 1)
    (u₀ : Fin c.n) (a : ℕ) (hs : c.okStart u₀ a = true)
    {R : (Fin c.n → ℕ) → Fin c.n → ℝ} (hR : IsRei R)
    (hU : ∀ v, R c.start v = 1 / Fintype.card (Fin c.n)) :
    value c.D c.start + a / 10000 < scoreAgainst c.D c.start R := by
  classical
  have hn : 0 < c.n := lt_of_le_of_lt (Nat.zero_le _) u₀.2
  have hv := value_le (D := c.D) (isRei g h) (isNorman g h u₀) fun N hN =>
    upper g h hN (below_start g)
  refine lt_of_lt_of_le ?_ (score_le_scoreAgainst (isNorman g h u₀) hR c.start)
  obtain ⟨k, hk⟩ : ∃ k, ∑ w, c.start w = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 =>
    (start_pos g u₀).ne'
      ((Finset.sum_eq_zero_iff (s := Finset.univ) (f := c.start)).mp h0 u₀ (Finset.mem_univ _))
  have hstep : (∑ v : Fin c.n, (1 / (c.n : ℝ)) *
      (pay c.D u₀ v + (tab c.L (c.enc c.start - c.pw v) : ℝ) / 67108864)) ≤
      score c.D c.start (c.norman u₀) R := by
    unfold score
    rw [hk, scoreAux]
    refine le_of_le_of_eq ?_ (Finset.sum_eq_single u₀ ?_ ?_).symm
    · refine Finset.sum_le_sum fun v _ => ?_
      have hn1 : c.norman u₀ c.start u₀ = 1 := by simp [norman]
      rw [hn1, hU, one_mul, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsum := sum_sub_single (start_pos g v).ne' hk
      have h1 := lower g h u₀ hR (below_sub v (below_start g))
      rw [enc_sub (start_pos g v).ne'] at h1
      unfold score at h1
      rw [hsum] at h1
      rw [scoreAux_congr hR k _ hsum (N' := c.norman' u₀)]
      · linarith
      · intro r' hr'
        have : r' ≠ c.start := by rintro rfl; omega
        funext u; simp [norman, norman', this]
    · intro u _ hu
      have : c.norman u₀ c.start u = 0 := by simp [norman, hu]
      exact Finset.sum_eq_zero fun v _ => by rw [this]; ring
    · simp
  refine lt_of_lt_of_le ?_ hstep
  have h3 := Nat.le_of_ble_eq_true hs
  rw [sumN_eq] at h3
  simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one] at h3
  rw [← henc] at h3
  have h4 : (c.n : ℝ) * (10000 * (tab c.U (c.enc c.start) + 67108864) + a * 67108864) + 1 ≤
      10000 * ∑ v : Fin c.n, ((c.gain u₀ v : ℝ) + tab c.L (c.enc c.start - c.pw v)) := by
    exact_mod_cast h3
  have h5 : ∑ v : Fin c.n, ((c.gain u₀ v : ℝ) + tab c.L (c.enc c.start - c.pw v)) =
      67108864 * c.n * (∑ v : Fin c.n, (1 / (c.n : ℝ)) *
      (pay c.D u₀ v + (tab c.L (c.enc c.start - c.pw v) : ℝ) / 67108864)) + 67108864 * c.n := by
    have hn' : (c.n : ℝ) ≠ 0 := by positivity
    have : (67108864 : ℝ) * c.n = ∑ _v : Fin c.n, (67108864 : ℝ) := by simp [mul_comm]
    conv_rhs => rw [Finset.mul_sum]; arg 2; rw [this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [gain_eq]; field_simp; ring
  rw [h5] at h4
  have hn' : (0 : ℝ) < c.n := by exact_mod_cast hn
  set X := ∑ v : Fin c.n, (1 / (c.n : ℝ)) *
      (pay c.D u₀ v + (tab c.L (c.enc c.start - c.pw v) : ℝ) / 67108864)
  have h6 : (c.n : ℝ) * (tab c.U (c.enc c.start) / 67108864 + a / 10000) < c.n * X := by
    linarith
  have := lt_of_mul_lt_mul_left h6 hn'.le
  linarith

end Cert

end SemiRPS
