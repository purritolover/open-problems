import FairT.Many

/-! The rule for five or more players is honest. -/

namespace FairT
namespace Many
variable {n : ℕ}

/-! ### Honesty -/

/-- Why a player's share can be below `1/n`. -/
lemma low (hn : 5 ≤ n) {B : Table n} (hB : Asym B) (i : Fin n) (h : f B i < 1 / n) :
    (∃ j, j ≠ i ∧ B i j = false ∧ ∀ k, k ≠ i → k ≠ j → B j k = true) ∨
    (∃ j, Top B j ∧ B j i = true) ∨
    (∃ a b c, Pair B a b c ∧ B a i = true ∧ B b i = true) := by
  have := recip hn
  by_cases hp : ∃ a b c, Pair B a b c
  · obtain ⟨a, b, c, hp⟩ := hp
    rw [f_pair hB hp] at h
    -- the share of a member of the tied pair
    have aux : ∀ a b, Pair B a b c → part B a b c < 1 / n →
        (∃ j, j ≠ a ∧ B a j = false ∧ ∀ k, k ≠ a → k ≠ j → B j k = true) ∨
        (∃ j, Top B j ∧ B j a = true) := by
      rintro a b ⟨h1, h2, h3, h4, h5, h6⟩ h
      unfold part at h
      generalize (1 : ℝ) / n = u at *
      generalize 1 / ((n : ℝ) - 2) = w at *
      by_cases x1 : B b c = true
      · refine Or.inl ⟨b, h1.symm, h4, fun k k1 k2 => ?_⟩
        by_cases k3 : k = c
        · subst k3; exact x1
        · exact (h6 k k1 k2 k3).2
      rw [if_neg x1] at h
      by_cases x2 : B a c = true
      · rw [if_pos x2] at h; linarith
      rw [if_neg x2] at h
      by_cases x3 : B c a = true
      · rw [if_pos x3] at h
        by_cases x4 : B c b = true
        · rw [if_pos x4] at h
          by_cases x5 : Top B c
          · exact Or.inr ⟨c, x5, x3⟩
          · rw [if_neg x5] at h; linarith
        · rw [if_neg x4] at h
          split_ifs at h <;> linarith
      rw [if_neg x3] at h
      by_cases x4 : B c b = true
      · rw [if_pos x4] at h
        by_cases x5 : Full B a b c
        · refine Or.inl ⟨c, h2.symm, by simpa using x2, fun k k1 k2 => ?_⟩
          by_cases k3 : k = b
          · subst k3; exact x4
          · exact x5 k k1 k3 k2
        · rw [if_neg x5] at h; linarith
      · rw [if_neg x4] at h; linarith
    by_cases i1 : i = a
    · subst i1
      rw [V, if_pos rfl] at h
      rcases aux i b hp h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · by_cases i2 : i = b
      · subst i2
        rw [V, if_neg i1, if_pos rfl] at h
        rcases aux i a hp.swap h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · by_cases i3 : i = c
        · subst i3
          have := third_ge hn B a b i
          rw [V, if_neg i1, if_neg i2, if_pos rfl] at h
          linarith
        · obtain ⟨g1, g2⟩ := hp.2.2.2.2.2 i i1 i2 i3
          exact Or.inr (Or.inr ⟨a, b, c, hp, g1, g2⟩)
  · push Not at hp
    by_cases hj : ∃ j, Top B j
    · obtain ⟨j, hj⟩ := hj
      by_cases hi : Top B i
      · rw [f_top hp hj hi] at h; linarith
      · have hij : i ≠ j := by rintro rfl; exact hi hj
        obtain ⟨l, l1, l2, l3⟩ := id hj
        by_cases il : i = l
        · subst il; exact Or.inl ⟨j, hij.symm, l2, fun k k1 k2 => l3 k k2 k1⟩
        · exact Or.inr (Or.inl ⟨j, hj, l3 i hij il⟩)
    · push Not at hj
      rw [f_base hp hj] at h; linarith

/-- Raising `i` keeps every row except those of `i` and `j`, and `j` only gets worse. -/
lemma _root_.FairT.Raise.of_beats {B B' : Table n} {i j : Fin n} (h : Raise B B' i j) {x y : Fin n}
    (hx : x ≠ i) (h' : B' x y = true) : B x y = true := by
  by_cases e : x = j ∧ y = i
  · obtain ⟨rfl, rfl⟩ := e; exact h.down h'
  · rw [← h.same x y (fun h => hx h.1) e]; exact h'

lemma _root_.FairT.Raise.other {B B' : Table n} {i j : Fin n} (h : Raise B B' i j) {x y : Fin n}
    (hx : x ≠ i) (hy : y ≠ i) : B' x y = B x y :=
  h.same x y (fun h => hx h.1) (fun h => hy h.2)

lemma _root_.FairT.Raise.mine {B B' : Table n} {i j : Fin n} (h : Raise B B' i j) {y : Fin n}
    (h' : B i y = true) : B' i y = true := by
  by_cases e : y = j
  · subst e; exact h.up h'
  · rw [h.same i y (fun h => e h.2) (fun g => h.ne g.1)]; exact h'

/-- If `x ≠ i` is at the top after `i` was raised, it was at the top before. -/
lemma _root_.FairT.Raise.top {B B' : Table n} (hB : Asym B) {i j : Fin n} (h : Raise B B' i j) {x : Fin n}
    (hx : x ≠ i) (hxi : B' x i = true) (h' : Top B' x) : Top B x := by
  obtain ⟨l, l1, l2, l3⟩ := h'
  by_cases li : l = i
  · subst li
    have := h.of_beats hx hxi
    exact ⟨l, l1, hB _ _ this, fun k k1 k2 => h.of_beats hx (l3 k k1 k2)⟩
  exact ⟨l, l1, by rw [← h.other li hx]; exact l2, fun k k1 k2 => h.of_beats hx (l3 k k1 k2)⟩

lemma third_mono (hn : 5 ≤ n) {B B' : Table n} (hB : Asym B) (hB' : Asym B') {i j a b : Fin n}
    (h : Raise B B' i j) (hp : Pair B a b i) (hp' : Pair B' a b i) :
    third B a b i ≤ third B' a b i := by
  have := recip hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have m1 := fun y => h.mine (y := y)
  have d1 := h.of_beats (y := i) h2
  have d2 := h.of_beats (y := i) h3
  have hF : Full B a b i → Full B' a b i := fun g k k1 k2 k3 => m1 k (g k k1 k2 k3)
  have hT : Top B i → Top B' i := by
    rintro ⟨l, l1, l2, l3⟩
    refine ⟨l, l1, ?_, fun k k1 k2 => m1 k (l3 k k1 k2)⟩
    by_contra hc
    have := h.of_beats l1 (by simpa using hc)
    simp_all
  have hFT : B' i a = true → B' i b = true → Full B' a b i → Top B' i := fun g1 g2 g3 =>
    ⟨a, h2, hB' _ _ g1, fun k k1 k2 => by
      by_cases k3 : k = b
      · subst k3; exact g2
      · exact g3 k k2 k3 k1⟩
  by_cases both : B a i = true ∧ B b i = true
  · have : third B a b i = 1 / ((n : ℝ) - 2) := by rw [third, if_pos both]
    rw [this]; exact third_ge hn B' a b i
  have both' : ¬(B' a i = true ∧ B' b i = true) := fun g => both ⟨d1 g.1, d2 g.2⟩
  by_cases win : B i a = true ∧ B i b = true
  · have win' : B' i a = true ∧ B' i b = true := ⟨m1 _ win.1, m1 _ win.2⟩
    simp only [third, if_neg both, if_neg both', if_pos win, if_pos win']
    by_cases t : Top B i
    · rw [if_pos t, if_pos (hT t)]
    · rw [if_neg t, two_div]; split_ifs <;> linarith
  by_cases win' : B' i a = true ∧ B' i b = true
  · simp only [third, if_neg both, if_neg both', if_neg win, if_pos win']
    by_cases r : Full B a b i
    · rw [if_pos (hFT win'.1 win'.2 (hF r))]; split_ifs <;> norm_num
    · rw [if_neg (fun g => r g.1), two_div]; split_ifs <;> linarith
  · simp only [third, if_neg both, if_neg both', if_neg win, if_neg win']
    have nb : ∀ x, x ≠ i → B x i = false → B' x i = false := by
      intro x hx g
      by_contra hc
      have := h.of_beats hx (by simpa using hc); simp_all
    by_cases g : Full B a b i ∧
        ((B i a = true ∧ B b i = false) ∨ (B i b = true ∧ B a i = false))
    · rw [if_pos g, if_pos ⟨hF g.1, g.2.imp (fun u => ⟨m1 _ u.1, nb _ h3 u.2⟩)
        (fun u => ⟨m1 _ u.1, nb _ h2 u.2⟩)⟩]
    · rw [if_neg g]; split_ifs <;> norm_num

lemma part_mono (hn : 5 ≤ n) {B B' : Table n} (hB : Asym B) (hB' : Asym B') {i b c : Fin n}
    (h : Raise B B' i c) (hp : Pair B i b c) : part B i b c ≤ part B' i b c := by
  have := recip hn
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  have e1 : B' b c = B b c := h.other h1.symm h2.symm
  have e2 : B' c b = B c b := h.other h2.symm h1.symm
  have hF : Full B' i b c ↔ Full B i b c := by
    constructor <;> intro g k k1 k2 k3
    · rw [← h.other h2.symm k1]; exact g k k1 k2 k3
    · rw [h.other h2.symm k1]; exact g k k1 k2 k3
  have hT : B' c i = true → Top B' c → Top B c := fun g => h.top hB h2.symm g
  have hA := hB i c
  have hA' := hB' i c
  have hb := hB b c
  have m1 := h.up
  have m2 := h.down
  have hFT : B c i = true → B c b = true → Full B i b c → Top B c := fun g1 g2 g3 =>
    ⟨i, h2, hB _ _ g1, fun k k1 k2 => by
      by_cases k3 : k = b
      · subst k3; exact g2
      · exact g3 k k2 k3 k1⟩
  clear h6
  unfold part
  generalize (1 : ℝ) / n = u at *
  generalize 1 / ((n : ℝ) - 2) = w at *
  obtain ⟨w1, w2, w3, w4⟩ := this
  by_cases t : Top B c <;> by_cases t' : Top B' c <;> by_cases r : Full B i b c <;>
  cases x1 : B i c <;> cases x2 : B b c <;> cases x3 : B c i <;> cases x4 : B c b <;>
  cases y1 : B' i c <;> cases y3 : B' c i <;>
  simp_all <;> linarith

lemma not_top_le (hn : 5 ≤ n) {B B' : Table n} (hB : Asym B) (hB' : Asym B') {i j : Fin n}
    (h : Raise B B' i j) (hp : ∀ a b c, ¬Pair B a b c) (ht : ∀ j, ¬Top B j) :
    f B i ≤ f B' i := by
  rw [f_base hp ht]
  by_contra hc
  push Not at hc
  rcases low hn hB' i hc with ⟨x, x1, x2, x3⟩ | ⟨x, x1, x2⟩ | ⟨a, b, c, x1, x2, x3⟩
  · refine ht x ⟨i, x1.symm, ?_, fun k k1 k2 => h.of_beats x1 (x3 k k2 k1)⟩
    by_contra hc
    have := h.mine (y := x) (by simpa using hc)
    simp_all
  · have hx : x ≠ i := by rintro rfl; have := hB' _ _ x2; simp_all
    exact ht x (h.top hB hx x2 x1)
  · have ha : a ≠ i := by rintro rfl; have := hB' _ _ x2; simp_all
    have hb : b ≠ i := by rintro rfl; have := hB' _ _ x3; simp_all
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := x1
    refine hp a b c ⟨g1, g2, g3, ?_, ?_, fun k k1 k2 k3 =>
      ⟨h.of_beats ha (g6 k k1 k2 k3).1, h.of_beats hb (g6 k k1 k2 k3).2⟩⟩
    · rw [← h.other ha hb]; exact g4
    · rw [← h.other hb ha]; exact g5

/-- `i`, tied with `b` at the top, improves against `b`. -/
lemma pair_break (hn : 5 ≤ n) {B B' : Table n} (hB : Asym B) (hB' : Asym B') {i b c : Fin n}
    (h : Raise B B' i b) (hp : Pair B i b c) : f B i ≤ f B' i := by
  have hr := recip hn
  by_cases hib : B' i b = true
  swap
  · -- nothing changed
    have hbi : B' b i = false := by
      by_contra hc
      have := h.down (by simpa using hc)
      have := hp.2.2.2.2.1
      simp_all
    have : B' = B := by
      funext x y
      by_cases e1 : x = i ∧ y = b
      · obtain ⟨rfl, rfl⟩ := e1; rw [hp.2.2.2.1]; simpa using hib
      · by_cases e2 : x = b ∧ y = i
        · obtain ⟨rfl, rfl⟩ := e2; rw [hp.2.2.2.2.1]; exact hbi
        · exact h.same x y e1 e2
    rw [this]
  rw [f_pair hB hp, V, if_pos rfl]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hp
  have hbi := hB' _ _ hib
  have ic : B' i c = B i c := h.same i c (fun g => h3 g.2.symm) (fun g => h1 g.1)
  have ci : B' c i = B c i := h.same c i (fun g => h2 g.1.symm) (fun g => h3 g.1.symm)
  have bc : B' b c = B b c := h.other h1.symm h2.symm
  have cb : B' c b = B c b := h.other h2.symm h1.symm
  have iF : ∀ k, k ≠ i → k ≠ c → B' i k = true := by
    intro k k1 k2
    by_cases k3 : k = b
    · subst k3; exact hib
    · exact h.mine (h6 k k1 k3 k2).1
  have bF : ∀ k, k ≠ i → k ≠ b → k ≠ c → B' b k = true := by
    intro k k1 k2 k3
    rw [h.other h1.symm k1]; exact (h6 k k1 k2 k3).2
  have cF : ∀ k, k ≠ i → B' c k = B c k := fun k hk => h.other h2.symm hk
  by_cases x1 : B b c = true
  · rw [part, if_pos x1]; exact f_nonneg hn hB' i
  by_cases x3 : B c i = true
  · -- `c` beats `i`
    have x2 := hB _ _ x3
    have key : (part B i b c = 1 / n ∧ ¬(Top B c ∧ B c b = true) ∧
        ¬(Full B i b c ∧ B c b = false)) ∨ part B i b c = 0 ∨
        (part B i b c = 1 / 3 ∧ Full B i b c ∧ B c b = false) := by
      rw [part, if_neg x1, if_neg (by simp [x2]), if_pos x3]
      by_cases x4 : B c b = true
      · rw [if_pos x4]
        by_cases x5 : Top B c
        · rw [if_pos x5]; exact Or.inr (Or.inl rfl)
        · rw [if_neg x5]; exact Or.inl ⟨rfl, fun g => x5 g.1, by simp [x4]⟩
      · rw [if_neg x4]
        by_cases x5 : Full B i b c
        · rw [if_pos x5]; exact Or.inr (Or.inr ⟨rfl, x5, by simpa using x4⟩)
        · rw [if_neg x5]; exact Or.inl ⟨rfl, fun g => x4 g.2, fun g => x5 g.1⟩
    rcases key with ⟨hk, hct⟩ | hk | ⟨hk, hF, hcb⟩
    · -- share `1/n`
      rw [hk]
      by_contra hc
      push Not at hc
      have beatsi : ∀ x, x ≠ i → B' i x = false → x = c := by
        intro x x1 x2
        by_contra hx
        have := iF x x1 hx; simp_all
      have topc : ¬Top B' c := by
        rintro ⟨l, l1, l2, l3⟩
        have hT := h.top hB h2.symm (by rw [ci]; exact x3) ⟨l, l1, l2, l3⟩
        by_cases hcb : B c b = true
        · exact hct.1 ⟨hT, hcb⟩
        · refine hct.2 ⟨fun k k1 k2 k3 => ?_, by simpa using hcb⟩
          have : l = b := by
            by_contra hl
            have := l3 b h3 (Ne.symm hl)
            rw [cb] at this; exact hcb this
          subst this
          rw [← cF k k1]; exact l3 k k3 k2
      rcases low hn hB' i hc with ⟨x, y1, y2, y3⟩ | ⟨x, y1, y2⟩ | ⟨a, b', c', y1, y2, y3⟩
      · have hx := beatsi x y1 y2
        rw [hx] at y2 y3
        exact topc ⟨i, h2, y2, fun k k1 k2 => y3 k k2 k1⟩
      · have hx : x ≠ i := by rintro rfl; have := hB' _ _ y2; simp_all
        rw [beatsi x hx (hB' _ _ y2)] at y1
        exact topc y1
      · have ha : a ≠ i := by rintro rfl; have := hB' _ _ y2; simp_all
        have hb : b' ≠ i := by rintro rfl; have := hB' _ _ y3; simp_all
        exact y1.1 ((beatsi a ha (hB' _ _ y2)).trans (beatsi b' hb (hB' _ _ y3)).symm)
    · rw [hk]; exact f_nonneg hn hB' i
    · -- `b` and `c` are now the tied pair
      rw [hk]
      have hp' : Pair B' b c i := ⟨h3, h1.symm, h2.symm, by rw [bc]; simpa using x1,
        by rw [cb]; exact hcb, fun k k1 k2 k3 => ⟨bF k k3 k1 k2, by
          rw [cF k k3]; exact hF k k3 k1 k2⟩⟩
      rw [f_pair hB' hp', V, if_neg h1, if_neg h2, if_pos rfl]
      unfold third
      rw [if_neg (by simp [hbi]), if_neg (by simp [ic, x2])]
      split_ifs <;> norm_num
  · -- `c` does not beat `i`, so `i` is at the top
    have x3' : B c i = false := by simpa using x3
    have hT : Top B' i := ⟨c, h2.symm, by rw [ci]; exact x3', fun k k1 k2 => iF k k1 k2⟩
    by_cases hq : ∃ a' b' c', Pair B' a' b' c'
    swap
    · push Not at hq
      rw [f_top hq hT hT]
      unfold part
      split_ifs <;> linarith
    obtain ⟨a', b', c', hq⟩ := hq
    have ple : part B i b c ≤ 2 / 3 := by unfold part; split_ifs <;> linarith
    have noloss : ∀ x, x ≠ i → B' x i = false := by
      intro x hx
      by_cases xc : x = c
      · subst xc; rw [ci]; exact x3'
      · exact hB' _ _ (iF x hx xc)
    have inpair : ∀ b' c', Pair B' i b' c' → part B i b c ≤ f B' i := by
      intro b' c' hq
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := id hq
      have e : b' = c := by
        by_contra hc
        have := iF b' q1.symm hc; simp_all
      subst e
      rw [f_pair hB' hq, V, if_pos rfl]
      have ic' := iF c' q2.symm q3.symm
      by_cases g : B' b' c' = true
      · -- then `c` beats everybody but `i`, and `i` had nothing before
        have all : ∀ k, k ≠ i → k ≠ b' → B b' k = true := by
          intro k k1 k2
          rw [← cF k k1]
          by_cases k3 : k = c'
          · subst k3; exact g
          · exact (q6 k k1 k2 k3).2
        have : part B i b b' = 0 := by
          have g1 := all b h1.symm h3
          have g2 : Full B i b b' := fun k k1 _ k3 => all k k1 k3
          have g3 : B i b' = false := by rw [← ic]; exact q4
          simp [part, x1, x3, g1, g2, g3]
        rw [this]; exact part_nonneg hn B' i b' c'
      · have : part B' i b' c' = 2 / 3 := by rw [part, if_neg g, if_pos ic']
        rw [this]; exact ple
    by_cases e1 : i = a'
    · subst e1; exact inpair _ _ hq
    by_cases e2 : i = b'
    · subst e2; exact inpair _ _ hq.swap
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := id hq
    by_cases e3 : i = c'
    · subst e3
      rw [f_pair hB' hq, V, if_neg e1, if_neg e2, if_pos rfl]
      refine le_trans ple ?_
      have n1 := noloss a' q2
      have n2 := noloss b' q3
      unfold third
      rw [if_neg (by simp [n1])]
      by_cases w : B' i a' = true ∧ B' i b' = true
      · have : Top B' i := hT
        rw [if_pos w, if_pos this]; norm_num
      · rw [if_neg w, if_pos]
        have F : (B' i a' = true ∧ b' = c) ∨ (B' i b' = true ∧ a' = c) := by
          by_cases r1 : a' = c
          · exact Or.inr ⟨iF b' q3 fun r => q1 (r1.trans r.symm), r1⟩
          · by_cases r2 : b' = c
            · exact Or.inl ⟨iF a' q2 r1, r2⟩
            · exact absurd ⟨iF a' q2 r1, iF b' q3 r2⟩ w
        rcases F with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · exact ⟨fun k k1 k2 k3 => iF k k3 (r2 ▸ k2), Or.inl ⟨r1, n2⟩⟩
        · exact ⟨fun k k1 k2 k3 => iF k k3 (r2 ▸ k1), Or.inr ⟨r1, n1⟩⟩
    · have := (q6 i e1 e2 e3).1
      rw [noloss a' (Ne.symm e1)] at this; simp at this

theorem f_mono (hn : 5 ≤ n) {B B' : Table n} (hB : Asym B) (hB' : Asym B') {i j : Fin n}
    (h : Raise B B' i j) : f B i ≤ f B' i := by
  have hr := recip hn
  by_cases hp : ∃ a b c, Pair B a b c
  · obtain ⟨a, b, c, hp⟩ := hp
    have hp0 := hp
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
    -- if `a` and `b` beat everybody except `i`, they still do
    have entitled : ∀ d, i ≠ a → i ≠ b →
        (∀ k, k ≠ a → k ≠ b → k ≠ d → B a k = true ∧ B b k = true) → d = i →
        Pair B' a b i := by
      rintro d ia ib g rfl
      refine ⟨h1, ia.symm, ib.symm, ?_, ?_, fun k k1 k2 k3 => ?_⟩
      · rw [h.other ia.symm ib.symm]; exact h4
      · rw [h.other ib.symm ia.symm]; exact h5
      · rw [h.other ia.symm k3, h.other ib.symm k3]; exact g k k1 k2 k3
    -- the share of a member of the tied pair
    have member : ∀ b, Pair B i b c → f B i ≤ f B' i := by
      intro b hp
      by_cases jb : j = b
      · subst jb; exact pair_break hn hB hB' h hp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hp
      have hp' : Pair B' i b c := by
        refine ⟨h1, h2, h3, ?_, ?_, fun k k1 k2 k3 => ⟨h.mine (h6 k k1 k2 k3).1, ?_⟩⟩
        · rw [h.same i b (fun g => jb g.2.symm) (fun g => h1 g.2.symm)]; exact h4
        · rw [h.same b i (fun g => h1 g.1.symm) (fun g => jb g.1.symm)]; exact h5
        · rw [h.other h1.symm k1]; exact (h6 k k1 k2 k3).2
      rw [f_pair hB hp, f_pair hB' hp', V, V, if_pos rfl, if_pos rfl]
      by_cases jc : j = c
      · subst jc; exact part_mono hn hB hB' h hp
      · -- `i` already beat `j`, so nothing changed
        have hij := (h6 j h.ne.symm jb jc).1
        have : B' = B := by
          funext x y
          by_cases e1 : x = i ∧ y = j
          · obtain ⟨rfl, rfl⟩ := e1; rw [hij, h.up hij]
          · by_cases e2 : x = j ∧ y = i
            · obtain ⟨rfl, rfl⟩ := e2; rw [hB _ _ hij, hB' _ _ (h.up hij)]
            · exact h.same x y e1 e2
        rw [this]
    by_cases ia : i = a
    · subst ia; exact member b hp0
    by_cases ib : i = b
    · subst ib; exact member a hp0.swap
    by_cases ic : i = c
    · subst ic
      have hp' := entitled i ia ib h6 rfl
      rw [f_pair hB hp0, f_pair hB' hp', V, V, if_neg ia, if_neg ib, if_pos rfl, if_neg ia,
        if_neg ib, if_pos rfl]
      exact third_mono hn hB hB' h hp0 hp'
    · rw [f_pair hB hp0, V, if_neg ia, if_neg ib, if_neg ic]
      split_ifs with hc
      · have hp' := entitled i ia ib (fun k k1 k2 _ => by
          by_cases k3 : k = c
          · subst k3; exact hc
          · exact h6 k k1 k2 k3) rfl
        rw [f_pair hB' hp', V, if_neg ia, if_neg ib, if_pos rfl]
        exact third_ge hn B' a b i
      · exact f_nonneg hn hB' i
  · push Not at hp
    by_cases hj : ∃ j, Top B j
    swap
    · push Not at hj; exact not_top_le hn hB hB' h hp hj
    obtain ⟨t, ht⟩ := hj
    by_cases hi : Top B i
    swap
    · rw [f_not_top hp ht hi]; exact f_nonneg hn hB' i
    -- `i` was at the top and still is, and no tied pair appears
    obtain ⟨l, l1, l2, l3⟩ := id hi
    have hl' : B' l i = false := by
      by_contra hc
      have := h.of_beats l1 (by simpa using hc); simp_all
    have hi' : Top B' i := ⟨l, l1, hl', fun k k1 k2 => h.mine (l3 k k1 k2)⟩
    have never : ∀ x, x ≠ i → B' x i = false := by
      intro x hx
      by_cases xl : x = l
      · subst xl; exact hl'
      · exact hB' _ _ (h.mine (l3 x hx xl))
    have pairi : ∀ b c, ¬Pair B' i b c := by
      rintro b c ⟨h1, h2, h3, h4, h5, h6⟩
      have bl : l = b := by
        by_contra hc
        have := h.mine (l3 b h1.symm (Ne.symm hc)); simp_all
      subst bl
      refine hp i l c ⟨h1, h2, h3, ?_, l2, fun k k1 k2 k3 => ⟨l3 k k1 k2, ?_⟩⟩
      · by_contra hc
        have := h.mine (y := l) (by simpa using hc); simp_all
      · rw [← h.other l1 k1]; exact (h6 k k1 k2 k3).2
    have hp' : ∀ a b c, ¬Pair B' a b c := by
      intro a b c hq
      have ia : i ≠ a := by rintro rfl; exact pairi _ _ hq
      have ib : i ≠ b := by rintro rfl; exact pairi _ _ hq.swap
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
      by_cases ic : i = c
      · subst ic
        refine hp a b i ⟨h1, h2, h3, ?_, ?_, fun k k1 k2 k3 => ?_⟩
        · rw [← h.other ia.symm ib.symm]; exact h4
        · rw [← h.other ib.symm ia.symm]; exact h5
        · rw [← h.other ia.symm k3, ← h.other ib.symm k3]; exact h6 k k1 k2 k3
      · have := (h6 i ia ib ic).1
        rw [never a ia.symm] at this; simp at this
    rw [f_top hp ht hi, f_top hp' hi' hi']

/-- The rule for `n ≥ 5` players. -/
noncomputable def rule (hn : 5 ≤ n) : Rule n where
  f := f
  nonneg _ hB k := f_nonneg hn hB k
  sum _ hB := f_sum hn hB
  relabel _ hB τ k := f_relabel hB τ k
  mono _ _ hB hB' _ _ h := f_mono hn hB hB' h

end Many
end FairT
