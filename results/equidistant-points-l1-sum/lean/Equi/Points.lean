import Equi.Fix
/-! From the split to points in Euclidean space, and the main theorem. -/
open Finset
namespace Equi
variable {M : ℕ} [NeZero M]

/-- `k ↦ √l_k (cos + sin)(2πjk/M)` with `l_k = -T(u²)(k)/(2M)`. -/
noncomputable def emb (S : Finset (ZMod M)) (u : ZMod M → ℝ) (j : ZMod M) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun k => √(-(T (fun j => u j ^ 2) k) / (2 * M)) * (co (j * (k : ZMod M)) + si (j * (k : ZMod M)))

lemma sum_odd {S : Finset (ZMod M)} (hs : ∀ k ∈ S, -k ∈ S) {h : ZMod M → ℝ}
    (ho : ∀ k, h (-k) = - h k) : ∑ k ∈ S, h k = 0 := by
  have : ∑ k ∈ S, h k = ∑ k ∈ S, h (-k) :=
    sum_nbij' (fun k => -k) (fun k => -k) hs hs (by simp) (by simp) (by simp)
  simp only [ho, sum_neg_distrib] at this; linarith

lemma sq_expand {u : ZMod M → ℝ} (he : Even' u) (h0 : u 0 = 0) {S : Finset (ZMod M)}
    (hS : ∀ k, k ≠ 0 → k ∉ S → T (fun j => u j ^ 2) k = 0) (h0S : 0 ∉ S) (j : ZMod M) :
    u j ^ 2 = ∑ k ∈ S, -(T (fun j => u j ^ 2) k) / M * (1 - co (j * k)) := by
  have hM := (Mpos (M := M)).ne'
  have he2 : Even' fun j => u j ^ 2 := fun j => by simp only [he j]
  have h1 := T_T he2 j
  have h2 := T_T he2 0
  rw [T_zero] at h2
  simp only [h0] at h2
  have h3 : u j ^ 2 = ∑ k, -(T (fun j => u j ^ 2) k) / M * (1 - co (j * k)) := by
    have : ∑ k, -(T (fun j => u j ^ 2) k) / M * (1 - co (j * k))
       = (T (T fun j => u j ^ 2) j - ∑ k, T (fun j => u j ^ 2) k) / M := by
      rw [T, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm k j]; ring
    rw [this, h1, h2]; field_simp; ring
  rw [h3]; symm
  refine sum_subset (subset_univ S) fun k _ hk => ?_
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp [hS k hk0 hk]

variable {S : Finset (ZMod M)} {u : ZMod M → ℝ}

lemma emb_dist (hs : ∀ k ∈ S, -k ∈ S) (he : Even' u) (h0 : u 0 = 0) (hn : ∀ j, 0 ≤ u j)
    (hT : ∀ k, k ≠ 0 → T (fun j => u j ^ 2) k ≤ 0)
    (hS : ∀ k, k ≠ 0 → k ∉ S → T (fun j => u j ^ 2) k = 0) (h0S : 0 ∉ S) (i j : ZMod M) :
    ‖emb S u i - emb S u j‖ = u (i - j) := by
  have hM := Mpos (M := M)
  rw [← sq_eq_sq₀ (norm_nonneg _) (hn _), EuclideanSpace.norm_sq_eq, sq_expand he h0 hS h0S]
  set l : ZMod M → ℝ := fun k => -(T (fun j => u j ^ 2) k) / (2 * M) with hl
  have hle : ∀ k, l (-k) = l k := fun k => by simp only [hl, T_even _ k]
  have hodd := sum_odd hs (h := fun k => l k * (2 * (co (i * k) * si (i * k) + co (j * k) * si (j * k)
      - co (i * k) * si (j * k) - si (i * k) * co (j * k)))) (fun k => by
        simp only [hle, mul_neg, co_neg, si_neg]; ring)
  rw [← add_zero (∑ k ∈ S, _), ← hodd, ← sum_add_distrib, ← sum_coe_sort S]
  refine sum_congr rfl fun k _ => ?_
  have hk : (k : ZMod M) ≠ 0 := fun h => h0S (h ▸ k.2)
  have hlk : 0 ≤ l k := div_nonneg (by linarith [hT k hk]) (by positivity)
  have e : -(T (fun j => u j ^ 2) k) / M = 2 * l k := by simp only [hl]; field_simp
  simp only [emb, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← mul_sub, mul_pow, Real.sq_sqrt hlk, e, sub_mul, co_sub]
  linear_combination l k * (co_sq_add (i * (k : ZMod M)) + co_sq_add (j * (k : ZMod M)))

lemma emb_norm (hs : ∀ k ∈ S, -k ∈ S) (h0 : u 0 = 0) (he : Even' u)
    (hT : ∀ k, k ≠ 0 → T (fun j => u j ^ 2) k ≤ 0)
    (hS : ∀ k, k ≠ 0 → k ∉ S → T (fun j => u j ^ 2) k = 0) (h0S : 0 ∉ S) (i : ZMod M) :
    ‖emb S u i‖ ^ 2 = (∑ j, u j ^ 2) / (2 * M) := by
  have hM := Mpos (M := M)
  rw [EuclideanSpace.norm_sq_eq]
  set l : ZMod M → ℝ := fun k => -(T (fun j => u j ^ 2) k) / (2 * M) with hl
  have hle : ∀ k, l (-k) = l k := fun k => by simp only [hl, T_even _ k]
  have hodd := sum_odd hs (h := fun k => l k * (2 * (co (i * k) * si (i * k)))) (fun k => by
        simp only [hle, mul_neg, co_neg, si_neg])
  have h1 : ∑ k : S, ‖emb S u i k‖ ^ 2 = ∑ k ∈ S, l k := by
    rw [← add_zero (∑ k ∈ S, l k), ← hodd, ← sum_add_distrib, ← sum_coe_sort S]
    refine sum_congr rfl fun k _ => ?_
    have hk : (k : ZMod M) ≠ 0 := fun h => h0S (h ▸ k.2)
    have hlk : 0 ≤ l k := div_nonneg (by linarith [hT k hk]) (by positivity)
    simp only [emb, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt hlk]
    linear_combination l k * co_sq_add (i * (k : ZMod M))
  have he2 : Even' fun j => u j ^ 2 := fun j => by simp only [he j]
  have h2 := T_T he2 0
  rw [T_zero] at h2
  have h3 : ∑ k ∈ S, T (fun j => u j ^ 2) k = - ∑ j, u j ^ 2 := by
    have : ∑ k ∈ insert 0 S, T (fun j => u j ^ 2) k = 0 := by
      rw [sum_subset (subset_univ _), h2]
      · simp [h0]
      · intro k _ hk; rw [mem_insert, not_or] at hk; exact hS k hk.1 hk.2
    rw [sum_insert h0S, T_zero] at this; linarith
  rw [h1]; simp only [hl]; rw [← sum_div, sum_neg_distrib, h3, neg_neg]

/-- A symmetric set of `2e` nonzero residues. -/
lemma exists_sym (e : ℕ) (h : 2 * e < M) :
    ∃ X : Finset (ZMod M), 0 ∉ X ∧ (∀ k ∈ X, -k ∈ X) ∧ X.card = 2 * e := by
  have inj : ∀ i ∈ Icc 1 e, ∀ j ∈ Icc 1 e, (i : ZMod M) = j → i = j := by
    intro i hi j hj hij
    rw [mem_Icc] at hi hj
    rw [ZMod.natCast_eq_natCast_iff] at hij
    exact Nat.ModEq.eq_of_lt_of_lt hij (by omega) (by omega)
  have ne : ∀ i ∈ Icc 1 e, ∀ j ∈ Icc 1 e, (i : ZMod M) ≠ -(j : ZMod M) := by
    intro i hi j hj hij
    rw [mem_Icc] at hi hj
    have : ((i + j : ℕ) : ZMod M) = 0 := by push_cast; rw [hij]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this; omega
  have n0 : ∀ i ∈ Icc 1 e, (i : ZMod M) ≠ 0 := by
    intro i hi h0
    rw [mem_Icc] at hi
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0; omega
  refine ⟨(Icc 1 e).image (fun i : ℕ => (i : ZMod M)) ∪ (Icc 1 e).image (fun i : ℕ => -(i : ZMod M)), ?_, ?_, ?_⟩
  · simp only [mem_union, mem_image, not_or, not_exists, not_and, neg_eq_zero]
    exact ⟨n0, n0⟩
  · intro k hk
    simp only [mem_union, mem_image] at hk ⊢
    rcases hk with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, by simp⟩
  · rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro i hi j hj hij; exact inj i hi j hj (neg_injective hij)
    · intro i hi j hj hij; exact inj i hi j hj hij
    · rw [disjoint_left]
      intro k hk hk'
      simp only [mem_image] at hk hk'
      obtain ⟨i, hi, rfl⟩ := hk
      obtain ⟨j, hj, h⟩ := hk'
      exact ne i hi j hj h.symm

/-- `M = 2e + b + 1` points in `ℝ^{2e} × ℝ^b`, on a product of two centred spheres. -/
lemma config (br : Brouwer) (e b : ℕ) (hb : 1 ≤ b) (hM : M = 2 * e + b + 1) :
    ∃ (X Y : Finset (ZMod M)) (x : ZMod M → EuclideanSpace ℝ X) (y : ZMod M → EuclideanSpace ℝ Y)
      (s r : ℝ), X.card = 2 * e ∧ Y.card = b ∧ 0 ≤ s ∧ 0 ≤ r ∧ s + r ≤ 1 ∧
      (∀ i, ‖x i‖ = s) ∧ (∀ i, ‖y i‖ = r) ∧ ∀ i j, i ≠ j → ‖x i - x j‖ + ‖y i - y j‖ = 1 := by
  obtain ⟨X, h0X, hs, hc⟩ := exists_sym (M := M) e (by omega)
  let Y : Finset (ZMod M) := univ.filter fun k => k ≠ 0 ∧ k ∉ X
  have hY : ∀ k, k ∈ Y ↔ k ≠ 0 ∧ k ∉ X := fun k => by simp [Y]
  have h0Y : 0 ∉ Y := by simp [hY]
  have hsY : ∀ k ∈ Y, -k ∈ Y := by
    intro k hk; rw [hY] at hk ⊢
    exact ⟨neg_ne_zero.2 hk.1, fun h => hk.2 (by simpa using hs _ h)⟩
  have hYc : Y.card = b := by
    have : Y = (insert 0 X)ᶜ := by ext k; simp [hY]
    rw [this, card_compl, card_insert_of_notMem h0X, hc, ZMod.card]; omega
  obtain ⟨p, q, H⟩ : ∃ p q, Split X p q := by
    rcases X.eq_empty_or_nonempty with hX | hX
    · subst hX; exact ⟨_, _, split_empty⟩
    · refine exists_split br X (by omega) h0X hs hX ?_
      obtain ⟨k, hk⟩ : Y.Nonempty := card_pos.1 (by omega)
      exact ⟨k, (hY k).1 hk⟩
  have hqS : ∀ k, k ≠ 0 → k ∉ Y → T (fun j => q j ^ 2) k = 0 := by
    intro k hk h; rw [hY] at h; push Not at h; exact H.qX k (h hk)
  have hM0 := Mpos (M := M)
  refine ⟨X, Y, emb X p, emb Y q, √((∑ j, p j ^ 2) / (2 * M)), √((∑ j, q j ^ 2) / (2 * M)), hc, hYc,
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have h1 : ∑ j, p j ^ 2 + ∑ j, q j ^ 2 ≤ M := by
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _j : ZMod M, (1 : ℝ) := sum_le_sum fun j _ => by
            by_cases hj : j = 0
            · rw [hj, H.p0, H.q0]; norm_num
            · nlinarith [H.sum j hj, H.pn j, H.qn j, mul_nonneg (H.pn j) (H.qn j)]
        _ = M := by simp [ZMod.card]
    have a1 := Real.sq_sqrt (div_nonneg (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (p j)) (by positivity : (0:ℝ) ≤ 2 * M))
    have a2 := Real.sq_sqrt (div_nonneg (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (q j)) (by positivity : (0:ℝ) ≤ 2 * M))
    have a3 : (∑ j, p j ^ 2) / (2 * M) + (∑ j, q j ^ 2) / (2 * M) ≤ 1 / 2 := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    set s := √((∑ j, p j ^ 2) / (2 * M))
    set r := √((∑ j, q j ^ 2) / (2 * M))
    nlinarith [sq_nonneg (s - r), sq_nonneg (s + r - 1)]
  · rw [← emb_norm hs H.p0 H.pe H.pT H.pY h0X i, Real.sqrt_sq (norm_nonneg _)]
  · rw [← emb_norm hsY H.q0 H.qe H.qT hqS h0Y i, Real.sqrt_sq (norm_nonneg _)]
  · rw [emb_dist hs H.pe H.p0 H.pn H.pT H.pY h0X, emb_dist hsY H.qe H.q0 H.qn H.qT hqS h0Y]
    exact H.sum _ (sub_ne_zero.2 hij)

/-- `a + b + 1` points at pairwise distance one. -/
def HasPoints (a b : ℕ) : Prop :=
  ∃ f : Fin (a + b + 1) → EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
    ∀ i j, i ≠ j → ‖(f i).1 - (f j).1‖ + ‖(f i).2 - (f j).2‖ = 1

lemma HasPoints.of {a b : ℕ} {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    (hι : Fintype.card ι = a + b + 1) (hα : Fintype.card α = a) (hβ : Fintype.card β = b)
    (x : ι → EuclideanSpace ℝ α) (y : ι → EuclideanSpace ℝ β)
    (h : ∀ i j, i ≠ j → ‖x i - x j‖ + ‖y i - y j‖ = 1) : HasPoints a b := by
  let eι := (Fintype.equivFinOfCardEq hι).symm
  let eα := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hα)
  let eβ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hβ)
  refine ⟨fun i => (eα (x (eι i)), eβ (y (eι i))), fun i j hij => ?_⟩
  simp only [← map_sub, LinearIsometryEquiv.norm_map]
  exact h _ _ (eι.injective.ne hij)

lemma HasPoints.symm {a b : ℕ} (h : HasPoints a b) : HasPoints b a := by
  obtain ⟨f, hf⟩ := h
  refine HasPoints.of (ι := Fin (a + b + 1)) (by simp; omega) (Fintype.card_fin b)
    (Fintype.card_fin a) (fun i => (f i).2) (fun i => (f i).1) fun i j hij => ?_
  rw [add_comm]; exact hf i j hij

lemma points_even (br : Brouwer) (e b : ℕ) (hb : 1 ≤ b) : HasPoints (2 * e) b := by
  obtain ⟨X, Y, x, y, s, r, hX, hY, -, -, -, -, -, h⟩ := config (M := 2 * e + b + 1) br e b hb rfl
  exact HasPoints.of (ZMod.card _) (by simpa using hX) (by simpa using hY) x y h

lemma points_odd (br : Brouwer) (e b : ℕ) (hb : 1 ≤ b) : HasPoints (2 * e + 1) b := by
  obtain ⟨X, Y, x, y, s, r, hX, hY, hs, hr, hsr, hx, hy, h⟩ :=
    config (M := 2 * e + b + 1) br e b hb rfl
  have hz : 0 ≤ (1 - r) ^ 2 - s ^ 2 := by nlinarith
  let up (v : EuclideanSpace ℝ X) (t : ℝ) : EuclideanSpace ℝ (Option X) :=
    WithLp.toLp 2 fun o => o.elim t v
  have hup : ∀ v w t t', ‖up v t - up w t'‖ ^ 2 = (t - t') ^ 2 + ‖v - w‖ ^ 2 := by
    intro v w t t'
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_option, up]
  have key : ∀ j, ‖up 0 √((1 - r) ^ 2 - s ^ 2) - up (x j) 0‖ + ‖(0 : EuclideanSpace ℝ Y) - y j‖ = 1 := by
    intro j
    have : ‖up 0 √((1 - r) ^ 2 - s ^ 2) - up (x j) 0‖ = 1 - r := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), hup, sub_zero, Real.sq_sqrt hz, zero_sub, norm_neg, hx]
      ring
    rw [this, zero_sub, norm_neg, hy]; ring
  refine HasPoints.of (ι := Option (ZMod (2 * e + b + 1))) (α := Option X) (β := Y)
    (by rw [Fintype.card_option, ZMod.card]; omega) (by simpa using hX) (by simpa using hY)
    (fun o => o.elim (up 0 √((1 - r) ^ 2 - s ^ 2)) fun j => up (x j) 0) (fun o => o.elim 0 y) ?_
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact key j
  · simp only [Option.elim]; rw [norm_sub_rev, norm_sub_rev (y i)]; exact key i
  · have : ‖up (x i) 0 - up (x j) 0‖ = ‖x i - x j‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hup]; ring
    simp only [Option.elim]; rw [this]; exact h i j fun h' => hij (h' ▸ rfl)

theorem main_of_brouwer (br : Brouwer) (a b : ℕ) (hb : 1 ≤ b) : HasPoints a b := by
  obtain ⟨e, he⟩ := Nat.even_or_odd' a
  rcases he with rfl | rfl
  · exact points_even br e b hb
  · exact points_odd br e b hb
end Equi
