import Mathlib

/-! The generic choice of the maps. `Disp c c'` is the space of families `u k : ℝ → ℝ` of
`1/2`-Lipschitz functions vanishing outside `(c k, c' k)`, with pointwise convergence. It is
compact, hence a Baire space. The maps are `x ↦ x + u k x`. -/

namespace RealSplit
open Set Filter Topology

variable {κ : Type*}

/-- Admissible families of displacements. -/
def Disp (c c' : κ → ℝ) : Set (κ → ℝ → ℝ) :=
  {u | ∀ k, (∀ x y, |u k x - u k y| ≤ |x - y| / 2) ∧ ∀ x, x ∉ Ioo (c k) (c' k) → u k x = 0}

variable {c c' : κ → ℝ}

theorem isCompact_disp : IsCompact (Disp c c') := by
  have hK : IsCompact (Set.pi univ fun k : κ => Set.pi univ fun x : ℝ =>
      Icc (-(|x - c k| / 2)) (|x - c k| / 2)) :=
    isCompact_univ_pi fun k => isCompact_univ_pi fun x => isCompact_Icc
  refine hK.of_isClosed_subset ?_ ?_
  · have : Disp c c' = ⋂ k, ((⋂ x, ⋂ y, {u : κ → ℝ → ℝ | |u k x - u k y| ≤ |x - y| / 2}) ∩
        ⋂ x, ⋂ (_ : x ∉ Ioo (c k) (c' k)), {u : κ → ℝ → ℝ | u k x = 0}) := by
      ext u; simp only [Disp, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    rw [this]
    have hev : ∀ k x, Continuous fun u : κ → ℝ → ℝ => u k x := fun k x =>
      (continuous_apply x).comp (continuous_apply k)
    refine isClosed_iInter fun k => IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((hev k x).sub (hev k y)).abs continuous_const
    · exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (hev k x) continuous_const
  · intro u hu k _ x _
    have h := (hu k).1 x (c k)
    rw [(hu k).2 (c k) (by simp), sub_zero] at h
    exact abs_le.1 h

theorem continuous_eval (k : κ) : Continuous fun q : Disp c c' × ℝ => q.1.1 k q.2 := by
  have hev : ∀ x, Continuous fun v : Disp c c' => v.1 k x := fun x =>
    (continuous_apply x).comp ((continuous_apply k).comp continuous_subtype_val)
  rw [continuous_iff_continuousAt]
  rintro ⟨u, x⟩
  have h1 : Tendsto (fun q : Disp c c' × ℝ => |q.2 - x| / 2 + |q.1.1 k x - u.1 k x|)
      (𝓝 (u, x)) (𝓝 0) := by
    have h2 : Continuous fun q : Disp c c' × ℝ => |q.2 - x| / 2 + |q.1.1 k x - u.1 k x| :=
      ((continuous_snd.sub continuous_const).abs.div_const 2).add
        (((hev x).comp continuous_fst).sub continuous_const).abs
    have h3 := h2.tendsto (u, x)
    simp only [sub_self, abs_zero, zero_div, add_zero] at h3
    exact h3
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ h1)
  rintro ⟨v, y⟩
  rw [Real.dist_eq]
  exact (abs_sub_le (v.1 k y) (v.1 k x) (u.1 k x)).trans
    (add_le_add ((v.2 k).1 y x) le_rfl)

/-- A Lipschitz bump. -/
theorem exists_bump {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ (M : ℝ) (b : ℝ → ℝ), 0 ≤ M ∧ (∀ x y, |b x - b y| ≤ M * |x - y|) ∧
      (∀ x ∈ K, b x = 1) ∧ ∀ x, x ∉ U → b x = 0 := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_thickening_subset_open hU h
  have hL := lipschitzWith_thickenedIndicator hδ K
  refine ⟨(δ.toNNReal⁻¹ : NNReal), fun x => (thickenedIndicator hδ K x : ℝ),
    NNReal.coe_nonneg _, ?_, ?_, ?_⟩
  rotate_left
  · intro x hx
    simp [thickenedIndicator_one hδ K hx]
  · intro x hx
    simp [thickenedIndicator_zero hδ K (fun h => hx (hs h))]
  · intro x y
    have := hL.dist_le_mul x y
    rwa [NNReal.dist_eq, Real.dist_eq] at this

/-- The families admitting a placement of the vertices `i` in the intervals `[p i, q i]` that
respects the edges `e`, from vertex `t e` to vertex `h e` along the map with label `l e`. -/
def Bad (c c' : κ → ℝ) {n m : ℕ} (t h : Fin m → Fin n) (l : Fin m → κ) (p q : Fin n → ℝ) :
    Set (Disp c c') :=
  {u | ∃ φ : Fin n → ℝ, (∀ i, φ i ∈ Icc (p i) (q i)) ∧
    ∀ e, φ (h e) = φ (t e) + u.1 (l e) (φ (t e))}

variable {n m : ℕ} {t h : Fin m → Fin n} {l : Fin m → κ} {p q : Fin n → ℝ}

theorem isClosed_bad : IsClosed (Bad c c' t h l p q) := by
  have hK : IsCompact (Set.pi univ fun i => Icc (p i) (q i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have := isCompact_iff_compactSpace.1 hK
  let Z : Set (Disp c c' × (Set.pi univ fun i => Icc (p i) (q i))) :=
    {z | ∀ e, z.2.1 (h e) = z.2.1 (t e) + z.1.1 (l e) (z.2.1 (t e))}
  have hZ : IsClosed Z := by
    have : Z = ⋂ e, {z | z.2.1 (h e) = z.2.1 (t e) + z.1.1 (l e) (z.2.1 (t e))} := by
      ext; simp [Z]
    rw [this]
    refine isClosed_iInter fun e => isClosed_eq ?_ (Continuous.add ?_ ?_)
    · exact (continuous_apply (h e)).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_apply (t e)).comp (continuous_subtype_val.comp continuous_snd)
    · exact (continuous_eval (c := c) (c' := c') (l e)).comp
        (continuous_fst.prodMk ((continuous_apply (t e)).comp
          (continuous_subtype_val.comp continuous_snd)))
  convert isClosedMap_fst_of_compactSpace _ hZ using 1
  ext u
  constructor
  · rintro ⟨φ, h1, h2⟩
    exact ⟨(u, ⟨φ, fun i _ => h1 i⟩), h2, rfl⟩
  · rintro ⟨⟨u, φ⟩, h2, rfl⟩
    exact ⟨φ.1, fun i => φ.2 i trivial, h2⟩

/-- More edges than free vertices: a generic family has no such placement. -/
theorem dense_compl_bad (hdisj : ∀ i j, i ≠ j → Disjoint (Icc (p i) (q i)) (Icc (p j) (q j)))
    (hin : ∀ e, Icc (p (t e)) (q (t e)) ⊆ Ioo (c (l e)) (c' (l e)))
    (hinj : ∀ e e', l e = l e' → t e = t e' → e = e')
    (hcard : (Finset.univ.filter fun i => p i ≠ q i).card < m) :
    Dense (Bad c c' t h l p q)ᶜ := by
  classical
  -- the bumps
  have hb : ∀ e, ∃ (M : ℝ) (b : ℝ → ℝ), 0 ≤ M ∧ (∀ x y, |b x - b y| ≤ M * |x - y|) ∧
      (∀ x ∈ Icc (p (t e)) (q (t e)), b x = 1) ∧
      ∀ x, x ∉ Ioo (c (l e)) (c' (l e)) \ ⋃ j ∈ {j | j ≠ t e}, Icc (p j) (q j) → b x = 0 := by
    intro e
    refine exists_bump isCompact_Icc (isOpen_Ioo.sdiff
      ((Set.toFinite _).isClosed_biUnion fun j _ => isClosed_Icc)) fun x hx => ⟨hin e hx, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hxj
    exact Set.disjoint_left.1 (hdisj j (t e) hj) hxj hx
  choose M b hM hbL hb1 hb0 using hb
  intro u
  -- the perturbed families
  let w : ℝ → (Fin m → ℝ) → κ → ℝ → ℝ := fun ε s k x =>
    (1 - ε) * u.1 k x + ∑ e, if l e = k then s e * b e x else 0
  have hw : ∀ ε s, 0 ≤ ε → ε ≤ 1 → (∑ e, |s e| * M e ≤ ε / 2) → w ε s ∈ Disp c c' := by
    intro ε s h0 h1 hs k
    constructor
    · intro x y
      have e1 : w ε s k x - w ε s k y = (1 - ε) * (u.1 k x - u.1 k y) +
          ∑ e, if l e = k then s e * (b e x - b e y) else 0 := by
        simp only [w]
        have : (∑ e, if l e = k then s e * (b e x - b e y) else 0) =
            (∑ e, if l e = k then s e * b e x else 0) -
            ∑ e, if l e = k then s e * b e y else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [this]; ring
      have e2 : |∑ e, if l e = k then s e * (b e x - b e y) else 0| ≤ ε / 2 * |x - y| := by
        calc _ ≤ ∑ e, |if l e = k then s e * (b e x - b e y) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e, |s e| * M e * |x - y| := by
              refine Finset.sum_le_sum fun e _ => ?_
              split_ifs
              · rw [abs_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_left (hbL e x y) (abs_nonneg _)
              · rw [abs_zero]
                exact mul_nonneg (mul_nonneg (abs_nonneg _) (hM e)) (abs_nonneg _)
          _ = (∑ e, |s e| * M e) * |x - y| := by rw [Finset.sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      rw [e1]
      calc _ ≤ |(1 - ε) * (u.1 k x - u.1 k y)| + _ := abs_add_le _ _
        _ ≤ (1 - ε) * (|x - y| / 2) + ε / 2 * |x - y| := by
            refine add_le_add ?_ e2
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ε)]
            exact mul_le_mul_of_nonneg_left ((u.2 k).1 x y) (by linarith)
        _ = _ := by ring
    · intro x hx
      simp only [w]
      rw [(u.2 k).2 x hx, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hk
      · rw [hb0 e x (fun h => hx (hk ▸ h.1)), mul_zero]
      · rfl
  -- outside a null set of shifts there is no placement
  have hgood : ∀ ε, Dense {s : Fin m → ℝ | ∀ hs : w ε s ∈ Disp c c',
      (⟨w ε s, hs⟩ : Disp c c') ∉ Bad c c' t h l p q} := by
    intro ε
    let F := {i // p i ≠ q i}
    let ext : (F → ℝ) → Fin n → ℝ := fun ψ i => if hi : p i ≠ q i then ψ ⟨i, hi⟩ else p i
    let G : (F → ℝ) → Fin m → ℝ := fun ψ e =>
      ext ψ (h e) - ext ψ (t e) - (1 - ε) * u.1 (l e) (ext ψ (t e))
    have hext : ∀ i, LipschitzWith 1 fun ψ => ext ψ i := by
      intro i
      by_cases hi : p i ≠ q i
      · simp only [ext, dite_eq_left hi]
        exact LipschitzWith.eval _
      · simp only [ext, dite_eq_right hi]
        exact (LipschitzWith.const _).weaken zero_le_one
    have huL : ∀ k, LipschitzWith 1 (u.1 k) := fun k => LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      have := (u.2 k).1 x y
      have := abs_nonneg (x - y)
      simp; linarith
    have hG : ∃ L, LipschitzWith L G := by
      refine ⟨1 + 1 + ‖1 - ε‖₊ * (1 * 1), LipschitzWith.of_dist_le_mul fun ψ ψ' => ?_⟩
      refine (dist_pi_le_iff (by positivity)).2 fun e => ?_
      have l1 := ((hext (h e)).sub (hext (t e))).sub
        ((lipschitzWith_smul (1 - ε)).comp ((huL (l e)).comp (hext (t e))))
      exact l1.dist_le_mul ψ ψ'
    obtain ⟨L, hL⟩ := hG
    have hdim : dimH (range G) < Module.finrank ℝ (Fin m → ℝ) := by
      refine lt_of_le_of_lt hL.dimH_range_le ?_
      rw [Real.dimH_univ_pi, Module.finrank_fin_fun, Fintype.card_subtype]
      exact_mod_cast hcard
    refine (dense_compl_of_dimH_lt_finrank hdim).mono ?_
    rintro s hs hsD ⟨φ, h1, h2⟩
    refine hs ⟨fun i => φ i.1, funext fun e => ?_⟩
    have hφ : ∀ i, ext (fun i => φ i.1) i = φ i := by
      intro i
      by_cases hi : p i ≠ q i
      · simp only [ext, dite_eq_left hi]
      · simp only [ext, dite_eq_right hi]
        have := h1 i
        rw [← not_not.1 hi, Icc_self] at this
        exact this.symm
    simp only [G, hφ]
    have h3 := h2 e
    have h4 : (∑ e', if l e' = l e then s e' * b e' (φ (t e)) else 0) = s e := by
      rw [Finset.sum_eq_single e]
      · rw [ite_eq_left rfl, hb1 e _ (h1 _), mul_one]
      · intro e' _ he'
        split_ifs with hl
        · rw [hb0 e' (φ (t e)), mul_zero]
          rintro ⟨-, h5⟩
          refine h5 (mem_iUnion₂.2 ⟨t e, ?_, h1 _⟩)
          exact fun h6 => he' (hinj e' e hl h6.symm)
        · rfl
      · simp
    simp only [w, h4] at h3
    linarith
  -- conclusion
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨N', hN', hNN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  have hcont : Continuous fun z : ℝ × (Fin m → ℝ) => w z.1 z.2 := by
    refine continuous_pi fun k => continuous_pi fun x => ?_
    simp only [w]
    refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun e _ => ?_)
    split_ifs <;> fun_prop
  have hw0 : w 0 0 = u.1 := by
    funext k x; simp [w]
  have h1 : ∀ᶠ z : ℝ × (Fin m → ℝ) in 𝓝 0 ×ˢ 𝓝 0, w z.1 z.2 ∈ N' := by
    rw [← nhds_prod_eq]
    exact hcont.tendsto (0, 0) (by simpa [hw0] using hN')
  have h2 := h1.curry
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (0 < ε ∧ ε ≤ 1) ∧ ∀ᶠ s : Fin m → ℝ in 𝓝 0, w ε s ∈ N' := by
    refine Filter.Eventually.and ?_ (h2.filter_mono nhdsWithin_le_nhds)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε h using h
  obtain ⟨ε, ⟨hε, hε1⟩, h4⟩ := h3.exists
  have h5 : ∀ᶠ s : Fin m → ℝ in 𝓝 0, ∑ e, |s e| * M e < ε / 2 := by
    have : Continuous fun s : Fin m → ℝ => ∑ e, |s e| * M e := by fun_prop
    exact this.tendsto 0 |>.eventually_lt_const (by simpa using half_pos hε)
  obtain ⟨s, hs, hs1, hs2⟩ := ((hgood ε).inter_nhds_nonempty (h4.and h5))
  have hD := hw ε s hε.le hε1 hs2.le
  exact ⟨⟨w ε s, hD⟩, hNN hs1, hs hD⟩

open Classical in
/-- Generic families: every finite set of edges has at least as many ends outside the
countable set `D` as it has edges. -/
theorem exists_generic [Countable κ] {D : Set ℝ} (hD : D.Countable) :
    ∃ u ∈ Disp c c', ∀ E : Finset (κ × ℝ), (∀ e ∈ E, e.2 ∈ Ioo (c e.1) (c' e.1)) →
      E.card ≤ ((E.image (fun e : κ × ℝ => e.2) ∪ E.image fun e : κ × ℝ => e.2 + u e.1 e.2).filter
        (· ∉ D)).card := by
  let P : Set ℝ := D ∪ range ((↑) : ℚ → ℝ)
  have hP : P.Countable := hD.union (countable_range _)
  have := hP.to_subtype
  let J := Σ a : ℕ × ℕ, (Fin a.2 → Fin a.1) × (Fin a.2 → Fin a.1) × (Fin a.2 → κ) ×
    (Fin a.1 → P) × (Fin a.1 → P)
  let good : J → Prop := fun ⟨_, t, _, l, p, q⟩ =>
    (∀ i j, i ≠ j → Disjoint (Icc (p i : ℝ) (q i)) (Icc (p j) (q j))) ∧
    (∀ e, Icc (p (t e) : ℝ) (q (t e)) ⊆ Ioo (c (l e)) (c' (l e))) ∧
    (∀ e e', l e = l e' → t e = t e' → e = e')
  let bad : J → Set (Disp c c') := fun ⟨_, t, h, l, p, q⟩ =>
    Bad c c' t h l (fun i => p i) (fun i => q i)
  let G : J → Set (Disp c c') := fun j =>
    if good j ∧ (Finset.univ.filter fun i => (j.2.2.2.2.1 i : ℝ) ≠ j.2.2.2.2.2 i).card < j.1.2
    then (bad j)ᶜ else univ
  have hGo : ∀ j, IsOpen (G j) := by
    intro j
    simp only [G]
    split_ifs
    · exact isClosed_bad.isOpen_compl
    · exact isOpen_univ
  have hGd : ∀ j, Dense (G j) := by
    intro j
    simp only [G]
    split_ifs with hj
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hj
      exact dense_compl_bad h1 h2 h3 h4
    · exact dense_univ
  have : CompactSpace (Disp c c') := isCompact_iff_compactSpace.1 isCompact_disp
  have hne : Nonempty (Disp c c') := ⟨⟨fun _ _ => 0, fun k => ⟨fun x y => by
    simp only [sub_self, abs_zero]; positivity, fun _ _ => rfl⟩⟩⟩
  obtain ⟨u, hu⟩ := (dense_iInter_of_isOpen hGo hGd).nonempty
  rw [mem_iInter] at hu
  refine ⟨u.1, u.2, fun E hE => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set W := E.image (fun e : κ × ℝ => e.2) ∪ E.image fun e : κ × ℝ => e.2 + u.1 e.1 e.2 with hW
  have htW : ∀ e ∈ E, e.2 ∈ W := fun e he =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hhW : ∀ e ∈ E, e.2 + u.1 e.1 e.2 ∈ W := fun e he =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e : κ × ℝ => e.2 + u.1 e.1 e.2) he)
  -- a small scale
  have hlim : ∀ {a : ℝ}, 0 < a → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < a := fun ha =>
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ (∀ v ∈ W, ∀ w ∈ W, v ≠ w → δ < |v - w| / 2) ∧
      ∀ e ∈ E, δ < e.2 - c e.1 ∧ δ < c' e.1 - e.2 := by
    refine Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and ?_ ?_)
    · refine (Filter.eventually_all_finset W).2 fun v _ =>
        (Filter.eventually_all_finset W).2 fun w _ => ?_
      by_cases hvw : v = w
      · simp [hvw]
      · filter_upwards [hlim (half_pos (abs_pos.2 (sub_ne_zero.2 hvw)))] with δ h _ using h
    · refine (Filter.eventually_all_finset E).2 fun e he => ?_
      exact (hlim (sub_pos.2 (hE e he).1)).and (hlim (sub_pos.2 (hE e he).2))
  obtain ⟨δ, hδ0, hδW, hδE⟩ := hδ.exists
  have hpq : ∀ x : ℝ, ∃ p q : P, (p : ℝ) ≤ x ∧ x ≤ q ∧ x - δ < p ∧ (q : ℝ) < x + δ ∧
      ((p : ℝ) ≠ q → x ∉ D) := by
    intro x
    by_cases hx : x ∈ D
    · exact ⟨⟨x, Or.inl hx⟩, ⟨x, Or.inl hx⟩, le_rfl, le_rfl, by simpa using hδ0,
        by simpa using hδ0, fun h => (h rfl).elim⟩
    · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self x hδ0)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ0)
      exact ⟨⟨p, Or.inr ⟨p, rfl⟩⟩, ⟨q, Or.inr ⟨q, rfl⟩⟩, hp2.le, hq1.le, hp1, hq2, fun _ => hx⟩
  choose p q hpx hxq hp hq hpqD using hpq
  let v := W.equivFin
  let ε := E.equivFin
  let j : J := ⟨(W.card, E.card),
    fun e => v ⟨_, htW _ (ε.symm e).2⟩, fun e => v ⟨_, hhW _ (ε.symm e).2⟩,
    fun e => (ε.symm e).1.1, fun i => p (v.symm i), fun i => q (v.symm i)⟩
  have hj : good j ∧ (Finset.univ.filter fun i =>
      (j.2.2.2.2.1 i : ℝ) ≠ j.2.2.2.2.2 i).card < j.1.2 := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b hab
      rw [Set.disjoint_left]
      rintro y ⟨h1, h2⟩ ⟨h3, h4⟩
      have h5 : (v.symm a : ℝ) ≠ v.symm b := fun h => hab (v.symm.injective (Subtype.ext h))
      have h6 := hδW _ (v.symm a).2 _ (v.symm b).2 h5
      have h7 := hp (v.symm a)
      have h8 := hq (v.symm a)
      have h9 := hp (v.symm b)
      have h10 := hq (v.symm b)
      have : |(v.symm a : ℝ) - v.symm b| < 2 * δ := by
        rw [abs_lt]; constructor <;> linarith
      linarith
    · intro e y hy
      simp only [Equiv.symm_apply_apply] at hy
      obtain ⟨h1, h2⟩ := hδE _ (ε.symm e).2
      have h3 := hp (ε.symm e).1.2
      have h4 := hq (ε.symm e).1.2
      constructor <;> linarith [hy.1, hy.2]
    · intro e e' h1 h2
      have h3 := congrArg Subtype.val (v.injective h2)
      exact ε.symm.injective (Subtype.ext (Prod.ext h1 h3))
    · refine lt_of_le_of_lt ?_ hlt
      refine Finset.card_le_card_of_injOn (fun i => (v.symm i : ℝ)) ?_ ?_
      · intro i hi
        have hi' := (Finset.mem_filter.1 hi).2
        exact Finset.mem_filter.2 ⟨(v.symm i).2, hpqD _ hi'⟩
      · intro a _ b _ hab
        exact v.symm.injective (Subtype.ext hab)
  have hu' := hu j
  simp only [G] at hu'
  rw [ite_eq_left hj] at hu'
  refine hu' ⟨fun i => v.symm i, fun i => ⟨hpx _, hxq _⟩, fun e => ?_⟩
  simp only [Equiv.symm_apply_apply]

end RealSplit
