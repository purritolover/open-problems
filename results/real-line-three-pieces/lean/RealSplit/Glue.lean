import Mathlib

/-! Gluing countably many maps between consecutive points of a sequence indexed by the integers. -/

namespace RealSplit
open Set Filter Topology

theorem exists_strictMono_atTop (T : Type*) [LinearOrder T] [Nonempty T] [NoMaxOrder T]
    [Countable T] : ∃ u : ℕ → T, StrictMono u ∧ Tendsto u atTop atTop := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter T)
  obtain ⟨φ, h1, h2⟩ := strictMono_subseq_of_tendsto_atTop hu
  exact ⟨u ∘ φ, h2, hu.comp h1.tendsto_atTop⟩

/-- In a nonempty open interval, a countable dense set contains a strictly increasing sequence
indexed by the integers whose steps cover the interval. -/
theorem exists_int_seq {I S : Set ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (hS : Dense S) (hSc : S.Countable) :
    ∃ z : ℤ → ℝ, StrictMono z ∧ (∀ n, z n ∈ S ∧ z n ∈ I) ∧
      ∀ x ∈ I, ∃ n, z n ≤ x ∧ x < z (n + 1) := by
  have hup : ∀ x ∈ I, ∃ y, x < y ∧ y ∈ S ∧ y ∈ I := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI x hx
    obtain ⟨y, hy, h1, h2⟩ := hS.exists_between (lt_add_of_pos_right x hε)
    exact ⟨y, h1, hy, hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  have hdown : ∀ x ∈ I, ∃ y, y < x ∧ y ∈ S ∧ y ∈ I := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI x hx
    obtain ⟨y, hy, h1, h2⟩ := hS.exists_between (sub_lt_self x hε)
    exact ⟨y, h2, hy, hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
  let T := {y : ℝ // y ∈ S ∧ y ∈ I}
  have : Countable T := (hSc.mono fun y (hy : y ∈ S ∧ y ∈ I) => hy.1).to_subtype
  have : NoMaxOrder T := ⟨fun x => by
    obtain ⟨y, h1, h2⟩ := hup x x.2.2
    exact ⟨⟨y, h2⟩, h1⟩⟩
  have : NoMinOrder T := ⟨fun x => by
    obtain ⟨y, h1, h2⟩ := hdown x x.2.2
    exact ⟨⟨y, h2⟩, h1⟩⟩
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨t0, -, ht0⟩ := hup x0 hx0
  let t : T := ⟨t0, ht0⟩
  have : Nonempty T := ⟨t⟩
  obtain ⟨a, ha1, ha2⟩ := exists_strictMono_atTop T
  have : Countable Tᵒᵈ := ‹Countable T›
  obtain ⟨b, hb1, hb2⟩ := exists_strictMono_atTop Tᵒᵈ
  obtain ⟨A, hA⟩ := (ha2.eventually_gt_atTop t).exists
  obtain ⟨B, hB⟩ := (hb2.eventually_gt_atTop (OrderDual.toDual t)).exists
  let z : ℤ → T := fun n => match n with
    | Int.ofNat n => a (n + A)
    | Int.negSucc n => OrderDual.ofDual (b (n + B))
  have hz : StrictMono z := by
    refine strictMono_int_of_lt_succ ?_
    rintro (n | n)
    · exact ha1 (by omega : n + A < n + 1 + A)
    · rcases n with _ | n
      · have h1 : OrderDual.ofDual (b (0 + B)) < t := by rw [zero_add]; exact hB
        have h2 : t < a (0 + A) := by rw [zero_add]; exact hA
        exact h1.trans h2
      · have : (Int.negSucc (n + 1) + 1) = Int.negSucc n := by omega
        rw [this]
        exact hb1 (by omega : n + B < n + 1 + B)
  refine ⟨fun n => z n, fun _ _ h => hz h, fun n => (z n).2, fun x hx => ?_⟩
  obtain ⟨y1, h1, hy1⟩ := hup x hx
  obtain ⟨y2, h2, hy2⟩ := hdown x hx
  obtain ⟨n1, hn1⟩ : ∃ n, (⟨y1, hy1⟩ : T) < z n := by
    obtain ⟨n, hn, hn'⟩ := ((ha2.eventually_gt_atTop ⟨y1, hy1⟩).and (eventually_ge_atTop A)).exists
    refine ⟨Int.ofNat (n - A), ?_⟩
    show _ < a (n - A + A)
    rwa [Nat.sub_add_cancel hn']
  obtain ⟨n2, hn2⟩ : ∃ n, z n < (⟨y2, hy2⟩ : T) := by
    obtain ⟨n, hn, hn'⟩ := ((hb2.eventually_gt_atTop
      (OrderDual.toDual ⟨y2, hy2⟩)).and (eventually_ge_atTop B)).exists
    refine ⟨Int.negSucc (n - B), ?_⟩
    show OrderDual.ofDual (b (n - B + B)) < _
    rw [Nat.sub_add_cancel hn']
    exact hn
  have h3 : x < z n1 := h1.trans hn1
  have h4 : (z n2 : ℝ) ≤ x := (lt_trans (show (z n2 : ℝ) < y2 from hn2) h2).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n => (z n : ℝ) ≤ x)
    ⟨n1, fun m hm => by
      by_contra h
      have : (z n1 : ℝ) < z m := hz (not_le.1 h)
      linarith⟩ ⟨n2, h4⟩
  refine ⟨n, hn, not_le.1 fun h => ?_⟩
  have := hmax _ h
  omega

theorem glue {A A' I : Set ℝ} (hI : I.OrdConnected) {z : ℤ → ℝ} (hz : StrictMono z)
    (hzI : ∀ n, z n ∈ I) (hcov : ∀ x ∈ I, ∃ n, z n ≤ x ∧ x < z (n + 1))
    {g : ℤ → ℝ → ℝ} (hmono : ∀ n, StrictMono (g n)) (hcont : ∀ n, Continuous (g n))
    (h0 : ∀ n, g n (z n) = z n) (h1 : ∀ n, g n (z (n + 1)) = z (n + 1))
    (hA : ∀ n, z n ∉ A) (hA' : ∀ n, z n ∉ A')
    (h : ∀ n, ∀ x ∈ Ioo (z n) (z (n + 1)), x ∈ A ↔ g n x ∈ A') :
    Nonempty (↥(A ∩ I) ≃o ↥(A' ∩ I)) := by
  choose! N hN1 hN2 using hcov
  have hin : ∀ x ∈ A ∩ I, x ∈ Ioo (z (N x)) (z (N x + 1)) := fun x hx =>
    ⟨lt_of_le_of_ne (hN1 x hx.2) fun h => hA _ (h ▸ hx.1), hN2 x hx.2⟩
  have hg : ∀ n x, x ∈ Ioo (z n) (z (n + 1)) → g n x ∈ Ioo (z n) (z (n + 1)) := by
    intro n x hx
    have a1 := hmono n hx.1
    have a2 := hmono n hx.2
    rw [h0] at a1
    rw [h1] at a2
    exact ⟨a1, a2⟩
  have hsub : ∀ n, Ioo (z n) (z (n + 1)) ⊆ I := fun n x hx =>
    hI.out (hzI n) (hzI (n + 1)) ⟨hx.1.le, hx.2.le⟩
  let F : ↥(A ∩ I) → ↥(A' ∩ I) := fun x => ⟨g (N x) x,
    (h _ _ (hin x x.2)).1 x.2.1, hsub _ (hg _ _ (hin x x.2))⟩
  have huniq : ∀ {n m : ℤ} {x : ℝ}, z n < x → x < z (m + 1) → n ≤ m := by
    intro n m x a1 a2
    have := hz.lt_iff_lt.1 (a1.trans a2)
    omega
  have hF : StrictMono F := by
    intro x y hxy
    have hxy' : (x : ℝ) < y := hxy
    show g (N x) x < g (N y) y
    have hx := hin x x.2
    have hy := hin y y.2
    rcases (huniq hx.1 (hxy'.trans hy.2)).eq_or_lt with e | l
    · rw [e]; exact hmono _ hxy'
    · have : z (N x + 1) ≤ z (N y) := hz.monotone (by omega)
      exact (hg _ _ hx).2.trans_le (this.trans (hg _ _ hy).1.le)
  refine ⟨hF.orderIsoOfSurjective F ?_⟩
  rintro ⟨y, hyA, hyI⟩
  have hy : y ∈ Ioo (z (N y)) (z (N y + 1)) :=
    ⟨lt_of_le_of_ne (hN1 y hyI) fun h => hA' _ (h ▸ hyA), hN2 y hyI⟩
  obtain ⟨x, hx, hxy⟩ : y ∈ g (N y) '' Ioo (z (N y)) (z (N y + 1)) := by
    apply intermediate_value_Ioo (hz (by omega)).le (hcont _).continuousOn
    rwa [h0, h1]
  have hxA : x ∈ A := (h _ _ hx).2 (by rw [hxy]; exact hyA)
  have hxI : x ∈ I := hsub _ hx
  refine ⟨⟨x, hxA, hxI⟩, Subtype.ext ?_⟩
  show g (N x) x = y
  have hx' := hin x ⟨hxA, hxI⟩
  rw [le_antisymm (huniq hx'.1 hx.2) (huniq hx.1 hx'.2)]
  exact hxy

end RealSplit
