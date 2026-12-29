import Heis.Statement

/-! # Group rings of iterated extensions by cyclic groups are noetherian -/

open Polynomial

namespace Noeth

variable {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (t : S)

/-- `∑ t^i φ(p_i)` -/
noncomputable def ev : R[X] →+ S where
  toFun p := p.sum fun i r => t ^ i * φ r
  map_zero' := by simp
  map_add' p q := Polynomial.sum_add_index _ _ _ (by simp) (by intros; simp [mul_add])

lemma ev_monomial (i : ℕ) (r : R) : ev φ t (monomial i r) = t ^ i * φ r := by
  simp [ev, Polynomial.sum_monomial_index]

lemma ev_X_mul (p : R[X]) : ev φ t (X * p) = t * ev φ t p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [mul_add, hp, hq]
  | monomial n a => rw [X_mul_monomial, ev_monomial, ev_monomial, pow_succ', mul_assoc]

lemma pow_comm (h : ∀ r, ∃ r', φ r * t = t * φ r') (i : ℕ) : ∀ r, ∃ r', φ r * t ^ i = t ^ i * φ r' := by
  induction i with
  | zero => intro r; exact ⟨r, by simp⟩
  | succ i ih =>
    intro r
    obtain ⟨r1, h1⟩ := ih r
    obtain ⟨r2, h2⟩ := h r1
    exact ⟨r2, by rw [pow_succ, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]⟩

lemma pow_comm' (h : ∀ r, ∃ r', φ r' * t = t * φ r) (i : ℕ) : ∀ r, ∃ r', φ r' * t ^ i = t ^ i * φ r := by
  induction i with
  | zero => intro r; exact ⟨r, by simp⟩
  | succ i ih =>
    intro r
    obtain ⟨r1, h1⟩ := h r
    obtain ⟨r2, h2⟩ := ih r1
    exact ⟨r2, by rw [pow_succ, ← mul_assoc, h2, mul_assoc, h1, mul_assoc]⟩

lemma ev_eq_sum (p : R[X]) : ev φ t p = ∑ i ∈ p.support, t ^ i * φ (p.coeff i) := rfl

lemma smul_ev (r : R) (c : ℕ → R) (hc : ∀ i, φ r * t ^ i = t ^ i * φ (c i)) (p : R[X]) :
    ∃ q : R[X], ev φ t q = φ r * ev φ t p ∧ ∀ i, q.coeff i = c i * p.coeff i := by
  refine ⟨∑ i ∈ p.support, monomial i (c i * p.coeff i), ?_, ?_⟩
  · rw [map_sum, ev_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_monomial, map_mul, ← mul_assoc, ← hc, mul_assoc]
  · intro i
    simp only [finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq' p.support i]
    split_ifs with h
    · rfl
    · simp [notMem_support_iff.1 h]

variable (h2 : ∀ r, ∃ r', φ r * t = t * φ r') (h3 : ∀ r, ∃ r', φ r' * t = t * φ r)

/-- leading coefficients of the polynomials of degree `≤ d` in `I` -/
noncomputable def lead (I : Submodule S S) (d : ℕ) : Submodule R R where
  carrier := {r | ∃ p : R[X], p.natDegree ≤ d ∧ p.coeff d = r ∧ ev φ t p ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨p, h1, rfl, hp⟩ ⟨q, h2, rfl, hq⟩
    exact ⟨p + q, (natDegree_add_le _ _).trans (max_le h1 h2), by simp,
      by rw [map_add]; exact I.add_mem hp hq⟩
  smul_mem' := by
    rintro r a ⟨p, hd, rfl, hp⟩
    obtain ⟨r', hr'⟩ := pow_comm' φ t h3 d r
    choose c hc using fun i => pow_comm φ t h2 i r'
    obtain ⟨q, hq, hqc⟩ := smul_ev φ t r' (Function.update c d r) (fun i => by
      by_cases h : i = d
      · subst h; simpa using hr'
      · simpa [Function.update_of_ne h] using hc i) p
    refine ⟨q, ?_, by simp [hqc], by rw [hq]; exact I.smul_mem _ hp⟩
    rw [natDegree_le_iff_coeff_eq_zero] at hd ⊢
    intro N hN
    rw [hqc, hd N hN, mul_zero]

lemma lead_succ (I : Submodule S S) (d : ℕ) : lead φ t h2 h3 I d ≤ lead φ t h2 h3 I (d + 1) := by
  rintro r ⟨p, hd, rfl, hp⟩
  refine ⟨X * p, ?_, by simp, by rw [ev_X_mul]; exact I.smul_mem _ hp⟩
  exact natDegree_mul_le.trans (by have := natDegree_X_le (R := R); omega)

lemma lead_mono {I J : Submodule S S} (hIJ : I ≤ J) {d e : ℕ} (hde : d ≤ e) :
    lead φ t h2 h3 I d ≤ lead φ t h2 h3 J e := by
  refine (monotone_nat_of_le_succ (lead_succ φ t h2 h3 I) hde).trans ?_
  rintro r ⟨p, hd, h, hp⟩
  exact ⟨p, hd, h, hIJ hp⟩

lemma ev_mem {I J : Submodule S S} (hIJ : J ≤ I)
    (h : ∀ d, lead φ t h2 h3 I d ≤ lead φ t h2 h3 J d) (d : ℕ) :
    ∀ p : R[X], p.natDegree < d → ev φ t p ∈ I → ev φ t p ∈ J := by
  induction d with
  | zero => intro p hp; omega
  | succ d ih =>
    intro p hd hp
    obtain ⟨q, hq, hqp, hqJ⟩ := h d ⟨p, by omega, rfl, hp⟩
    have h0 : ev φ t (p - q) ∈ J := by
      by_cases hz : p - q = 0
      · simp [hz]
      refine ih (p - q) ?_ (by rw [map_sub]; exact I.sub_mem hp (hIJ hqJ))
      have hle : (p - q).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le (by omega) hq)
      refine lt_of_le_of_ne hle fun he => hz ?_
      rw [← leadingCoeff_eq_zero, leadingCoeff, he, coeff_sub, hqp, sub_self]
    have := J.add_mem h0 hqJ
    rwa [← map_add, sub_add_cancel] at this

include h2 h3 in
theorem noeth [IsNoetherianRing R] (ht : IsUnit t)
    (h1 : ∀ s : S, ∃ n : ℕ, ∃ p : R[X], t ^ n * s = ev φ t p) : IsNoetherianRing S := by
  rw [IsNoetherianRing, ← monotone_stabilizes_iff_noetherian]
  intro f
  have hstab := (monotone_stabilizes_iff_noetherian (R := R) (M := R)).2 inferInstance
  obtain ⟨m, hm⟩ := hstab ⟨fun n => lead φ t h2 h3 (f n) n,
    fun a b hab => lead_mono φ t h2 h3 (f.mono hab) hab⟩
  choose g hg using fun d => hstab ⟨fun n => lead φ t h2 h3 (f n) d,
    fun a b hab => lead_mono φ t h2 h3 (f.mono hab) le_rfl⟩
  change ∀ n, m ≤ n → lead φ t h2 h3 (f m) m = lead φ t h2 h3 (f n) n at hm
  change ∀ d n, g d ≤ n → lead φ t h2 h3 (f (g d)) d = lead φ t h2 h3 (f n) d at hg
  let N := max m ((Finset.range m).sup g)
  have key : ∀ n, N ≤ n → ∀ d, lead φ t h2 h3 (f n) d ≤ lead φ t h2 h3 (f N) d := by
    intro n hn d
    by_cases hd : d < m
    · have : g d ≤ N := (Finset.le_sup (Finset.mem_range.2 hd)).trans (le_max_right _ _)
      rw [← hg d n (this.trans hn), ← hg d N this]
    · push Not at hd
      calc _ ≤ lead φ t h2 h3 (f (max n d)) (max n d) :=
            lead_mono φ t h2 h3 (f.mono (le_max_left _ _)) (le_max_right _ _)
        _ = lead φ t h2 h3 (f m) m := (hm _ (hd.trans (le_max_right _ _))).symm
        _ ≤ _ := lead_mono φ t h2 h3 (f.mono (le_max_left _ _)) hd
  refine ⟨N, fun n hn => le_antisymm (f.mono hn) fun s hs => ?_⟩
  obtain ⟨k, p, hp⟩ := h1 s
  have h := ev_mem φ t h2 h3 (f.mono hn) (key n hn) _ p (Nat.lt_succ_self _)
    (by rw [← hp]; exact (f n).smul_mem _ hs)
  rw [← hp] at h
  obtain ⟨u, hu⟩ := ht.pow k
  have := (f N).smul_mem (↑u⁻¹ : S) h
  rwa [← hu, smul_eq_mul, Units.inv_mul_cancel_left] at this

section Group
variable {k N G : Type*} [CommRing k] [Group N] [Group G]

theorem groupStep [IsNoetherianRing (MonoidAlgebra k N)] (ι : N →* G) (t : G)
    (h1 : ∀ g : G, ∃ (i : ℤ) (n : N), g = t ^ i * ι n)
    (h2 : ∀ n, ∃ n', ι n * t = t * ι n') (h3 : ∀ n, ∃ n', ι n' * t = t * ι n) :
    IsNoetherianRing (MonoidAlgebra k G) := by
  let φ : MonoidAlgebra k N →+* MonoidAlgebra k G := MonoidAlgebra.mapDomainRingHom k ι
  let T : MonoidAlgebra k G := MonoidAlgebra.single t 1
  have hφ : ∀ n c, φ (MonoidAlgebra.single n c) = MonoidAlgebra.single (ι n) c := fun n c => by
    simp [φ]
  have hT : ∀ i : ℕ, T ^ i = MonoidAlgebra.single (t ^ i) 1 := fun i => by
    simp [T, MonoidAlgebra.single_pow]
  refine noeth φ T ?_ ?_ ?_ ?_
  · intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, map_add, add_mul, mul_add, ha, hb]⟩
    | single n c =>
      obtain ⟨n', h⟩ := h2 n
      exact ⟨MonoidAlgebra.single n' c, by simp [hφ, T, MonoidAlgebra.single_mul_single, h]⟩
  · intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, map_add, add_mul, mul_add, ha, hb]⟩
    | single n c =>
      obtain ⟨n', h⟩ := h3 n
      exact ⟨MonoidAlgebra.single n' c, by simp [hφ, T, MonoidAlgebra.single_mul_single, h]⟩
  · refine ⟨⟨T, MonoidAlgebra.single t⁻¹ 1, ?_, ?_⟩, rfl⟩ <;>
    simp [T, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  · intro s
    induction s using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add a b ha hb =>
      obtain ⟨n, p, ha⟩ := ha
      obtain ⟨m, q, hb⟩ := hb
      have hX : ∀ (j : ℕ) (p : (MonoidAlgebra k N)[X]), ev φ T (X ^ j * p) = T ^ j * ev φ T p := by
        intro j p
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', mul_assoc, ev_X_mul, ih, pow_succ', mul_assoc]
      refine ⟨n + m, X ^ m * p + X ^ n * q, ?_⟩
      rw [map_add, hX, hX, ← ha, ← hb, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
        add_comm m n]
    | single g c =>
      obtain ⟨i, n, rfl⟩ := h1 g
      refine ⟨i.natAbs, monomial (i.natAbs + i).toNat (MonoidAlgebra.single n c), ?_⟩
      rw [ev_monomial, hφ, hT, hT, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]

theorem trivialGroup (k : Type*) [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (MonoidAlgebra k Unit) := by
  refine isNoetherianRing_of_surjective k _
    (algebraMap k (MonoidAlgebra k Unit)) fun x => ⟨x.coeff (), ?_⟩
  ext
  simp

/-- The groups `ℍ × ℤ^k`. -/
abbrev HZ (k : ℕ) := Heis × Multiplicative (Fin k → ℤ)

theorem heisNoeth (k : Type*) [CommRing k] [IsNoetherianRing k] :
    IsNoetherianRing (MonoidAlgebra k Heis) := by
  have h0 := trivialGroup k
  let i1 : Multiplicative ℤ →* Heis :=
    { toFun := fun n => ⟨0, 0, n.toAdd⟩, map_one' := rfl, map_mul' := by intros; ext <;> simp }
  let i2 : Multiplicative (ℤ × ℤ) →* Heis :=
    { toFun := fun n => ⟨0, n.toAdd.1, n.toAdd.2⟩, map_one' := rfl
      map_mul' := by intros; ext <;> simp }
  let j : Multiplicative ℤ →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun n => .ofAdd (0, n.toAdd), map_one' := rfl
      map_mul' := fun a b => by apply Multiplicative.toAdd.injective; ext <;> simp }
  have a1 : IsNoetherianRing (MonoidAlgebra k (Multiplicative ℤ)) :=
    groupStep (1 : Unit →* _) (.ofAdd 1)
      (fun g => ⟨g.toAdd, (), by simp [← ofAdd_zsmul]⟩)
      (fun n => ⟨(), by simp⟩) (fun n => ⟨(), by simp⟩)
  have a2 : IsNoetherianRing (MonoidAlgebra k (Multiplicative (ℤ × ℤ))) :=
    groupStep j (.ofAdd (1, 0))
      (fun g => ⟨g.toAdd.1, .ofAdd g.toAdd.2, by
        apply Multiplicative.toAdd.injective; ext <;> simp [j]⟩)
      (fun n => ⟨n, mul_comm _ _⟩) (fun n => ⟨n, mul_comm _ _⟩)
  have hx : ∀ i : ℤ, (⟨1, 0, 0⟩ : Heis) ^ i = ⟨i, 0, 0⟩ := by
    intro i
    let f : Multiplicative ℤ →* Heis :=
      { toFun := fun n => ⟨n.toAdd, 0, 0⟩, map_one' := rfl, map_mul' := by intros; ext <;> simp }
    have := map_zpow f (.ofAdd 1) i
    rw [← ofAdd_zsmul] at this
    simpa [f] using this.symm
  refine groupStep i2 ⟨1, 0, 0⟩
      (fun g => ⟨g.a, .ofAdd (g.b, g.c), by rw [hx]; ext <;> simp [i2]⟩)
      (fun n => ⟨.ofAdd (n.toAdd.1, n.toAdd.2 + n.toAdd.1), by ext <;> simp [i2]⟩)
      (fun n => ⟨.ofAdd (n.toAdd.1, n.toAdd.2 - n.toAdd.1), by ext <;> simp [i2]⟩)

theorem hzNoeth (k : Type*) [CommRing k] [IsNoetherianRing k] (n : ℕ) :
    IsNoetherianRing (MonoidAlgebra k (HZ n)) := by
  induction n with
  | zero =>
    have := heisNoeth k
    exact groupStep (MonoidHom.inl Heis (Multiplicative (Fin 0 → ℤ))) 1
      (fun g => ⟨0, g.1, by
        ext1
        · simp
        · exact Subsingleton.elim _ _⟩)
      (fun n => ⟨n, by simp⟩) (fun n => ⟨n, by simp⟩)
  | succ n ih =>
    let c : Multiplicative (Fin n → ℤ) →* Multiplicative (Fin (n + 1) → ℤ) :=
      { toFun := fun v => .ofAdd (Fin.cons 0 v.toAdd)
        map_one' := by
          apply Multiplicative.toAdd.injective; funext i; refine Fin.cases ?_ ?_ i <;> simp
        map_mul' := fun a b => by
          apply Multiplicative.toAdd.injective; funext i; refine Fin.cases ?_ ?_ i <;> simp }
    exact groupStep (MonoidHom.prodMap (MonoidHom.id Heis) c)
      (1, .ofAdd (Pi.single 0 1))
      (fun g => ⟨g.2.toAdd 0, (g.1, .ofAdd (Fin.tail g.2.toAdd)), by
        ext1
        · simp
        · apply Multiplicative.toAdd.injective; funext i
          refine Fin.cases ?_ ?_ i
          · simp [c]
          · intro i; simp [c, Fin.tail]⟩)
      (fun n => ⟨n, by ext1 <;> simp [mul_comm]⟩) (fun n => ⟨n, by ext1 <;> simp [mul_comm]⟩)

end Group

end Noeth
