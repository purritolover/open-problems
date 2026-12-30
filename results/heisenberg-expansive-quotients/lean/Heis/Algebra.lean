import Heis.Noeth
import Heis.Eigen
import Heis.Torus
import Heis.Density

/-! # Submodules of modules without bounded functionals, for `ℍ × ℤ^k` -/

set_option linter.unusedSectionVars false

universe u

namespace Bd

open Noeth Twist

section layers
variable {G : Type} [Group G]

/-- `c` acts by a scalar of modulus one -/
def Sc (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] [Module ℂ V] (c : G) : Prop :=
  ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ v : V, act c v = ζ • v

/-- The theorem for all modules on which the elements of `L` act by scalars and `z` trivially. -/
def Good (z : G) (L : Set G) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] [Module ℂ V]
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) V] [IsNoetherian (MonoidAlgebra ℂ G) V],
    (∀ d ∈ L, Sc V d) → (∀ v : V, act z v = v) → ¬ HasBd G V →
      ∀ W : Submodule (MonoidAlgebra ℂ G) V, ¬ HasBd G W

theorem layer (z : G) (L : Set G) (c : G)
    (hc : ∀ (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] [Module ℂ V]
      [IsScalarTower ℂ (MonoidAlgebra ℂ G) V], (∀ d ∈ L, Sc V d) → (∀ v : V, act z v = v) →
      ∀ (g : G) (v : V), act c (act g v) = act g (act c v))
    (h : Good.{u} z (insert c L)) : Good.{u} z L := by
  intro V _ _ _ _ _ hL hz hV W hW
  have hcV := hc V hL hz
  obtain ⟨ζ, hζ, φ, hφ0, hφb, hφ⟩ := eigen (V := W) c
    (fun g w => Subtype.ext (by simpa only [act_coe] using hcV g w)) hW
  refine hφ0 (descend c ζ hcV hV ?_ W φ hφb hφ)
  intro N hN
  have hq : ∀ (g : G) (v : V), act g (N.mkQ v) = N.mkQ (act g v) := fun g v =>
    (map_smul N.mkQ _ _).symm
  have hqs : ∀ (a : ℂ) (v : V), a • (N.mkQ v) = N.mkQ (a • v) := fun a v => rfl
  refine h (V ⧸ N) ?_ ?_ (fun h => hV (h.of_surj N.mkQ N.mkQ_surjective))
  · intro d hd
    rcases Set.mem_insert_iff.1 hd with rfl | hd
    · refine ⟨ζ, hζ, fun v => ?_⟩
      obtain ⟨v, rfl⟩ := N.mkQ_surjective v
      rw [hq, hqs, ← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hN v)
    · obtain ⟨a, ha, h1⟩ := hL d hd
      refine ⟨a, ha, fun v => ?_⟩
      obtain ⟨v, rfl⟩ := N.mkQ_surjective v
      rw [hq, h1, hqs]
  · intro v
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    rw [hq, hz]

theorem layers (z : G) (C : Finset G) (hC : ∀ c ∈ C, ∀ g : G, c * g = g * c)
    (h : Good.{u} z C) : Good.{u} z ∅ := by
  classical
  induction C using Finset.induction_on with
  | empty => simpa using h
  | insert c C _ ih =>
    refine ih (fun d hd => hC d (Finset.mem_insert_of_mem hd)) (layer z C c ?_ (by simpa using h))
    intro V _ _ _ _ _ _ g v
    rw [← act_mul, ← act_mul, hC c (Finset.mem_insert_self _ _)]

variable {V : Type u} [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] [Module ℂ V]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) V]

variable (V) in
/-- the elements acting by scalars of modulus one form a subgroup -/
def scal : Subgroup G where
  carrier := {c | Sc V c}
  one_mem' := ⟨1, by simp, fun v => by rw [act_one, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    exact ⟨y * x, by simp [hx, hy], fun v => by rw [act_mul, hb, act_smul, ha, smul_smul]⟩
  inv_mem' := by
    rintro a ⟨x, hx, ha⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    refine ⟨x⁻¹, by simp [hx], fun v => ?_⟩
    have h1 := ha (act a⁻¹ v)
    rw [← act_mul, mul_inv_cancel, act_one] at h1
    conv_rhs => rw [h1]
    rw [smul_smul, inv_mul_cancel₀ hx0, one_smul]

end layers

section HZ
variable {k : ℕ}

def gz (k : ℕ) : HZ k := (⟨0, 0, 1⟩, 1)
def gt (j : Fin k) : HZ k := (1, .ofAdd (Pi.single j 1))
/-- `x^p₁ y^p₂` -/
def mon (k : ℕ) (p : ℤ × ℤ) : HZ k := (⟨p.1, p.2, 0⟩, 1)

noncomputable def cen (k : ℕ) : Finset (HZ k) := by
  classical exact insert (gz k) (Finset.univ.image gt)

lemma cen_central : ∀ c ∈ cen k, ∀ g : HZ k, c * g = g * c := by
  classical
  intro c hc g
  rcases Finset.mem_insert.1 hc with rfl | hc
  · ext1
    · ext <;> simp [gz, add_comm]
    · simp [gz]
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    ext1
    · simp [gt]
    · exact mul_comm _ _

/-- the homomorphism `n ↦ x^(an) y^(bn) z^(cn)` when `ab = 0` -/
def line (k : ℕ) (a b c : ℤ) (h : a * b = 0) : Multiplicative ℤ →* HZ k where
  toFun n := (⟨a * n.toAdd, b * n.toAdd, c * n.toAdd⟩, 1)
  map_one' := by ext1 <;> [ext; rfl] <;> simp
  map_mul' m n := by
    ext1
    · ext
      · simp [mul_add]
      · simp [mul_add]
      · have : b * m.toAdd * (a * n.toAdd) = 0 := by linear_combination m.toAdd * n.toAdd * h
        simp [mul_add, this]
    · simp

lemma line_mem (H : Subgroup (HZ k)) (a b c : ℤ) (h : a * b = 0) (hm : ((⟨a, b, c⟩, 1) : HZ k) ∈ H)
    (n : ℤ) : ((⟨a * n, b * n, c * n⟩, 1) : HZ k) ∈ H := by
  have h1 := map_zpow (line k a b c h) (.ofAdd 1) n
  rw [← ofAdd_zsmul] at h1
  have h2 : line k a b c h (.ofAdd (n • 1)) = ((⟨a * n, b * n, c * n⟩, 1) : HZ k) := by
    simp [line]
  have h3 : line k a b c h (.ofAdd 1) = ((⟨a, b, c⟩, 1) : HZ k) := by simp [line]
  rw [← h2, h1, h3]
  exact H.zpow_mem hm n

/-- all central elements of the obvious form lie in a subgroup containing the generators -/
lemma cen_mem (H : Subgroup (HZ k)) (hH : ∀ c ∈ cen k, c ∈ H) (c : ℤ)
    (n : Multiplicative (Fin k → ℤ)) : ((⟨0, 0, c⟩, n) : HZ k) ∈ H := by
  classical
  have h1 : ((⟨0, 0, c⟩, 1) : HZ k) ∈ H := by
    have := line_mem H 0 0 1 (by simp) (hH _ (Finset.mem_insert_self _ _)) c
    simpa using this
  have h2 : ((1, n) : HZ k) ∈ H := by
    let H' : AddSubgroup (Fin k → ℤ) :=
      { carrier := {v | ((1, .ofAdd v) : HZ k) ∈ H}
        zero_mem' := H.one_mem
        add_mem' := fun {a b} ha hb => by
          have := H.mul_mem ha hb
          simpa [← ofAdd_add] using this
        neg_mem' := fun {a} ha => by
          have := H.inv_mem ha
          simpa [← ofAdd_neg] using this }
    have h3 : ∀ j, (Pi.single j 1 : Fin k → ℤ) ∈ H' := fun j =>
      hH _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have h4 : n.toAdd = ∑ j, n.toAdd j • (Pi.single j 1 : Fin k → ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have h5 : n.toAdd ∈ H' := by
      rw [h4]; exact H'.sum_mem fun j _ => H'.zsmul_mem (h3 j) _
    exact h5
  have := H.mul_mem h1 h2
  simpa using this

/-- all but finitely many scalar directions: `x`, `y` have scalar `q`-th powers -/
theorem good_finite (q : ℕ) (hq : 0 < q) :
    Good.{u} (gz k ^ q) (insert (mon k (q, 0)) (insert (mon k (0, q)) (cen k : Set (HZ k)))) := by
  intro V _ _ _ _ _ hL _ hV W hW
  let H : Subgroup (HZ k) := scal V
  have hx : mon k (q, 0) ∈ H := hL _ (by simp)
  have hy : mon k (0, q) ∈ H := hL _ (by simp)
  have hcen : ∀ c ∈ cen k, c ∈ H := fun c hc => hL _ (by simp [hc])
  have hq0 : (q : ℤ) ≠ 0 := by omega
  -- every functional has bounded orbits
  have hall : ∀ φ : V →ₗ[ℂ] ℂ, Bounded (G := HZ k) φ := by
    intro φ v
    let I := Finset.Ico (0 : ℤ) q ×ˢ Finset.Ico (0 : ℤ) q
    refine ⟨∑ p ∈ I, ‖φ (act (mon k p) v)‖, fun g => ?_⟩
    let p : ℤ × ℤ := (g.1.a % q, g.1.b % q)
    have hp : p ∈ I := by
      simp only [I, p, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨Int.emod_nonneg _ hq0, Int.emod_lt_of_pos _ (by omega)⟩,
        ⟨Int.emod_nonneg _ hq0, Int.emod_lt_of_pos _ (by omega)⟩⟩
    let a := g.1.a / q
    let b := g.1.b / q
    have h1 : ((⟨q * a, 0, 0⟩, 1) : HZ k) ∈ H := by
      simpa using line_mem H q 0 0 (by simp) hx a
    have h2 : ((⟨0, q * b, 0⟩, 1) : HZ k) ∈ H := by
      simpa using line_mem H 0 q 0 (by simp) hy b
    have h3 := cen_mem H hcen (g.1.c - p.2 * (q * a)) g.2
    have h4 : g = mon k p * (((⟨q * a, 0, 0⟩, 1) : HZ k) * ((⟨0, q * b, 0⟩, 1) : HZ k) *
        ((⟨0, 0, g.1.c - p.2 * (q * a)⟩, g.2) : HZ k)) := by
      ext1
      · ext
        · simp [mon, p, a, Int.emod_add_mul_ediv]
        · simp [mon, p, b, Int.emod_add_mul_ediv]
        · simp [mon]
      · simp [mon]
    obtain ⟨x, hx1, hx2⟩ := H.mul_mem (H.mul_mem h1 h2) h3
    rw [h4, act_mul, hx2, act_smul, map_smul, norm_smul, hx1, one_mul]
    exact Finset.single_le_sum (f := fun p => ‖φ (act (mon k p) v)‖)
      (fun _ _ => norm_nonneg _) hp
  obtain ⟨φ, hφ, -⟩ := hW
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  have hw0 : (w : V) ≠ 0 := fun h => hw (by
    have : w = 0 := Subtype.ext h
    rw [this, map_zero])
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V →ₗ[ℂ] ℂ, ψ w ≠ 0 := by
    by_contra h; push Not at h
    exact hw0 ((Module.forall_dual_apply_eq_zero_iff ℂ (w : V)).1 h)
  exact hV ⟨ψ, fun h => hψ (by rw [h]; rfl), hall ψ⟩

theorem good_root (q : ℕ) (hq : 0 < q) : Good.{u} (gz k ^ q) (cen k : Set (HZ k)) := by
  have hzq : ∀ n : ℤ, ((⟨0, 0, q * n⟩, 1) : HZ k) = (gz k ^ q) ^ n := by
    intro n
    have h1 := map_zpow (line k 0 0 1 (by simp)) (.ofAdd 1) (q * n)
    rw [← ofAdd_zsmul] at h1
    have h2 : line k 0 0 1 (by simp) (.ofAdd 1) = gz k := by simp [line, gz]
    rw [h2, zpow_mul, zpow_natCast] at h1
    rw [← h1]; simp [line, mul_comm]
  have hcomm : ∀ (p : ℤ × ℤ), (∃ r : ℤ × ℤ, p = (q * r.1, q * r.2)) →
      ∀ (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra ℂ (HZ k)) V] [Module ℂ V]
      [IsScalarTower ℂ (MonoidAlgebra ℂ (HZ k)) V],
      (∀ v : V, act (gz k ^ q) v = v) →
      ∀ (g : HZ k) (v : V), act (mon k p) (act g v) = act g (act (mon k p) v) := by
    rintro _ ⟨r, rfl⟩ V _ _ _ _ hz g v
    have hz' : ∀ (n : ℤ) (v : V), act ((gz k ^ q) ^ n) v = v := by
      let S : Subgroup (HZ k) :=
        { carrier := {g | ∀ v : V, act g v = v}
          one_mem' := act_one
          mul_mem' := fun ha hb v => by rw [act_mul, hb, ha]
          inv_mem' := fun {a} ha v => by
            conv_lhs => rw [← ha v]
            rw [← act_mul, inv_mul_cancel, act_one] }
      exact fun n => S.zpow_mem (show gz k ^ q ∈ S from hz) n
    have h1 : mon k (q * r.1, q * r.2) * g =
        g * mon k (q * r.1, q * r.2) * ((⟨0, 0, q * (r.2 * g.1.a - g.1.b * r.1)⟩, 1) : HZ k) := by
      ext1
      · ext
        · simp [mon, add_comm]
        · simp [mon, add_comm]
        · simp [mon]; ring
      · simp [mon]
    rw [← act_mul, h1, hzq, act_mul, hz', act_mul]
  refine layer _ _ (mon k (0, q)) (fun V _ _ _ _ _ hz => hcomm _ ⟨(0, 1), by simp⟩ V hz) ?_
  exact layer _ _ (mon k (q, 0)) (fun V _ _ _ _ _ hz => hcomm _ ⟨(1, 0), by simp⟩ V hz)
    (good_finite q hq)

section tw
variable {V : Type u} [AddCommGroup V] [Module (MonoidAlgebra ℂ (HZ k)) V] [Module ℂ V]
  [IsScalarTower ℂ (MonoidAlgebra ℂ (HZ k)) V]

variable (V) in
noncomputable def MV (p : ℤ × ℤ) : V →ₗ[ℂ] V where
  toFun := act (mon k p)
  map_add' := act_add _
  map_smul' c v := act_smul _ c v

/-- an element acts by a scalar times a monomial -/
lemma act_eq (hL : ∀ d ∈ (cen k : Set (HZ k)), Sc V d) (g : HZ k) :
    ∃ x : ℂ, ‖x‖ = 1 ∧ ∀ v : V, act g v = x • MV (k := k) V (g.1.a, g.1.b) v := by
  obtain ⟨x, hx, h⟩ := cen_mem (scal V) (fun c hc => hL c hc) g.1.c g.2
  refine ⟨x, hx, fun v => ?_⟩
  have : g = mon k (g.1.a, g.1.b) * ((⟨0, 0, g.1.c⟩, g.2) : HZ k) := by
    ext1
    · ext <;> simp [mon]
    · simp [mon]
  conv_lhs => rw [this, act_mul, h, act_smul]
  rfl

lemma MV_mul (ζ : ℂ) (hz : ∀ v : V, act (gz k) v = ζ • v) (hζ : ζ ≠ 0) (p q : ℤ × ℤ) (v : V) :
    MV (k := k) V p (MV (k := k) V q v) = ζ ^ (p.2 * q.1) • MV (k := k) V (p + q) v := by
  have hzn : ∀ (n : ℤ) (v : V), act (gz k ^ n) v = ζ ^ n • v := by
    have hzn : ∀ (n : ℕ) (v : V), act (gz k ^ n) v = ζ ^ n • v := by
      intro n
      induction n with
      | zero => intro v; simp [act_one]
      | succ n ih => intro v; rw [pow_succ, act_mul, hz, act_smul, ih, smul_smul, pow_succ, mul_comm]
    intro n v
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using hzn m v
    · have h1 := hzn m (act (gz k ^ (-(m : ℤ))) v)
      rw [← act_mul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, act_one] at h1
      conv_rhs => rw [h1]
      rw [smul_smul, ← zpow_natCast ζ m, ← zpow_add₀ hζ, neg_add_cancel, zpow_zero, one_smul]
  have h1 := map_zpow (line k 0 0 1 (by simp)) (.ofAdd 1) (p.2 * q.1)
  rw [← ofAdd_zsmul] at h1
  have h2 : line k 0 0 1 (by simp) (.ofAdd 1) = gz k := by simp [line, gz]
  rw [h2] at h1
  have h3 : mon k p * mon k q = mon k (p + q) * gz k ^ (p.2 * q.1) := by
    rw [← h1]
    ext1
    · ext <;> simp [mon, line, mul_comm]
    · simp [mon, line]
  change act (mon k p) (act (mon k q) v) = ζ ^ (p.2 * q.1) • act (mon k (p + q)) v
  rw [← act_mul, h3, act_mul, hzn, act_smul]

/-- action of a group element as a linear automorphism -/
noncomputable def actE (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra ℂ (HZ k)) V]
    [Module ℂ V] [IsScalarTower ℂ (MonoidAlgebra ℂ (HZ k)) V] (g : HZ k) : V ≃ₗ[ℂ] V where
  toFun := act g
  invFun := act g⁻¹
  map_add' := act_add _
  map_smul' c v := act_smul _ c v
  left_inv v := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv v := by rw [← act_mul, mul_inv_cancel, act_one]

lemma MV_zero (v : V) : MV (k := k) V 0 v = v := act_one v

/-- the case in which `z` acts by a scalar that is not a root of unity -/
theorem twisted (ζ : ℂ) (hζ1 : ‖ζ‖ = 1) (hroot : ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1)
    (hz : ∀ v : V, act (gz k) v = ζ • v) (hL : ∀ d ∈ (cen k : Set (HZ k)), Sc V d)
    [Module.Finite (MonoidAlgebra ℂ (HZ k)) V] (hV : ¬ HasBd (HZ k) V)
    (W : Submodule (MonoidAlgebra ℂ (HZ k)) V) : ¬ HasBd (HZ k) W := by
  have hζ : ζ ≠ 0 := by rintro rfl; simp at hζ1
  have hLW : ∀ d ∈ (cen k : Set (HZ k)), Sc W d := fun d hd => by
    obtain ⟨a, ha, h⟩ := hL d hd
    exact ⟨a, ha, fun w => Subtype.ext (h w)⟩
  have hzW : ∀ w : W, act (gz k) w = ζ • w := fun w => Subtype.ext (hz w)
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := MonoidAlgebra ℂ (HZ k)) (M := V)
  have hspan : Submodule.span ℂ (Set.range fun x : (ℤ × ℤ) × Fin n => MV (k := k) V x.1 (s x.2)) =
      ⊤ := by
    rw [eq_top_iff]
    rintro v -
    refine span_ind (G := HZ k) (s := Set.range s) (fun v => v ∈ Submodule.span ℂ
      (Set.range fun x : (ℤ × ℤ) × Fin n => MV (k := k) V x.1 (s x.2)))
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c)
      ?_ ?_ hs v
    · intro g x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨p, i⟩, rfl⟩ := hx
        obtain ⟨a, -, ha⟩ := act_eq hL g
        change act g (MV (k := k) V p (s i)) ∈ _
        rw [ha, MV_mul ζ hz hζ]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(_, i), rfl⟩))
      | zero => rw [act_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [act_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [act_smul]; exact Submodule.smul_mem _ _ hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(0, i), MV_zero _⟩
  have hNV : Null (Px ζ hζ1) (Qy ζ hζ1) (actE V (mon k (1, 0))) (actE V (mon k (0, 1))) := by
    refine null_of_no_bd ζ hζ1 (MV (k := k) V) (MV_mul ζ hz hζ) MV_zero (fun _ => rfl)
      (fun _ => rfl) s hspan ?_
    intro ψ hψ
    by_contra hne
    refine hV ⟨ψ, hne, fun v => ?_⟩
    obtain ⟨C, hC⟩ := hψ v
    refine ⟨C, fun g => ?_⟩
    obtain ⟨a, ha1, ha⟩ := act_eq hL g
    rw [ha, map_smul, norm_smul, ha1, one_mul]; exact hC _
  have hNW : Null (Px ζ hζ1) (Qy ζ hζ1) (actE W (mon k (1, 0))) (actE W (mon k (0, 1))) := by
    refine null_sub ζ hζ hroot _ _ (PQ ζ hζ1) (TF_L1 ζ hζ1) (actE V (mon k (1, 0)))
      (actE V (mon k (0, 1))) ?_ _ _ (W.subtype.restrictScalars ℂ) W.injective_subtype
      (fun _ => rfl) (fun _ => rfl) hNV
    intro v
    change MV (k := k) V (0, 1) (MV (k := k) V (1, 0) v) =
      ζ • MV (k := k) V (1, 0) (MV (k := k) V (0, 1) v)
    rw [MV_mul ζ hz hζ, MV_mul ζ hz hζ, add_comm]; simp
  rintro ⟨φ, hφ0, hφ⟩
  refine hφ0 (no_bd_of_null ζ hζ1 (MV (k := k) W) (MV_mul ζ hzW hζ) MV_zero (fun _ => rfl)
    (fun _ => rfl) hNW φ fun v => ?_)
  obtain ⟨C, hC⟩ := hφ v
  exact ⟨C, fun p => hC _⟩
end tw

theorem good_cen : Good.{u} (1 : HZ k) (cen k : Set (HZ k)) := by
  intro V _ _ _ _ _ hL _ hV W
  obtain ⟨ζ, hζ1, hz⟩ := hL (gz k) (by simp [cen])
  by_cases hroot : ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1
  · exact twisted ζ hζ1 hroot hz hL hV W
  · push Not at hroot
    obtain ⟨q, hq, h⟩ := hroot
    refine good_root q hq V hL (fun v => ?_) hV W
    have : ∀ (n : ℕ) (v : V), act (gz k ^ n) v = ζ ^ n • v := by
      intro n
      induction n with
      | zero => intro v; simp [act_one]
      | succ n ih => intro v; rw [pow_succ, act_mul, hz, act_smul, ih, smul_smul, pow_succ, mul_comm]
    rw [this, h, one_smul]

/-- **Main algebraic theorem.** A finitely generated module over the group algebra of `ℍ × ℤ^k`
without a nonzero functional with bounded orbits has no submodule with one. -/
theorem main (V : Type u) [AddCommGroup V] [Module (MonoidAlgebra ℂ (HZ k)) V] [Module ℂ V]
    [IsScalarTower ℂ (MonoidAlgebra ℂ (HZ k)) V] [Module.Finite (MonoidAlgebra ℂ (HZ k)) V]
    (hV : ¬ HasBd (HZ k) V) (W : Submodule (MonoidAlgebra ℂ (HZ k)) V) : ¬ HasBd (HZ k) W := by
  haveI := hzNoeth ℂ k
  exact layers 1 (cen k) cen_central good_cen V (by simp) act_one hV W

end HZ
end Bd
