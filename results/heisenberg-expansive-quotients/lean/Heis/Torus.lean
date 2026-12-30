import Heis.Step

/-! # Submodules of null modules are null (parameter not a root of unity) -/

open Polynomial

set_option linter.unusedSectionVars false

universe u

namespace Twist

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- restriction of an automorphism to a subspace -/
def restr (e : V ≃ₗ[ℂ] V) (U : Submodule ℂ V) (h : ∀ v, e v ∈ U ↔ v ∈ U) : U ≃ₗ[ℂ] U where
  toFun u := ⟨e u, (h _).2 u.2⟩
  invFun u := ⟨e.symm u, (h _).1 (by rw [e.apply_symm_apply]; exact u.2)⟩
  map_add' a b := Subtype.ext (map_add e _ _)
  map_smul' c a := Subtype.ext (map_smul e _ _)
  left_inv u := Subtype.ext (e.symm_apply_apply _)
  right_inv u := Subtype.ext (e.apply_symm_apply _)

lemma aeval_mem (f : V →ₗ[ℂ] V) (N : Submodule ℂ V) (h : ∀ v ∈ N, f v ∈ N) (p : ℂ[X]) :
    ∀ v ∈ N, aeval f p v ∈ N := by
  intro v hv
  have h1 : ∀ i : ℕ, f^[i] v ∈ N := by
    intro i
    induction i with
    | zero => exact hv
    | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih
  rw [aeval_apply]
  exact N.sum_mem fun i _ => N.smul_mem _ (h1 i)

/-- elements that a nonzero polynomial in `f` moves into `N` -/
def tors (f : V →ₗ[ℂ] V) (N : Submodule ℂ V) (h : ∀ v ∈ N, f v ∈ N) : Submodule ℂ V where
  carrier := {v | ∃ p : ℂ[X], p ≠ 0 ∧ aeval f p v ∈ N}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [map_add]
    refine N.add_mem ?_ ?_
    · rw [mul_comm, map_mul, Module.End.mul_apply]; exact aeval_mem f N h _ _ ha
    · rw [map_mul, Module.End.mul_apply]; exact aeval_mem f N h _ _ hb
  smul_mem' := by
    rintro c a ⟨p, hp, ha⟩
    exact ⟨p, hp, by rw [map_smul]; exact N.smul_mem _ ha⟩

/-- `g` preserves the `f`-torsion if `g f = a f g` -/
lemma tors_stable (f g : V →ₗ[ℂ] V) (N : Submodule ℂ V) (h : ∀ v ∈ N, f v ∈ N)
    (hg : ∀ v ∈ N, g v ∈ N) (a : ℂ) (ha : a ≠ 0) (hgf : ∀ v, g (f v) = a • f (g v)) :
    ∀ v ∈ tors f N h, g v ∈ tors f N h := by
  rintro v ⟨p, hp, hv⟩
  refine ⟨sig a ha p, by simpa using hp, ?_⟩
  rw [← sig_semilinear f g a ha hgf]
  exact hg _ hv

/-- An element that is torsion for both `X` and `Y` modulo `N` lies in `N`. -/
lemma both (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζ : ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1) (X Y : V ≃ₗ[ℂ] V)
    (hYX : ∀ v, Y (X v) = ζ • X (Y v)) (N : Submodule ℂ V) (hX : ∀ v, X v ∈ N ↔ v ∈ N)
    (hY : ∀ v, Y v ∈ N ↔ v ∈ N) (n : ℕ) :
    ∀ (p : ℂ[X]), p ≠ 0 → p.natDegree = n → ∀ v ∈ tors Y.toLinearMap N (fun v => (hY v).2),
      aeval X.toLinearMap p v ∈ N → v ∈ N := by
  have hXY : ∀ v, X (Y v) = ζ⁻¹ • Y (X v) := fun v => by
    rw [hYX, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
  have hTX : ∀ v ∈ tors Y.toLinearMap N (fun v => (hY v).2),
      X v ∈ tors Y.toLinearMap N (fun v => (hY v).2) :=
    tors_stable Y.toLinearMap X.toLinearMap N _ (fun v => (hX v).2) ζ⁻¹ (inv_ne_zero hζ0) hXY
  -- the case of an eigenvector
  have eig : ∀ (l : ℂ), ∀ u ∈ tors Y.toLinearMap N (fun v => (hY v).2),
      X u - l • u ∈ N → u ∈ N := by
    rintro l u ⟨q, hq, hqu⟩ hl
    by_contra hu
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_zero, hX] at hl
      exact hu hl
    let y : ℕ → V ⧸ N := fun i => N.mkQ (Y^[i] u)
    let X' : Module.End ℂ (V ⧸ N) := N.mapQ N X.toLinearMap (fun v hv => (hX v).2 hv)
    have h1 : ∀ i : ℕ, X (Y^[i] u) - (l * ζ⁻¹ ^ i) • Y^[i] u ∈ N := by
      intro i
      induction i with
      | zero => simpa using hl
      | succ i ih =>
        rw [Function.iterate_succ_apply', hXY]
        have := N.smul_mem ζ⁻¹ ((hY _).2 ih)
        rw [map_sub, map_smul, smul_sub, smul_smul] at this
        convert! this using 3
        ring
    have h2 : ∀ i : ℕ, Y^[i] u ∉ N := by
      intro i
      induction i with
      | zero => exact hu
      | succ i ih => rw [Function.iterate_succ_apply', hY]; exact ih
    have h3 : ∀ i, X'.HasEigenvector (l * ζ⁻¹ ^ i) (y i) := by
      intro i
      refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => h2 i ?_⟩
      · change N.mkQ (X (Y^[i] u)) = (l * ζ⁻¹ ^ i) • N.mkQ (Y^[i] u)
        rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact h1 i
      · exact (Submodule.Quotient.mk_eq_zero _).1 h
    have hinj : Function.Injective fun i : ℕ => l * ζ⁻¹ ^ i := by
      have key : ∀ i j : ℕ, i < j → ζ⁻¹ ^ i ≠ ζ⁻¹ ^ j := by
        intro i j hij h
        rw [inv_pow, inv_pow, inv_inj] at h
        apply hζ (j - i) (by omega)
        have h4 : ζ ^ i * ζ ^ (j - i) = ζ ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, h]
        exact mul_left_cancel₀ (pow_ne_zero _ hζ0) h4
      intro i j h
      have h := mul_left_cancel₀ hl0 h
      rcases lt_trichotomy i j with h5 | h5 | h5
      · exact absurd h (key i j h5)
      · exact h5
      · exact absurd h.symm (key j i h5)
    have h4 := Module.End.eigenvectors_linearIndependent' X' _ hinj y h3
    have h5 : ∑ i ∈ q.support, q.coeff i • y i = 0 := by
      rw [aeval_apply] at hqu
      have := (Submodule.Quotient.mk_eq_zero N).2 hqu
      rw [← Submodule.mkQ_apply, map_sum] at this
      simp only [map_smul] at this
      exact this
    have h6 := linearIndependent_iff'.1 h4 q.support q.coeff h5
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hq
    exact mem_support_iff.1 hi (h6 i hi)
  induction n with
  | zero =>
    intro p hp hd v _ hv
    rw [natDegree_eq_zero] at hd
    obtain ⟨c, rfl⟩ := hd
    have hc : c ≠ 0 := by simpa using hp
    rw [aeval_C, Module.algebraMap_end_apply] at hv
    have := N.smul_mem c⁻¹ hv
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  | succ n ih =>
    intro p hp hd v hv hpv
    obtain ⟨l, hl⟩ := Complex.exists_root (f := p) (by
      rw [← natDegree_pos_iff_degree_pos]; omega)
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hl
    have hr : r ≠ 0 := right_ne_zero_of_mul hp
    have hdr : r.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero l) hr, natDegree_X_sub_C] at hd; omega
    refine ih r hr hdr v hv (eig l _ (aeval_mem _ _ hTX r v hv) ?_)
    rw [map_mul, Module.End.mul_apply] at hpv
    simpa using hpv

variable {B : Type} [AddCommGroup B] [Module ℂ B] {W : Type u} [AddCommGroup W] [Module ℂ W]

theorem null_sub (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζ : ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1)
    (P Q : B ≃ₗ[ℂ] B) (hPQ : ∀ b, P (Q b) = ζ • Q (P b))
    (hTF : TF P Q) (X Y : V ≃ₗ[ℂ] V) (hYX : ∀ v, Y (X v) = ζ • X (Y v))
    (X' Y' : W ≃ₗ[ℂ] W) (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    (hfX : ∀ w, f (X' w) = X (f w)) (hfY : ∀ w, f (Y' w) = Y (f w))
    (hN : Null P Q X Y) : Null P Q X' Y' := by
  let N := LinearMap.range f
  have hX : ∀ v, X v ∈ N ↔ v ∈ N := fun v => by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨X'.symm w, X.injective ?_⟩
      rw [← hfX, X'.apply_symm_apply, hw]
    · rintro ⟨w, rfl⟩; exact ⟨X' w, hfX w⟩
  have hY : ∀ v, Y v ∈ N ↔ v ∈ N := fun v => by
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Y'.symm w, Y.injective ?_⟩
      rw [← hfY, Y'.apply_symm_apply, hw]
    · rintro ⟨w, rfl⟩; exact ⟨Y' w, hfY w⟩
  have hXY : ∀ v, X (Y v) = ζ⁻¹ • Y (X v) := fun v => by
    rw [hYX, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
  let U := tors X.toLinearMap N (fun v => (hX v).2)
  have hUX : ∀ v, X v ∈ U ↔ v ∈ U := fun v => by
    constructor
    · rintro ⟨p, hp, h⟩
      refine ⟨p, hp, (hX _).1 ?_⟩
      have := sig_semilinear X.toLinearMap X.toLinearMap 1 one_ne_zero (by simp) p v
      have h1 : sig 1 one_ne_zero p = p := by simp [sig]
      rw [h1] at this
      exact this ▸ h
    · exact tors_stable X.toLinearMap X.toLinearMap N _ (fun v => (hX v).2) 1 one_ne_zero
        (by simp) v
  have hUY : ∀ v, Y v ∈ U ↔ v ∈ U := fun v => by
    constructor
    · intro h
      have := tors_stable X.toLinearMap Y.symm.toLinearMap N (fun v => (hX v).2)
        (fun v hv => (hY _).1 (by simpa using hv)) ζ⁻¹ (inv_ne_zero hζ0) (fun v => by
          change Y.symm (X v) = ζ⁻¹ • X (Y.symm v)
          apply Y.injective
          rw [map_smul, hYX, smul_smul, inv_mul_cancel₀ hζ0, one_smul]; simp) _ h
      simpa using this
    · exact tors_stable X.toLinearMap Y.toLinearMap N _ (fun v => (hY v).2) ζ hζ0 hYX v
  have hNU : ∀ w, f w ∈ U := fun w => ⟨1, one_ne_zero, by simp [N]⟩
  -- first pass to the `X`-torsion part
  have h1 : Null P Q (restr X U hUX) (restr Y U hUY) := by
    refine step ζ hζ0 P Q hPQ hTF X Y hYX _ _ U.subtype U.injective_subtype (fun _ => rfl)
      (fun _ => rfl) ?_ hN
    intro p v hp hv
    rw [Submodule.range_subtype] at hv ⊢
    obtain ⟨q, hq, h⟩ := hv
    exact ⟨q * p, mul_ne_zero hq hp, by rwa [map_mul, Module.End.mul_apply]⟩
  -- the rest is `Y`-torsion-free
  have h2 : Null Q P Y' X' := by
    refine step ζ⁻¹ (inv_ne_zero hζ0) Q P (fun b => by
      rw [hPQ, smul_smul, inv_mul_cancel₀ hζ0, one_smul]) (hTF.swap ζ hζ0 hPQ)
      (restr Y U hUY) (restr X U hUX) (fun v => Subtype.ext (hXY v)) Y' X' (f.codRestrict U hNU)
      (fun a b h => hf (congrArg Subtype.val h)) (fun w => Subtype.ext (hfY w))
      (fun w => Subtype.ext (hfX w)) ?_ h1.swap
    rintro q ⟨v, p, hp, hpv⟩ hq ⟨w, hw⟩
    have h3 : aeval Y.toLinearMap q v = f w := by
      have h4 := congrArg Subtype.val hw
      rw [aeval_apply] at h4 ⊢
      rw [← show ((f.codRestrict U hNU w : U) : V) = f w from rfl, h4]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul]
      congr 1
      have : ∀ (i : ℕ) (u : U), ((restr Y U hUY)^[i] u : V) = Y^[i] (u : V) := by
        intro i
        induction i with
        | zero => intro u; rfl
        | succ i ih => intro u; rw [Function.iterate_succ_apply, ih]; rfl
      exact (this i ⟨v, p, hp, hpv⟩).symm
    obtain ⟨w', hw'⟩ := both ζ hζ0 hζ X Y hYX N hX hY _ p hp rfl v
      ⟨q, hq, h3 ▸ ⟨w, rfl⟩⟩ hpv
    exact ⟨w', Subtype.ext hw'⟩
  exact h2.swap

end Twist
