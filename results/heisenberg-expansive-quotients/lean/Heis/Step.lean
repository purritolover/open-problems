import Heis.Tensor

/-! # Exactness for the quantum torus when the parameter is not a root of unity

`B` carries commuting-up-to-`ζ` operators `P` (right multiplication by `x`) and `Q` (right
multiplication by `y`), and a module `V` carries `X` and `Y`. `Null` says that the tensor product of
`B` and `V` over the twisted group algebra vanishes. -/

open TensorProduct Polynomial

set_option linter.unusedSectionVars false

universe u

namespace Twist

section defs
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- `β (b · a) v = β b (a · v)` for `a` a scalar, `x` or `y` -/
structure Balanced (P Q : B ≃ₗ[ℂ] B) (X Y : V ≃ₗ[ℂ] V) {E : Type u} [AddCommGroup E]
    (β : B →+ V →+ E) : Prop where
  smul : ∀ (c : ℂ) b v, β (c • b) v = β b (c • v)
  x : ∀ b v, β (P b) v = β b (X v)
  y : ∀ b v, β (Q b) v = β b (Y v)

/-- every balanced map vanishes -/
def Null (P Q : B ≃ₗ[ℂ] B) (X Y : V ≃ₗ[ℂ] V) : Prop :=
  ∀ (E : Type u) [AddCommGroup E] (β : B →+ V →+ E), Balanced P Q X Y β → β = 0

/-- no element of `B` is a zero divisor -/
def TF (P Q : B ≃ₗ[ℂ] B) : Prop :=
  ∀ (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℂ), S.Nonempty → (∀ s ∈ S, a s ≠ 0) → ∀ b : B,
    ∑ s ∈ S, a s • (P^[s.1] (Q^[s.2] b)) = 0 → b = 0

lemma Balanced.swap {P Q : B ≃ₗ[ℂ] B} {X Y : V ≃ₗ[ℂ] V} {E : Type u} [AddCommGroup E]
    {β : B →+ V →+ E} (h : Balanced P Q X Y β) : Balanced Q P Y X β := ⟨h.smul, h.y, h.x⟩

lemma Null.swap {P Q : B ≃ₗ[ℂ] B} {X Y : V ≃ₗ[ℂ] V} (h : Null P Q X Y) : Null Q P Y X :=
  fun E _ β hβ => h E β hβ.swap

lemma iter_comm (P Q : B ≃ₗ[ℂ] B) (ζ : ℂ) (hPQ : ∀ b, P (Q b) = ζ • Q (P b)) (i j : ℕ) (b : B) :
    P^[i] (Q^[j] b) = ζ ^ (i * j) • Q^[j] (P^[i] b) := by
  have smulP : ∀ (i : ℕ) (c : ℂ) b, P^[i] (c • b) = c • P^[i] b := by
    intro i c b
    induction i generalizing b with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply, map_smul, ih, Function.iterate_succ_apply]
  have h1 : ∀ (j : ℕ) b, P (Q^[j] b) = ζ ^ j • Q^[j] (P b) := by
    intro j b
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', hPQ, ih, map_smul, smul_smul, Function.iterate_succ_apply',
        pow_succ']
  induction i generalizing b with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, h1, smulP, ih, smul_smul, Function.iterate_succ_apply]
    congr 1; ring

lemma TF.swap {P Q : B ≃ₗ[ℂ] B} (ζ : ℂ) (hζ : ζ ≠ 0) (hPQ : ∀ b, P (Q b) = ζ • Q (P b))
    (h : TF P Q) : TF Q P := by
  classical
  intro S a hS ha b hb
  refine h (S.image Prod.swap) (fun s => a s.swap * (ζ ^ (s.1 * s.2))⁻¹) (hS.image _) ?_ b ?_
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact mul_ne_zero (ha t ht) (inv_ne_zero (pow_ne_zero _ hζ))
  · rw [Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h), ← hb]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
    rw [iter_comm P Q ζ hPQ, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hζ)]
end defs

/-- `ℂ[X]`-module structure in which `X` acts by `f` -/
@[reducible] noncomputable def polyMod {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) :
    Module ℂ[X] V := Module.compHom V (aeval f : ℂ[X] →ₐ[ℂ] Module.End ℂ V).toRingHom

lemma aeval_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) (p : ℂ[X]) (v : V) :
    aeval f p v = ∑ i ∈ p.support, p.coeff i • f^[i] v := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_self _), LinearMap.sum_apply]
  rw [← Finset.sum_subset (fun i hi => Finset.mem_range.2
    (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi)))]
  · exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, Module.End.pow_apply]
  · intro i _ hi
    rw [notMem_support_iff.1 hi]; simp

/-- the automorphism `X ↦ a X` of `ℂ[X]` -/
noncomputable def sig (a : ℂ) (ha : a ≠ 0) : ℂ[X] ≃ₐ[ℂ] ℂ[X] :=
  AlgEquiv.ofAlgHom (aeval (C a * X)) (aeval (C a⁻¹ * X))
    (by ext; simp [← mul_assoc, ← C_mul, ha]) (by ext; simp [← mul_assoc, ← C_mul, ha])

lemma sig_semilinear {V : Type*} [AddCommGroup V] [Module ℂ V] (f g : V →ₗ[ℂ] V) (a : ℂ)
    (ha : a ≠ 0) (h : ∀ v, g (f v) = a • f (g v)) (p : ℂ[X]) (v : V) :
    g (aeval f p v) = aeval f (sig a ha p) (g v) := by
  induction p using Polynomial.induction_on' generalizing v with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    have h1 : sig a ha (monomial n c) = C (c * a ^ n) * X ^ n := by
      simp only [sig, AlgEquiv.ofAlgHom_apply, aeval_monomial, mul_pow, ← C_pow]
      rw [C_mul]; simp [mul_assoc]
    rw [h1, map_mul, aeval_C, map_pow, aeval_X, aeval_monomial]
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, mul_smul]
    congr 1
    clear h1
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, h, map_smul, smul_smul, pow_succ,
        Module.End.mul_apply]

section step
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem step (ζ : ℂ) (hζ : ζ ≠ 0) (P Q : B ≃ₗ[ℂ] B) (hPQ : ∀ b, P (Q b) = ζ • Q (P b))
    (hTF : TF P Q) (X Y : V ≃ₗ[ℂ] V) (hYX : ∀ v, Y (X v) = ζ • X (Y v))
    (X' Y' : W ≃ₗ[ℂ] W) (f : W →ₗ[ℂ] V) (hf : Function.Injective f)
    (hfX : ∀ w, f (X' w) = X (f w)) (hfY : ∀ w, f (Y' w) = Y (f w))
    (htf : ∀ (p : ℂ[X]) (v : V), p ≠ 0 → aeval X.toLinearMap p v ∈ LinearMap.range f →
      v ∈ LinearMap.range f)
    (hN : Null P Q X Y) : Null P Q X' Y' := by
  letI mB : Module ℂ[X] B := polyMod P.toLinearMap
  letI mV : Module ℂ[X] V := polyMod X.toLinearMap
  letI mW : Module ℂ[X] W := polyMod X'.toLinearMap
  have sB : ∀ (p : ℂ[X]) (b : B), p • b = aeval P.toLinearMap p b := fun _ _ => rfl
  have sV : ∀ (p : ℂ[X]) (b : V), p • b = aeval X.toLinearMap p b := fun _ _ => rfl
  have sW : ∀ (p : ℂ[X]) (b : W), p • b = aeval X'.toLinearMap p b := fun _ _ => rfl
  have hB : ∀ b : B, b ≠ 0 → ∀ n : ℕ, LinearIndependent ℂ[X] fun j : Fin n => Q^[j] b := by
    intro b hb n
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hcon
    push Not at hcon
    obtain ⟨j0, hj0⟩ := hcon
    obtain ⟨i0, hi0⟩ := Polynomial.support_nonempty.2 hj0
    let S : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin n)).biUnion fun j =>
      (g j).support.map ⟨fun i => (i, (j : ℕ)), fun a b h => (Prod.ext_iff.1 h).1⟩
    let a : ℕ × ℕ → ℂ := fun s => if h : s.2 < n then (g ⟨s.2, h⟩).coeff s.1 else 0
    refine hb (hTF S a ⟨(i0, j0), ?_⟩ ?_ b ?_)
    · simp only [S, Finset.mem_biUnion, Finset.mem_map]
      exact ⟨j0, Finset.mem_univ _, i0, hi0, rfl⟩
    · intro s hs
      simp only [S, Finset.mem_biUnion, Finset.mem_map] at hs
      obtain ⟨j, -, i, hi, rfl⟩ := hs
      have h1 : a (i, (j : ℕ)) = (g j).coeff i := by simp [a]
      change a (i, (j : ℕ)) ≠ 0
      rw [h1]; exact mem_support_iff.1 hi
    · rw [Finset.sum_biUnion]
      · rw [← hg]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sB, aeval_apply, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : a (i, (j : ℕ)) = (g j).coeff i := by simp [a]
        change a (i, (j : ℕ)) • P^[i] (Q^[(j : ℕ)] b) = _
        rw [h1]; rfl
      · intro j _ j' _ hjj'
        rw [Function.onFun, Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_map] at h1 h2
        obtain ⟨i, -, rfl⟩ := h1
        obtain ⟨i', -, h⟩ := h2
        exact hjj' (Fin.ext (Prod.ext_iff.1 h).2.symm)
  haveI : Module.IsTorsionFree ℂ[X] B := torsionFree_of fun p b hp h => by
    by_contra hb
    have := Fintype.linearIndependent_iff.1 (hB b hb 1) (fun _ => p) (by simpa using h) 0
    exact hp this
  let F : W →ₗ[ℂ[X]] V :=
    { toFun := f, map_add' := map_add f
      map_smul' := fun p w => by
        rw [RingHom.id_apply, sV, sW]
        induction p using Polynomial.induction_on' generalizing w with
        | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
        | monomial n c =>
          simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul]
          congr 1
          induction n generalizing w with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
            exact congrArg _ (hfX w) }
  have hrange : ∀ v, v ∈ LinearMap.range F ↔ v ∈ LinearMap.range f := fun v => Iff.rfl
  haveI : Module.IsTorsionFree ℂ[X] (V ⧸ LinearMap.range F) := torsionFree_of (by
    rintro p ⟨v⟩ hp h
    change (LinearMap.range F).mkQ (p • v) = 0 at h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).2 (htf p v hp h))
  have hζ' : ζ⁻¹ ≠ 0 := inv_ne_zero hζ
  let σ : ℂ[X] ≃+* ℂ[X] := (sig ζ⁻¹ hζ').toRingEquiv
  have hQ : ∀ (k : ℂ[X]) b, Q.toLinearMap.toAddMonoidHom (k • b) =
      σ k • Q.toLinearMap.toAddMonoidHom b := fun k b =>
    sig_semilinear P.toLinearMap Q.toLinearMap ζ⁻¹ hζ' (fun b => by
      change Q (P b) = ζ⁻¹ • P (Q b)
      rw [hPQ, smul_smul, inv_mul_cancel₀ hζ, one_smul]) k b
  have hZ : ∀ (k : ℂ[X]) v, Y.symm.toLinearMap.toAddMonoidHom (k • v) =
      σ k • Y.symm.toLinearMap.toAddMonoidHom v := fun k v =>
    sig_semilinear X.toLinearMap Y.symm.toLinearMap ζ⁻¹ hζ' (fun v => by
      change Y.symm (X v) = ζ⁻¹ • X (Y.symm v)
      apply Y.injective
      rw [map_smul, hYX, smul_smul, inv_mul_cancel₀ hζ, one_smul]; simp) k v
  have hfY' : ∀ w, f (Y'.symm w) = Y.symm (f w) := fun w => by
    apply Y.injective; rw [← hfY]; simp
  have hYX' : ∀ w, Y' (X' w) = ζ • X' (Y' w) := fun w => by
    apply hf; rw [hfY, hfX, hYX, map_smul, hfX, hfY]
  have hZ' : ∀ (k : ℂ[X]) v, Y'.symm.toLinearMap.toAddMonoidHom (k • v) =
      σ k • Y'.symm.toLinearMap.toAddMonoidHom v := fun k v =>
    sig_semilinear X'.toLinearMap Y'.symm.toLinearMap ζ⁻¹ hζ' (fun v => by
      change Y'.symm (X' v) = ζ⁻¹ • X' (Y'.symm v)
      apply Y'.injective
      rw [map_smul, hYX', smul_smul, inv_mul_cancel₀ hζ, one_smul]; simp) k v
  -- the tensor product with `V` vanishes
  have hs : ∀ t : B ⊗[ℂ[X]] V, ∃ u, tau σ _ hQ _ hZ u - u = t := by
    let D : B ⊗[ℂ[X]] V →+ B ⊗[ℂ[X]] V := tau σ _ hQ _ hZ - AddMonoidHom.id _
    let q := QuotientAddGroup.mk' D.range
    let β : B →+ V →+ (B ⊗[ℂ[X]] V ⧸ D.range) :=
      { toFun := fun b =>
          { toFun := fun v => q (b ⊗ₜ v)
            map_zero' := by simp
            map_add' := fun x y => by rw [tmul_add, map_add] }
        map_zero' := by ext v; simp
        map_add' := fun x y => by ext v; simp [add_tmul] }
    have hβ : β = 0 := hN _ β
      { smul := fun c b v => by
          change q ((c • b) ⊗ₜ v) = q (b ⊗ₜ (c • v))
          have h1 : c • b = (C c : ℂ[X]) • b := by rw [sB, aeval_C]; rfl
          have h2 : c • v = (C c : ℂ[X]) • v := by rw [sV, aeval_C]; rfl
          rw [h1, h2, smul_tmul]
        x := fun b v => by
          change q (P b ⊗ₜ v) = q (b ⊗ₜ X v)
          have h1 : P b = (Polynomial.X : ℂ[X]) • b := by rw [sB, aeval_X]; rfl
          have h2 : X v = (Polynomial.X : ℂ[X]) • v := by rw [sV, aeval_X]; rfl
          rw [h1, h2, smul_tmul]
        y := fun b v => by
          change q (Q b ⊗ₜ v) = q (b ⊗ₜ Y v)
          rw [← sub_eq_zero, ← map_sub]
          refine (QuotientAddGroup.eq_zero_iff _).2 ⟨b ⊗ₜ Y v, ?_⟩
          change tau σ _ hQ _ hZ (b ⊗ₜ Y v) - b ⊗ₜ Y v = _
          rw [tau_tmul]
          change Q b ⊗ₜ Y.symm (Y v) - _ = _
          rw [Y.symm_apply_apply] }
    intro t
    have hq : ∀ t, q t = 0 := by
      intro t
      induction t with
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
      | tmul b v => exact DFunLike.congr_fun (DFunLike.congr_fun hβ b) v
    exact (QuotientAddGroup.eq_zero_iff _).1 (hq t)
  have hs' := surj_descend (B := B) F hf σ _ hQ _ hZ (fun v => by
      rw [hrange, hrange]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨Y' w, by rw [hfY, hw]; exact Y.apply_symm_apply v⟩
      · rintro ⟨w, rfl⟩
        exact ⟨Y'.symm w, hfY' w⟩) _ (fun w => hfY' w) hZ' hB hs
  -- so the tensor product with `W` vanishes
  intro E _ β hβ
  have hpoly : ∀ (k : ℂ[X]) b w, β (k • b) w = β b (k • w) := by
    intro k b w
    rw [sB, sW]
    induction k using Polynomial.induction_on' generalizing b w with
    | add p q hp hq =>
      simp only [map_add, LinearMap.add_apply, AddMonoidHom.add_apply, hp, hq]
    | monomial n c =>
      simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      rw [hβ.smul]
      have : ∀ n (b : B) (w : W), β ((P.toLinearMap ^ n) b) w = β b ((X'.toLinearMap ^ n) w) := by
        intro n
        induction n with
        | zero => intro b w; simp
        | succ n ih =>
          intro b w
          rw [pow_succ', Module.End.mul_apply, pow_succ, Module.End.mul_apply]
          exact (hβ.x _ _).trans (ih _ _)
      rw [this, LinearMap.map_smul]
  let β' : B ⊗[ℂ[X]] W →+ E := TensorProduct.liftAddHom β hpoly
  have hβ't : ∀ t, β' (tau σ _ hQ _ hZ' t) = β' t := by
    intro t
    induction t with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul b w =>
      change β (Q b) (Y'.symm w) = β b w
      rw [hβ.y, Y'.apply_symm_apply]
  ext b w
  obtain ⟨u, hu⟩ := hs' (b ⊗ₜ w)
  change β' (b ⊗ₜ w) = 0
  rw [← hu, map_sub, hβ't, sub_self]

end step
end Twist
