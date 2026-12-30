import Heis.Statement

/-! # Fixed vectors of a semilinear map on a tensor product -/

open TensorProduct

namespace Twist

variable {K : Type*} [CommRing K]

section tau
variable {B V : Type*} [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V]

/-- `b ⊗ v ↦ Q b ⊗ Z v` for `σ`-semilinear `Q`, `Z`. -/
noncomputable def tau (σ : K ≃+* K) (Q : B →+ B) (hQ : ∀ (k : K) b, Q (k • b) = σ k • Q b)
    (Z : V →+ V) (hZ : ∀ (k : K) v, Z (k • v) = σ k • Z v) : B ⊗[K] V →+ B ⊗[K] V :=
  TensorProduct.liftAddHom
    { toFun := fun b =>
        { toFun := fun v => Q b ⊗ₜ Z v
          map_zero' := by simp
          map_add' := fun x y => by simp [tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_tmul] }
    (fun r b v => by simp [hQ, hZ, smul_tmul])

@[simp] lemma tau_tmul (σ : K ≃+* K) (Q : B →+ B) (hQ : ∀ (k : K) b, Q (k • b) = σ k • Q b)
    (Z : V →+ V) (hZ : ∀ (k : K) v, Z (k • v) = σ k • Z v) (b : B) (v : V) :
    tau σ Q hQ Z hZ (b ⊗ₜ v) = Q b ⊗ₜ Z v := rfl

lemma tau_natural {V' : Type*} [AddCommGroup V'] [Module K V']
    (σ : K ≃+* K) (Q : B →+ B) (hQ : ∀ (k : K) b, Q (k • b) = σ k • Q b)
    (Z : V →+ V) (hZ : ∀ (k : K) v, Z (k • v) = σ k • Z v)
    (Z' : V' →+ V') (hZ' : ∀ (k : K) v, Z' (k • v) = σ k • Z' v)
    (f : V →ₗ[K] V') (hf : ∀ v, f (Z v) = Z' (f v)) (t : B ⊗[K] V) :
    f.lTensor B (tau σ Q hQ Z hZ t) = tau σ Q hQ Z' hZ' (f.lTensor B t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b v => simp [hf]
end tau

variable [IsDomain K] [IsPrincipalIdealRing K]
variable {B S : Type*} [AddCommGroup B] [Module K B] [AddCommGroup S] [Module K S]

lemma coeff_zero {C : Type*} [AddCommGroup C] [Module K C] [Module.IsTorsionFree K C]
    {n : ℕ} (s : Fin n → S) (hs : LinearIndependent K s) (c : Fin n → C)
    (h : ∑ i, c i ⊗ₜ[K] s i = 0) (i : Fin n) : c i = 0 := by
  let f : (Fin n → K) →ₗ[K] S := Fintype.linearCombination K s
  have hf : Function.Injective f := by
    exact hs.fintypeLinearCombination_injective
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := C) f hf
  have h2 : ∑ i, c i ⊗ₜ[K] (Pi.single i (1 : K) : Fin n → K) = 0 := by
    apply h1
    rw [map_sum, map_zero, ← h]
    simp [f, Fintype.linearCombination_apply_single]
  have h3 := congrArg (fun z => TensorProduct.rid K C ((LinearMap.proj i).lTensor C z)) h2
  simpa [Pi.single_apply] using h3

/-- the elements that have a nonzero multiple in `U` -/
def sat (U : Submodule K B) : Submodule K B where
  carrier := {b | ∃ p : K, p ≠ 0 ∧ p • b ∈ U}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [smul_add]
    refine U.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact U.smul_mem _ ha
    · rw [mul_smul]; exact U.smul_mem _ hb
  smul_mem' := by
    rintro c b ⟨p, hp, hb⟩
    exact ⟨p, hp, by rw [smul_comm]; exact U.smul_mem _ hb⟩

omit [IsPrincipalIdealRing K] in
lemma torsionFree_of {C : Type*} [AddCommGroup C] [Module K C]
    (h : ∀ (p : K) (c : C), p ≠ 0 → p • c = 0 → c = 0) : Module.IsTorsionFree K C := by
  refine ⟨fun r hr x y hxy => ?_⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  have : r • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
  exact sub_eq_zero.1 (h r _ hr0 this)

instance satTF (U : Submodule K B) : Module.IsTorsionFree K (B ⧸ sat U) := by
  refine torsionFree_of ?_
  rintro p ⟨b⟩ hp h
  change (sat U).mkQ (p • b) = 0 at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨q, hq, h⟩ := h
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨q * p, mul_ne_zero hq hp, by rwa [mul_smul]⟩

theorem fixed_eq_zero [Module.IsTorsionFree K S]
    (σ : K ≃+* K) (Q : B →+ B) (hQ : ∀ (k : K) b, Q (k • b) = σ k • Q b)
    (Z : S →+ S) (hZ : ∀ (k : K) v, Z (k • v) = σ k • Z v) (hZi : Function.Injective Z)
    (hB : ∀ b : B, b ≠ 0 → ∀ n : ℕ, LinearIndependent K fun j : Fin n => Q^[j] b)
    (t : B ⊗[K] S) (ht : tau σ Q hQ Z hZ t = t) : t = 0 := by
  -- write `t = ∑ b_i ⊗ s_i` with independent `s_i`
  obtain ⟨n, s, b, hs, rfl⟩ : ∃ (n : ℕ) (s : Fin n → S) (b : Fin n → B),
      LinearIndependent K s ∧ t = ∑ i, b i ⊗ₜ[K] s i := by
    obtain ⟨S0, hfin, hS0⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
      ({t} : Set (B ⊗[K] S)) (Set.finite_singleton t)
    obtain ⟨t0, rfl⟩ := hS0 rfl
    have : Module.Free K S0 := inferInstance
    let e := Module.finBasis K S0
    refine ⟨_, fun i => (e i : S), ?_⟩
    have hli : LinearIndependent K fun i => (e i : S) :=
      e.linearIndependent.map' S0.subtype (by simp)
    suffices h : ∃ b : Fin (Module.finrank K S0) → B, t0 = ∑ i, b i ⊗ₜ[K] e i by
      obtain ⟨b, hb⟩ := h
      refine ⟨b, hli, ?_⟩
      rw [hb]; simp
    clear hS0 ht
    induction t0 with
    | add x y hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨b + c, by simp [add_tmul, Finset.sum_add_distrib, ← hb, ← hc]⟩
    | tmul c v =>
      refine ⟨fun i => e.repr v i • c, ?_⟩
      conv_lhs => rw [← e.sum_repr v]
      rw [tmul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_tmul _ _ _).symm
  rw [map_sum] at ht
  simp only [tau_tmul] at ht
  let U := Submodule.span K (Set.range b)
  have hbU : ∀ i, b i ∈ sat U := fun i =>
    ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, rfl⟩⟩
  have hZs : LinearIndependent K fun i => Z (s i) := by
    rw [Fintype.linearIndependent_iff] at hs ⊢
    intro g hg i
    have : Z (∑ i, σ.symm (g i) • s i) = 0 := by
      rw [map_sum, ← hg]; simp [hZ]
    have := hs _ (hZi (by rw [this, map_zero])) i
    simpa using this
  have h1 : ∑ i, (sat U).mkQ (Q (b i)) ⊗ₜ[K] Z (s i) = 0 := by
    have := congrArg ((sat U).mkQ.rTensor S) ht
    simp only [map_sum, LinearMap.rTensor_tmul] at this
    rw [this]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (hbU i), zero_tmul]
  have h2 : ∀ i, Q (b i) ∈ sat U := fun i => by
    have := coeff_zero _ hZs _ h1 i
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have h3 : ∀ c ∈ U, Q c ∈ sat U := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h2 i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact (sat U).add_mem hx hy
    | smul k x _ hx => rw [hQ]; exact (sat U).smul_mem _ hx
  have h4 : ∀ c ∈ sat U, Q c ∈ sat U := by
    rintro c ⟨p, hp, hc⟩
    obtain ⟨q, hq, h⟩ := h3 _ hc
    rw [hQ, ← mul_smul] at h
    exact ⟨q * σ p, mul_ne_zero hq (by simpa using hp), h⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  suffices b i = 0 by rw [this, zero_tmul]
  by_contra hbi
  have h5 : ∀ j : ℕ, Q^[j] (b i) ∈ sat U := by
    intro j
    induction j with
    | zero => exact hbU i
    | succ j ih => rw [Function.iterate_succ_apply']; exact h4 _ ih
  choose p hp hpU using h5
  have h6 : LinearIndependent K fun j : Fin (n + 1) => p j • Q^[j] (b i) := by
    have := hB _ hbi (n + 1)
    rw [Fintype.linearIndependent_iff] at this ⊢
    intro g hg j
    have := this (fun j => g j * p j) (by simpa [mul_smul] using hg) j
    exact (mul_eq_zero.1 this).resolve_right (hp j)
  have : Fintype (Set.range b) := Fintype.ofFinite _
  have h7 := linearIndependent_le_span' _ h6 (Set.range b) (by
    rintro _ ⟨j, rfl⟩; exact hpU j)
  have h8 : Fintype.card (Set.range b) ≤ n := by
    simpa using Fintype.card_range_le b
  have h9 : n + 1 ≤ Fintype.card (Set.range b) := by simpa using h7
  omega

theorem surj_descend [Module.IsTorsionFree K B] {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : W →ₗ[K] V) (hf : Function.Injective f)
    [Module.IsTorsionFree K (V ⧸ LinearMap.range f)]
    (σ : K ≃+* K) (Q : B →+ B) (hQ : ∀ (k : K) b, Q (k • b) = σ k • Q b)
    (Z : V →+ V) (hZ : ∀ (k : K) v, Z (k • v) = σ k • Z v)
    (hZW : ∀ v, Z v ∈ LinearMap.range f ↔ v ∈ LinearMap.range f)
    (ZW : W →+ W) (hZWc : ∀ w, f (ZW w) = Z (f w))
    (hZW' : ∀ (k : K) v, ZW (k • v) = σ k • ZW v)
    (hB : ∀ b : B, b ≠ 0 → ∀ n : ℕ, LinearIndependent K fun j : Fin n => Q^[j] b)
    (hs : ∀ v : B ⊗[K] V, ∃ u, tau σ Q hQ Z hZ u - u = v) (w : B ⊗[K] W) :
    ∃ u, tau σ Q hQ ZW hZW' u - u = w := by
  let N := LinearMap.range f
  let ZS : V ⧸ N →+ V ⧸ N :=
    QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup Z (fun v hv => (hZW v).2 hv)
  have hZSm : ∀ v, N.mkQ (Z v) = ZS (N.mkQ v) := fun v => rfl
  have hZS : ∀ (k : K) v, ZS (k • v) = σ k • ZS v := by
    rintro k ⟨v⟩
    change ZS (N.mkQ (k • v)) = σ k • ZS (N.mkQ v)
    rw [← hZSm, ← hZSm, hZ, map_smul]
  have hZSi : Function.Injective ZS := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v⟩ h
    change ZS (N.mkQ v) = 0 at h
    rw [← hZSm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hZW] at h
    exact (Submodule.Quotient.mk_eq_zero _).2 h
  obtain ⟨u, hu⟩ := hs (f.lTensor B w)
  have h0 : N.mkQ.lTensor B u = 0 := by
    refine fixed_eq_zero σ Q hQ ZS hZS hZSi hB _ ?_
    rw [← tau_natural σ Q hQ Z hZ ZS hZS N.mkQ hZSm, ← sub_eq_zero, ← map_sub, hu,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : N.mkQ ∘ₗ f = 0 := by ext w; simp [N]
    simp [this]
  have hex : Function.Exact (f.lTensor B) (N.mkQ.lTensor B) :=
    lTensor_exact B (by rw [LinearMap.exact_iff]; simp [N]) N.mkQ_surjective
  obtain ⟨u', rfl⟩ := (hex u).1 h0
  refine ⟨u', Module.Flat.lTensor_preserves_injective_linearMap (M := B) f hf ?_⟩
  rw [← hu, map_sub, tau_natural σ Q hQ ZW hZW' Z hZ f hZWc]

end Twist
