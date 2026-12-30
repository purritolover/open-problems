import Heis.Statement

/-! # Functionals with bounded orbits -/

open Topology Filter

set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace Bd

variable {G : Type*} [Group G]

local notation "R" => MonoidAlgebra ℂ G

section
variable {V : Type*} [AddCommGroup V] [Module (MonoidAlgebra ℂ G) V] [Module ℂ V]
  [IsScalarTower ℂ (MonoidAlgebra ℂ G) V]

/-- the action of a group element -/
noncomputable def act (g : G) (v : V) : V := MonoidAlgebra.of ℂ G g • v

/-- `φ` is bounded on every orbit -/
def Bounded (φ : V →ₗ[ℂ] ℂ) : Prop := ∀ v, ∃ C : ℝ, ∀ g : G, ‖φ (act g v)‖ ≤ C

variable (G V) in
/-- there is a nonzero functional with bounded orbits -/
def HasBd : Prop := ∃ φ : V →ₗ[ℂ] ℂ, φ ≠ 0 ∧ Bounded (G := G) φ

lemma act_mul (g h : G) (v : V) : act (g * h) v = act g (act h v) := by
  simp only [act, map_mul, mul_smul]

lemma act_one (v : V) : act (1 : G) v = v := by rw [act, map_one, one_smul]

lemma act_add (g : G) (v w : V) : act g (v + w) = act g v + act g w := smul_add _ _ _

lemma act_sub (g : G) (v w : V) : act g (v - w) = act g v - act g w := smul_sub _ _ _

lemma act_zero (g : G) : act g (0 : V) = 0 := smul_zero _

lemma act_smul (g : G) (c : ℂ) (v : V) : act g (c • v) = c • act g v := smul_comm _ _ _

lemma act_coe (W : Submodule (MonoidAlgebra ℂ G) V) (g : G) (w : W) :
    ((act g w : W) : V) = act g (w : V) := rfl

lemma act_mem (W : Submodule (MonoidAlgebra ℂ G) V) (g : G) {w : V} (hw : w ∈ W) :
    act g w ∈ W := W.smul_mem _ hw

/-- An additive property closed under scalars and the group holds on the submodule spanned. -/
lemma span_ind {s : Set V} (P : V → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsm : ∀ (c : ℂ) x, P x → P (c • x)) (hact : ∀ (g : G) x, P x → P (act g x))
    (hs : ∀ x ∈ s, P x) (hsp : Submodule.span (MonoidAlgebra ℂ G) s = ⊤) (x : V) : P x := by
  let W : Submodule (MonoidAlgebra ℂ G) V :=
    { carrier := {x | P x}, zero_mem' := h0, add_mem' := fun ha hb => hadd _ _ ha hb
      smul_mem' := by
        intro c x hx
        induction c using MonoidAlgebra.induction_linear with
        | zero => simpa using h0
        | add a b ha hb => rw [add_smul]; exact hadd _ _ ha hb
        | single g c =>
          have : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℂ G g := by simp
          rw [this, smul_assoc]
          exact hsm c _ (hact g x hx) }
  have : (⊤ : Submodule (MonoidAlgebra ℂ G) V) ≤ W := hsp ▸ Submodule.span_le.2 hs
  exact this Submodule.mem_top


lemma exists_factor {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (hf : Function.Surjective f) (φ : A →ₗ[ℂ] ℂ)
    (h : ∀ a, f a = 0 → φ a = 0) : ∃ ψ : B →ₗ[ℂ] ℂ, ∀ a, ψ (f a) = φ a := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  refine ⟨φ ∘ₗ g, fun a => ?_⟩
  have h1 : f (g (f a) - a) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply f g, hg]; simp
  have h2 := h _ h1
  rw [map_sub, sub_eq_zero] at h2
  exact h2

lemma HasBd.of_surj {V' : Type*} [AddCommGroup V'] [Module (MonoidAlgebra ℂ G) V'] [Module ℂ V']
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) V'] (f : V →ₗ[MonoidAlgebra ℂ G] V')
    (hf : Function.Surjective f) (h : HasBd G V') : HasBd G V := by
  obtain ⟨φ, h0, hb⟩ := h
  refine ⟨φ ∘ₗ f.restrictScalars ℂ, fun h => h0 ?_, fun v => ?_⟩
  · ext v
    obtain ⟨u, rfl⟩ := hf v
    exact LinearMap.congr_fun h u
  · obtain ⟨C, hC⟩ := hb (f v)
    refine ⟨C, fun g => ?_⟩
    have : f (act g v) = act g (f v) := map_smul f _ _
    change ‖φ (f (act g v))‖ ≤ C
    rw [this]; exact hC g

/-- Artin-Rees, for a single endomorphism that preserves every submodule. -/
lemma artin_rees {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] [IsNoetherian S M]
    (d : M →ₗ[S] M) (hd : ∀ U : Submodule S M, ∀ u ∈ U, d u ∈ U) (W : Submodule S M) :
    ∃ n : ℕ, ∀ v, (d ^ n) v ∈ W → (d ^ n) v ∈ W.map d := by
  obtain ⟨U, hU, hmax⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherian S M›
    {U : Submodule S M | U ⊓ W = W.map d} ⟨W.map d, inf_eq_left.2 (by
      rintro _ ⟨w, hw, rfl⟩; exact hd W w hw)⟩
  have hdU : ∀ n : ℕ, ∀ u ∈ U, (d ^ n) u ∈ U := by
    intro n u hu
    induction n with
    | zero => simpa using hu
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hd _ _ ih
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherian S M›
    ⟨fun n => U.comap (d ^ n), monotone_nat_of_le_succ fun n u hu => by
      change (d ^ (n + 1)) u ∈ U
      rw [pow_succ', Module.End.mul_apply]; exact hd _ _ hu⟩
  refine ⟨n, ?_⟩
  have hle : LinearMap.range (d ^ n) ≤ U := by
    by_contra hnot
    refine hmax (U ⊔ LinearMap.range (d ^ n)) ?_ (left_lt_sup.2 hnot)
    refine le_antisymm ?_ (le_inf ((hU ▸ inf_le_left).trans le_sup_left) (hU ▸ inf_le_right))
    rintro w ⟨h1, hw⟩
    obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h1
    have h2 : d (u + (d ^ n) v) ∈ U := (hU.ge ⟨_, hw, rfl⟩ : _ ∈ U ⊓ W).1
    have h3 : (d ^ (n + 1)) v ∈ U := by
      rw [map_add] at h2
      have := U.sub_mem h2 (hd U u hu)
      rwa [add_sub_cancel_left, ← Module.End.mul_apply, ← pow_succ'] at this
    have h4 : (d ^ n) v ∈ U := by
      have := hn (n + 1) (Nat.le_succ n)
      change U.comap (d ^ n) = U.comap (d ^ (n + 1)) at this
      exact (this.ge h3 : v ∈ U.comap (d ^ n))
    exact hU.le ⟨U.add_mem hu h4, hw⟩
  intro v hv
  exact hU.le ⟨hle ⟨v, rfl⟩, hv⟩

/-- Reduction to the quotients on which `c` acts by the scalar `ζ`. -/
theorem descend [IsNoetherian (MonoidAlgebra ℂ G) V] (c : G) (ζ : ℂ)
    (hc : ∀ (g : G) (v : V), act c (act g v) = act g (act c v)) (hV : ¬ HasBd G V)
    (hyp : ∀ N : Submodule (MonoidAlgebra ℂ G) V, (∀ v, act c v - ζ • v ∈ N) →
      ∀ W' : Submodule (MonoidAlgebra ℂ G) (V ⧸ N), ¬ HasBd G W')
    (W : Submodule (MonoidAlgebra ℂ G) V) (φ : W →ₗ[ℂ] ℂ) (hb : Bounded (G := G) φ)
    (hφ : ∀ w, φ (act c w) = ζ * φ w) : φ = 0 := by
  have hcR : ∀ (r : MonoidAlgebra ℂ G) (v : V), act c (r • v) = r • act c v := by
    intro r v
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp [act]
    | add a b ha hb => rw [add_smul, act_add, ha, hb, add_smul]
    | single g z =>
      have : MonoidAlgebra.single g z = z • MonoidAlgebra.of ℂ G g := by simp
      rw [this, smul_assoc, smul_assoc, act_smul]
      exact congrArg _ (hc g v)
  let d : V →ₗ[MonoidAlgebra ℂ G] V :=
    { toFun := fun v => act c v - ζ • v
      map_add' := fun x y => by rw [act_add, smul_add]; abel
      map_smul' := fun r x => by rw [hcR, smul_comm ζ r x, RingHom.id_apply, smul_sub] }
  have hsm : ∀ (U : Submodule (MonoidAlgebra ℂ G) V) (z : ℂ), ∀ u ∈ U, z • u ∈ U := by
    intro U z u hu
    rw [← one_smul (MonoidAlgebra ℂ G) u, ← smul_assoc]; exact U.smul_mem _ hu
  have hd : ∀ U : Submodule (MonoidAlgebra ℂ G) V, ∀ u ∈ U, d u ∈ U := fun U u hu =>
    U.sub_mem (act_mem U c hu) (hsm U ζ u hu)
  obtain ⟨n, hn⟩ := artin_rees d hd W
  have key : ∀ i, i ≤ n → ∀ w : W, (∃ v, (d ^ (n - i)) v = w) → φ w = 0 := by
    intro i
    induction i with
    | zero =>
      rintro - ⟨w, hw⟩ ⟨v, rfl⟩
      obtain ⟨w', hw', he⟩ := hn v hw
      have : (⟨_, hw⟩ : W) = act c (⟨w', hw'⟩ : W) - ζ • (⟨w', hw'⟩ : W) := by
        ext; exact he.symm
      rw [this, map_sub, hφ, map_smul, smul_eq_mul, sub_self]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      let m := n - (i + 1)
      have hm : n - i = m + 1 := by omega
      rw [hm] at ih
      let N : Submodule (MonoidAlgebra ℂ G) V := (LinearMap.range (d ^ (m + 1))).comap (d ^ m)
      have hN : ∀ v, act c v - ζ • v ∈ N := fun v =>
        ⟨v, by rw [pow_succ, Module.End.mul_apply]; rfl⟩
      let Wi : Submodule (MonoidAlgebra ℂ G) V := W.comap (d ^ m)
      let f : Wi →ₗ[MonoidAlgebra ℂ G] Wi.map N.mkQ := N.mkQ.submoduleMap Wi
      let e : Wi →ₗ[MonoidAlgebra ℂ G] W := (d ^ m).restrict (fun v hv => hv)
      obtain ⟨ψ, hψ⟩ := exists_factor (f.restrictScalars ℂ)
        (N.mkQ.submoduleMap_surjective Wi) (φ ∘ₗ e.restrictScalars ℂ) (by
          intro a ha
          have h1 : N.mkQ (a : V) = 0 := congrArg Subtype.val ha
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
          obtain ⟨v, hv⟩ := h1
          exact ih _ ⟨v, hv⟩)
      have hψ0 : ψ = 0 := by
        by_contra hne
        refine hyp N hN _ ⟨ψ, hne, fun u => ?_⟩
        obtain ⟨a, rfl⟩ := N.mkQ.submoduleMap_surjective Wi u
        obtain ⟨C, hC⟩ := hb (e a)
        refine ⟨C, fun g => ?_⟩
        have h1 : act g (f a) = f (act g a) := (map_smul f _ _).symm
        have h2 : e (act g a) = act g (e a) := map_smul e _ _
        change ‖ψ (act g (f a))‖ ≤ C
        rw [h1]
        have := hψ (act g a)
        change ψ (f (act g a)) = φ (e (act g a)) at this
        rw [this, h2]; exact hC g
      rintro ⟨w, hw⟩ ⟨v, rfl⟩
      have := hψ ⟨v, hw⟩
      rw [hψ0] at this
      exact this.symm
  ext w
  exact key n le_rfl w ⟨w, by simp⟩

end

end Bd
