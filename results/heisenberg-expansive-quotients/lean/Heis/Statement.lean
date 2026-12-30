import Mathlib

/-!
# Quotients of expansive actions of the discrete Heisenberg group: the statement

This file contains only definitions and the statement. The proof is in the other files.
-/

open Topology

/-- The discrete Heisenberg group. The triple `(a, b, c)` stands for `x^a y^b z^c`, where `z` is
central and `y x = z x y`. -/
@[ext] structure Heis where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Heis

instance : Mul Heis := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.c + h.c + g.b * h.a⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun g => ⟨-g.a, -g.b, -g.c + g.b * g.a⟩⟩

@[simp] lemma mul_a (g h : Heis) : (g * h).a = g.a + h.a := rfl
@[simp] lemma mul_b (g h : Heis) : (g * h).b = g.b + h.b := rfl
@[simp] lemma mul_c (g h : Heis) : (g * h).c = g.c + h.c + g.b * h.a := rfl
@[simp] lemma one_a : (1 : Heis).a = 0 := rfl
@[simp] lemma one_b : (1 : Heis).b = 0 := rfl
@[simp] lemma one_c : (1 : Heis).c = 0 := rfl
@[simp] lemma inv_a (g : Heis) : (g⁻¹).a = -g.a := rfl
@[simp] lemma inv_b (g : Heis) : (g⁻¹).b = -g.b := rfl
@[simp] lemma inv_c (g : Heis) : (g⁻¹).c = -g.c + g.b * g.a := rfl

instance : Group Heis :=
  Group.ofLeftAxioms (by intros; ext <;> simp <;> ring) (by intros; ext <;> simp)
    (by intros; ext <;> simp)

end Heis

/-- The action of `Γ` on `X` is expansive: some neighbourhood `U` of `0` contains no full orbit
except that of `0`. This says that the intersection of all translates `γ U` is `{0}`. -/
def IsExpansive (Γ X : Type*) [Group Γ] [AddCommGroup X] [TopologicalSpace X]
    [DistribMulAction Γ X] : Prop :=
  ∃ U ∈ 𝓝 (0 : X), ∀ x : X, (∀ γ : Γ, γ • x ∈ U) → x = 0

/-- The action of `Γ` on `X ⧸ Y` induced by an action on `X` that preserves `Y`. -/
@[reducible] def quotientAction {Γ X : Type*} [Group Γ] [AddCommGroup X] [DistribMulAction Γ X]
    (Y : AddSubgroup X) (hY : ∀ γ : Γ, ∀ y ∈ Y, γ • y ∈ Y) : DistribMulAction Γ (X ⧸ Y) where
  smul γ := QuotientAddGroup.map Y Y (DistribSMul.toAddMonoidHom X γ) (hY γ)
  one_smul := by rintro ⟨x⟩; exact congrArg (QuotientAddGroup.mk (s := Y)) (one_smul Γ x)
  mul_smul := by
    rintro γ δ ⟨x⟩; exact congrArg (QuotientAddGroup.mk (s := Y)) (mul_smul γ δ x)
  smul_zero γ := map_zero (QuotientAddGroup.map Y Y (DistribSMul.toAddMonoidHom X γ) (hY γ))
  smul_add γ := map_add (QuotientAddGroup.map Y Y (DistribSMul.toAddMonoidHom X γ) (hY γ))

/-- The induced action sends the class of `x` to the class of `γ • x`. -/
example {Γ X : Type*} [Group Γ] [AddCommGroup X] [DistribMulAction Γ X]
    (Y : AddSubgroup X) (hY : ∀ γ : Γ, ∀ y ∈ Y, γ • y ∈ Y) (γ : Γ) (x : X) :
    letI := quotientAction Y hY
    γ • (x : X ⧸ Y) = ((γ • x : X) : X ⧸ Y) := rfl

/-- "Expansive actions of `Γ` have expansive quotients": whenever `Γ` acts expansively by continuous
automorphisms on a compact Hausdorff abelian group `X`, and `Y` is a closed invariant subgroup,
the induced action on `X ⧸ Y` is expansive. -/
def QuotientsOfExpansiveAreExpansive.{u, v} (Γ : Type u) [Group Γ] : Prop :=
  ∀ (X : Type v) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    [T2Space X] [DistribMulAction Γ X] [ContinuousConstSMul Γ X],
    IsExpansive Γ X →
    ∀ (Y : AddSubgroup X), IsClosed (Y : Set X) → ∀ hY : ∀ γ : Γ, ∀ y ∈ Y, γ • y ∈ Y,
      letI := quotientAction Y hY
      IsExpansive Γ (X ⧸ Y)
