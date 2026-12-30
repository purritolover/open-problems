import FairT.Tables

/-! The two rules for four players. All finite checks are done by the kernel. -/

open scoped BigOperators

namespace FairT.Four

/-- The share of `k` in the table of results `m` (0 loss, 1 tie, 2 win). -/
def look (bits : ℕ) (m : Fin 4 → Fin 4 → ℕ) (k : Fin 4) : ℕ :=
  (bits >>> (5 * (4 * (243 * m 0 1 + 81 * m 0 2 + 27 * m 0 3 + 9 * m 1 2 + 3 * m 1 3 + m 2 3)
    + k.val))) % 32

/-- The results as a matrix. -/
def mat (a b c d e g : Fin 3) (x y : Fin 4) : ℕ :=
  match x.val, y.val with
  | 0, 1 => a | 0, 2 => b | 0, 3 => c | 1, 2 => d | 1, 3 => e | 2, 3 => g
  | 1, 0 => 2 - a | 2, 0 => 2 - b | 3, 0 => 2 - c | 2, 1 => 2 - d | 3, 1 => 2 - e | 3, 2 => 2 - g
  | _, _ => 1

/-- Exchange `i` and `j`. -/
def sw (i j x : Fin 4) : Fin 4 := if x = i then j else if x = j then i else x

/-- Set the result of `i` against `j` to `v`. -/
def upd (m : Fin 4 → Fin 4 → ℕ) (i j : Fin 4) (v : ℕ) (x y : Fin 4) : ℕ :=
  if x = i ∧ y = j then v else if x = j ∧ y = i then 2 - v else m x y

def SumOK (bits q : ℕ) : Prop := ∀ a b c d e g : Fin 3,
  look bits (mat a b c d e g) 0 + look bits (mat a b c d e g) 1 + look bits (mat a b c d e g) 2 +
    look bits (mat a b c d e g) 3 = q

def SwapOK (bits : ℕ) : Prop := ∀ a b c d e g : Fin 3, ∀ i j k : Fin 4,
  look bits (fun x y => mat a b c d e g (sw i j x) (sw i j y)) k =
    look bits (mat a b c d e g) (sw i j k)

def MonoOK (bits : ℕ) : Prop := ∀ a b c d e g : Fin 3, ∀ i j : Fin 4, i ≠ j → ∀ v : Fin 3,
  mat a b c d e g i j ≤ v →
    look bits (mat a b c d e g) i ≤ look bits (upd (mat a b c d e g) i j v) i

instance (bits q) : Decidable (SumOK bits q) := by unfold SumOK; infer_instance
instance (bits) : Decidable (SwapOK bits) := by unfold SwapOK; infer_instance
instance (bits) : Decidable (MonoOK bits) := by unfold MonoOK; infer_instance

/-- The result of `x` against `y` as a digit. -/
def dig (B : Table 4) (x y : Fin 4) : ℕ := if B x y then 2 else if B y x then 0 else 1

lemma dig_lt (B : Table 4) (x y) : dig B x y < 3 := by unfold dig; split_ifs <;> norm_num

lemma dig_eq {B : Table 4} (hB : Asym B) : ∃ a b c d e g : Fin 3, dig B = mat a b c d e g := by
  refine ⟨⟨dig B 0 1, dig_lt _ _ _⟩, ⟨dig B 0 2, dig_lt _ _ _⟩, ⟨dig B 0 3, dig_lt _ _ _⟩,
    ⟨dig B 1 2, dig_lt _ _ _⟩, ⟨dig B 1 3, dig_lt _ _ _⟩, ⟨dig B 2 3, dig_lt _ _ _⟩, ?_⟩
  have r : ∀ x y, dig B x y = 2 - dig B y x := by
    intro x y
    have := hB x y
    unfold dig
    cases h1 : B x y <;> cases h2 : B y x <;> simp_all
  have r0 : ∀ x, dig B x x = 1 := fun x => by have := r x x; have := dig_lt B x x; omega
  funext x y
  fin_cases x <;> fin_cases y <;> first | rfl | exact r0 _ | exact r _ _

/-- The rule read off from a table. -/
noncomputable def ruleOf (bits q : ℕ) (hq : 0 < q) (h1 : SumOK bits q) (h2 : SwapOK bits)
    (h3 : MonoOK bits) : Rule 4 where
  f B k := (look bits (dig B) k : ℝ) / q
  nonneg B _ k := by positivity
  sum B hB := by
    obtain ⟨a, b, c, d, e, g, h⟩ := dig_eq hB
    have hq' : (q : ℝ) ≠ 0 := by positivity
    rw [h, Fin.sum_univ_four, ← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hq']
    exact_mod_cast h1 a b c d e g
  relabel B hB τ := by
    have key : ∀ τ : Equiv.Perm (Fin 4), ∀ B : Table 4, Asym B → ∀ k,
        look bits (dig fun x y => B (τ x) (τ y)) k = look bits (dig B) (τ k) := by
      intro τ
      induction τ using Equiv.Perm.swap_induction_on with
      | one => intro B _ k; rfl
      | swap_mul τ i j _ ih =>
        intro B hB k
        have hB' : Asym fun x y => B (Equiv.swap i j x) (Equiv.swap i j y) :=
          fun _ _ h => hB _ _ h
        have e1 := ih _ hB' k
        simp only [Equiv.Perm.mul_apply]
        rw [e1]
        obtain ⟨a, b, c, d, e, g, h⟩ := dig_eq hB
        have hs : ∀ x, Equiv.swap i j x = sw i j x := fun x => Equiv.swap_apply_def i j x
        have e2 : (dig fun x y => B (Equiv.swap i j x) (Equiv.swap i j y)) =
            fun x y => mat a b c d e g (sw i j x) (sw i j y) := by
          funext x y; rw [← h, ← hs, ← hs]; rfl
        rw [e2, h, hs]
        exact h2 a b c d e g i j _
    intro k
    rw [key τ B hB k]
  mono B B' hB hB' i j hr := by
    obtain ⟨a, b, c, d, e, g, h⟩ := dig_eq hB
    have h' : dig B' = upd (dig B) i j (dig B' i j) := by
      funext x y
      unfold upd
      split_ifs with c1 c2
      · rw [c1.1, c1.2]
      · rw [c2.1, c2.2]
        have := hB' i j
        unfold dig
        cases h1 : B' i j <;> cases h2 : B' j i <;> simp_all
      · unfold dig
        rw [hr.same x y c1 c2, hr.same y x (fun g => c2 ⟨g.2, g.1⟩) (fun g => c1 ⟨g.2, g.1⟩)]
    have hle : dig B i j ≤ dig B' i j := by
      have u := hr.up
      have w := hr.down
      unfold dig
      cases g1 : B i j <;> cases g2 : B j i <;> cases g3 : B' i j <;> cases g4 : B' j i <;>
        simp_all
    have := h3 a b c d e g i j hr.ne ⟨dig B' i j, dig_lt _ _ _⟩ (by rw [← h]; exact hle)
    rw [h', h]
    rw [h] at h'
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast this

theorem worst_sum : SumOK bitsWorst 24 := by decide +kernel
theorem worst_swap : SwapOK bitsWorst := by decide +kernel
theorem worst_mono : MonoOK bitsWorst := by decide +kernel
theorem best_sum : SumOK bitsBest 12 := by decide +kernel
theorem best_swap : SwapOK bitsBest := by decide +kernel
theorem best_mono : MonoOK bitsBest := by decide +kernel

noncomputable def ruleWorst : Rule 4 := ruleOf bitsWorst 24 (by norm_num) worst_sum worst_swap worst_mono
noncomputable def ruleBest : Rule 4 := ruleOf bitsBest 12 (by norm_num) best_sum best_swap best_mono

/-- Player 0 beats 2 and 3, and all else is tied. -/
def tableWorst : Table 4 := fun i j => decide (i.val = 0 ∧ 2 ≤ j.val)

/-- Players 0 and 1 beat 2 and 3, and all else is tied. -/
def tableBest : Table 4 := fun i j => decide (i.val < 2 ∧ 2 ≤ j.val)

lemma worst_value : ruleWorst.f tableWorst 3 = 3 / 8 := by
  have : look bitsWorst (dig tableWorst) 3 = 9 := by decide +kernel
  show (look bitsWorst (dig tableWorst) 3 : ℝ) / (24 : ℕ) = _
  rw [this]; norm_num

lemma best_value : ruleBest.f tableBest 0 = 1 / 6 := by
  have : look bitsBest (dig tableBest) 0 = 2 := by decide +kernel
  show (look bitsBest (dig tableBest) 0 : ℝ) / (12 : ℕ) = _
  rw [this]; norm_num

lemma worst_mem : ruleWorst.f tableWorst ∈ A 4 := by
  refine rule_mem_A ruleWorst (by unfold Asym; decide) ⟨?_, ?_⟩ <;> intro i j k h <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | (exfalso; revert h; decide)
      | (simp [toMatrix, tableWorst] <;> norm_num)

lemma best_mem : ruleBest.f tableBest ∈ A 4 := by
  refine rule_mem_A ruleBest (by unfold Asym; decide) ⟨?_, ?_⟩ <;> intro i j k h <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first
      | (exfalso; revert h; decide)
      | (simp [toMatrix, tableBest] <;> norm_num)

end FairT.Four
