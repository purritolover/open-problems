import FairT.Honest
import FairT.Four

/-! The final theorems. -/

namespace FairT

/-- The two best players beat everybody else, and all else is tied. -/
def tableTwo (n : ℕ) : Table n := fun i j => decide (i.val < 2 ∧ 2 ≤ j.val)

theorem best_two_never_win : BestTwoNeverWin := by
  intro n hn
  have hB : Asym (tableTwo n) := by
    intro i j; simp only [tableTwo, decide_eq_true_eq, decide_eq_false_iff_not]; omega
  have hD : DoublyMonotonic (toMatrix (tableTwo n)) := by
    constructor <;> intro i j k h <;> have h := Fin.le_def.1 h <;>
      simp only [toMatrix, tableTwo, decide_eq_true_eq] <;> split_ifs <;>
      first | (exfalso; omega) | norm_num
  have h := rule_mem_A (Many.rule hn) hB hD
  convert h using 1
  funext k
  have hp : Many.Pair (tableTwo n) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ := by
    refine ⟨by simp, by simp, by simp, by simp [tableTwo], by simp [tableTwo], ?_⟩
    intro k k1 k2 k3
    simp only [ne_eq, Fin.ext_iff] at k1 k2 k3
    simp only [tableTwo, decide_eq_true_eq]
    omega
  show _ = Many.f (tableTwo n) k
  rw [Many.f_pair hB hp]
  have e1 : tableTwo n ⟨0, by omega⟩ ⟨2, by omega⟩ = true := by simp [tableTwo]
  have e2 : tableTwo n ⟨1, by omega⟩ ⟨2, by omega⟩ = true := by simp [tableTwo]
  simp only [Many.V, Many.part, Many.third, e1, e2, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all

theorem worst_of_four : WorstOfFour := by
  refine ⟨⟨_, Four.worst_mem, Four.worst_value⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hc : IsClosed {x : Fin 4 → ℝ | x 3 ≤ 3 / 8} :=
    isClosed_le (continuous_apply 3) continuous_const
  exact closure_minimal (fun x hx => achievable_four_worst hx) hc hx

theorem best_of_four : BestOfFour := by
  refine ⟨⟨_, Four.best_mem, Four.best_value⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hc : IsClosed {x : Fin 4 → ℝ | 1 / 6 ≤ x 0} :=
    isClosed_le continuous_const (continuous_apply 0)
  exact closure_minimal (fun x hx => achievable_four_best hx) hc hx

theorem conjecture_fails : ConjectureFails := by
  intro n hn h
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · obtain rfl : n = 4 := by omega
    have := astar_first (by norm_num) (h ▸ Four.best_mem)
    have e := Four.best_value
    have e' : Four.ruleBest.f Four.tableBest ⟨0, by norm_num⟩ = 1 / 6 := e
    rw [e'] at this
    norm_num at this
  · have hm := best_two_never_win n h5
    rw [← h] at hm
    have := astar_first (by omega) hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp : (0 : ℝ) < 1 / n := by positivity
    simp at this
    linarith [inv_pos.2 hn']

end FairT

#print axioms FairT.conjecture_fails
#print axioms FairT.best_two_never_win
#print axioms FairT.worst_of_four
#print axioms FairT.best_of_four
