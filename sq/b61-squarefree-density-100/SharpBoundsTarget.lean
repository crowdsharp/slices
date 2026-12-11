import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact squarefree density up to `100`: `Q(100)/100 ≥ C` (exact `61/100 = 0.61`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  C ≤ (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ)

end SharpBounds

namespace SharpBounds

private def squarefreeWitnesses : Finset ℕ := {1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47, 51, 53, 55, 57, 58, 59, 61, 62, 65, 66, 67, 69, 70, 71, 73, 74, 77, 78, 79, 82, 83, 85, 86, 87, 89, 91, 93, 94, 95, 97}

set_option maxRecDepth 4500 in
theorem target_bound : target_pred (61/100) := by
  have hsub : squarefreeWitnesses ⊆ (Finset.Icc 1 100).filter Squarefree := by
    intro x hx
    simp only [squarefreeWitnesses, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], squarefree_one⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 2).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 3).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 5).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 3).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 7).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 5).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 11).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 13).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 7)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 5).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 17).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 19).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 7)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 11)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 11).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 23).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 13)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 13).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 29).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 15)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 5).prime.squarefree⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 31).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 11)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 11).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 17)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 17).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr ⟨(by norm_num : Nat.Prime 5).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 37).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 19)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 19).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 13)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 13).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 41).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 21)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (Nat.squarefree_mul (by decide : Nat.Coprime 3 7)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 43).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 23)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 23).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 47).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 17)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 17).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 53).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 5 11)).mpr ⟨(by norm_num : Nat.Prime 5).prime.squarefree, (by norm_num : Nat.Prime 11).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 19)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 19).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 29)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 29).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 59).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 61).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 31)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 31).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 5 13)).mpr ⟨(by norm_num : Nat.Prime 5).prime.squarefree, (by norm_num : Nat.Prime 13).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 33)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (Nat.squarefree_mul (by decide : Nat.Coprime 3 11)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 11).prime.squarefree⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 67).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 23)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 23).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 35)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr ⟨(by norm_num : Nat.Prime 5).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 71).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 73).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 37)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 37).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 7 11)).mpr ⟨(by norm_num : Nat.Prime 7).prime.squarefree, (by norm_num : Nat.Prime 11).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 39)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (Nat.squarefree_mul (by decide : Nat.Coprime 3 13)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 13).prime.squarefree⟩⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 79).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 41)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 41).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 83).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 5 17)).mpr ⟨(by norm_num : Nat.Prime 5).prime.squarefree, (by norm_num : Nat.Prime 17).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 43)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 43).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 29)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 29).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 89).prime.squarefree⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 7 13)).mpr ⟨(by norm_num : Nat.Prime 7).prime.squarefree, (by norm_num : Nat.Prime 13).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 3 31)).mpr ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 31).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 2 47)).mpr ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 47).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (Nat.squarefree_mul (by decide : Nat.Coprime 5 19)).mpr ⟨(by norm_num : Nat.Prime 5).prime.squarefree, (by norm_num : Nat.Prime 19).prime.squarefree⟩⟩
    · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], (by norm_num : Nat.Prime 97).prime.squarefree⟩
  have h : 61 ≤ ((Finset.Icc 1 100).filter Squarefree).card :=
    (by decide : squarefreeWitnesses.card = 61) ▸ Finset.card_le_card hsub
  change (61/100:ℝ) ≤ (((Finset.Icc 1 100).filter Squarefree).card : ℝ)/100
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

end SharpBounds

#print axioms SharpBounds.target_bound
