import ErdosMoserDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace ErdosMoserDag.SmallBasesUpToSixEliminator


theorem small_bases_up_to_six_ok : ErdosMoserDag.Specs.SmallBasesUpToSixEliminatorSpec := by

  intro m k hm hlo hk hsol
  change (∑ j ∈ Finset.Icc 1 (m-1), j^k) = m^k at hsol
  by_cases h4 : 4 ≤ k
  · have hbase : (∑ j ∈ Finset.Icc 1 (m-1), j^4) < m^4 := by
      interval_cases m <;> decide
    have hstep (t : ℕ) (ht : (∑ j ∈ Finset.Icc 1 (m-1), j^t) < m^t) :
        (∑ j ∈ Finset.Icc 1 (m-1), j^(t+1)) < m^(t+1) := by
      simp only [pow_succ]
      calc
        _ ≤ ∑ j ∈ Finset.Icc 1 (m-1), j^t*m :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ (by
            have := (Finset.mem_Icc.mp hj).2
            omega)
        _ = (∑ j ∈ Finset.Icc 1 (m-1), j^t)*m := (Finset.sum_mul (Finset.Icc 1 (m-1)) (fun j => j^t) m).symm
        _ < _ := Nat.mul_lt_mul_of_pos_right ht (by omega)
    have hlt : ∀ t, (∑ j ∈ Finset.Icc 1 (m-1), j^(t+4)) < m^(t+4) := by
      intro t
      induction t with
      | zero => exact hbase
      | succ t ih =>
        have ht : t+1+4 = (t+4)+1 := by omega
        rw [ht]
        exact hstep _ ih
    exact ((hlt (k-4)).ne (by rwa [Nat.sub_add_cancel h4])).elim
  · have ht : k ≤ 3 := by omega
    interval_cases m <;> interval_cases k <;> first | exact ⟨rfl, rfl⟩ | exact ((by decide : ¬ _ ) hsol).elim


end ErdosMoserDag.SmallBasesUpToSixEliminator
