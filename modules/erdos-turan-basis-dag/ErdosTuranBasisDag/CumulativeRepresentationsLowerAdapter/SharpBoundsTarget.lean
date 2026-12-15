import ErdosTuranBasisDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ErdosTuranBasisDag.CumulativeRepresentationsLowerAdapter

open Specs

theorem cumulative_reps_lower_ok : CumulativeRepresentationsLowerAdapterSpec := by
  classical
  intro A h
  have hrep (n : ℕ) : 1 ≤ repCount A n := by
    obtain ⟨a, ha, b, hb, hab⟩ := h n
    apply Finset.card_pos.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ha, by simpa only [show n - a = b by omega] using hb⟩⟩
  refine ⟨hrep, ?_⟩
  intro N
  simpa [Nat.card_Icc] using Finset.sum_le_sum (s := Finset.Icc 0 N) (fun n _ => hrep n)

#print axioms cumulative_reps_lower_ok

end ErdosTuranBasisDag.CumulativeRepresentationsLowerAdapter
