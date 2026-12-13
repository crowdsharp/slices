import QuantumKleinPinskerDag.Specs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace QuantumKleinPinskerDag.LogConcavityPinchedSpectrumWitness

theorem log_concavity_pinch_ok : Specs.LogConcavityPinchedSpectrumWitnessSpec := by
  intro n w q h hmass
  have hsome : ∃ j : Fin n, 0 < w j := by
    by_contra! hnone
    have hs : (∑ j : Fin n, w j) ≤ 0 := Finset.sum_nonpos (fun j _ => hnone j)
    rw [hmass] at hs
    norm_num at hs
  obtain ⟨j, hj⟩ := hsome
  constructor
  · apply Finset.sum_pos'
    · exact fun i _ => mul_nonneg (h i).1 (h i).2.le
    · exact ⟨j, Finset.mem_univ j, mul_pos hj (h j).2⟩
  · simpa only [smul_eq_mul] using
      (strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (t := Finset.univ) (p := q) (fun i _ => (h i).1) hmass (fun i _ => (h i).2))

#print axioms log_concavity_pinch_ok
end QuantumKleinPinskerDag.LogConcavityPinchedSpectrumWitness
