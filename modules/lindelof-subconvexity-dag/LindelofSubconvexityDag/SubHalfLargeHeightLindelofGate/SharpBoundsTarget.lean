import LindelofSubconvexityDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace LindelofSubconvexityDag.SubHalfLargeHeightLindelofGate


theorem subhalf_lindelof_gate_ok : LindelofSubconvexityDag.Specs.SubHalfLargeHeightLindelofGateSpec := by
  intro hbox hhalf htail ε hε
  by_cases h : (1/2 : ℝ) ≤ ε
  · exact hhalf ε h
  obtain ⟨T,C,hT,hC,hlarge⟩ := htail ε hε (lt_of_not_ge h)
  obtain ⟨B,hB,hbounded⟩ := hbox T hT
  refine ⟨max B C, hB.trans_le (le_max_left _ _), ?_⟩
  intro t ht
  by_cases htT : |t| ≤ T
  · exact (hbounded t ht htT).trans ((le_max_left B C).trans
      (le_mul_of_one_le_right (hB.le.trans (le_max_left _ _)) (Real.one_le_rpow ht hε.le)))
  · exact (hlarge t (lt_of_not_ge htT)).trans
      (mul_le_mul_of_nonneg_right (le_max_right B C) (Real.rpow_nonneg (by linarith) _))

end LindelofSubconvexityDag.SubHalfLargeHeightLindelofGate
