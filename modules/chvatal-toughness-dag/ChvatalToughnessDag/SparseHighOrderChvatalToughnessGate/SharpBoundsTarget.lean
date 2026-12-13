import ChvatalToughnessDag.Specs
import Mathlib.Tactic.Linarith

namespace ChvatalToughnessDag.SparseHighOrderChvatalToughnessGate

open Specs

theorem sparse_chvatal_toughness_gate_ok : SparseHighOrderChvatalToughnessGateSpec := by
  intro _ small _ large
  obtain ⟨t, ht, large⟩ := large
  refine ⟨t, by linarith, ?_⟩
  intro n adj hn hlo hsym htough
  rcases le_or_gt (n : ℝ) (2 * t + 2) with h | h
  · exact small t n adj ht hn h hlo hsym htough
  · exact large n adj hn h hlo hsym htough

#print axioms sparse_chvatal_toughness_gate_ok

end ChvatalToughnessDag.SparseHighOrderChvatalToughnessGate
