import ErdosMinOverlapDag.Specs

open scoped Classical

namespace ErdosMinOverlapDag.NarrowGapErdosMinimumOverlapGate

open ErdosMinOverlapDag.Specs

theorem narrow_erdos36_gate_ok : ErdosMinOverlapDag.Specs.NarrowGapErdosMinimumOverlapGateSpec := by
  intro _ _ hwide hnarrow e he
  by_cases h : (88 / 1000 : ℝ) ≤ e
  · exact hwide e h
  · exact hnarrow e he (lt_of_not_ge h)

end ErdosMinOverlapDag.NarrowGapErdosMinimumOverlapGate
