import FermatCompositesDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace FermatCompositesDag.BeyondEightFermatCompositeGate


theorem beyond_eight_fermat_gate_ok : FermatCompositesDag.Specs.BeyondEightFermatCompositeGateSpec := by
  intro _ h56 h78 htail n hn
  change ¬ Nat.Prime (Specs.fermatNum n)
  by_cases h : 9 ≤ n
  · exact htail n h
  · have hu : n ≤ 8 := by omega
    interval_cases n
    · exact h56.2.1
    · exact h56.2.2.2
    · exact h78.2.1
    · exact h78.2.2.2

end FermatCompositesDag.BeyondEightFermatCompositeGate
