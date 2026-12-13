import NoThreeInLineDag.Specs

open scoped Classical

namespace NoThreeInLineDag.ExcludeTwoRegularNoThreeInLineGate


theorem exclude_two_regular_2n_gate_ok : NoThreeInLineDag.Specs.ExcludeTwoRegularNoThreeInLineGateSpec := by
  rintro hceil _ _ ⟨N₀, _, hne⟩
  refine ⟨N₀, fun N S hN hnt => ?_⟩
  exact lt_of_le_of_ne (hceil N S hnt).2.2 (hne N S hN hnt)

end NoThreeInLineDag.ExcludeTwoRegularNoThreeInLineGate
