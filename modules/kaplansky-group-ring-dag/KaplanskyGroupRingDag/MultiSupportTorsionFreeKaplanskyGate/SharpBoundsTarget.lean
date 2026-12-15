import KaplanskyGroupRingDag.Specs
import Mathlib.Data.Finsupp.Defs

namespace KaplanskyGroupRingDag.MultiSupportTorsionFreeKaplanskyGate

open KaplanskyGroupRingDag.Specs

theorem multisupp_kaplansky_gate_ok : MultiSupportTorsionFreeKaplanskyGateSpec := by
  intro singleton residual G _ torsionFree α β hα hβ
  have ha := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hα)
  have hb := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hβ)
  by_cases h : α.support.card = 1 ∨ β.support.card = 1
  · exact singleton G α β h hα hβ
  · exact residual G torsionFree α β (by omega) (by omega)

#print axioms multisupp_kaplansky_gate_ok

end KaplanskyGroupRingDag.MultiSupportTorsionFreeKaplanskyGate
