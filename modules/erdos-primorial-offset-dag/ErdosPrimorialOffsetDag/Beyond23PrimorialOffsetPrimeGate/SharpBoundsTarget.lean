import ErdosPrimorialOffsetDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace ErdosPrimorialOffsetDag.Beyond23PrimorialOffsetPrimeGate

theorem beyond23_erdos779_gate_ok : Specs.Beyond23PrimorialOffsetPrimeGateSpec := by
  intro _ _ small large p hp hp₃
  by_cases h₂₃ : p ≤ 23
  · exact small p hp hp₃ h₂₃
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have h₂₉ : 29 ≤ p := by
    by_contra! h
    rcases (show p=25 ∨ p=27 by omega) with rfl | rfl <;> norm_num at hp
  exact large p hp h₂₉

#print axioms beyond23_erdos779_gate_ok
end ErdosPrimorialOffsetDag.Beyond23PrimorialOffsetPrimeGate
