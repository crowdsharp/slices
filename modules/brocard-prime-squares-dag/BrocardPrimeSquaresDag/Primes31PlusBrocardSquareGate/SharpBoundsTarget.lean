import BrocardPrimeSquaresDag.Specs
import Mathlib.Tactic.NormNum.Prime

namespace BrocardPrimeSquaresDag.Primes31PlusBrocardSquareGate

theorem brocard_p31_plus_gate_ok : Specs.Primes31PlusBrocardSquareGateSpec := by
  intro small middle large p q h
  by_cases h₇ : p ≤ 7
  · exact small p q h h₇
  by_cases h₃₁ : 31 ≤ p
  · exact large p q h h₃₁
  have hp := h.1
  have hlo : 11 ≤ p := by
    by_contra! h₁₁
    rcases (show p = 8 ∨ p = 9 ∨ p = 10 by omega) with rfl | rfl | rfl <;> norm_num at hp
  have hhi : p ≤ 29 := by
    by_contra! h₂₉
    have he : p = 30 := by omega
    subst p
    norm_num at hp
  exact middle p q h hlo hhi

#print axioms brocard_p31_plus_gate_ok
end BrocardPrimeSquaresDag.Primes31PlusBrocardSquareGate
