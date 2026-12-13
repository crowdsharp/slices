import WallSunSunDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace WallSunSunDag.Primes31PlusWallSunSunGate


theorem wss_p31_plus_gate_ok : WallSunSunDag.Specs.Primes31PlusWallSunSunGateSpec := by
  intro h₁ h₂ htail p hp hne2 hne5
  by_cases h13 : p ≤ 13
  · exact h₁ p hp hne2 hne5 h13
  by_cases h31 : 31 ≤ p
  · exact htail p hp h31
  by_cases h17 : 17 ≤ p
  · have h29 : p ≤ 29 := by
      by_contra! h
      have he : p = 30 := by omega
      subst p
      norm_num at hp
    exact h₂ p hp h17 h29
  have hlo : 14 ≤ p := by omega
  have hhi : p ≤ 16 := by omega
  interval_cases p <;> norm_num at hp

end WallSunSunDag.Primes31PlusWallSunSunGate
