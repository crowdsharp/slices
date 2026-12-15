import SierpinskiEgyptianDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SierpinskiEgyptianDag.ResiduesOneSevenElevenMod30SierpinskiGate


theorem mod30_1_7_11_sierpinski_gate_ok : SierpinskiEgyptianDag.Specs.ResiduesOneSevenElevenMod30SierpinskiGateSpec := by
  intro hdiv hmod hsmall hrest n hn
  by_cases h31 : n ≤ 31
  · exact hsmall n hn h31
  · by_cases hd : 2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n
    · exact hdiv n hn hd
    · by_cases hm : n % 5 = 3 ∨ n % 5 = 4 ∨ n % 15 = 2
      · exact hmod n hn hm
      · apply hrest n (by omega)
        have h2 : n % 2 ≠ 0 := fun h => hd (Or.inl (Nat.dvd_of_mod_eq_zero h))
        have h3 : n % 3 ≠ 0 := fun h => hd (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h)))
        have h5 : n % 5 ≠ 0 := fun h => hd (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h)))
        have e2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 30)
        have e3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 30)
        have e5 := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 30)
        have e15 := Nat.mod_mod_of_dvd n (by decide : 15 ∣ 30)
        rw [← e2] at h2
        rw [← e3] at h3
        rw [← e5] at h5
        rw [← e5, ← e15] at hm
        clear e2 e3 e5 e15
        have hr : n % 30 < 30 := Nat.mod_lt n (by decide)
        generalize n % 30 = r at h2 h3 h5 hm hr ⊢
        interval_cases r <;> simp_all

end SierpinskiEgyptianDag.ResiduesOneSevenElevenMod30SierpinskiGate
