import BurgessNonresidueDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BurgessNonresidueDag.OneSevenModEightNarrowBurgessGate


theorem one_seven_mod8_burgess_gate_ok : BurgessNonresidueDag.Specs.OneSevenModEightNarrowBurgessGateSpec := by
  intro two half small tail ε hε
  by_cases h : (1 / 2 : ℝ) ≤ ε
  · exact ⟨2, by norm_num, half ε h⟩
  obtain ⟨C, hC, ht⟩ := tail ε hε (lt_of_not_ge h)
  refine ⟨C, by linarith, ?_⟩
  intro p hp hprime
  have hbase : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpow : (1 : ℝ) ≤ (p : ℝ)^ε := Real.one_le_rpow hbase hε.le
  have hbound : (7 : ℝ) ≤ C*(p : ℝ)^ε := by
    have hc := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C by linarith)
    linarith
  by_cases hs : p ≤ 100
  · obtain ⟨n, hn, h7, hEuler⟩ := small p hp hs hprime
    exact ⟨n, hn, hEuler, (show (n : ℝ) ≤ 7 by exact_mod_cast h7).trans hbound⟩
  by_cases h₂ : p % 8 = 3 ∨ p % 8 = 5
  · obtain ⟨hn, he⟩ := two p hp hprime h₂
    exact ⟨2, hn, he, by norm_num; linarith⟩
  · obtain htwo | hodd := hprime.eq_two_or_odd
    · omega
    · exact ht p (by omega) hprime (by omega)

end BurgessNonresidueDag.OneSevenModEightNarrowBurgessGate
