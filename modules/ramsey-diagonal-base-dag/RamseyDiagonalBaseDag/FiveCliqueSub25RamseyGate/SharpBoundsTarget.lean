import RamseyDiagonalBaseDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace RamseyDiagonalBaseDag.FiveCliqueSub25RamseyGate


theorem five_clique_sub25_ramsey_gate_ok : RamseyDiagonalBaseDag.Specs.FiveCliqueSub25RamseyGateSpec := by
  intro hsmall hfour _ ⟨K,hK,hTail⟩
  refine ⟨K,(by norm_num : (0:ℝ)<1).trans_le hK,?_⟩
  intro k N red hk hn hd hs
  by_cases h : 5 ≤ k
  · exact hTail k N red h hn hd hs
  have hn' : (5/2:ℝ)^k ≤ (N:ℝ) :=
    (le_mul_of_one_le_left (by positivity) hK).trans hn
  have hk' : k ≤ 4 := by omega
  interval_cases k
  · exact hsmall.1 N red (by exact_mod_cast (show (2:ℝ)≤N by norm_num at hn'; linarith)) hd hs
  · exact hsmall.2 N red (by exact_mod_cast (show (6:ℝ)≤N by norm_num at hn'; linarith)) hd hs
  · exact hfour N red (by exact_mod_cast (show (18:ℝ)≤N by norm_num at hn'; linarith)) hd hs

end RamseyDiagonalBaseDag.FiveCliqueSub25RamseyGate
