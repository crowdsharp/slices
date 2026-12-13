import EulerGammaIrrationalDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace EulerGammaIrrationalDag.EulerGammaHalfToThreeFifthsBracketWitness

theorem gamma_half_3fifths_ok : Specs.EulerGammaHalfToThreeFifthsBracketWitnessSpec := by
  refine ⟨Real.one_half_lt_eulerMascheroniConstant,
    (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 32).trans ?_⟩
  have hseq : Real.eulerMascheroniSeq' 32 = (harmonic 32 : ℝ) - Real.log 32 := by
    norm_num [Real.eulerMascheroniSeq']
  have hh : (harmonic 32 : ℝ) < 203 / 50 := by norm_num
  have hl : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hseq, hl]
  linarith only [hh, Real.log_two_gt_d9]

#print axioms gamma_half_3fifths_ok
end EulerGammaIrrationalDag.EulerGammaHalfToThreeFifthsBracketWitness
