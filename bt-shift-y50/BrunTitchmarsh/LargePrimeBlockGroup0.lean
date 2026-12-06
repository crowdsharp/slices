import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeData
import Mathlib.Tactic.FinCases

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock0_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (0*1000) 1000 = largePrimeBlocks[0]! := by
  decide +kernel

theorem largePrimeBlock1_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (1*1000) 1000 = largePrimeBlocks[1]! := by
  decide +kernel

theorem largePrimeBlock2_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (2*1000) 1000 = largePrimeBlocks[2]! := by
  decide +kernel

theorem largePrimeBlock3_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (3*1000) 1000 = largePrimeBlocks[3]! := by
  decide +kernel

theorem largePrimeBlock4_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (4*1000) 1000 = largePrimeBlocks[4]! := by
  decide +kernel

theorem largePrimeBlock5_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (5*1000) 1000 = largePrimeBlocks[5]! := by
  decide +kernel

theorem largePrimeBlock6_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (6*1000) 1000 = largePrimeBlocks[6]! := by
  decide +kernel

theorem largePrimeBlock7_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (7*1000) 1000 = largePrimeBlocks[7]! := by
  decide +kernel

theorem largePrimeBlock8_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (8*1000) 1000 = largePrimeBlocks[8]! := by
  decide +kernel

theorem largePrimeBlock9_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (9*1000) 1000 = largePrimeBlocks[9]! := by
  decide +kernel

theorem largePrimeBlocks_group0 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((0+i.val)*1000) 1000 = largePrimeBlocks[0+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock0_certificate
  · exact largePrimeBlock1_certificate
  · exact largePrimeBlock2_certificate
  · exact largePrimeBlock3_certificate
  · exact largePrimeBlock4_certificate
  · exact largePrimeBlock5_certificate
  · exact largePrimeBlock6_certificate
  · exact largePrimeBlock7_certificate
  · exact largePrimeBlock8_certificate
  · exact largePrimeBlock9_certificate

end BrunTitchmarsh
