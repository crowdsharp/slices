import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup3

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock40_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (40*1000) 1000 = largePrimeBlocks[40]! := by
  decide +kernel

theorem largePrimeBlock41_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (41*1000) 1000 = largePrimeBlocks[41]! := by
  decide +kernel

theorem largePrimeBlock42_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (42*1000) 1000 = largePrimeBlocks[42]! := by
  decide +kernel

theorem largePrimeBlock43_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (43*1000) 1000 = largePrimeBlocks[43]! := by
  decide +kernel

theorem largePrimeBlock44_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (44*1000) 1000 = largePrimeBlocks[44]! := by
  decide +kernel

theorem largePrimeBlock45_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (45*1000) 1000 = largePrimeBlocks[45]! := by
  decide +kernel

theorem largePrimeBlock46_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (46*1000) 1000 = largePrimeBlocks[46]! := by
  decide +kernel

theorem largePrimeBlock47_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (47*1000) 1000 = largePrimeBlocks[47]! := by
  decide +kernel

theorem largePrimeBlock48_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (48*1000) 1000 = largePrimeBlocks[48]! := by
  decide +kernel

theorem largePrimeBlock49_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (49*1000) 1000 = largePrimeBlocks[49]! := by
  decide +kernel

theorem largePrimeBlocks_group4 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((40+i.val)*1000) 1000 = largePrimeBlocks[40+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock40_certificate
  · exact largePrimeBlock41_certificate
  · exact largePrimeBlock42_certificate
  · exact largePrimeBlock43_certificate
  · exact largePrimeBlock44_certificate
  · exact largePrimeBlock45_certificate
  · exact largePrimeBlock46_certificate
  · exact largePrimeBlock47_certificate
  · exact largePrimeBlock48_certificate
  · exact largePrimeBlock49_certificate

end BrunTitchmarsh
