import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup1

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock20_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (20*1000) 1000 = largePrimeBlocks[20]! := by
  decide +kernel

theorem largePrimeBlock21_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (21*1000) 1000 = largePrimeBlocks[21]! := by
  decide +kernel

theorem largePrimeBlock22_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (22*1000) 1000 = largePrimeBlocks[22]! := by
  decide +kernel

theorem largePrimeBlock23_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (23*1000) 1000 = largePrimeBlocks[23]! := by
  decide +kernel

theorem largePrimeBlock24_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (24*1000) 1000 = largePrimeBlocks[24]! := by
  decide +kernel

theorem largePrimeBlock25_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (25*1000) 1000 = largePrimeBlocks[25]! := by
  decide +kernel

theorem largePrimeBlock26_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (26*1000) 1000 = largePrimeBlocks[26]! := by
  decide +kernel

theorem largePrimeBlock27_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (27*1000) 1000 = largePrimeBlocks[27]! := by
  decide +kernel

theorem largePrimeBlock28_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (28*1000) 1000 = largePrimeBlocks[28]! := by
  decide +kernel

theorem largePrimeBlock29_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (29*1000) 1000 = largePrimeBlocks[29]! := by
  decide +kernel

theorem largePrimeBlocks_group2 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((20+i.val)*1000) 1000 = largePrimeBlocks[20+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock20_certificate
  · exact largePrimeBlock21_certificate
  · exact largePrimeBlock22_certificate
  · exact largePrimeBlock23_certificate
  · exact largePrimeBlock24_certificate
  · exact largePrimeBlock25_certificate
  · exact largePrimeBlock26_certificate
  · exact largePrimeBlock27_certificate
  · exact largePrimeBlock28_certificate
  · exact largePrimeBlock29_certificate

end BrunTitchmarsh
