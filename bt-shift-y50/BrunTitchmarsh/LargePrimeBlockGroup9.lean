import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup8

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock90_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (90*1000) 1000 = largePrimeBlocks[90]! := by
  decide +kernel

theorem largePrimeBlock91_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (91*1000) 1000 = largePrimeBlocks[91]! := by
  decide +kernel

theorem largePrimeBlock92_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (92*1000) 1000 = largePrimeBlocks[92]! := by
  decide +kernel

theorem largePrimeBlock93_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (93*1000) 1000 = largePrimeBlocks[93]! := by
  decide +kernel

theorem largePrimeBlock94_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (94*1000) 1000 = largePrimeBlocks[94]! := by
  decide +kernel

theorem largePrimeBlock95_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (95*1000) 1000 = largePrimeBlocks[95]! := by
  decide +kernel

theorem largePrimeBlock96_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (96*1000) 1000 = largePrimeBlocks[96]! := by
  decide +kernel

theorem largePrimeBlock97_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (97*1000) 1000 = largePrimeBlocks[97]! := by
  decide +kernel

theorem largePrimeBlock98_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (98*1000) 1000 = largePrimeBlocks[98]! := by
  decide +kernel

theorem largePrimeBlock99_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (99*1000) 1000 = largePrimeBlocks[99]! := by
  decide +kernel

theorem largePrimeBlocks_group9 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((90+i.val)*1000) 1000 = largePrimeBlocks[90+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock90_certificate
  · exact largePrimeBlock91_certificate
  · exact largePrimeBlock92_certificate
  · exact largePrimeBlock93_certificate
  · exact largePrimeBlock94_certificate
  · exact largePrimeBlock95_certificate
  · exact largePrimeBlock96_certificate
  · exact largePrimeBlock97_certificate
  · exact largePrimeBlock98_certificate
  · exact largePrimeBlock99_certificate

end BrunTitchmarsh
