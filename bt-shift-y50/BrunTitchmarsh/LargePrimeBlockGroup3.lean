import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup2

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock30_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (30*1000) 1000 = largePrimeBlocks[30]! := by
  decide +kernel

theorem largePrimeBlock31_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (31*1000) 1000 = largePrimeBlocks[31]! := by
  decide +kernel

theorem largePrimeBlock32_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (32*1000) 1000 = largePrimeBlocks[32]! := by
  decide +kernel

theorem largePrimeBlock33_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (33*1000) 1000 = largePrimeBlocks[33]! := by
  decide +kernel

theorem largePrimeBlock34_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (34*1000) 1000 = largePrimeBlocks[34]! := by
  decide +kernel

theorem largePrimeBlock35_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (35*1000) 1000 = largePrimeBlocks[35]! := by
  decide +kernel

theorem largePrimeBlock36_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (36*1000) 1000 = largePrimeBlocks[36]! := by
  decide +kernel

theorem largePrimeBlock37_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (37*1000) 1000 = largePrimeBlocks[37]! := by
  decide +kernel

theorem largePrimeBlock38_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (38*1000) 1000 = largePrimeBlocks[38]! := by
  decide +kernel

theorem largePrimeBlock39_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (39*1000) 1000 = largePrimeBlocks[39]! := by
  decide +kernel

theorem largePrimeBlocks_group3 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((30+i.val)*1000) 1000 = largePrimeBlocks[30+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock30_certificate
  · exact largePrimeBlock31_certificate
  · exact largePrimeBlock32_certificate
  · exact largePrimeBlock33_certificate
  · exact largePrimeBlock34_certificate
  · exact largePrimeBlock35_certificate
  · exact largePrimeBlock36_certificate
  · exact largePrimeBlock37_certificate
  · exact largePrimeBlock38_certificate
  · exact largePrimeBlock39_certificate

end BrunTitchmarsh
