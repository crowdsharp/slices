import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup5

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock60_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (60*1000) 1000 = largePrimeBlocks[60]! := by
  decide +kernel

theorem largePrimeBlock61_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (61*1000) 1000 = largePrimeBlocks[61]! := by
  decide +kernel

theorem largePrimeBlock62_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (62*1000) 1000 = largePrimeBlocks[62]! := by
  decide +kernel

theorem largePrimeBlock63_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (63*1000) 1000 = largePrimeBlocks[63]! := by
  decide +kernel

theorem largePrimeBlock64_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (64*1000) 1000 = largePrimeBlocks[64]! := by
  decide +kernel

theorem largePrimeBlock65_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (65*1000) 1000 = largePrimeBlocks[65]! := by
  decide +kernel

theorem largePrimeBlock66_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (66*1000) 1000 = largePrimeBlocks[66]! := by
  decide +kernel

theorem largePrimeBlock67_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (67*1000) 1000 = largePrimeBlocks[67]! := by
  decide +kernel

theorem largePrimeBlock68_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (68*1000) 1000 = largePrimeBlocks[68]! := by
  decide +kernel

theorem largePrimeBlock69_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (69*1000) 1000 = largePrimeBlocks[69]! := by
  decide +kernel

theorem largePrimeBlocks_group6 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((60+i.val)*1000) 1000 = largePrimeBlocks[60+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock60_certificate
  · exact largePrimeBlock61_certificate
  · exact largePrimeBlock62_certificate
  · exact largePrimeBlock63_certificate
  · exact largePrimeBlock64_certificate
  · exact largePrimeBlock65_certificate
  · exact largePrimeBlock66_certificate
  · exact largePrimeBlock67_certificate
  · exact largePrimeBlock68_certificate
  · exact largePrimeBlock69_certificate

end BrunTitchmarsh
