import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup0

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock10_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (10*1000) 1000 = largePrimeBlocks[10]! := by
  decide +kernel

theorem largePrimeBlock11_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (11*1000) 1000 = largePrimeBlocks[11]! := by
  decide +kernel

theorem largePrimeBlock12_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (12*1000) 1000 = largePrimeBlocks[12]! := by
  decide +kernel

theorem largePrimeBlock13_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (13*1000) 1000 = largePrimeBlocks[13]! := by
  decide +kernel

theorem largePrimeBlock14_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (14*1000) 1000 = largePrimeBlocks[14]! := by
  decide +kernel

theorem largePrimeBlock15_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (15*1000) 1000 = largePrimeBlocks[15]! := by
  decide +kernel

theorem largePrimeBlock16_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (16*1000) 1000 = largePrimeBlocks[16]! := by
  decide +kernel

theorem largePrimeBlock17_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (17*1000) 1000 = largePrimeBlocks[17]! := by
  decide +kernel

theorem largePrimeBlock18_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (18*1000) 1000 = largePrimeBlocks[18]! := by
  decide +kernel

theorem largePrimeBlock19_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (19*1000) 1000 = largePrimeBlocks[19]! := by
  decide +kernel

theorem largePrimeBlocks_group1 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((10+i.val)*1000) 1000 = largePrimeBlocks[10+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock10_certificate
  · exact largePrimeBlock11_certificate
  · exact largePrimeBlock12_certificate
  · exact largePrimeBlock13_certificate
  · exact largePrimeBlock14_certificate
  · exact largePrimeBlock15_certificate
  · exact largePrimeBlock16_certificate
  · exact largePrimeBlock17_certificate
  · exact largePrimeBlock18_certificate
  · exact largePrimeBlock19_certificate

end BrunTitchmarsh
