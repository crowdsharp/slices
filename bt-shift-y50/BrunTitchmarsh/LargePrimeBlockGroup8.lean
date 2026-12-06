import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup7

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock80_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (80*1000) 1000 = largePrimeBlocks[80]! := by
  decide +kernel

theorem largePrimeBlock81_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (81*1000) 1000 = largePrimeBlocks[81]! := by
  decide +kernel

theorem largePrimeBlock82_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (82*1000) 1000 = largePrimeBlocks[82]! := by
  decide +kernel

theorem largePrimeBlock83_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (83*1000) 1000 = largePrimeBlocks[83]! := by
  decide +kernel

theorem largePrimeBlock84_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (84*1000) 1000 = largePrimeBlocks[84]! := by
  decide +kernel

theorem largePrimeBlock85_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (85*1000) 1000 = largePrimeBlocks[85]! := by
  decide +kernel

theorem largePrimeBlock86_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (86*1000) 1000 = largePrimeBlocks[86]! := by
  decide +kernel

theorem largePrimeBlock87_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (87*1000) 1000 = largePrimeBlocks[87]! := by
  decide +kernel

theorem largePrimeBlock88_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (88*1000) 1000 = largePrimeBlocks[88]! := by
  decide +kernel

theorem largePrimeBlock89_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (89*1000) 1000 = largePrimeBlocks[89]! := by
  decide +kernel

theorem largePrimeBlocks_group8 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((80+i.val)*1000) 1000 = largePrimeBlocks[80+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock80_certificate
  · exact largePrimeBlock81_certificate
  · exact largePrimeBlock82_certificate
  · exact largePrimeBlock83_certificate
  · exact largePrimeBlock84_certificate
  · exact largePrimeBlock85_certificate
  · exact largePrimeBlock86_certificate
  · exact largePrimeBlock87_certificate
  · exact largePrimeBlock88_certificate
  · exact largePrimeBlock89_certificate

end BrunTitchmarsh
