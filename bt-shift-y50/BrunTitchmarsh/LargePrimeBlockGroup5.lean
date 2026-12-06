import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup4

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock50_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (50*1000) 1000 = largePrimeBlocks[50]! := by
  decide +kernel

theorem largePrimeBlock51_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (51*1000) 1000 = largePrimeBlocks[51]! := by
  decide +kernel

theorem largePrimeBlock52_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (52*1000) 1000 = largePrimeBlocks[52]! := by
  decide +kernel

theorem largePrimeBlock53_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (53*1000) 1000 = largePrimeBlocks[53]! := by
  decide +kernel

theorem largePrimeBlock54_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (54*1000) 1000 = largePrimeBlocks[54]! := by
  decide +kernel

theorem largePrimeBlock55_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (55*1000) 1000 = largePrimeBlocks[55]! := by
  decide +kernel

theorem largePrimeBlock56_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (56*1000) 1000 = largePrimeBlocks[56]! := by
  decide +kernel

theorem largePrimeBlock57_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (57*1000) 1000 = largePrimeBlocks[57]! := by
  decide +kernel

theorem largePrimeBlock58_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (58*1000) 1000 = largePrimeBlocks[58]! := by
  decide +kernel

theorem largePrimeBlock59_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (59*1000) 1000 = largePrimeBlocks[59]! := by
  decide +kernel

theorem largePrimeBlocks_group5 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((50+i.val)*1000) 1000 = largePrimeBlocks[50+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock50_certificate
  · exact largePrimeBlock51_certificate
  · exact largePrimeBlock52_certificate
  · exact largePrimeBlock53_certificate
  · exact largePrimeBlock54_certificate
  · exact largePrimeBlock55_certificate
  · exact largePrimeBlock56_certificate
  · exact largePrimeBlock57_certificate
  · exact largePrimeBlock58_certificate
  · exact largePrimeBlock59_certificate

end BrunTitchmarsh
