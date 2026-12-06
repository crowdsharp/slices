import Mathlib.Data.Fintype.Fin
import BrunTitchmarsh.LargePrimeBlockGroup6

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largePrimeBlock70_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (70*1000) 1000 = largePrimeBlocks[70]! := by
  decide +kernel

theorem largePrimeBlock71_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (71*1000) 1000 = largePrimeBlocks[71]! := by
  decide +kernel

theorem largePrimeBlock72_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (72*1000) 1000 = largePrimeBlocks[72]! := by
  decide +kernel

theorem largePrimeBlock73_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (73*1000) 1000 = largePrimeBlocks[73]! := by
  decide +kernel

theorem largePrimeBlock74_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (74*1000) 1000 = largePrimeBlocks[74]! := by
  decide +kernel

theorem largePrimeBlock75_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (75*1000) 1000 = largePrimeBlocks[75]! := by
  decide +kernel

theorem largePrimeBlock76_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (76*1000) 1000 = largePrimeBlocks[76]! := by
  decide +kernel

theorem largePrimeBlock77_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (77*1000) 1000 = largePrimeBlocks[77]! := by
  decide +kernel

theorem largePrimeBlock78_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (78*1000) 1000 = largePrimeBlocks[78]! := by
  decide +kernel

theorem largePrimeBlock79_certificate :
    sparsePrimeSegment largeTrialPrimes 1 (79*1000) 1000 = largePrimeBlocks[79]! := by
  decide +kernel

theorem largePrimeBlocks_group7 : ∀ i : Fin 10,
    sparsePrimeSegment largeTrialPrimes 1 ((70+i.val)*1000) 1000 = largePrimeBlocks[70+i.val]! := by
  intro i
  fin_cases i
  · exact largePrimeBlock70_certificate
  · exact largePrimeBlock71_certificate
  · exact largePrimeBlock72_certificate
  · exact largePrimeBlock73_certificate
  · exact largePrimeBlock74_certificate
  · exact largePrimeBlock75_certificate
  · exact largePrimeBlock76_certificate
  · exact largePrimeBlock77_certificate
  · exact largePrimeBlock78_certificate
  · exact largePrimeBlock79_certificate

end BrunTitchmarsh
