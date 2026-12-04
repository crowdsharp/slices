import BrunTitchmarsh.CanonicalPrimeLists

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock0_length :
    (wheelPrimeSegment 161 1 10001 500).length = 55 := by decide +kernel

theorem originPrimeBlock1_length :
    (wheelPrimeSegment 161 1 10501 500).length = 51 := by decide +kernel

theorem originPrimeBlock2_length :
    (wheelPrimeSegment 161 1 11001 500).length = 52 := by decide +kernel

theorem originPrimeBlock3_length :
    (wheelPrimeSegment 161 1 11501 500).length = 51 := by decide +kernel

end BrunTitchmarsh
