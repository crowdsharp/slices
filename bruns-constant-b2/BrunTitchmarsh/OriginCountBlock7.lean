import BrunTitchmarsh.OriginCountBlock6

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock28_length :
    (wheelPrimeSegment 161 1 24001 500).length = 50 := by decide +kernel

theorem originPrimeBlock29_length :
    (wheelPrimeSegment 161 1 24501 500).length = 44 := by decide +kernel

theorem originPrimeBlock30_length :
    (wheelPrimeSegment 161 1 25001 500).length = 48 := by decide +kernel

theorem originPrimeBlock31_length :
    (wheelPrimeSegment 161 1 25501 500).length = 50 := by decide +kernel

end BrunTitchmarsh
