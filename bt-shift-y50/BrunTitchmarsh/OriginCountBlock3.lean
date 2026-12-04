import BrunTitchmarsh.OriginCountBlock2

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock12_length :
    (wheelPrimeSegment 161 1 16001 500).length = 50 := by decide +kernel

theorem originPrimeBlock13_length :
    (wheelPrimeSegment 161 1 16501 500).length = 48 := by decide +kernel

theorem originPrimeBlock14_length :
    (wheelPrimeSegment 161 1 17001 500).length = 54 := by decide +kernel

theorem originPrimeBlock15_length :
    (wheelPrimeSegment 161 1 17501 500).length = 50 := by decide +kernel

end BrunTitchmarsh
