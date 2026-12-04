import BrunTitchmarsh.OriginCountBlock0

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock4_length :
    (wheelPrimeSegment 161 1 12001 500).length = 54 := by decide +kernel

theorem originPrimeBlock5_length :
    (wheelPrimeSegment 161 1 12501 500).length = 55 := by decide +kernel

theorem originPrimeBlock6_length :
    (wheelPrimeSegment 161 1 13001 500).length = 53 := by decide +kernel

theorem originPrimeBlock7_length :
    (wheelPrimeSegment 161 1 13501 500).length = 52 := by decide +kernel

end BrunTitchmarsh
