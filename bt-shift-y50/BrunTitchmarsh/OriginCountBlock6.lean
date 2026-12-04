import BrunTitchmarsh.OriginCountBlock5

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock24_length :
    (wheelPrimeSegment 161 1 22001 500).length = 51 := by decide +kernel

theorem originPrimeBlock25_length :
    (wheelPrimeSegment 161 1 22501 500).length = 49 := by decide +kernel

theorem originPrimeBlock26_length :
    (wheelPrimeSegment 161 1 23001 500).length = 49 := by decide +kernel

theorem originPrimeBlock27_length :
    (wheelPrimeSegment 161 1 23501 500).length = 55 := by decide +kernel

end BrunTitchmarsh
