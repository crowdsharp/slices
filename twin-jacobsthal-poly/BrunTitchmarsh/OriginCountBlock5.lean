import BrunTitchmarsh.OriginCountBlock4

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock20_length :
    (wheelPrimeSegment 161 1 20001 500).length = 51 := by decide +kernel

theorem originPrimeBlock21_length :
    (wheelPrimeSegment 161 1 20501 500).length = 47 := by decide +kernel

theorem originPrimeBlock22_length :
    (wheelPrimeSegment 161 1 21001 500).length = 52 := by decide +kernel

theorem originPrimeBlock23_length :
    (wheelPrimeSegment 161 1 21501 500).length = 52 := by decide +kernel

end BrunTitchmarsh
