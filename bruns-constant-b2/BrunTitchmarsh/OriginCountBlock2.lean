import BrunTitchmarsh.OriginCountBlock1

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock8_length :
    (wheelPrimeSegment 161 1 14001 500).length = 46 := by decide +kernel

theorem originPrimeBlock9_length :
    (wheelPrimeSegment 161 1 14501 500).length = 56 := by decide +kernel

theorem originPrimeBlock10_length :
    (wheelPrimeSegment 161 1 15001 500).length = 56 := by decide +kernel

theorem originPrimeBlock11_length :
    (wheelPrimeSegment 161 1 15501 500).length = 52 := by decide +kernel

end BrunTitchmarsh
