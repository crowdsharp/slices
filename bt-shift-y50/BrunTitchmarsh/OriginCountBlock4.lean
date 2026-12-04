import BrunTitchmarsh.OriginCountBlock3

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
namespace BrunTitchmarsh

theorem originPrimeBlock16_length :
    (wheelPrimeSegment 161 1 18001 500).length = 54 := by decide +kernel

theorem originPrimeBlock17_length :
    (wheelPrimeSegment 161 1 18501 500).length = 40 := by decide +kernel

theorem originPrimeBlock18_length :
    (wheelPrimeSegment 161 1 19001 500).length = 54 := by decide +kernel

theorem originPrimeBlock19_length :
    (wheelPrimeSegment 161 1 19501 500).length = 50 := by decide +kernel

end BrunTitchmarsh
