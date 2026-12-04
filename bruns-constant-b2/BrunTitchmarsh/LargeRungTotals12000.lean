import BrunTitchmarsh.LargeRungTotals650

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung12000_raw_certificate :
    integerSieveTotals 1000000000000 12000 (largeRungPrimes 12000) 1 1 = (2751379693374, 2826518457577005) ∧
      (largeRungBasePrimes 12000).length = 1438 := by
  decide +kernel

end BrunTitchmarsh
