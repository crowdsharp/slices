import BrunTitchmarsh.LargeRungTotals22000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung28000_raw_certificate :
    integerSieveTotals 1000000000000 28000 (largeRungPrimes 28000) 1 1 = (2945259364257, 6602330338212901) ∧
      (largeRungBasePrimes 28000).length = 3055 := by
  decide +kernel

end BrunTitchmarsh
