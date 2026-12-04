import BrunTitchmarsh.LargeRungIntegerData

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung650_raw_certificate :
    integerSieveTotals 1000000000000 650 (largeRungPrimes 650) 1 1 = (2084121943552, 153397137302799) ∧
      (largeRungBasePrimes 650).length = 118 := by
  decide +kernel

end BrunTitchmarsh
