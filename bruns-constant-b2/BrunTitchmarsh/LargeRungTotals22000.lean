import BrunTitchmarsh.LargeRungTotals18000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung22000_raw_certificate :
    integerSieveTotals 1000000000000 22000 (largeRungPrimes 22000) 1 1 = (2890098122785, 5186636097213948) ∧
      (largeRungBasePrimes 22000).length = 2464 := by
  decide +kernel

end BrunTitchmarsh
