import BrunTitchmarsh.LargeRungTotals12000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung15000_raw_certificate :
    integerSieveTotals 1000000000000 15000 (largeRungPrimes 15000) 1 1 = (2802672531182, 3538268177301032) ∧
      (largeRungBasePrimes 15000).length = 1754 := by
  decide +kernel

end BrunTitchmarsh
