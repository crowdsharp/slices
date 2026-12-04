import BrunTitchmarsh.LargeRungTotals45000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung56000_raw_certificate :
    integerSieveTotals 1000000000000 56000 (largeRungPrimes 56000) 1 1 = (3103660817095, 13201810788919756) ∧
      (largeRungBasePrimes 56000).length = 5683 := by
  decide +kernel

end BrunTitchmarsh
