import BrunTitchmarsh.LargeRungTotals85000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung100000_raw_certificate :
    integerSieveTotals 1000000000000 100000 (largeRungPrimes 100000) 1 1 = (3236160029197, 23570127642516725) ∧
      (largeRungBasePrimes 100000).length = 9592 := by
  decide +kernel

end BrunTitchmarsh
