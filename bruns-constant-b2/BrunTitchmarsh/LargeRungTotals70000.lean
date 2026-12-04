import BrunTitchmarsh.LargeRungTotals56000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung70000_raw_certificate :
    integerSieveTotals 1000000000000 70000 (largeRungPrimes 70000) 1 1 = (3154585756780, 16495819728163060) ∧
      (largeRungBasePrimes 70000).length = 6935 := by
  decide +kernel

end BrunTitchmarsh
