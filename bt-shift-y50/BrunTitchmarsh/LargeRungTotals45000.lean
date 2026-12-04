import BrunTitchmarsh.LargeRungTotals35000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung45000_raw_certificate :
    integerSieveTotals 1000000000000 45000 (largeRungPrimes 45000) 1 1 = (3053672115607, 10609157122258415) ∧
      (largeRungBasePrimes 45000).length = 4675 := by
  decide +kernel

end BrunTitchmarsh
