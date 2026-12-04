import BrunTitchmarsh.LargeRungTotals15000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung18000_raw_certificate :
    integerSieveTotals 1000000000000 18000 (largeRungPrimes 18000) 1 1 = (2844194354302, 4242580225665879) ∧
      (largeRungBasePrimes 18000).length = 2064 := by
  decide +kernel

end BrunTitchmarsh
