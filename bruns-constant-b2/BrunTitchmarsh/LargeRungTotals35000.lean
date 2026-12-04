import BrunTitchmarsh.LargeRungTotals28000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung35000_raw_certificate :
    integerSieveTotals 1000000000000 35000 (largeRungPrimes 35000) 1 1 = (2996259417135, 8252905643366558) ∧
      (largeRungBasePrimes 35000).length = 3732 := by
  decide +kernel

end BrunTitchmarsh
