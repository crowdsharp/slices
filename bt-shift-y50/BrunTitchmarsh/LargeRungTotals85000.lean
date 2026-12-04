import BrunTitchmarsh.LargeRungTotals70000

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace BrunTitchmarsh

theorem largeRung85000_raw_certificate :
    integerSieveTotals 1000000000000 85000 (largeRungPrimes 85000) 1 1 = (3198999968057, 20033838800977866) ∧
      (largeRungBasePrimes 85000).length = 8277 := by
  decide +kernel

end BrunTitchmarsh
