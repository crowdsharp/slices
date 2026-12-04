import TwinJacobsthal.GPrimeLogCertificate020

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_021 :
    gPrimeLogRoundedRun 5376 256 (451009190449,451009200962)=(451026952253,451026963022) := by
  decide +kernel

theorem gPrimeLogBracket_5632 :
    GPrimeLogBracket 5632 (451026952253,451026963022) :=
  gPrimeLogBracket_step (n:=5376) (k:=256)
    (B:=(451009190449,451009200962)) (C:=(451026952253,451026963022))
    gPrimeLogBracket_5376 gPrimeLogRunCertificate_021

end TwinJacobsthal
