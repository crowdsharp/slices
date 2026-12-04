import TwinJacobsthal.GPrimeLogCertificate096

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_097 :
    gPrimeLogRoundedRun 24832 256 (451301596789,451301626759)=(451302377172,451302407398) := by
  decide +kernel

theorem gPrimeLogBracket_25088 :
    GPrimeLogBracket 25088 (451302377172,451302407398) :=
  gPrimeLogBracket_step (n:=24832) (k:=256)
    (B:=(451301596789,451301626759)) (C:=(451302377172,451302407398))
    gPrimeLogBracket_24832 gPrimeLogRunCertificate_097

end TwinJacobsthal
