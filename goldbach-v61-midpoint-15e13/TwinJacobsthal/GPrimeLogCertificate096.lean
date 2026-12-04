import TwinJacobsthal.GPrimeLogCertificate095

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_096 :
    gPrimeLogRoundedRun 24576 256 (451300934271,451300963985)=(451301596789,451301626759) := by
  decide +kernel

theorem gPrimeLogBracket_24832 :
    GPrimeLogBracket 24832 (451301596789,451301626759) :=
  gPrimeLogBracket_step (n:=24576) (k:=256)
    (B:=(451300934271,451300963985)) (C:=(451301596789,451301626759))
    gPrimeLogBracket_24576 gPrimeLogRunCertificate_096

end TwinJacobsthal
