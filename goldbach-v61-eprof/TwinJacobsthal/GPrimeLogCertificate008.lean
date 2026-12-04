import TwinJacobsthal.GPrimeLogCertificate007

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_008 :
    gPrimeLogRoundedRun 2048 256 (450412097925,450412105097)=(450519644984,450519652419) := by
  decide +kernel

theorem gPrimeLogBracket_2304 :
    GPrimeLogBracket 2304 (450519644984,450519652419) :=
  gPrimeLogBracket_step (n:=2048) (k:=256)
    (B:=(450412097925,450412105097)) (C:=(450519644984,450519652419))
    gPrimeLogBracket_2048 gPrimeLogRunCertificate_008

end TwinJacobsthal
