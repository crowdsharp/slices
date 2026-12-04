import TwinJacobsthal.GPrimeLogCertificate004

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_005 :
    gPrimeLogRoundedRun 1280 256 (449832228415,449832234819)=(450090728574,450090735234) := by
  decide +kernel

theorem gPrimeLogBracket_1536 :
    GPrimeLogBracket 1536 (450090728574,450090735234) :=
  gPrimeLogBracket_step (n:=1280) (k:=256)
    (B:=(449832228415,449832234819)) (C:=(450090728574,450090735234))
    gPrimeLogBracket_1280 gPrimeLogRunCertificate_005

end TwinJacobsthal
