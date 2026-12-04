import TwinJacobsthal.GPrimeLogCertificate113

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_114 :
    gPrimeLogRoundedRun 29184 256 (451313610098,451313644420)=(451314256318,451314290896) := by
  decide +kernel

theorem gPrimeLogBracket_29440 :
    GPrimeLogBracket 29440 (451314256318,451314290896) :=
  gPrimeLogBracket_step (n:=29184) (k:=256)
    (B:=(451313610098,451313644420)) (C:=(451314256318,451314290896))
    gPrimeLogBracket_29184 gPrimeLogRunCertificate_114

end TwinJacobsthal
