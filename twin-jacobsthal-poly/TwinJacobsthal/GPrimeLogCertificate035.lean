import TwinJacobsthal.GPrimeLogCertificate034

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_035 :
    gPrimeLogRoundedRun 8960 256 (451159324502,451159338600)=(451165727673,451165742027) := by
  decide +kernel

theorem gPrimeLogBracket_9216 :
    GPrimeLogBracket 9216 (451165727673,451165742027) :=
  gPrimeLogBracket_step (n:=8960) (k:=256)
    (B:=(451159324502,451159338600)) (C:=(451165727673,451165742027))
    gPrimeLogBracket_8960 gPrimeLogRunCertificate_035

end TwinJacobsthal
