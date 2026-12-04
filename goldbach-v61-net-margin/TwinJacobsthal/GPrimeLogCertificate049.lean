import TwinJacobsthal.GPrimeLogCertificate048

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_049 :
    gPrimeLogRoundedRun 12544 256 (451222994432,451223012114)=(451226292196,451226310134) := by
  decide +kernel

theorem gPrimeLogBracket_12800 :
    GPrimeLogBracket 12800 (451226292196,451226310134) :=
  gPrimeLogBracket_step (n:=12544) (k:=256)
    (B:=(451222994432,451223012114)) (C:=(451226292196,451226310134))
    gPrimeLogBracket_12544 gPrimeLogRunCertificate_049

end TwinJacobsthal
