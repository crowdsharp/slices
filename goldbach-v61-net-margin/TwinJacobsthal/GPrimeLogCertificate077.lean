import TwinJacobsthal.GPrimeLogCertificate076

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_077 :
    gPrimeLogRoundedRun 19712 256 (451280525739,451280550589)=(451281833156,451281858262) := by
  decide +kernel

theorem gPrimeLogBracket_19968 :
    GPrimeLogBracket 19968 (451281833156,451281858262) :=
  gPrimeLogBracket_step (n:=19712) (k:=256)
    (B:=(451280525739,451280550589)) (C:=(451281833156,451281858262))
    gPrimeLogBracket_19712 gPrimeLogRunCertificate_077

end TwinJacobsthal
