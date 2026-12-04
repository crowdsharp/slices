import TwinJacobsthal.GPrimeLogCertificate033

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_034 :
    gPrimeLogRoundedRun 8704 256 (451152551347,451152565188)=(451159324502,451159338600) := by
  decide +kernel

theorem gPrimeLogBracket_8960 :
    GPrimeLogBracket 8960 (451159324502,451159338600) :=
  gPrimeLogBracket_step (n:=8704) (k:=256)
    (B:=(451152551347,451152565188)) (C:=(451159324502,451159338600))
    gPrimeLogBracket_8704 gPrimeLogRunCertificate_034

end TwinJacobsthal
