import TwinJacobsthal.GPrimeLogCertificate042

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_043 :
    gPrimeLogRoundedRun 11008 256 (451201097126,451201113272)=(451205000282,451205016684) := by
  decide +kernel

theorem gPrimeLogBracket_11264 :
    GPrimeLogBracket 11264 (451205000282,451205016684) :=
  gPrimeLogBracket_step (n:=11008) (k:=256)
    (B:=(451201097126,451201113272)) (C:=(451205000282,451205016684))
    gPrimeLogBracket_11008 gPrimeLogRunCertificate_043

end TwinJacobsthal
