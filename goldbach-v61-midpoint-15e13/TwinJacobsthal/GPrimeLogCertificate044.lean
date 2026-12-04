import TwinJacobsthal.GPrimeLogCertificate043

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_044 :
    gPrimeLogRoundedRun 11264 256 (451205000282,451205016684)=(451208883857,451208900515) := by
  decide +kernel

theorem gPrimeLogBracket_11520 :
    GPrimeLogBracket 11520 (451208883857,451208900515) :=
  gPrimeLogBracket_step (n:=11264) (k:=256)
    (B:=(451205000282,451205016684)) (C:=(451208883857,451208900515))
    gPrimeLogBracket_11264 gPrimeLogRunCertificate_044

end TwinJacobsthal
