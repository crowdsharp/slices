import TwinJacobsthal.GPrimeLogCertificate123

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_124 :
    gPrimeLogRoundedRun 31744 256 (451318997285,451319034167)=(451319364807,451319401945) := by
  decide +kernel

theorem gPrimeLogBracket_32000 :
    GPrimeLogBracket 32000 (451319364807,451319401945) :=
  gPrimeLogBracket_step (n:=31744) (k:=256)
    (B:=(451318997285,451319034167)) (C:=(451319364807,451319401945))
    gPrimeLogBracket_31744 gPrimeLogRunCertificate_124

end TwinJacobsthal
