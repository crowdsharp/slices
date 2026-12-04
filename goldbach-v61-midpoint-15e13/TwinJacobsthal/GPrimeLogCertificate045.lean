import TwinJacobsthal.GPrimeLogCertificate044

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_045 :
    gPrimeLogRoundedRun 11520 256 (451208883857,451208900515)=(451211646754,451211663668) := by
  decide +kernel

theorem gPrimeLogBracket_11776 :
    GPrimeLogBracket 11776 (451211646754,451211663668) :=
  gPrimeLogBracket_step (n:=11520) (k:=256)
    (B:=(451208883857,451208900515)) (C:=(451211646754,451211663668))
    gPrimeLogBracket_11520 gPrimeLogRunCertificate_045

end TwinJacobsthal
