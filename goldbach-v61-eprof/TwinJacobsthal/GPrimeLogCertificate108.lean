import TwinJacobsthal.GPrimeLogCertificate107

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_108 :
    gPrimeLogRoundedRun 27648 256 (451309642242,451309675028)=(451310411530,451310444572) := by
  decide +kernel

theorem gPrimeLogBracket_27904 :
    GPrimeLogBracket 27904 (451310411530,451310444572) :=
  gPrimeLogBracket_step (n:=27648) (k:=256)
    (B:=(451309642242,451309675028)) (C:=(451310411530,451310444572))
    gPrimeLogBracket_27648 gPrimeLogRunCertificate_108

end TwinJacobsthal
