import TwinJacobsthal.GPrimeLogCertificate108

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_109 :
    gPrimeLogRoundedRun 27904 256 (451310411530,451310444572)=(451311063473,451311096771) := by
  decide +kernel

theorem gPrimeLogBracket_28160 :
    GPrimeLogBracket 28160 (451311063473,451311096771) :=
  gPrimeLogBracket_step (n:=27904) (k:=256)
    (B:=(451310411530,451310444572)) (C:=(451311063473,451311096771))
    gPrimeLogBracket_27904 gPrimeLogRunCertificate_109

end TwinJacobsthal
