import TwinJacobsthal.GPrimeLogCertificate112

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_113 :
    gPrimeLogRoundedRun 28928 256 (451313050610,451313084676)=(451313610098,451313644420) := by
  decide +kernel

theorem gPrimeLogBracket_29184 :
    GPrimeLogBracket 29184 (451313610098,451313644420) :=
  gPrimeLogBracket_step (n:=28928) (k:=256)
    (B:=(451313050610,451313084676)) (C:=(451313610098,451313644420))
    gPrimeLogBracket_28928 gPrimeLogRunCertificate_113

end TwinJacobsthal
