import TwinJacobsthal.GPrimeLogCertificate111

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_112 :
    gPrimeLogRoundedRun 28672 256 (451312431802,451312465612)=(451313050610,451313084676) := by
  decide +kernel

theorem gPrimeLogBracket_28928 :
    GPrimeLogBracket 28928 (451313050610,451313084676) :=
  gPrimeLogBracket_step (n:=28672) (k:=256)
    (B:=(451312431802,451312465612)) (C:=(451313050610,451313084676))
    gPrimeLogBracket_28672 gPrimeLogRunCertificate_112

end TwinJacobsthal
