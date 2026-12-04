import TwinJacobsthal.GPrimeLogCertificate078

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_079 :
    gPrimeLogRoundedRun 20224 256 (451283257209,451283282571)=(451284502552,451284528170) := by
  decide +kernel

theorem gPrimeLogBracket_20480 :
    GPrimeLogBracket 20480 (451284502552,451284528170) :=
  gPrimeLogBracket_step (n:=20224) (k:=256)
    (B:=(451283257209,451283282571)) (C:=(451284502552,451284528170))
    gPrimeLogBracket_20224 gPrimeLogRunCertificate_079

end TwinJacobsthal
