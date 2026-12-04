import TwinJacobsthal.GPrimeLogCertificate079

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_080 :
    gPrimeLogRoundedRun 20480 256 (451284502552,451284528170)=(451285531767,451285557641) := by
  decide +kernel

theorem gPrimeLogBracket_20736 :
    GPrimeLogBracket 20736 (451285531767,451285557641) :=
  gPrimeLogBracket_step (n:=20480) (k:=256)
    (B:=(451284502552,451284528170)) (C:=(451285531767,451285557641))
    gPrimeLogBracket_20480 gPrimeLogRunCertificate_080

end TwinJacobsthal
