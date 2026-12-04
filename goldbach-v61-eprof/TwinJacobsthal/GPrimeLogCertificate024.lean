import TwinJacobsthal.GPrimeLogCertificate023

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_024 :
    gPrimeLogRoundedRun 6144 256 (451058190543,451058201824)=(451072815037,451072826574) := by
  decide +kernel

theorem gPrimeLogBracket_6400 :
    GPrimeLogBracket 6400 (451072815037,451072826574) :=
  gPrimeLogBracket_step (n:=6144) (k:=256)
    (B:=(451058190543,451058201824)) (C:=(451072815037,451072826574))
    gPrimeLogBracket_6144 gPrimeLogRunCertificate_024

end TwinJacobsthal
