import TwinJacobsthal.GPrimeLogCertificate018

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_019 :
    gPrimeLogRoundedRun 4864 256 (450971666072,450971676073)=(450994874312,450994884569) := by
  decide +kernel

theorem gPrimeLogBracket_5120 :
    GPrimeLogBracket 5120 (450994874312,450994884569) :=
  gPrimeLogBracket_step (n:=4864) (k:=256)
    (B:=(450971666072,450971676073)) (C:=(450994874312,450994884569))
    gPrimeLogBracket_4864 gPrimeLogRunCertificate_019

end TwinJacobsthal
