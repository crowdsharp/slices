import TwinJacobsthal.GPrimeLogCertificate019

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_020 :
    gPrimeLogRoundedRun 5120 256 (450994874312,450994884569)=(451009190449,451009200962) := by
  decide +kernel

theorem gPrimeLogBracket_5376 :
    GPrimeLogBracket 5376 (451009190449,451009200962) :=
  gPrimeLogBracket_step (n:=5120) (k:=256)
    (B:=(450994874312,450994884569)) (C:=(451009190449,451009200962))
    gPrimeLogBracket_5120 gPrimeLogRunCertificate_020

end TwinJacobsthal
