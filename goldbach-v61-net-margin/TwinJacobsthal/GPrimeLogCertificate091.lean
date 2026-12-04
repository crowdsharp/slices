import TwinJacobsthal.GPrimeLogCertificate090

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_091 :
    gPrimeLogRoundedRun 23296 256 (451296424159,451296452593)=(451297194656,451297223346) := by
  decide +kernel

theorem gPrimeLogBracket_23552 :
    GPrimeLogBracket 23552 (451297194656,451297223346) :=
  gPrimeLogBracket_step (n:=23296) (k:=256)
    (B:=(451296424159,451296452593)) (C:=(451297194656,451297223346))
    gPrimeLogBracket_23296 gPrimeLogRunCertificate_091

end TwinJacobsthal
