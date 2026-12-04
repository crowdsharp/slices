import TwinJacobsthal.GPrimeLogCertificate114

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_115 :
    gPrimeLogRoundedRun 29440 256 (451314256318,451314290896)=(451314774237,451314809071) := by
  decide +kernel

theorem gPrimeLogBracket_29696 :
    GPrimeLogBracket 29696 (451314774237,451314809071) :=
  gPrimeLogBracket_step (n:=29440) (k:=256)
    (B:=(451314256318,451314290896)) (C:=(451314774237,451314809071))
    gPrimeLogBracket_29440 gPrimeLogRunCertificate_115

end TwinJacobsthal
