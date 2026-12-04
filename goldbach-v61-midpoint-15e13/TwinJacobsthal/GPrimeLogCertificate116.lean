import TwinJacobsthal.GPrimeLogCertificate115

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_116 :
    gPrimeLogRoundedRun 29696 256 (451314774237,451314809071)=(451315260518,451315295608) := by
  decide +kernel

theorem gPrimeLogBracket_29952 :
    GPrimeLogBracket 29952 (451315260518,451315295608) :=
  gPrimeLogBracket_step (n:=29696) (k:=256)
    (B:=(451314774237,451314809071)) (C:=(451315260518,451315295608))
    gPrimeLogBracket_29696 gPrimeLogRunCertificate_116

end TwinJacobsthal
