import TwinJacobsthal.GPrimeLogCertificate118

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_119 :
    gPrimeLogRoundedRun 30464 256 (451316301123,451316336725)=(451316874973,451316910831) := by
  decide +kernel

theorem gPrimeLogBracket_30720 :
    GPrimeLogBracket 30720 (451316874973,451316910831) :=
  gPrimeLogBracket_step (n:=30464) (k:=256)
    (B:=(451316301123,451316336725)) (C:=(451316874973,451316910831))
    gPrimeLogBracket_30464 gPrimeLogRunCertificate_119

end TwinJacobsthal
