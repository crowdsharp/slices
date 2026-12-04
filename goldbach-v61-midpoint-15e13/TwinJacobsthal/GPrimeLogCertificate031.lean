import TwinJacobsthal.GPrimeLogCertificate030

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_031 :
    gPrimeLogRoundedRun 7936 256 (451131184076,451131197149)=(451138366448,451138379777) := by
  decide +kernel

theorem gPrimeLogBracket_8192 :
    GPrimeLogBracket 8192 (451138366448,451138379777) :=
  gPrimeLogBracket_step (n:=7936) (k:=256)
    (B:=(451131184076,451131197149)) (C:=(451138366448,451138379777))
    gPrimeLogBracket_7936 gPrimeLogRunCertificate_031

end TwinJacobsthal
