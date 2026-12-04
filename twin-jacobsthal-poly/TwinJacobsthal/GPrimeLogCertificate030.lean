import TwinJacobsthal.GPrimeLogCertificate029

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_030 :
    gPrimeLogRoundedRun 7680 256 (451122647579,451122660396)=(451131184076,451131197149) := by
  decide +kernel

theorem gPrimeLogBracket_7936 :
    GPrimeLogBracket 7936 (451131184076,451131197149) :=
  gPrimeLogBracket_step (n:=7680) (k:=256)
    (B:=(451122647579,451122660396)) (C:=(451131184076,451131197149))
    gPrimeLogBracket_7680 gPrimeLogRunCertificate_030

end TwinJacobsthal
