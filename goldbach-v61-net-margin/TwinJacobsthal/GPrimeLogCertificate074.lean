import TwinJacobsthal.GPrimeLogCertificate073

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_074 :
    gPrimeLogRoundedRun 18944 256 (451276458875,451276482957)=(451277651795,451277676133) := by
  decide +kernel

theorem gPrimeLogBracket_19200 :
    GPrimeLogBracket 19200 (451277651795,451277676133) :=
  gPrimeLogBracket_step (n:=18944) (k:=256)
    (B:=(451276458875,451276482957)) (C:=(451277651795,451277676133))
    gPrimeLogBracket_18944 gPrimeLogRunCertificate_074

end TwinJacobsthal
