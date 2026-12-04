import TwinJacobsthal.GPrimeLogCertificate053

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_054 :
    gPrimeLogRoundedRun 13824 256 (451237779854,451237798816)=(451240333370,451240352588) := by
  decide +kernel

theorem gPrimeLogBracket_14080 :
    GPrimeLogBracket 14080 (451240333370,451240352588) :=
  gPrimeLogBracket_step (n:=13824) (k:=256)
    (B:=(451237779854,451237798816)) (C:=(451240333370,451240352588))
    gPrimeLogBracket_13824 gPrimeLogRunCertificate_054

end TwinJacobsthal
