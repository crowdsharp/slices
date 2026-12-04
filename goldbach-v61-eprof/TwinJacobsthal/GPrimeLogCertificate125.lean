import TwinJacobsthal.GPrimeLogCertificate124

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_125 :
    gPrimeLogRoundedRun 32000 256 (451319364807,451319401945)=(451319907942,451319945336) := by
  decide +kernel

theorem gPrimeLogBracket_32256 :
    GPrimeLogBracket 32256 (451319907942,451319945336) :=
  gPrimeLogBracket_step (n:=32000) (k:=256)
    (B:=(451319364807,451319401945)) (C:=(451319907942,451319945336))
    gPrimeLogBracket_32000 gPrimeLogRunCertificate_125

end TwinJacobsthal
