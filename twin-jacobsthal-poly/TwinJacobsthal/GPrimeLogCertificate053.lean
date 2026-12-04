import TwinJacobsthal.GPrimeLogCertificate052

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_053 :
    gPrimeLogRoundedRun 13568 256 (451234936146,451234954852)=(451237779854,451237798816) := by
  decide +kernel

theorem gPrimeLogBracket_13824 :
    GPrimeLogBracket 13824 (451237779854,451237798816) :=
  gPrimeLogBracket_step (n:=13568) (k:=256)
    (B:=(451234936146,451234954852)) (C:=(451237779854,451237798816))
    gPrimeLogBracket_13568 gPrimeLogRunCertificate_053

end TwinJacobsthal
