import TwinJacobsthal.GPrimeLogCertificate026

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_027 :
    gPrimeLogRoundedRun 6912 256 (451094557549,451094569598)=(451104234799,451104247104) := by
  decide +kernel

theorem gPrimeLogBracket_7168 :
    GPrimeLogBracket 7168 (451104234799,451104247104) :=
  gPrimeLogBracket_step (n:=6912) (k:=256)
    (B:=(451094557549,451094569598)) (C:=(451104234799,451104247104))
    gPrimeLogBracket_6912 gPrimeLogRunCertificate_027

end TwinJacobsthal
