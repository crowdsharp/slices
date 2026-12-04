import TwinJacobsthal.GPrimeLogCertificate125

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_126 :
    gPrimeLogRoundedRun 32256 256 (451319907942,451319945336)=(451320502134,451320539784) := by
  decide +kernel

theorem gPrimeLogBracket_32512 :
    GPrimeLogBracket 32512 (451320502134,451320539784) :=
  gPrimeLogBracket_step (n:=32256) (k:=256)
    (B:=(451319907942,451319945336)) (C:=(451320502134,451320539784))
    gPrimeLogBracket_32256 gPrimeLogRunCertificate_126

end TwinJacobsthal
