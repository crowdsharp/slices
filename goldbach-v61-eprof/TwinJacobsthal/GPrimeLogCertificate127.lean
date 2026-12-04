import TwinJacobsthal.GPrimeLogCertificate126

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_127 :
    gPrimeLogRoundedRun 32512 256 (451320502134,451320539784)=(451320951267,451320989173) := by
  decide +kernel

theorem gPrimeLogBracket_32768 :
    GPrimeLogBracket 32768 (451320951267,451320989173) :=
  gPrimeLogBracket_step (n:=32512) (k:=256)
    (B:=(451320502134,451320539784)) (C:=(451320951267,451320989173))
    gPrimeLogBracket_32512 gPrimeLogRunCertificate_127

end TwinJacobsthal
