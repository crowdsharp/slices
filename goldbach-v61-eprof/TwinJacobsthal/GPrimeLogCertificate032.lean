import TwinJacobsthal.GPrimeLogCertificate031

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_032 :
    gPrimeLogRoundedRun 8192 256 (451138366448,451138379777)=(451145927759,451145941344) := by
  decide +kernel

theorem gPrimeLogBracket_8448 :
    GPrimeLogBracket 8448 (451145927759,451145941344) :=
  gPrimeLogBracket_step (n:=8192) (k:=256)
    (B:=(451138366448,451138379777)) (C:=(451145927759,451145941344))
    gPrimeLogBracket_8192 gPrimeLogRunCertificate_032

end TwinJacobsthal
