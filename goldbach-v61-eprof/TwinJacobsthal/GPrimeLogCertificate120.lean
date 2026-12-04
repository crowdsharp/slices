import TwinJacobsthal.GPrimeLogCertificate119

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_120 :
    gPrimeLogRoundedRun 30720 256 (451316874973,451316910831)=(451317396249,451317432363) := by
  decide +kernel

theorem gPrimeLogBracket_30976 :
    GPrimeLogBracket 30976 (451317396249,451317432363) :=
  gPrimeLogBracket_step (n:=30720) (k:=256)
    (B:=(451316874973,451316910831)) (C:=(451317396249,451317432363))
    gPrimeLogBracket_30720 gPrimeLogRunCertificate_120

end TwinJacobsthal
