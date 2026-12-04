import TwinJacobsthal.GPrimeLogCertificate110

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel-reduced integer rounding certificate; no floating-point oracle. -/
theorem gPrimeLogRunCertificate_111 :
    gPrimeLogRoundedRun 28416 256 (451311626909,451311660463)=(451312431802,451312465612) := by
  decide +kernel

theorem gPrimeLogBracket_28672 :
    GPrimeLogBracket 28672 (451312431802,451312465612) :=
  gPrimeLogBracket_step (n:=28416) (k:=256)
    (B:=(451311626909,451311660463)) (C:=(451312431802,451312465612))
    gPrimeLogBracket_28416 gPrimeLogRunCertificate_111

end TwinJacobsthal
