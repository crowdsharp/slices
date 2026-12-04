import TwinJacobsthal.GSecondLogFiniteChecker

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_00 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      0 256 (0,0)=(4036264410735,4036264524428) := by decide +kernel

theorem gSecondLogBracket_256 :
    RationalSumBracket gPrimeSecondLogTerm 256 (4036264410735,4036264524428) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=0) (k:=256)
    (B:=(0,0)) (C:=(4036264410735,4036264524428))
    (rationalSumBracket_zero gPrimeSecondLogTerm) gSecondLogRunCertificate_00

end TwinJacobsthal
