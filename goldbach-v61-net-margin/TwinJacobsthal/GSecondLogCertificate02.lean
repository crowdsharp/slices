import TwinJacobsthal.GSecondLogCertificate01

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_02 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      512 256 (4127339332830,4127339452861)=(4159015313372,4159015435272) := by decide +kernel

theorem gSecondLogBracket_768 :
    RationalSumBracket gPrimeSecondLogTerm 768 (4159015313372,4159015435272) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=512) (k:=256)
    (B:=(4127339332830,4127339452861)) (C:=(4159015313372,4159015435272))
    gSecondLogBracket_512 gSecondLogRunCertificate_02

end TwinJacobsthal
