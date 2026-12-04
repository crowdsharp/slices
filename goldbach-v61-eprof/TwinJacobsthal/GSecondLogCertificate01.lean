import TwinJacobsthal.GSecondLogCertificate00

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_01 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      256 256 (4036264410735,4036264524428)=(4127339332830,4127339452861) := by decide +kernel

theorem gSecondLogBracket_512 :
    RationalSumBracket gPrimeSecondLogTerm 512 (4127339332830,4127339452861) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=256) (k:=256)
    (B:=(4036264410735,4036264524428)) (C:=(4127339332830,4127339452861))
    gSecondLogBracket_256 gSecondLogRunCertificate_01

end TwinJacobsthal
