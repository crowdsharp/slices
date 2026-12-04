import TwinJacobsthal.GSecondLogCertificate06

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_07 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      1792 256 (4200197101540,4200197225776)=(4204028090344,4204028214837) := by decide +kernel

theorem gSecondLogBracket_2048 :
    RationalSumBracket gPrimeSecondLogTerm 2048 (4204028090344,4204028214837) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=1792) (k:=256)
    (B:=(4200197101540,4200197225776)) (C:=(4204028090344,4204028214837))
    gSecondLogBracket_1792 gSecondLogRunCertificate_07

end TwinJacobsthal
