import TwinJacobsthal.GSecondLogCertificate14

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_15 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      3840 256 (4218327489293,4218327616202)=(4219445742153,4219445869319) := by decide +kernel

theorem gSecondLogBracket_4096 :
    RationalSumBracket gPrimeSecondLogTerm 4096 (4219445742153,4219445869319) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=3840) (k:=256)
    (B:=(4218327489293,4218327616202)) (C:=(4219445742153,4219445869319))
    gSecondLogBracket_3840 gSecondLogRunCertificate_15

end TwinJacobsthal
