import TwinJacobsthal.GSecondLogCertificate10

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_11 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      2816 256 (4212395708896,4212395834773)=(4214166998174,4214167124309) := by decide +kernel

theorem gSecondLogBracket_3072 :
    RationalSumBracket gPrimeSecondLogTerm 3072 (4214166998174,4214167124309) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=2816) (k:=256)
    (B:=(4212395708896,4212395834773)) (C:=(4214166998174,4214167124309))
    gSecondLogBracket_2816 gSecondLogRunCertificate_11

end TwinJacobsthal
