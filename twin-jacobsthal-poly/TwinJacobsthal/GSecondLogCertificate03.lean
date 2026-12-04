import TwinJacobsthal.GSecondLogCertificate02

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_03 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      768 256 (4159015313372,4159015435272)=(4176271662796,4176271784975) := by decide +kernel

theorem gSecondLogBracket_1024 :
    RationalSumBracket gPrimeSecondLogTerm 1024 (4176271662796,4176271784975) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=768) (k:=256)
    (B:=(4159015313372,4159015435272)) (C:=(4176271662796,4176271784975))
    gSecondLogBracket_768 gSecondLogRunCertificate_03

end TwinJacobsthal
