import TwinJacobsthal.GSecondLogCertificate05

namespace TwinJacobsthal
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gSecondLogRunCertificate_06 :
    roundedRationalSumRun gSecondLogRationalLower gSecondLogRationalUpper
      1536 256 (4194427294407,4194427418380)=(4200197101540,4200197225776) := by decide +kernel

theorem gSecondLogBracket_1792 :
    RationalSumBracket gPrimeSecondLogTerm 1792 (4200197101540,4200197225776) :=
  rationalSumBracket_step gPrimeSecondLogTerm gSecondLogRationalLower gSecondLogRationalUpper
    gSecondLogTerm_rational_bounds (n:=1536) (k:=256)
    (B:=(4194427294407,4194427418380)) (C:=(4200197101540,4200197225776))
    gSecondLogBracket_1536 gSecondLogRunCertificate_06

end TwinJacobsthal
