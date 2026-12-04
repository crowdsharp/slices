import TwinJacobsthal.QMassFiniteChecker

open scoped BigOperators
namespace TwinJacobsthal

/-- Candidate root bounds; correctness is checked by integer fourth powers. -/
def qMassRootHundredths : ℕ → ℕ
  | 5 => 334
  | 7 => 430
  | 11 => 604
  | 13 => 684
  | 17 => 837
  | 19 => 910
  | 23 => 1050
  | 29 => 1249
  | 31 => 1313
  | 37 => 1500
  | 41 => 1620
  | 43 => 1679
  | 47 => 1795
  | 53 => 1964
  | 59 => 2128
  | 61 => 2182
  | 67 => 2341
  | 71 => 2445
  | 73 => 2497
  | 79 => 2649
  | 83 => 2749
  | 89 => 2897
  | 97 => 3090
  | 101 => 3185
  | 103 => 3233
  | 107 => 3326
  | 109 => 3373
  | 113 => 3465
  | 127 => 3783
  | 131 => 3872
  | 137 => 4004
  | 139 => 4048
  | 149 => 4264
  | 151 => 4307
  | 157 => 4435
  | 163 => 4561
  | 167 => 4645
  | 173 => 4770
  | 179 => 4893
  | 181 => 4934
  | 191 => 5137
  | 193 => 5178
  | 197 => 5258
  | 199 => 5298
  | 211 => 5536
  | 223 => 5770
  | 227 => 5848
  | 229 => 5886
  | 233 => 5963
  | 239 => 6078
  | 241 => 6116
  | 251 => 6306
  | _ => 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem qMassRootHundredths_certificate :
    ∀ n ∈ Finset.range 256, qLeadingPrimeCheck n=true →
      0<qMassRootHundredths n ∧ (qMassRootHundredths n)^4≤n^3*100^4 := by
  decide +kernel

theorem qMassProduct_256_certificate :
    (∏ n ∈ Finset.range 256, qMassRationalTerm n (qMassRootHundredths n))≤(49/5:ℚ) := by
  decide +kernel

end TwinJacobsthal
