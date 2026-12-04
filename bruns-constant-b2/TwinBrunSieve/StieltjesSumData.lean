import TwinBrunSieve.StieltjesLogCertificates

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem stieltjes_lower_sum_64 :
    (∑ k ∈ Finset.Icc 1 64, stieltjesLogLower k/(k : ℚ)) = (21201408316837529680459920313287059863/2463056008547546390648670000000000000) := by
  decide +kernel

theorem stieltjes_upper_sum_64 :
    (∑ k ∈ Finset.Icc 1 64, stieltjesLogUpper k/(k : ℚ)) = (2924332182419847806815397984270809831/339731863247937433192920000000000000) := by
  decide +kernel

end TwinBrunSieve
