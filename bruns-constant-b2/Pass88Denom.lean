import Pass88Uniform
import Pass73Bounds
import TwinBrunSieve.RationalLogCertificates
import Pass76Counts

namespace TwinBrunSieve.Certificate88
open Certificate76 Certificate74 Certificate70

theorem error_from_prefix (cells : ∀ u : ℝ, 1≤u → u≤3002000 → |actualSieveError u| ≤ 944463/10^6)
    {u : ℝ} (hu : 1≤u) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases h : u≤3002000
  · exact cells u hu h
  · exact (error_after_table (le_of_not_ge h)).le.trans (by norm_num)

end TwinBrunSieve.Certificate88
