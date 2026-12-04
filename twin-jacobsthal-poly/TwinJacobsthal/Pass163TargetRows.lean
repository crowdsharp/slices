import TwinJacobsthal.Pass163Packed
import TwinJacobsthal.Pass163Stage13

namespace TwinJacobsthal.Pass163

/-- The endpoint integers from the fourteenth lower sweep. Their analytic
interpretation requires the schedule's recursive certificate. -/
def finalCandidateRow (t : ℕ) : Row := suffixRow t 16128 5061 (unpackCell lower13 (t-2187))

theorem row2187_data : finalCandidateRow 2187 = ⟨999668609656,4762488174⟩ := by decide +kernel

theorem row2192_data : finalCandidateRow 2192 = ⟨988228313278,4751624834⟩ := by decide +kernel

end TwinJacobsthal.Pass163
