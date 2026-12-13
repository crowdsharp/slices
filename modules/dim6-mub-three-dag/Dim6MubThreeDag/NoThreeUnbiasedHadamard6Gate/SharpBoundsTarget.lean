import Dim6MubThreeDag.Specs

namespace Dim6MubThreeDag.NoThreeUnbiasedHadamard6Gate

open Specs

theorem no_three_hadamard6_mub_gate_ok : NoThreeUnbiasedHadamard6GateSpec := by
  intro _ hreduce _ hnone hex
  exact hnone (hreduce hex)

#print axioms no_three_hadamard6_mub_gate_ok

end Dim6MubThreeDag.NoThreeUnbiasedHadamard6Gate
