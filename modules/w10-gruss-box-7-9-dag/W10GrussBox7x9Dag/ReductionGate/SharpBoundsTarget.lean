import W10GrussBox7x9Dag.Specs
import Mathlib.Tactic.NormNum

namespace W10GrussBox7x9Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro variance centered covariance n w u v h hmass
  rw [centered n w u v hmass]
  apply covariance n w _ _ (fun i => (h i).1)
  · simpa only [show (7 : ℝ)^2 = 49 by norm_num] using
      variance n w u 7 (by norm_num) (fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩) hmass
  · simpa only [show (9 : ℝ)^2 = 81 by norm_num] using
      variance n w v 9 (by norm_num) (fun i => ⟨(h i).1, (h i).2.2.2.1, (h i).2.2.2.2⟩) hmass

#print axioms reduction_gate_ok
end W10GrussBox7x9Dag.ReductionGate
