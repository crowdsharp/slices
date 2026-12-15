import W10GrussBox2x4Dag.Specs
import Mathlib.Tactic.NormNum

namespace W10GrussBox2x4Dag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro variance centered covariance n w u v h hmass
  rw [centered n w u v hmass]
  apply covariance n w _ _ (fun i => (h i).1)
  · simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      variance n w u 2 (by norm_num) (fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩) hmass
  · simpa only [show (4 : ℝ)^2 = 16 by norm_num] using
      variance n w v 4 (by norm_num) (fun i => ⟨(h i).1, (h i).2.2.2.1, (h i).2.2.2.2⟩) hmass

#print axioms reduction_gate_ok
end W10GrussBox2x4Dag.ReductionGate
