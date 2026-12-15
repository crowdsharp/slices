import W10GrussBox8x10Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10GrussBox8x10Dag.ReductionGate


theorem reduction_gate_ok : W10GrussBox8x10Dag.Specs.ReductionGateSpec := by
  intro variance center bound n w u v hb hm
  rw [center n w u v hm]
  apply bound n w _ _ (fun i => (hb i).1)
  · simpa only [show (8 : ℝ) ^ 2 = 64 by norm_num] using
      variance n w u 8 (by norm_num) (fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.1⟩) hm
  · simpa only [show (10 : ℝ) ^ 2 = 100 by norm_num] using
      variance n w v 10 (by norm_num) (fun i => ⟨(hb i).1, (hb i).2.2.2.1, (hb i).2.2.2.2⟩) hm

end W10GrussBox8x10Dag.ReductionGate
