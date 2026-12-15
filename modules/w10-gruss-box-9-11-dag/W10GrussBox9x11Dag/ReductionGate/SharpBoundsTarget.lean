import W10GrussBox9x11Dag.Specs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W10GrussBox9x11Dag.ReductionGate


theorem reduction_gate_ok : W10GrussBox9x11Dag.Specs.ReductionGateSpec := by
  intro variance center bound n w u v hb hm
  rw [center n w u v hm]
  apply bound n w _ _ (fun i => (hb i).1)
  · simpa only [show (9 : ℝ) ^ 2 = 81 by norm_num] using
      variance n w u 9 (by norm_num) (fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.1⟩) hm
  · simpa only [show (11 : ℝ) ^ 2 = 121 by norm_num] using
      variance n w v 11 (by norm_num) (fun i => ⟨(hb i).1, (hb i).2.2.2.1, (hb i).2.2.2.2⟩) hm

end W10GrussBox9x11Dag.ReductionGate
