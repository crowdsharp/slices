import W10BonamiL4Rho9x10Dag.Specs

open scoped Classical

namespace W10BonamiL4Rho9x10Dag.ReductionGate


theorem reduction_gate_ok : W10BonamiL4Rho9x10Dag.Specs.ReductionGateSpec := by
  intro hcollapse hdeficit hsub a b
  have ha : (a ^ 2) ^ 2 = a ^ 4 := (pow_mul a 2 2).symm
  have hb : (b ^ 2) ^ 2 = b ^ 4 := (pow_mul b 2 2).symm
  have hd := hdeficit (a ^ 2) (b ^ 2)
  rw [ha, hb] at hd
  exact (hcollapse a b).le.trans (hsub a b hd)

end W10BonamiL4Rho9x10Dag.ReductionGate
