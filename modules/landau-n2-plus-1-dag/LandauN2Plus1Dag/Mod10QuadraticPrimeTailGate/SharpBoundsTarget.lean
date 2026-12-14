import LandauN2Plus1Dag.Specs

open scoped Classical

namespace LandauN2Plus1Dag.Mod10QuadraticPrimeTailGate


theorem mod10_quadratic_tail_gate_ok : LandauN2Plus1Dag.Specs.Mod10QuadraticPrimeTailGateSpec := by

  intro _mod10 _divisors prefixBound tail N
  by_cases hN : N ≤ 100000
  · exact prefixBound N hN
  · obtain ⟨n, hn, _, hp⟩ := tail N (by omega)
    exact ⟨n,hn,hp⟩


end LandauN2Plus1Dag.Mod10QuadraticPrimeTailGate
