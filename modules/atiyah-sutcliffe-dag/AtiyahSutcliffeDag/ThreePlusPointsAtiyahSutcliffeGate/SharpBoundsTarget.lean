import AtiyahSutcliffeDag.Specs

namespace AtiyahSutcliffeDag.ThreePlusPointsAtiyahSutcliffeGate

theorem n3_plus_atiyah_sutcliffe_gate_ok : Specs.ThreePlusPointsAtiyahSutcliffeGateSpec := by
  intro two higher n x hn hx
  by_cases h : n = 2
  · subst n
    exact two x hx
  · exact higher n x (by omega) hx

#print axioms n3_plus_atiyah_sutcliffe_gate_ok
end AtiyahSutcliffeDag.ThreePlusPointsAtiyahSutcliffeGate
