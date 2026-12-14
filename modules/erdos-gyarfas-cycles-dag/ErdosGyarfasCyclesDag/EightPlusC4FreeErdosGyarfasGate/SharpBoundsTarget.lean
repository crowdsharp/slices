import ErdosGyarfasCyclesDag.Specs

open scoped Classical

namespace ErdosGyarfasCyclesDag.EightPlusC4FreeErdosGyarfasGate


theorem eight_plus_c4_free_eg_gate_ok : ErdosGyarfasCyclesDag.Specs.EightPlusC4FreeErdosGyarfasGateSpec := by

  intro minOrder cherry small frontier n adj hn hloop hsym hdeg
  by_cases order : n ≤ 7
  · exact small minOrder cherry n adj hn order hloop hsym hdeg
  by_cases dense : n * (n - 1) < ∑ u : Fin n,
      let d := (Finset.univ.filter (fun v => adj u v = true)).card
      d * (d - 1)
  · exact cherry n adj hloop hsym dense
  exact frontier n adj (by omega) hloop hsym hdeg (Nat.le_of_not_gt dense)


end ErdosGyarfasCyclesDag.EightPlusC4FreeErdosGyarfasGate
