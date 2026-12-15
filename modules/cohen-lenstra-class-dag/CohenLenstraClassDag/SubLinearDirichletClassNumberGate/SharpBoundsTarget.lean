import CohenLenstraClassDag.Specs
import Mathlib.Tactic.NormNum.Basic

namespace CohenLenstraClassDag.SubLinearDirichletClassNumberGate

open Specs

theorem sublinear_class_num_gate_ok : SubLinearDirichletClassNumberGateSpec := by
  intro _ _ _ hbound p ε hp hε
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨C, hC, h⟩ := hbound p δ hp hδ (min_le_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  refine ⟨C, hCpos, ?_⟩
  intro d m hd hd' hd4 I hI hdistinct
  refine (h d m hd hd' hd4 I hI hdistinct).trans ?_
  apply mul_le_mul_of_nonneg_left _ hCpos.le
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ d by omega)) (min_le_left _ _)

#print axioms sublinear_class_num_gate_ok

end CohenLenstraClassDag.SubLinearDirichletClassNumberGate
