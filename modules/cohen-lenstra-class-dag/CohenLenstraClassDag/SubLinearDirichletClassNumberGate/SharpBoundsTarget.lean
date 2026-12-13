import CohenLenstraClassDag.Specs
import Mathlib.Tactic.NormNum.Basic

namespace CohenLenstraClassDag.SubLinearDirichletClassNumberGate

open Specs

theorem sublinear_class_num_gate_ok : SubLinearDirichletClassNumberGateSpec := by
  intro _ _ _ hbound p ε _ hε
  let δ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδhalf : δ < (1 / 2 : ℝ) := (min_le_right ε _).trans_lt (by norm_num)
  obtain ⟨C, hC, hc⟩ := hbound δ hδ hδhalf
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hC
  refine ⟨C, hCpos, ?_⟩
  intro d hd hsf hm
  refine (hc d hd hsf hm).trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ d by omega)) (add_le_add le_rfl (min_le_left ε (1 / 4)))

#print axioms sublinear_class_num_gate_ok

end CohenLenstraClassDag.SubLinearDirichletClassNumberGate
