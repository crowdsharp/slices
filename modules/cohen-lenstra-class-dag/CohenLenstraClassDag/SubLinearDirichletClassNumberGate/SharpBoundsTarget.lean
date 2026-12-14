import CohenLenstraClassDag.Specs

namespace CohenLenstraClassDag.SubLinearDirichletClassNumberGate

theorem sublinear_class_num_gate_ok : Specs.SubLinearDirichletClassNumberGateSpec := by
  intro _ _ _ h p ε hp hε
  let δ := min ε (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨C, hC, hbound⟩ := h p δ hp hδ (min_le_right _ _)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro d m hd hd' hd'' I hI hdistinct
  refine (hbound d m hd hd' hd'' I hI hdistinct).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ d by omega)) (min_le_left _ _)

end CohenLenstraClassDag.SubLinearDirichletClassNumberGate
