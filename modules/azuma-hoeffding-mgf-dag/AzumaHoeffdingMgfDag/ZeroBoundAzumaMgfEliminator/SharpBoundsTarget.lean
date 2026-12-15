import AzumaHoeffdingMgfDag.Specs

namespace AzumaHoeffdingMgfDag.ZeroBoundAzumaMgfEliminator

theorem zero_bound_azuma_ok : Specs.ZeroBoundAzumaMgfEliminatorSpec := by
  intro m p x s hx hp
  have hzero (i : Fin m) : x i = 0 := abs_eq_zero.mp (le_antisymm (hx i).2 (abs_nonneg _))
  simp only [hzero, mul_zero, Real.exp_zero, mul_one, hp]
  exact le_rfl

end AzumaHoeffdingMgfDag.ZeroBoundAzumaMgfEliminator

#print axioms AzumaHoeffdingMgfDag.ZeroBoundAzumaMgfEliminator.zero_bound_azuma_ok
