import OdlyzkoDiscriminantsDag.Specs

open scoped Classical

namespace OdlyzkoDiscriminantsDag.MinkowskiUnitRootDiscrFloorWitness


theorem minkowski_unit_root_discr_ok : OdlyzkoDiscriminantsDag.Specs.MinkowskiUnitRootDiscrFloorWitnessSpec := by
  intro K _ _
  have hf : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hi : (1 : ℤ) ≤ |NumberField.discr K| := by
    have h := abs_pos.mpr (NumberField.discr_ne_zero K)
    omega
  refine ⟨hf, Real.one_le_rpow (by exact_mod_cast hi) ?_⟩
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

end OdlyzkoDiscriminantsDag.MinkowskiUnitRootDiscrFloorWitness
