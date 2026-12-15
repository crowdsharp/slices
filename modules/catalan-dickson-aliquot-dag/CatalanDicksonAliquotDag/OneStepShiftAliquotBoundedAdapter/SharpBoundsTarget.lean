import CatalanDicksonAliquotDag.Specs

open scoped Classical

namespace CatalanDicksonAliquotDag.OneStepShiftAliquotBoundedAdapter


theorem one_step_shift_aliquot_ok : CatalanDicksonAliquotDag.Specs.OneStepShiftAliquotBoundedAdapterSpec := by
  intro n₀ M₁ h k
  cases k with
  | zero => simpa using (le_max_left n₀ M₁)
  | succ k =>
    rw [Function.iterate_succ_apply]
    exact (h k).trans (le_max_right n₀ M₁)

end CatalanDicksonAliquotDag.OneStepShiftAliquotBoundedAdapter
