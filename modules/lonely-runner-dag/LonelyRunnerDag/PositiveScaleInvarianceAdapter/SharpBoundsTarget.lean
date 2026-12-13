import LonelyRunnerDag.Specs

open scoped Classical

namespace LonelyRunnerDag.PositiveScaleInvarianceAdapter


theorem positive_scale_runner_ok : LonelyRunnerDag.Specs.PositiveScaleInvarianceAdapterSpec := by
  intro k c v hc ⟨t, ht, h⟩
  have hc' : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  refine ⟨t/(c:ℝ), div_pos ht hc', ?_⟩
  intro j m
  simp only [Nat.cast_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ hc'.ne']
  exact h j m

end LonelyRunnerDag.PositiveScaleInvarianceAdapter
