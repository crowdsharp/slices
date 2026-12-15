import CatalanDicksonAliquotDag.Specs

open scoped Classical

namespace CatalanDicksonAliquotDag.PrimeAndPerfectFixedPointAliquotEliminator


theorem prime_perfect_aliquot_ok : CatalanDicksonAliquotDag.Specs.PrimeAndPerfectFixedPointAliquotEliminatorSpec := by
  have h0 : Specs.aliquotStep 0 = 0 := by simp [Specs.aliquotStep]
  have h1 : Specs.aliquotStep 1 = 0 := by simp [Specs.aliquotStep]
  refine ⟨⟨h0, h1⟩, ?_, ?_⟩
  · intro p hp k
    have h : Specs.aliquotStep p = 1 := by simp [Specs.aliquotStep, hp.properDivisors]
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [Function.iterate_succ_apply, h]
      cases k with
      | zero => exact hp.one_lt.le
      | succ k => rw [Function.iterate_succ_apply, h1, Function.iterate_fixed h0]; exact Nat.zero_le _
  · intro n₀ h k
    rw [Function.iterate_fixed h]

end CatalanDicksonAliquotDag.PrimeAndPerfectFixedPointAliquotEliminator
