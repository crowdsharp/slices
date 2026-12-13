import AndricaFiroozbakhtDag.Specs
import Mathlib.Tactic.Linarith

namespace AndricaFiroozbakhtDag.AndricaQuadraticGapEquivalenceAdapter

open Specs

theorem andrica_quadratic_gap_ok : AndricaQuadraticGapEquivalenceAdapterSpec := by
  intro p q _ hpq
  rw [Nat.cast_sub hpq.le, sub_lt_iff_lt_add, add_comm 1 (Real.sqrt (p : ℝ)),
    ← sq_lt_sq₀ (Real.sqrt_nonneg _)
    (add_nonneg (Real.sqrt_nonneg _) zero_le_one), Real.sq_sqrt (Nat.cast_nonneg q)]
  have hp := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  constructor <;> intro h <;> nlinarith only [h, hp]

#print axioms andrica_quadratic_gap_ok

end AndricaFiroozbakhtDag.AndricaQuadraticGapEquivalenceAdapter
