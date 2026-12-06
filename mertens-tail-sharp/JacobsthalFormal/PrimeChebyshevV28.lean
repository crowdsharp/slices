import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Primorial
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Chebyshev's theta function at a natural endpoint. -/
def primeThetaNat (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)

theorem primeThetaNat_eq_log_primorial (n : ℕ) :
    primeThetaNat n=Real.log (_root_.primorial n:ℝ) := by
  unfold primeThetaNat _root_.primorial
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- An unconditional linear Chebyshev estimate, derived from the proved
_root_.primorial inequality and valid at every natural endpoint. -/
theorem primeThetaNat_le (n : ℕ) : primeThetaNat n ≤ (n:ℝ)*Real.log 4 := by
  rw [primeThetaNat_eq_log_primorial]
  have hp : (0:ℝ) < _root_.primorial n := by exact_mod_cast _root_.primorial_pos n
  have hb : (_root_.primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast _root_.primorial_le_four_pow n
  exact (Real.log_le_log hp hb).trans_eq (Real.log_pow 4 n)
end
end JacobsthalFormal
