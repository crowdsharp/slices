import AndricaFiroozbakhtDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace AndricaFiroozbakhtDag.FiroozbakhtExactNatPowerAdapter


theorem firoozbakht_nat_power_ok : AndricaFiroozbakhtDag.Specs.FiroozbakhtExactNatPowerAdapterSpec := by
  intro n p q hn hp hpq
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  let z := (n : ℝ) * ((n+1 : ℕ) : ℝ)
  have hz : 0 < z := mul_pos hn' hs
  have eq₁ : (1 : ℝ)/((n+1 : ℕ) : ℝ)*z = (n : ℝ) := by
    dsimp [z]
    field_simp
  have eq₂ : (1 : ℝ)/(n : ℝ)*z = ((n+1 : ℕ) : ℝ) := by
    dsimp [z]
    field_simp
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg q) _) (Real.rpow_nonneg (Nat.cast_nonneg p) _) hz]
  rw [← Real.rpow_mul (Nat.cast_nonneg q), ← Real.rpow_mul (Nat.cast_nonneg p),eq₁,eq₂,
    Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast (Iff.rfl : q^n < p^(n+1) ↔ q^n < p^(n+1))

end AndricaFiroozbakhtDag.FiroozbakhtExactNatPowerAdapter
