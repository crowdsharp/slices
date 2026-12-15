import WeylExpSumsDag.Specs

open scoped Classical

namespace WeylExpSumsDag.LargeEpsilonWeylMomentEliminator

theorem large_eps_weyl_moment_ok : WeylExpSumsDag.Specs.LargeEpsilonWeylMomentEliminatorSpec := by
  intro triangle k ε hk hε N hN
  refine (triangle k N hk hN).trans ?_
  rw [one_mul, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  calc
    _ ≤ ε := hε
    _ ≤ _ := le_add_of_nonneg_left (Nat.cast_nonneg _)

end WeylExpSumsDag.LargeEpsilonWeylMomentEliminator
