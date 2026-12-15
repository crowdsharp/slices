import DittertPermanentDag.Specs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace DittertPermanentDag.MarginalAmGmBoundAdapter
open DittertPermanentDag.Specs
theorem marginal_am_gm_ok : MarginalAmGmBoundAdapterSpec := by
  intro n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (div_le_one (pow_pos hpos n)).2
    exact_mod_cast Nat.factorial_le_pow n
  · intro r hr hsum
    have hw : (∑ _ : Fin n, 1 / (n : ℝ)) = 1 := by
      simp [nsmul_eq_mul, one_div, ne_of_gt hpos]
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n => 1 / (n : ℝ)) r (fun _ _ => div_nonneg zero_le_one hpos.le)
      hw (fun i _ => hr i)
    rw [← Finset.mul_sum, hsum, one_div, inv_mul_cancel₀ (ne_of_gt hpos)] at h
    have hp := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hr i) _)) h n
    rw [one_pow, ← Finset.prod_pow] at hp
    have heq (i : Fin n) : ((r i) ^ (n : ℝ)⁻¹) ^ n = r i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hr i), inv_mul_cancel₀ (ne_of_gt hpos),
        Real.rpow_one]
    simpa only [heq] using hp
#print axioms marginal_am_gm_ok
end DittertPermanentDag.MarginalAmGmBoundAdapter
