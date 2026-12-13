import LoomisWhitneyDag.Specs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

open scoped Classical

namespace LoomisWhitneyDag.DiscreteGeneralizedHolderSliceWitness


theorem discrete_gen_holder_ok : LoomisWhitneyDag.Specs.DiscreteGeneralizedHolderSliceWitnessSpec := by
  classical
  intro m K w hm hw
  let A (r : Fin m) := ∑ c : Fin K, w c r ^ m
  have hA (r : Fin m) : 0 ≤ A r := Finset.sum_nonneg fun c _ => pow_nonneg (hw c r) _
  by_cases hz : ∃ r, A r = 0
  · obtain ⟨r, hr⟩ := hz
    have hzero (c : Fin K) : w c r = 0 := by
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun c (_ : c ∈ (Finset.univ : Finset (Fin K))) =>
        pow_nonneg (hw c r) m)).1 hr c (Finset.mem_univ _)
      exact (pow_eq_zero_iff (by omega : m ≠ 0)).1 hs
    have hprod (c : Fin K) : ∏ j : Fin m, w c j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (hzero c)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) hr]
    simp [hprod, show m ≠ 0 by omega]
  · have hpos (r : Fin m) : 0 < A r := lt_of_le_of_ne (hA r) (Ne.symm fun h => hz ⟨r, h⟩)
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let t (r : Fin m) := A r ^ (1 / (m : ℝ))
    have ht (r) : 0 < t r := Real.rpow_pos_of_pos (hpos r) _
    have htpow (r) : (t r) ^ m = A r := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hA r), one_div_mul_cancel hm'.ne', Real.rpow_one]
    let u (c : Fin K) (r : Fin m) := w c r / t r
    have hu (c r) : 0 ≤ u c r := div_nonneg (hw c r) (ht r).le
    have hu1 (r) : (∑ c, u c r ^ m) = 1 := by
      simp only [u, div_pow, htpow, ← Finset.sum_div]
      exact div_self (hpos r).ne'
    have weights : (∑ _r : Fin m, (1 : ℝ) / (m : ℝ)) = 1 := by
      simp [hm'.ne', nsmul_eq_mul]
    have hrow (c) : (∏ r, u c r) ≤ ∑ r, (1 / (m : ℝ)) * u c r ^ m := by
      have hag := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m))
        (fun _ => 1 / (m : ℝ)) (fun r => u c r ^ m) (fun _ _ => by positivity)
        weights (fun r _ => pow_nonneg (hu c r) _)
      have he (r) : (u c r ^ m) ^ (1 / (m : ℝ)) = u c r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu c r), mul_one_div_cancel hm'.ne', Real.rpow_one]
      simpa only [he] using hag
    have hnormalized : (∑ c, ∏ r, u c r) ≤ 1 := by
      calc
        _ ≤ ∑ c, ∑ r, (1 / (m : ℝ)) * u c r ^ m :=
          Finset.sum_le_sum fun c _ => hrow c
        _ = 1 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hu1, mul_one, weights]
    have hT : 0 < ∏ r, t r := Finset.prod_pos (fun r _ => ht r)
    have hsum : ∑ c, ∏ r, w c r ≤ ∏ r, t r := by
      simp only [u, Finset.prod_div_distrib, ← Finset.sum_div] at hnormalized
      simpa only [one_mul] using (div_le_iff₀ hT).1 hnormalized
    calc
      _ ≤ (∏ r, t r) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun r _ => hw c r) hsum _
      _ = _ := by simp only [← Finset.prod_pow, htpow, A]

end LoomisWhitneyDag.DiscreteGeneralizedHolderSliceWitness
