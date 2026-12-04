import TwinJacobsthal.GMassLocalFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def gMassPrimeFactorNat (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then gMassLocalFactor (n:ℝ) else 1

def gMassPartialProduct (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, gMassPrimeFactorNat n

theorem gMassPrimeFactorNat_pos (n : ℕ) : 0<gMassPrimeFactorNat n := by
  unfold gMassPrimeFactorNat
  split_ifs with h
  · exact gMassFactorAt_pos (by exact_mod_cast h.2)
      (Real.rpow_pos_of_pos (by exact_mod_cast h.1.pos) _)
  · norm_num

theorem gMassPrimeFactorNat_hasProd : HasProd gMassPrimeFactorNat gContourWeightedMass := by
  let f : ℕ → ℝ := fun n => if 5≤n then gMassLocalFactor (n:ℝ) else 1
  have hnorm : Summable (fun n => ‖kernelAbsWeight gContourCorrection (1/4) n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (kernelAbsWeight_nonneg _ _ _)] using
      gContourCorrection_weighted_summable
  have hp : HasProd (f ∘ Subtype.val : {n : ℕ // n.Prime} → ℝ) gContourWeightedMass := by
    have h := EulerProduct.eulerProduct_hasProd (kernelAbsWeight_one _ _ gContourCorrection_one)
      (fun h => kernelAbsWeight_mul _ _ gContourCorrection_multiplicative.map_mul_of_coprime h)
      hnorm (kernelAbsWeight_zero _ _ (by simp))
    convert h using 1
    funext p
    exact (gWeightedKernel_prime_power_sum p.property).symm
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  change HasProd ({n : ℕ | n.Prime}.mulIndicator f) gContourWeightedMass at h
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) hn f]
    simp [gMassPrimeFactorNat, hn, f]
  · rw [Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) hn f]
    simp [gMassPrimeFactorNat, hn]

theorem gMassPartialProduct_tendsto :
    Tendsto gMassPartialProduct atTop (𝓝 gContourWeightedMass) :=
  gMassPrimeFactorNat_hasProd.tendsto_prod_nat

theorem gMassPartialProduct_pos (N : ℕ) : 0<gMassPartialProduct N :=
  Finset.prod_pos (fun n _ => gMassPrimeFactorNat_pos n)

theorem gMassPartialProduct_add (N k : ℕ) :
    gMassPartialProduct (N+k)=gMassPartialProduct N*
      ∏ i ∈ Finset.range k, gMassPrimeFactorNat (N+i) :=
  Finset.prod_range_add _ _ _

theorem gMassPrimeFactorNat_large {n : ℕ} (hn : 256≤n) :
    gMassPrimeFactorNat n≤1+5*(n:ℝ)^(-(3/2:ℝ)) := by
  unfold gMassPrimeFactorNat
  split_ifs
  · exact gMassLocalFactor_large (by exact_mod_cast hn)
  · have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(3/2:ℝ)); nlinarith

end
end TwinJacobsthal
