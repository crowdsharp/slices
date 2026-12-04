import TwinJacobsthal.QMassLocalFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def qMassPrimeFactorNat (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then qMassLocalFactor (n:ℝ) else 1

def qMassPartialProduct (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, qMassPrimeFactorNat n

theorem qMassPrimeFactorNat_pos (n : ℕ) : 0<qMassPrimeFactorNat n := by
  unfold qMassPrimeFactorNat
  split_ifs with h
  · exact qMassFactorAt_pos (by exact_mod_cast h.2)
      (Real.rpow_pos_of_pos (by exact_mod_cast h.1.pos) _)
  · norm_num

theorem qMassPrimeFactorNat_hasProd : HasProd qMassPrimeFactorNat qContourWeightedMass := by
  let f : ℕ → ℝ := fun n => if 5≤n then qMassLocalFactor (n:ℝ) else 1
  have hnorm : Summable (fun n => ‖kernelAbsWeight qContourCorrection (-(3/4)) n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (kernelAbsWeight_nonneg _ _ _)] using
      qContourCorrection_weighted_summable
  have hp : HasProd (f ∘ Subtype.val : {n : ℕ // n.Prime} → ℝ) qContourWeightedMass := by
    have h := EulerProduct.eulerProduct_hasProd (kernelAbsWeight_one _ _ qContourCorrection_one)
      (fun h => kernelAbsWeight_mul _ _ qContourCorrection_multiplicative.map_mul_of_coprime h)
      hnorm (kernelAbsWeight_zero _ _ (by simp))
    convert h using 1
    funext p
    exact (qWeightedKernel_prime_power_sum p.property).symm
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  change HasProd ({n : ℕ | n.Prime}.mulIndicator f) qContourWeightedMass at h
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) hn f]
    simp [qMassPrimeFactorNat, hn, f]
  · rw [Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) hn f]
    simp [qMassPrimeFactorNat, hn]

theorem qMassPartialProduct_tendsto :
    Tendsto qMassPartialProduct atTop (𝓝 qContourWeightedMass) :=
  qMassPrimeFactorNat_hasProd.tendsto_prod_nat

theorem qMassPartialProduct_pos (N : ℕ) : 0<qMassPartialProduct N :=
  Finset.prod_pos (fun n _ => qMassPrimeFactorNat_pos n)

theorem qMassPartialProduct_add (N k : ℕ) :
    qMassPartialProduct (N+k)=qMassPartialProduct N*
      ∏ i ∈ Finset.range k, qMassPrimeFactorNat (N+i) :=
  Finset.prod_range_add _ _ _

theorem qMassPrimeFactorNat_large {n : ℕ} (hn : 256≤n) :
    qMassPrimeFactorNat n≤1+5*(n:ℝ)^(-(3/2:ℝ)) := by
  unfold qMassPrimeFactorNat
  split_ifs
  · exact qMassLocalFactor_large (by exact_mod_cast hn)
  · have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(3/2:ℝ)); nlinarith

end
end TwinJacobsthal
