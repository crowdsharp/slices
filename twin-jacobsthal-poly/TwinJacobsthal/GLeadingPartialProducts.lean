import TwinJacobsthal.TwinPrimeConstant

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def gLeadingLocalFactor (x : ℝ) : ℝ := (x-1)^2/(x*(x-2))
def gLeadingPrimeFactorNat (n : ℕ) : ℝ :=
  if n.Prime ∧ 5≤n then gLeadingLocalFactor (n:ℝ) else 1
def gLeadingPartialProduct (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, gLeadingPrimeFactorNat n

theorem gLeadingPrimeFactorNat_pos (n : ℕ) : 0<gLeadingPrimeFactorNat n := by
  unfold gLeadingPrimeFactorNat
  split_ifs with h
  · have hn : (5:ℝ)≤n := by exact_mod_cast h.2
    unfold gLeadingLocalFactor
    exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (by linarith) (by linarith))
  · norm_num

theorem gLeadingPrimeFactorNat_hasProd :
    HasProd gLeadingPrimeFactorNat (18*gContourLeadingCoefficient) := by
  let f : ℕ → ℝ := fun n => if 5≤n then gLeadingLocalFactor (n:ℝ) else 1
  have hv : (∑' n : ℕ, gContourCorrection n)=18*gContourLeadingCoefficient := by
    rw [gContourLeadingCoefficient, kernelLogMoment_zero]
    ring
  have hp : HasProd (f ∘ Subtype.val : {n : ℕ // n.Prime} → ℝ)
      (18*gContourLeadingCoefficient) := by
    rw [← hv]
    exact gContourEulerFactor_hasProd
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  change HasProd ({n : ℕ | n.Prime}.mulIndicator f) (18*gContourLeadingCoefficient) at h
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) (f:=f) hn]
    simp [gLeadingPrimeFactorNat, hn, f]
  · rw [Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) (f:=f) hn]
    simp [gLeadingPrimeFactorNat, hn]

theorem gLeadingPartialProduct_tendsto :
    Tendsto gLeadingPartialProduct atTop (𝓝 (18*gContourLeadingCoefficient)) :=
  gLeadingPrimeFactorNat_hasProd.tendsto_prod_nat

theorem gLeadingPartialProduct_pos (N : ℕ) : 0<gLeadingPartialProduct N :=
  Finset.prod_pos (fun n _ => gLeadingPrimeFactorNat_pos n)

end
end TwinJacobsthal
