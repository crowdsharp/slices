import TwinJacobsthal.GMassPartialProducts

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

theorem exp_one_sixth_le_six_fifths : Real.exp (1/6)≤(6/5:ℝ) := by
  have h := Real.exp_bound' (x:=(1/6:ℝ)) (by norm_num) (by norm_num) (n:=4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem gMassPartialProduct_tail_4096 (k : ℕ) :
    gMassPartialProduct (4096+k)≤gMassPartialProduct 4096*(6/5) := by
  have hs := neg_three_halves_sum_bound (N:=4096) (by decide) k
  have hroot : (60:ℝ)≤Real.sqrt (4095:ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hinv : (Real.sqrt (4095:ℝ))⁻¹≤(1/60:ℝ) := by
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<60) hroot
  norm_num only [Nat.cast_ofNat, show (4096:ℝ)-1=4095 by norm_num] at hs
  have hsum : (∑ i ∈ Finset.range k, 5*((4096+i:ℕ):ℝ)^(-(3/2:ℝ)))≤(1/6:ℝ) := by
    rw [← Finset.mul_sum]
    linarith
  rw [gMassPartialProduct_add]
  apply mul_le_mul_of_nonneg_left _ (gMassPartialProduct_pos 4096).le
  calc
    _ ≤ ∏ i ∈ Finset.range k, Real.exp (5*((4096+i:ℕ):ℝ)^(-(3/2:ℝ))) := by
      apply Finset.prod_le_prod (fun i _ => (gMassPrimeFactorNat_pos _).le)
      intro i _
      exact (gMassPrimeFactorNat_large (n:=4096+i) (by omega)).trans
        (by linarith [Real.add_one_le_exp (5*((4096+i:ℕ):ℝ)^(-(3/2:ℝ)))])
    _ = Real.exp (∑ i ∈ Finset.range k, 5*((4096+i:ℕ):ℝ)^(-(3/2:ℝ))) :=
      (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1/6) := Real.exp_le_exp.mpr hsum
    _ ≤ _ := exp_one_sixth_le_six_fifths

theorem gContourWeightedMass_partial_upper :
    gContourWeightedMass≤gMassPartialProduct 4096*(6/5) := by
  apply le_of_tendsto gMassPartialProduct_tendsto
  filter_upwards [eventually_ge_atTop 4096] with M hM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
  exact gMassPartialProduct_tail_4096 k

end
end TwinJacobsthal
