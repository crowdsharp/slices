import TwinJacobsthal.QMassPartialProducts

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- An elementary telescoping majorant for the three-halves p-series. -/
theorem neg_three_halves_le_sqrt_difference {x : ℝ} (hx : 2≤x) :
    x^(-(3/2:ℝ))≤2*((Real.sqrt (x-1))⁻¹-(Real.sqrt x)⁻¹) := by
  have hx0 : 0<x := by linarith
  have hm : 0<x-1 := by linarith
  have ha := Real.sqrt_pos.mpr hx0
  have hb := Real.sqrt_pos.mpr hm
  have ha2 := Real.sq_sqrt hx0.le
  have hb2 := Real.sq_sqrt hm.le
  have hab : Real.sqrt (x-1)≤Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
  have he : 2*((Real.sqrt (x-1))⁻¹-(Real.sqrt x)⁻¹)=
      2/(Real.sqrt x*Real.sqrt (x-1)*(Real.sqrt x+Real.sqrt (x-1))) := by
    field_simp
    calc
      _ = 2*Real.sqrt x*Real.sqrt (x-1)*((Real.sqrt x)^2-(Real.sqrt (x-1))^2) := by ring
      _ = _ := by rw [ha2, hb2]; ring
  have hp : x^(-(3/2:ℝ))=1/(x*Real.sqrt x) := by
    rw [Real.rpow_neg hx0.le, show (3/2:ℝ)=1+1/2 by norm_num,
      Real.rpow_add hx0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  rw [he, hp]
  apply (div_le_div_iff₀ (mul_pos hx0 ha) (by positivity)).mpr
  have hprod : Real.sqrt (x-1)*(Real.sqrt x+Real.sqrt (x-1))≤2*x := by
    have h := mul_le_mul_of_nonneg_left hab ha.le
    nlinarith
  have h := mul_le_mul_of_nonneg_left hprod ha.le
  nlinarith

theorem neg_three_halves_sum_bound {N : ℕ} (hN : 2≤N) (k : ℕ) :
    (∑ i ∈ Finset.range k, ((N+i:ℕ):ℝ)^(-(3/2:ℝ)))≤
      2*(Real.sqrt ((N:ℝ)-1))⁻¹ := by
  have h : (∑ i ∈ Finset.range k, ((N+i:ℕ):ℝ)^(-(3/2:ℝ)))≤
      2*((Real.sqrt ((N:ℝ)-1))⁻¹-(Real.sqrt ((N+k:ℕ)-1:ℝ))⁻¹) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have ht := neg_three_halves_le_sqrt_difference (x:=((N+k:ℕ):ℝ))
        (by exact_mod_cast (show 2≤N+k by omega))
      have he : (((N+(k+1):ℕ):ℝ)-1)=((N+k:ℕ):ℝ) := by push_cast; ring
      rw [he]
      linarith
  have hp : 0≤(Real.sqrt ((N+k:ℕ)-1:ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  linarith

theorem exp_two_thirds_le : Real.exp (2/3)≤(39/20:ℝ) := by
  have h := Real.exp_bound' (x:=(2/3:ℝ)) (by norm_num) (by norm_num) (n:=6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem qMassPartialProduct_tail_256 (k : ℕ) :
    qMassPartialProduct (256+k)≤qMassPartialProduct 256*(39/20) := by
  have hs := neg_three_halves_sum_bound (N:=256) (by decide) k
  have hroot : (15:ℝ)≤Real.sqrt (255:ℝ) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hinv : (Real.sqrt (255:ℝ))⁻¹≤(1/15:ℝ) := by
    simpa using inv_anti₀ (by norm_num : (0:ℝ)<15) hroot
  norm_num only [Nat.cast_ofNat, show (256:ℝ)-1=255 by norm_num] at hs
  have hsum : (∑ i ∈ Finset.range k, 5*((256+i:ℕ):ℝ)^(-(3/2:ℝ)))≤(2/3:ℝ) := by
    rw [← Finset.mul_sum]
    linarith
  rw [qMassPartialProduct_add]
  apply mul_le_mul_of_nonneg_left _ (qMassPartialProduct_pos 256).le
  calc
    _ ≤ ∏ i ∈ Finset.range k, Real.exp (5*((256+i:ℕ):ℝ)^(-(3/2:ℝ))) := by
      apply Finset.prod_le_prod (fun i _ => (qMassPrimeFactorNat_pos _).le)
      intro i _
      exact (qMassPrimeFactorNat_large (n:=256+i) (by omega)).trans
        (by linarith [Real.add_one_le_exp (5*((256+i:ℕ):ℝ)^(-(3/2:ℝ)))])
    _ = Real.exp (∑ i ∈ Finset.range k, 5*((256+i:ℕ):ℝ)^(-(3/2:ℝ))) :=
      (Real.exp_sum _ _).symm
    _ ≤ Real.exp (2/3) := Real.exp_le_exp.mpr hsum
    _ ≤ _ := exp_two_thirds_le

theorem qContourWeightedMass_partial_upper :
    qContourWeightedMass≤qMassPartialProduct 256*(39/20) := by
  apply le_of_tendsto qMassPartialProduct_tendsto
  filter_upwards [eventually_ge_atTop 256] with M hM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
  exact qMassPartialProduct_tail_256 k

end
end TwinJacobsthal
