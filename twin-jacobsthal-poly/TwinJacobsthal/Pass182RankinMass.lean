import TwinJacobsthal.Pass182RankinConvolution
import Mathlib.NumberTheory.Harmonic.Bounds

namespace TwinJacobsthal.Pass182
open scoped BigOperators
open Pass181

theorem rankin_deletion_double {n : ℕ} (hn : 0 < n) :
    rankinDeletionFactor (2*n) = rankinDeletionFactor n := by
  unfold rankinDeletionFactor
  rw [Nat.primeFactors_mul (by decide) hn.ne', Finset.filter_union]
  have h : (2:ℕ).primeFactors = {2} := by
    ext p
    simp only [Nat.mem_primeFactors,Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    · rintro rfl
      exact ⟨Nat.prime_two,dvd_refl 2,by decide⟩
  rw [h, Finset.filter_singleton]
  norm_num

private theorem rankin_cofactor_domain_one (W : ℕ) :
    rankinCofactorDomain W 1 = (Finset.Icc 1 W).filter (fun a => a % 2 = 1) := by
  simp [rankinCofactorDomain]

private theorem rankin_cofactor_domain_two (W : ℕ) :
    rankinCofactorDomain W 2 = Finset.Icc 1 (W/2) := by
  simp [rankinCofactorDomain]

/-- The two cofactor domains divide the total deletion mass into its odd
and even parts. Doubling a cofactor leaves all factors at primes at least five unchanged. -/
theorem rankin_deletion_domain_split (W k : ℕ) :
    (∑ n ∈ rankinCofactorDomain W 1, (rankinDeletionFactor n:ℝ)^k)+
    (∑ n ∈ rankinCofactorDomain W 2, (rankinDeletionFactor n:ℝ)^k) =
      ∑ n ∈ Finset.Icc 1 W, (rankinDeletionFactor n:ℝ)^k := by
  let S := Finset.Icc 1 W
  let E := Finset.Icc 1 (W/2)
  let f (n : ℕ) : ℝ := (rankinDeletionFactor n:ℝ)^k
  have he : E.image (fun n => 2*n) = S.filter (fun n => ¬ n % 2 = 1) := by
    ext n
    constructor
    · intro hn
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro hn
      obtain ⟨hnI,hnP⟩ := Finset.mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hnI
      exact Finset.mem_image.mpr ⟨n/2,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have hmass : (∑ n ∈ E.image (fun n => 2*n), f n) = ∑ n ∈ E, f n := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    apply Finset.sum_congr rfl
    intro n hn
    unfold f
    rw [rankin_deletion_double (Finset.mem_Icc.mp hn).1]
  rw [rankin_cofactor_domain_one,rankin_cofactor_domain_two]
  change (∑ n ∈ S.filter (fun a => a % 2 = 1), f n)+(∑ n ∈ E, f n) = _
  rw [← hmass,he,Finset.sum_filter_add_sum_filter_not]

private theorem odd_harmonic_range (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), 1/(2*(j:ℝ)+1)) ≤ 1+Real.log (2*(m:ℝ)+1)/2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let a : ℝ := 2*(m:ℝ)+1
    let b : ℝ := 2*(m:ℝ)+3
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne',inv_div] at h
    have he : (1:ℝ)-a/b = 2/b := by
      field_simp [hb.ne']
      dsimp [a,b]
      ring
    rw [he] at h
    rw [Finset.sum_range_succ, Nat.cast_succ,show 2*((m:ℝ)+1)+1 = b by dsimp [b]; ring]
    change (∑ j ∈ Finset.range (m+1), 1/(2*(j:ℝ)+1)) + 1/b ≤ 1+Real.log b/2
    change (∑ j ∈ Finset.range (m+1), 1/(2*(j:ℝ)+1)) ≤ 1+Real.log a/2 at ih
    simp only [div_eq_mul_inv] at h ih ⊢
    linarith only [h,ih]

theorem rankin_odd_harmonic_le {W : ℕ} (hW : 0 < W) :
    (∑ n ∈ rankinCofactorDomain W 1, 1/(n:ℝ)) ≤ 1+Real.log (W:ℝ)/2 := by
  let m := (W-1)/2
  have he : rankinCofactorDomain W 1 = (Finset.range (m+1)).image (fun j => 2*j+1) := by
    rw [rankin_cofactor_domain_one]
    ext n
    constructor
    · intro hn
      obtain ⟨hnI,hnP⟩ := Finset.mem_filter.mp hn
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hnI
      exact Finset.mem_image.mpr ⟨n/2,Finset.mem_range.mpr (by dsimp [m]; omega),by omega⟩
    · intro hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      have hj' := Finset.mem_range.mp hj
      dsimp [m] at hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [he,Finset.sum_image (fun x _ y _ h => by omega)]
  push_cast
  refine (odd_harmonic_range m).trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by norm_num)) _)
  apply Real.log_le_log (by positivity)
  have hh : 2*m+1 ≤ W := by dsimp [m]; omega
  exact_mod_cast hh

theorem rankin_half_harmonic_le (W : ℕ) :
    (∑ n ∈ rankinCofactorDomain W 2, 1/(n:ℝ)) ≤ 1+Real.log (W:ℝ) := by
  rw [rankin_cofactor_domain_two]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Icc 1 (W/2) ⊆ Finset.Icc 1 W from fun n hn => Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2.trans (Nat.div_le_self ..)⟩)
    (fun _ _ _ => by positivity)).trans ?_
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log W

/-- The aggregated mass and squared mass use both cofactor domains together. -/
theorem rankin_deletion_joint_mass (W : ℕ) :
    rankinDeletionMass (rankinCofactorDomain W 1) + rankinDeletionMass (rankinCofactorDomain W 2) ≤
      (W:ℝ)*rankinEulerMajorant W 1 := by
  simpa only [rankinDeletionMass,pow_one] using
    (rankin_deletion_domain_split W 1).le.trans (rankin_deletion_moment_le W 1)

theorem rankin_deletion_joint_square_mass (W : ℕ) :
    rankinDeletionSquareMass (rankinCofactorDomain W 1) + rankinDeletionSquareMass (rankinCofactorDomain W 2) ≤
      (W:ℝ)*rankinEulerMajorant W 2 := by
  exact (rankin_deletion_domain_split W 2).le.trans (rankin_deletion_moment_le W 2)

/-- The ordinary and odd harmonic estimates inserted into the cofactor sums.
The finite Euler products are the only remaining multiplicative coefficients. -/
theorem rankin_deletion_domain_harmonics {W : ℕ} (hW : 0 < W) :
    rankinDeletionHarmonic (rankinCofactorDomain W 1) ≤ rankinEulerMajorant W 1*(1+Real.log (W:ℝ)/2) ∧
    rankinDeletionHarmonic (rankinCofactorDomain W 2) ≤ rankinEulerMajorant W 1*(1+Real.log (W:ℝ)) := by
  have h0 : 0 ≤ rankinEulerMajorant W 1 := by
    unfold rankinEulerMajorant
    exact Finset.prod_nonneg fun p hp =>
      add_nonneg zero_le_one (div_nonneg
        (rankin_euler_weight_nonneg (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1) (by positivity))
  exact ⟨(rankin_deletion_harmonic_le W 1).trans (mul_le_mul_of_nonneg_left (rankin_odd_harmonic_le hW) h0),
    (rankin_deletion_harmonic_le W 2).trans (mul_le_mul_of_nonneg_left (rankin_half_harmonic_le W) h0)⟩

end TwinJacobsthal.Pass182
