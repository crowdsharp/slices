import TwinJacobsthal.Pass173RoundingBudget
import TwinJacobsthal.Pass168PowerTail
import TwinJacobsthal.Pass100Replay

namespace TwinJacobsthal.Pass173
open scoped BigOperators
open Pass100 Pass100Replay Pass168
noncomputable section
set_option maxRecDepth 40000

private theorem valuation_fraction_lo (N : ℕ) {p : ℕ} (hp : p.Prime) :
    (N.factorial.factorization p:ℝ) + ((N:ℝ)/p-(N/p:ℕ)) ≤ (N:ℝ)/((p:ℝ)-1) := by
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ : 0 < (p:ℝ) := by linarith only [hp₁]
  have hdiv : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p :=
    (le_div_iff₀ hp₀).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
  have hv := factorial_valuation_le_real_div (N/p) hp
  have hh := div_le_div_of_nonneg_right hdiv (by linarith only [hp₁] : 0 ≤ (p:ℝ)-1)
  rw [factorial_valuation_recurrence N hp,Nat.cast_add]
  have he : (N:ℝ)/((p:ℝ)-1) = (N:ℝ)/p+((N:ℝ)/p)/((p:ℝ)-1) := by
    field_simp [hp₀.ne', (sub_pos.mpr hp₁).ne']
    <;> ring
  linarith only [he,hv,hh]

private theorem factorial_round_lower (N : ℕ) :
    Real.log (N.factorial:ℝ)+roundingSum N ≤
      (N:ℝ)*∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/((p:ℝ)-1) := by
  rw [log_factorial_eq_prime_factorization,roundingSum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primesBelow hp
  have h := mul_le_mul_of_nonneg_right (valuation_fraction_lo N hpr)
    (Real.log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤p))
  simpa only [add_mul,div_mul_eq_mul_div,mul_comm (Real.log (p:ℝ)),mul_div_assoc] using h

private theorem valuation_fraction_hi (N k : ℕ) {p : ℕ} (hp : p.Prime) :
    (N:ℝ)/p+(N:ℝ)*primePowerTailWeight p k ≤
      (N.factorial.factorization p:ℝ)+(k:ℝ)+((N:ℝ)/p-(N/p:ℕ)) := by
  have h := Finset.sum_le_sum (s:=Finset.range k) (fun i _ =>
    real_div_le_nat_div_add_one N (p^(i+2)) (pow_pos hp.pos _))
  simp only [Nat.cast_pow, Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  have hv := factorial_primePower_floor_sum_le N (k+1) hp
  rw [Finset.sum_range_succ'] at hv
  simp only [zero_add,pow_one] at hv
  have hv' : (∑ i ∈ Finset.range k, ((N/p^(i+2):ℕ):ℝ))+(N/p:ℕ) ≤ (N.factorial).factorization p := by
    exact_mod_cast hv
  unfold primePowerTailWeight
  rw [Finset.mul_sum]
  simp only [mul_one_div]
  linarith only [h,hv']

private theorem factorial_round_upper (N : ℕ) :
    (N:ℝ)*(primeLogPartial N +
      ∑ p ∈ (N+1).primesBelow, primePowerTailWeight p (correctionDepth p)*Real.log p) ≤
      Real.log (N.factorial:ℝ) +
        (∑ p ∈ (N+1).primesBelow, (correctionDepth p:ℝ)*Real.log p)+roundingSum N := by
  rw [primeLogPartial,mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    log_factorial_eq_prime_factorization,roundingSum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primesBelow hp
  have hl := Real.log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤p)
  convert mul_le_mul_of_nonneg_right (valuation_fraction_hi N (correctionDepth p) hpr) hl using 1 <;> ring

theorem logfac_upper {N : ℕ} (hN : 1≤N) :
    Real.log (N.factorial:ℝ)≤(N:ℝ)*Real.log N-N+Real.log N+1 := by
  induction N,hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hn1 : (0:ℝ)<(N:ℝ)+1 := by linarith
    have hd := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn)
    rw [Real.log_div hn1.ne' hn.ne'] at hd
    have he : 1-(((N:ℝ)+1)/N)⁻¹=1/((N:ℝ)+1) := by field_simp
    rw [he] at hd
    have hm := (div_le_iff₀ hn1).mp hd
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hn1.ne' (by exact_mod_cast Nat.factorial_ne_zero N)]
    nlinarith

private theorem depth_cost {N : ℕ} (hN : 541 ≤ N) :
    (∑ p ∈ (N+1).primesBelow, (correctionDepth p:ℝ)*Real.log p) ≤ 25000 := by
  have hP : (N+1).primesBelow.filter (fun p => p<542) = (542:ℕ).primesBelow := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨h,hp⟩
    · rintro ⟨h,hp⟩; exact ⟨⟨by omega,hp⟩,h⟩
  simp only [correctionDepth,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,ite_mul,zero_mul]
  rw [← Finset.sum_filter,hP,← Finset.mul_sum]
  have hθ := prime_log_sum_le_log_four 541
  change (∑ p ∈ (542:ℕ).primesBelow, Real.log (p:ℝ)) ≤ (541:ℝ)*Real.log 4 at hθ
  have h4 : Real.log 4 ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  linarith only [hθ,h4]

private theorem prime_log_endpoints_q :
    (-1464743/1000000:ℚ) ≤ -1+roundingCapQ false-7557/10000-1/100000 ∧
    -1+roundingCapQ true-3767681/5000000+1/100000 ≤ (-1198886/1000000:ℚ) := by
  decide +kernel

/-- The two unconditional prime-log bounds required by the row 4374
telescope. Their exact rational width is 0.265857. -/
theorem prime_log_error_bounds {N : ℕ} (hN : Real.exp 812 ≤ (N:ℝ)) :
    (-1464743/1000000:ℝ) ≤ primeLogError N ∧
      primeLogError N ≤ (-1198886/1000000:ℝ) := by
  have hn : (0:ℝ)<N := (Real.exp_pos _).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  have hNlarge := large_N (show 800 ≤ Real.log (N:ℝ) by linarith only [hlog])
  have hNR : (32768000000:ℝ) ≤ N := by exact_mod_cast hNlarge
  have hround := rounding_budget_bounds hlog
  have hlo := factorial_round_lower N
  have hhi := factorial_round_upper N
  have hfl := log_factorial_lower (N:=N) (by omega)
  have hfu := logfac_upper (N:=N) (by omega)
  have hDepth := depth_cost (N:=N) (by omega)
  have hPowerLo := prime_power_correction_lower (N:=N) (by omega)
  have hPowerHi : (∑ p ∈ (N+1).primesBelow,Real.log (p:ℝ)/((p:ℝ)-1))-primeLogPartial N≤7557/10000 := by
    have hc := prime_log_denominator_correction_sum_le_series (N+1).primesBelow
      (fun _ hp => Nat.prime_of_mem_primesBelow hp)
    unfold primeLogPartial
    linarith only [hc,gPrimeLogSum_enclosure.2,Real.log_two_lt_d9,log_three_enclosure_pass34.2]
  have hlogSmall : Real.log (N:ℝ)+1 ≤ (N:ℝ)/10^8 := by
    let t := Real.log (N:ℝ)
    have ht : 800 ≤ t := by linarith only [hlog]
    have h := Real.pow_div_factorial_le_exp (x:=t) (by linarith only [ht]) 5
    norm_num [Nat.factorial] at h
    rw [Real.exp_log hn] at h
    have hpow := pow_le_pow_left₀ (show (0:ℝ)≤800 by norm_num) ht 4
    have hh := mul_le_mul_of_nonneg_right hpow (show 0≤t by linarith only [ht])
    change t+1 ≤ _
    nlinarith only [h,hh,ht]
  have h_err : Real.log (N:ℝ)+1+25000+48 ≤ (N:ℝ)/100000 := by
    linarith only [hlogSmall,hNR]
  have hlc := mul_le_mul_of_nonneg_left hPowerHi hn.le
  have hhc := mul_le_mul_of_nonneg_left hPowerLo hn.le
  have hne := mul_le_mul_of_nonneg_right
    ((Rat.cast_le (K:=ℝ)).mpr prime_log_endpoints_q.1) hn.le
  have hpe := mul_le_mul_of_nonneg_right
    ((Rat.cast_le (K:=ℝ)).mpr prime_log_endpoints_q.2) hn.le
  push_cast at hne hpe
  constructor
  · apply le_of_mul_le_mul_right _ hn
    unfold primeLogError
    linarith only [hlo,hround.1,hfl,hlc,hne,hNR]
  · apply le_of_mul_le_mul_right _ hn
    unfold primeLogError
    linarith only [hhi,hround.2,hfu,hDepth,hhc,hpe,h_err]

end
end TwinJacobsthal.Pass173
