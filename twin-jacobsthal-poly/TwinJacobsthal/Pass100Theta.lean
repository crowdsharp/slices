import TwinJacobsthal.EulerConstantPreciseNumerics
import TwinJacobsthal.Pass100Chebyshev
namespace TwinJacobsthal.Pass100
noncomputable section
private theorem log_factorial_upper_linear {N : ℕ} (hN : 1≤N) :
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

private theorem theta_thirty_numeric {m : ℕ} (hm : 1000≤m) :
    primeLogBefore (30*m+1) ≤ primeLogBefore (5*m+1)+(923/1000)*(30*m) := by
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hmR : (1000:ℝ)≤m := by exact_mod_cast hm
  have hh := theta_thirty_step m
  have h30 := log_factorial_upper_linear (N:=30*m) (by omega)
  have h1 := log_factorial_upper_linear (N:=m) (by omega)
  have h15 := log_factorial_lower (N:=15*m) (by omega)
  have h10 := log_factorial_lower (N:=10*m) (by omega)
  have h6 := log_factorial_lower (N:=6*m) (by omega)
  push_cast at h30 h15 h10 h6
  rw [Real.log_mul (by norm_num) hm0.ne'] at h30 h15 h10 h6
  have he30 : Real.log 30=Real.log 2+Real.log 3+Real.log 5 := by
    rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0),
        ← Real.log_mul (by norm_num : (2*3:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]
    norm_num
  have he15 : Real.log 15=Real.log 3+Real.log 5 := by rw [← Real.log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]; norm_num
  have he10 : Real.log 10=Real.log 2+Real.log 5 := by rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]; norm_num
  have he6 : Real.log 6=Real.log 2+Real.log 3 := by rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]; norm_num
  rw [he30] at h30
  rw [he15] at h15
  rw [he10] at h10
  rw [he6] at h6
  have h5 : Real.log 5 ≤ 161/100 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=(161/100:ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have hc : 14*Real.log 2+9*Real.log 3+5*Real.log 5 ≤ (922/1000)*30 := by
    linarith [Real.log_two_lt_d9,log_three_enclosure_pass34.2]
  have hlogm := Real.log_le_sub_one_of_pos (div_pos hm0 (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div hm0.ne' (by norm_num)] at hlogm
  have hlog1000 := Real.log_le_log (by norm_num : (0:ℝ)<1000) (by norm_num : (1000:ℝ) ≤ 2^10)
  rw [Real.log_pow] at hlog1000
  norm_num only [Nat.cast_ofNat] at hlog1000
  have hrem : Real.log 2+Real.log 3+Real.log 5+2*Real.log m ≤ (30/1000)*m := by
    linarith [Real.log_two_lt_d9,log_three_enclosure_pass34.2]
  linarith only [hh,h30,h1,h15,h10,h6,mul_le_mul_of_nonneg_right hc hm0.le,hrem]

/-- An explicit Chebyshev bound in the range used by the manuscript tail. -/
theorem theta_upper {N : ℕ} (hN : 180000 ≤ N) : primeLogBefore (N+1) ≤ (112/100)*(N:ℝ) := by
  let m := (N+29)/30
  let k := (5*m+29)/30
  have hm : 1000 ≤ m := by dsimp [m]; omega
  have hk : 1000 ≤ k := by dsimp [k,m]; omega
  have mono {x y : ℕ} (hxy : x ≤ y) : primeLogBefore (x+1) ≤ primeLogBefore (y+1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hh,hp'⟩ := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by omega,hp'⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)
  have ha := (mono (show N≤30*m by dsimp [m]; omega)).trans (theta_thirty_numeric hm)
  have hb := (mono (show 5*m≤30*k by dsimp [k]; omega)).trans (theta_thirty_numeric hk)
  have hc := prime_log_sum_le_log_four (5*k)
  change primeLogBefore (5*k+1) ≤ _ at hc
  have h4 : Real.log 4 ≤ 139/100 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; linarith [Real.log_two_lt_d9]
  have hc4 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (5*k))
  have hmr : 30*(m:ℝ) ≤ N+29 := by exact_mod_cast (show 30*m≤N+29 by dsimp [m]; omega)
  have hkr : 30*(k:ℝ) ≤ 5*m+29 := by exact_mod_cast (show 30*k≤5*m+29 by dsimp [k]; omega)
  have hnR : (180000:ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hc hc4
  linarith only [ha,hb,hc,hc4,hmr,hkr,hnR]

end
end TwinJacobsthal.Pass100
