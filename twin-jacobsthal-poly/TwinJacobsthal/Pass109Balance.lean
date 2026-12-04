import TwinJacobsthal.Pass109Factorial
namespace TwinJacobsthal.Pass109
open Pass100
noncomputable section

private theorem logfac_upper {N : ℕ} (hN : 1≤N) :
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

private theorem balance_lower_with_log_error {m : ℕ} (hm : 1≤m) :
    (921/1000)*(30*(m:ℝ))-3*Real.log (30*m)-1 ≤ balance m := by
  have hm0 : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have h30 := log_factorial_lower (N:=30*m) (by omega)
  have h1 := log_factorial_lower (N:=m) hm
  have h15 := logfac_upper (N:=15*m) (by omega)
  have h10 := logfac_upper (N:=10*m) (by omega)
  have h6 := logfac_upper (N:=6*m) (by omega)
  have l15 := Real.log_le_log (by positivity : (0:ℝ)<15*m) (show (15:ℝ)*m≤30*m by linarith)
  have l10 := Real.log_le_log (by positivity : (0:ℝ)<10*m) (show (10:ℝ)*m≤30*m by linarith)
  have l6 := Real.log_le_log (by positivity : (0:ℝ)<6*m) (show (6:ℝ)*m≤30*m by linarith)
  push_cast at h30 h15 h10 h6
  rw [Real.log_mul (by norm_num) hm0.ne'] at h30 h15 h10 h6 l15 l10 l6 ⊢
  have e30 : Real.log 30=Real.log 2+Real.log 3+Real.log 5 := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0),
      ←Real.log_mul (by norm_num : (2*3:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]; norm_num
  have e15 : Real.log 15=Real.log 3+Real.log 5 := by
    rw [←Real.log_mul (by norm_num : (3:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]; norm_num
  have e10 : Real.log 10=Real.log 2+Real.log 5 := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (5:ℝ)≠0)]; norm_num
  have e6 : Real.log 6=Real.log 2+Real.log 3 := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]; norm_num
  have l5 : (594:ℝ)*Real.log 2 ≤ 256*Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^594)
      (show (2:ℝ)^594≤5^256 by exact_mod_cast (show (2:ℕ)^594≤5^256 by decide +kernel))
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have c : (921/1000:ℝ)*30 ≤ 14*Real.log 2+9*Real.log 3+5*Real.log 5 := by
    linarith only [Real.log_two_gt_d9,log_three_enclosure_pass34.1,l5]
  rw [e30] at h30 ⊢
  rw [e15] at h15
  rw [e10] at h10
  rw [e6] at h6
  simp only [e30,e15,e10,e6] at l15 l10 l6
  rw [Real.log_mul (by norm_num : (30:ℝ)≠0) hm0.ne',e30] at l15 l10 l6
  unfold balance
  linarith only [h30,h1,h15,h10,h6,mul_le_mul_of_nonneg_right c hm0.le,l15,l10,l6]

/-- Restores the exact exported Pass 109 statement after a concurrent edit. -/
theorem balance_lower {m : ℕ} (hm : 1000000≤m) :
    (9209/10000)*(30*(m:ℝ))≤balance m := by
  have hr : (1000000:ℝ)≤m := by exact_mod_cast hm
  have hpos : (0:ℝ)<30*(m:ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : (0:ℝ)<30000000))
  rw [Real.log_div hpos.ne' (by norm_num)] at h
  have b := Real.log_le_log (by norm_num : (0:ℝ)<30000000) (by norm_num : (30000000:ℝ)≤2^25)
  rw [Real.log_pow] at b
  norm_num only [Nat.cast_ofNat] at b
  have err : 3*Real.log (30*(m:ℝ))+1≤(1/10000)*(30*(m:ℝ)) := by
    linarith only [h,b,Real.log_two_lt_d9,hr]
  linarith only [balance_lower_with_log_error (m:=m) (by omega),err]

end
end TwinJacobsthal.Pass109
