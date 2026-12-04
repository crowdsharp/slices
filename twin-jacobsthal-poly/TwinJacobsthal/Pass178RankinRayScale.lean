import TwinJacobsthal.Pass170Taylor
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace TwinJacobsthal.Pass178
noncomputable section

/-- A uniform logarithm ratio on the Rankin ray. -/
theorem rankin_ray_log_ratio {L u : ℝ} (hL : 600 ≤ L) (hu₀ : L ≤ u)
    (hu₁ : u ≤ L+Real.log L) : Real.log u ≤ (601/600:ℝ)*Real.log L := by
  have h₀ : 0 < L := by linarith only [hL]
  have hu : 0 < u := h₀.trans_le hu₀
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL])
  have h := Real.log_le_sub_one_of_pos (div_pos hu h₀)
  rw [Real.log_div hu.ne' h₀.ne'] at h
  have hdiv := div_le_div_of_nonneg_right hu₁ h₀.le
  rw [add_div,div_self h₀.ne'] at hdiv
  have hbound := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hL) hlog
  rw [← div_eq_mul_one_div] at hbound
  linarith only [h,hdiv,hbound]

/-- The scale factor remains above 0.496 when `L = log n`,
`u = log x₁`, and `x = x₁/n` satisfy the ray size bounds. -/
theorem rankin_ray_scale_ratio {L u x : ℝ} (hL : 600 ≤ L) (hu₀ : L ≤ u)
    (hu₁ : u ≤ L+Real.log L) (hx : (499999999/1000000000:ℝ)*L ≤ x) :
    (L^4*(Real.log (Real.log L))^2/(Real.log L)^4)*(496/1000) ≤
      x*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 := by
  have h₀ : 0 < L := by linarith only [hL]
  have h1 : 1 < Real.log L := (Real.lt_log_iff_exp_lt h₀).mpr
    (Real.exp_one_lt_d9.trans_le (by linarith only [hL]))
  have hM := Real.log_le_log h₀ hu₀
  have hlog : 0 < Real.log L := by linarith only [h1]
  have hlog₂ := Real.log_le_log hlog hM
  have hlog₂₀ : 0 ≤ Real.log (Real.log L) := Real.log_nonneg h1.le
  have hx₀ : 0 ≤ (499999999/1000000000:ℝ)*L := mul_nonneg (by norm_num) h₀.le
  have hNum : (499999999/1000000000:ℝ)*L * L^3 * (Real.log (Real.log L))^2 ≤
      x*u^3*(Real.log (Real.log u))^2 :=
    mul_le_mul (mul_le_mul hx (pow_le_pow_left₀ h₀.le hu₀ 3) (pow_nonneg h₀.le 3)
      (hx₀.trans hx)) (pow_le_pow_left₀ hlog₂₀ hlog₂ 2)
      (sq_nonneg _) (mul_nonneg (hx₀.trans hx)
        (pow_nonneg (h₀.le.trans hu₀) 3))
  have hden := pow_le_pow_left₀ (hlog.le.trans hM) (rankin_ray_log_ratio hL hu₀ hu₁) 4
  have hf : (L^4*(Real.log (Real.log L))^2/(Real.log L)^4)*(496/1000) =
      (496/1000:ℝ)*(L^4*(Real.log (Real.log L))^2/(Real.log L)^4) := mul_comm ..
  rw [hf]
  calc
    _ ≤ ((499999999/1000000000:ℝ)/(601/600)^4)*
          (L^4*(Real.log (Real.log L))^2/(Real.log L)^4) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ((499999999/1000000000:ℝ)*L*L^3*(Real.log (Real.log L))^2)/
          (((601/600:ℝ)*Real.log L)^4) := by rw [mul_pow]; ring
    _ ≤ _ := div_le_div₀ (mul_nonneg (mul_nonneg (hx₀.trans hx)
      (pow_nonneg (h₀.le.trans hu₀) 3)) (sq_nonneg _))
      hNum (pow_pos (hlog.trans_le hM) 4) hden

/-- The usual two-sided prime-index inequalities imply the ray scale
bound with the error from rounding the half-index included. -/
theorem rankin_ray_scale_from_prime_bounds {n k x : ℝ} (hn : 0 < n) (hL : 600 ≤ Real.log n)
    (hk₀ : n/2-1 ≤ k) (hk₁ : k ≤ n/2)
    (hprime₀ : k*(Real.log k+Real.log (Real.log k)-1) ≤ x)
    (hprime₁ : x ≤ k*(Real.log k+Real.log (Real.log k))) :
    let L := Real.log n
    let u := Real.log x
    (L^4*(Real.log (Real.log L))^2/(Real.log L)^4)*(496/1000) ≤
      (x/n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 := by
  let L := Real.log n
  have hL' : 600 ≤ L := hL
  have hN : 10^9 ≤ n := by
    have h := Real.pow_div_factorial_le_exp L (by linarith only [hL']) 4
    change L^4/(Nat.factorial 4:ℝ) ≤ Real.exp (Real.log n) at h
    rw [Real.exp_log hn] at h
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 600) hL' 4
    norm_num [Nat.factorial] at h hp ⊢
    linarith only [h,hp]
  have hk : (499999999/1000000000:ℝ)*n ≤ k := by linarith only [hN,hk₀]
  have hkpos : 0 < k := (mul_pos (by norm_num) hn).trans_le hk
  have he : (5/2:ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (x:=(1:ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    exact h
  have hK : L-1 ≤ Real.log k := by
    apply (Real.le_log_iff_exp_le hkpos).mpr
    change Real.exp (Real.log n-1) ≤ k
    rw [Real.exp_sub,Real.exp_log hn]
    apply (div_le_iff₀ (Real.exp_pos 1)).mpr
    have h := mul_le_mul hk he (by norm_num : (0:ℝ) ≤ 5/2) hkpos.le
    linarith only [h,hn]
  have hK' : Real.log k ≤ L := Real.log_le_log hkpos (by linarith only [hn,hk₁])
  have hlog₂ : (2:ℝ) ≤ Real.log (Real.log k) := by
    apply (Real.le_log_iff_exp_le (by linarith only [hK,hL'] : 0 < Real.log k)).mpr
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    rw [← Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat,mul_one] at h
    linarith only [h,hK,hL']
  have hmin : (499999999/1000000000:ℝ)*n*L ≤ x := by
    refine (mul_le_mul_of_nonneg_right hk (by linarith only [hL'])).trans ?_
    exact (mul_le_mul_of_nonneg_left (by linarith only [hK,hlog₂] : L ≤ Real.log k+Real.log (Real.log k)-1)
      hkpos.le).trans hprime₀
  have hnx : n ≤ x := by
    calc
      n = n*1 := (mul_one n).symm
      _ ≤ n*((499999999/1000000000:ℝ)*L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hL']) hn.le
      _ = (499999999/1000000000:ℝ)*n*L := by ring
      _ ≤ x := hmin
  have hx : 0 < x := hn.trans_le hnx
  have hmax : x ≤ n*L := by
    have hlog := Real.log_le_log (by linarith only [hK,hL'] : 0 < Real.log k) hK'
    have hlogL := Real.log_le_sub_one_of_pos (by linarith only [hL'] : 0 < L)
    have ha : 0 ≤ Real.log k + Real.log (Real.log k) := by linarith only [hK,hL',hlog₂]
    have hb : Real.log k+Real.log (Real.log k) ≤ 2*L := by linarith only [hK',hlog,hlogL]
    exact hprime₁.trans ((mul_le_mul hk₁ hb ha (by positivity)).trans_eq (by ring))
  have hlow : L ≤ Real.log x := Real.log_le_log hn hnx
  have hhigh : Real.log x ≤ L+Real.log L := by
    have hh := Real.log_le_log hx hmax
    rwa [Real.log_mul hn.ne' (by linarith only [hL'] : 0 < L).ne'] at hh
  have hdiv : (499999999/1000000000:ℝ)*L ≤ x/n :=
    (le_div_iff₀ hn).mpr (by simpa only [mul_right_comm] using hmin)
  exact rankin_ray_scale_ratio hL hlow hhigh hdiv

theorem rankin_ray_scale_of_half_index {n x : ℕ} (hn : 0 < n) (hL : 600 ≤ Real.log (n:ℝ))
    (hprime₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hprime₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ)))) :
    let L := Real.log (n:ℝ)
    let u := Real.log (x:ℝ)
    (L^4*(Real.log (Real.log L))^2/(Real.log L)^4)*(496/1000) ≤
      ((x:ℝ)/n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 := by
  have h₀ : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+2 := by
    exact_mod_cast (show n ≤ 2*(n/2)+2 by omega)
  have h₁ : (2:ℝ)*((n/2:ℕ):ℝ) ≤ n := by
    exact_mod_cast (show 2*(n/2) ≤ n by omega)
  exact rankin_ray_scale_from_prime_bounds (by exact_mod_cast hn) hL
    (by linarith only [h₀]) (by linarith only [h₁]) hprime₀ hprime₁

end
end TwinJacobsthal.Pass178
