import TwinJacobsthal.Pass98Exponential
open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass98
noncomputable section

private theorem exponential_five : Real.exp (5-2-5*Real.log (5/2)) ≤ (2057/10000:ℝ) := by
  rw [show (5-2:ℝ)=3 by norm_num,
      show 5*Real.log (5/2) = Real.log ((5/2:ℝ)^5) by rw [Real.log_pow]; norm_num,
      Real.exp_sub, Real.exp_log (by norm_num)]
  have he : Real.exp 3 = (Real.exp 1)^3 := by
    simpa using Real.exp_nat_mul (1:ℝ) 3
  rw [he, div_le_iff₀ (by norm_num)]
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  exact h.trans (by norm_num)


private theorem upper_neg (x y : ℝ) (hy : 0<y) (h : y ≤ Real.exp x) :
    Real.exp (-x) ≤ 1/y := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le hy h

theorem signed_five {q : ℕ} (hq : 19 ≤ q) :
    let W := (q:ℝ)^5
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    (31/40 : ℝ) ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  have h := signed_exponential_from_19 (X:=5) hq (by norm_num) (by norm_num)
    (Real.log (5/2)) (Real.log_nonneg (by norm_num))
  dsimp only at h ⊢
  rw [show (q:ℝ)^(5:ℝ)=(q:ℝ)^(5:ℕ) from Real.rpow_natCast _ 5,
      Real.exp_log (by norm_num : (0:ℝ)<5/2)] at h
  apply le_trans _ h
  let A := Real.exp (3-5*Real.log (5/2))
  have hA : A ≤ 2057/10000 := by simpa only [A, show (5-2:ℝ)=3 by norm_num] using exponential_five
  have hpos : 0 ≤ A := (Real.exp_pos _).le
  by_cases hq32 : q < 32
  · simp only [if_pos hq32]
    rw [show (27/20:ℝ)*(5/2-1)-Real.log (5/2)*5 =
        (3-5*Real.log (5/2))+(-(39/40)) by ring,Real.exp_add]
    have he := Real.sum_le_exp_of_nonneg (x:=(39/40:ℝ)) (by norm_num) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    have hb := upper_neg (39/40) (12/5) (by norm_num) (by linarith)
    change _ ≤ 1-A*Real.exp (-(39/40))-13/100
    linarith only [mul_le_mul_of_nonneg_left hb hpos,hA]
  · simp only [if_neg hq32]
    by_cases hq1024 : q < 1024
    · simp only [if_pos hq1024]
      let d := (q:ℝ)-7
      have hd : 25 ≤ d := by
        have : (32:ℝ) ≤ q := by exact_mod_cast (show 32≤q by omega)
        dsimp [d]; linarith
      let t := 25/d
      have ht : 0 ≤ t := div_nonneg (by norm_num) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith : 0<d)).mpr hd
      have he := Real.sum_le_exp_of_nonneg (x:=(6/5:ℝ)) (by norm_num) 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at he
      have hb := upper_neg (6/5) (16/5) (by norm_num) (by linarith)
      have hv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(6/5):ℝ)) (sub_nonneg.mpr ht1) ht
        (show 1-t+t=1 by ring)
      simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at hv
      have hfac : Real.exp (t*(-(6/5))) ≤ 1-t+t*(1/(16/5)) := by
        linarith only [hv,mul_le_mul_of_nonneg_left hb ht]
      have hcost := mul_le_mul hA hfac (Real.exp_pos _).le (by norm_num)
      change _ ≤ 1-Real.exp ((2-20/d)*(5/2-1)-Real.log (5/2)*5)-4/d
      rw [show (2-20/d)*(5/2-1)-Real.log (5/2)*5 =
          (3-5*Real.log (5/2))+t*(-(6/5)) by dsimp [t]; ring,Real.exp_add]
      change _ ≤ 1-A*Real.exp (t*(-(6/5)))-4/d
      rw [show 4/d=(4/25)*t by dsimp [t]; ring]
      linarith only [hcost,ht1]
    · simp only [if_neg hq1024]
      have hqR : (1024:ℝ) ≤ q := by exact_mod_cast (show 1024≤q by omega)
      have herr : 4/((q:ℝ)-7) ≤ 1/250 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      rw [show (2:ℝ)*(5/2-1)-Real.log (5/2)*5=3-5*Real.log (5/2) by ring]
      change _ ≤ 1-A-4/((q:ℝ)-7)
      linarith only [hA,herr]

end
end TwinJacobsthal.Pass98
