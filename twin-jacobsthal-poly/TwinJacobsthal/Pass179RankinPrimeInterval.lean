import TwinJacobsthal.Pass179RankinPrimePage0
import TwinJacobsthal.Pass179RankinPrimePage1
import TwinJacobsthal.Pass179RankinPrimePage2
import TwinJacobsthal.Pass179RankinPrimePage3
import Mathlib.Data.Complex.ExponentialBounds

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
noncomputable section

theorem rankin_prime_boxes_checked : PrimeLogRowsChecked rankinBlocks :=
  (primeIndexPage0.append primeIndexPage1).append (primeIndexPage2.append primeIndexPage3)

def RankinFiniteScale (n x : ℕ) : Prop :=
  let L := Real.log (n:ℝ)
  let u := Real.log (x:ℝ)
  (L^4*(Real.log (Real.log L))^2/(Real.log L)^4)*(496/1000) ≤
    ((x:ℝ)/n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4

private theorem finite_scale_from_box {b : RankinBox} {lo hi n x : ℕ}
    (hcert : checkPrimeLogBox b lo hi = true) (hlog : checkRankinLogs b = true)
    (hidx : PrimeIndexBoxBounds b lo n x) (hreal : RankinRealBounds b)
    (hN : 10^25 ≤ n) (ha : logEndpoint (RankinBox.lna1e7 b) ≤ Real.log n) (hb : Real.log n ≤ logEndpoint (RankinBox.lnb1e7 b)) :
    RankinFiniteScale n x := by
  let L := Real.log (n:ℝ)
  let u := Real.log (x:ℝ)
  let f := rankinIndexFactorLo b lo
  have hq (k : ℕ) : 0 ≤ (q6 k:ℝ) := by unfold q6; positivity
  have hLg (m : ℕ) : (q7 m:ℝ) = logEndpoint m := by norm_num [q7,logEndpoint]
  have hL : 3 ≤ L := by
    have hn : (10:ℝ)^25 ≤ (n:ℝ) := by exact_mod_cast hN
    have h := rankin_first_endpoint_le_log_power.trans (Real.log_le_log (by positivity) hn)
    norm_num [logEndpoint] at h
    linarith only [h]
  have h₁ : 1 < Real.log L := (Real.lt_log_iff_exp_lt (by linarith only [hL])).mpr
    (Real.exp_one_lt_d9.trans_le (by linarith only [hL]))
  have ⟨hl₂,_,hh₃⟩ := rankin_logs_of_check hlog ha hb
  have hll : 0 < (q6 (RankinBox.ln2a b):ℝ) := by
    have h : 0 < q6 (RankinBox.ln2a b) := (of_decide_eq_true hlog : 0 < q6 (RankinBox.ln2a b) ∧ _).1
    exact_mod_cast h
  have hdlog : 0 ≤ Real.log (Real.log L) := Real.log_nonneg h₁.le
  have hDen : L^4*(Real.log (Real.log L))^2/(Real.log L)^4 ≤
      (q7 (RankinBox.lnb1e7 b):ℝ)^4*(q6 (RankinBox.ln3b b):ℝ)^2/(q6 (RankinBox.ln2a b):ℝ)^4 := by
    have hB : L ≤ (q7 (RankinBox.lnb1e7 b):ℝ) := (by rw [hLg]; exact hb)
    exact div_le_div₀ (by positivity)
      (mul_le_mul (pow_le_pow_left₀ (by linarith only [hL]) hB 4)
        (pow_le_pow_left₀ hdlog hh₃ 2) (sq_nonneg _) (by positivity))
      (pow_pos hll _) (pow_le_pow_left₀ hll.le hl₂ _)
  obtain ⟨h2lo,h2hi⟩ := hreal.logL1 hidx.log_lower hidx.log_upper
  obtain ⟨h3lo,_⟩ := hreal.logL2 h2lo h2hi
  simp only [checkPrimeLogBox,Bool.and_assoc,Bool.and_eq_true,decide_eq_true_eq] at hcert
  obtain ⟨⟨_,_,_,_,_,_,hpos,hp₁,hp₂⟩,_,_,_,_,_⟩ := hcert
  have hF : 0 ≤ (f:ℝ) := by
    have ht : 0 ≤ f := mul_nonneg (by norm_num) hpos
    exact_mod_cast ht
  have hp₁' : 0 < (q6 (RankinBox.L1lo b):ℝ) := by exact_mod_cast hp₁
  have hp₂' : 0 < (q6 (RankinBox.L2lo b):ℝ) := by exact_mod_cast hp₂
  have hNum : (f:ℝ)*(q6 (RankinBox.L1lo b):ℝ)^3*(q6 (RankinBox.L3lo b):ℝ)^2/(q6 (RankinBox.L2hi b):ℝ)^4 ≤
      ((x:ℝ)/n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 := by
    have h2pos : 0 < Real.log u := hp₂'.trans_le h2lo
    have hnum := mul_le_mul (mul_le_mul hidx.ratio_lower
      (pow_le_pow_left₀ hp₁'.le hidx.log_lower 3) (pow_nonneg hp₁'.le 3) (hF.trans hidx.ratio_lower))
      (pow_le_pow_left₀ (hq _) h3lo 2) (sq_nonneg _)
      (mul_nonneg (hF.trans hidx.ratio_lower) (pow_nonneg (hp₁'.le.trans hidx.log_lower) 3))
    exact div_le_div₀ (by positivity) hnum (pow_pos h2pos 4) (pow_le_pow_left₀ h2pos.le h2hi 4)
  have hBridge : ((q7 (RankinBox.lnb1e7 b):ℝ)^4*(q6 (RankinBox.ln3b b):ℝ)^2/(q6 (RankinBox.ln2a b):ℝ)^4)*(496/1000) ≤
      (f:ℝ)*(q6 (RankinBox.L1lo b):ℝ)^3*(q6 (RankinBox.L3lo b):ℝ)^2/(q6 (RankinBox.L2hi b):ℝ)^4 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (pow_pos hll _) (pow_pos (hp₂'.trans_le (h2lo.trans h2hi)) _)).mpr
    have h := (Rat.cast_le (K := ℝ)).mpr hidx.scale_test
    push_cast at h
    convert h using 1 <;> ring
  exact ((mul_le_mul_of_nonneg_right hDen (by norm_num)).trans hBridge).trans hNum

/-- The finite cells and both endpoint logarithms now apply directly to the
prime at the integer half-index under the two prime-index inequalities. -/
theorem rankin_finite_scale_of_half_index {n x : ℕ} (hn : 10^25 ≤ n) (hU : Real.log (n:ℝ) ≤ 600)
    (hp₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hp₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ)))) :
    ∃ b : RankinBox, RankinRealBounds b ∧ (q6 (RankinBox.L1lo b):ℝ) ≤ Real.log x ∧
      Real.log x ≤ (q6 (RankinBox.L1hi b):ℝ) ∧ RankinFiniteScale n x := by
  have hnR : (10:ℝ)^25 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨block,hm,k,b,hb,ha,hb',_,_,_,hreal⟩ := rankin_box_with_real_bounds
    (Real.log_le_log (by positivity) hnR) hU
  obtain ⟨lo,hi,hcert⟩ := rankin_prime_boxes_checked block hm k b hb
  have hlog := rankin_logs_checked block hm k b hb
  have hidx := prime_index_of_box hcert hn ha hb' hp₀ hp₁
  exact ⟨b,hreal,hidx.log_lower,hidx.log_upper,finite_scale_from_box hcert hlog hidx hreal hn ha hb'⟩

end
end TwinJacobsthal.Pass179
