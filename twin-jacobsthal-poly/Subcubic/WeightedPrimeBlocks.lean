import Oppermann.WeightedPrimeSums

/-! Weighted reciprocal-prime bounds on arbitrary exponent subintervals.
The cutoff remains X^(1/k), with each lower-endpoint error retained. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

noncomputable def reciprocalBlockBound (X k a b : ℝ) : ℝ :=
  Real.log (b/a)-k*(b-a)+5/(a*Real.log X)^3*(1-k*a)
noncomputable def rationalBlockBound (X A k a b : ℝ) : ℝ :=
  (Real.log (b/a)+(A*k-1)*Real.log ((A-b)/(A-a)))/A+
    5/(a*Real.log X)^3*((1-k*a)/(A-a))

theorem reciprocalWeight_rpow {X k a : ℝ} (hX : 1 < X) (hk : k ≠ 0) :
    reciprocalWeight (X^(1/k)) (X^a) = 1-k*a := by
  rw [reciprocalWeight, Real.log_rpow (by linarith : 0 < X),
    Real.log_rpow (by linarith : 0 < X)]
  field_simp [(Real.log_pos hX).ne',hk]
  <;> ring

theorem reciprocal_block_integral {X k a b : ℝ}
    (hX : 1 < X) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in (X^a)..(X^b), reciprocalWeight (X^(1/k)) t/(t*Real.log t)) =
      Real.log (b/a)-k*(b-a) := by
  have hy := Real.one_lt_rpow hX (one_div_pos.mpr hk)
  have he := Real.rpow_le_rpow_of_exponent_le hX.le hab
  have haX := Real.one_lt_rpow hX ha
  have ht (t : ℝ) (ht : t ∈ Icc (X^a) (X^b)) : 1 < t := haX.trans_le ht.1
  have hc : ContinuousOn (fun t => reciprocalWeight (X^(1/k)) t/(t*Real.log t))
      (Icc (X^a) (X^b)) := by
    have hlog : ContinuousOn Real.log (Icc (X^a) (X^b)) :=
      fun t ht' => (Real.continuousAt_log (by linarith [ht t ht'] : t ≠ 0)).continuousWithinAt
    exact (continuousOn_const.sub (hlog.div_const _)).div
      (continuousOn_id.mul hlog)
      (fun t ht' => mul_ne_zero (by linarith [ht t ht']) (Real.log_pos (ht t ht')).ne')
  have hd : ∀ t ∈ uIcc (X^a) (X^b), HasDerivAt (reciprocalPrimitive (X^(1/k)))
      (reciprocalWeight (X^(1/k)) t/(t*Real.log t)) t := by
    rw [uIcc_of_le he]
    exact fun t ht' => hasDerivAt_reciprocalPrimitive hy (ht t ht')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc he)]
  dsimp [reciprocalPrimitive]
  simp only [Real.log_rpow (by linarith : 0 < X)]
  have hL := Real.log_pos hX
  have hb := ha.trans_le hab
  rw [Real.log_mul hb.ne' hL.ne', Real.log_mul ha.ne' hL.ne', Real.log_div hb.ne' ha.ne']
  field_simp [hL.ne',hk.ne']
  <;> ring

theorem reciprocal_prime_block_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X k a b : ℝ} (hX : 1 < X) (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ 1/k) (hz : 1000 < X^a) :
    (∑ p ∈ primeWindow (X^a) (X^b), logWeight (X^(1/k)) p/p) ≤
      reciprocalBlockBound X k a b := by
  have hxp : 0 < X := by linarith
  have hy := Real.one_lt_rpow hX (one_div_pos.mpr hk)
  have hby := Real.rpow_le_rpow_of_exponent_le hX.le hb
  have ht (t : ℝ) (ht : t ∈ Icc (X^a) (X^b)) : 0 < t :=
    (Real.rpow_pos_of_pos hxp a).trans_le ht.1
  have h := nonnegative_weighted_prime_bound hgreaves hprime hz
    (Real.rpow_lt_rpow_of_exponent_lt hX hab)
    (fun t ht' => reciprocalWeight_nonneg hy (ht t ht') (ht'.2.trans hby))
    (fun t ht' u hu htu => (strictAntiOn_reciprocalWeight hy).antitoneOn
      (ht t ht') (ht u hu) htu)
    (fun t ht' => hasDerivAt_reciprocalWeight (y := X^(1/k)) (ht t ht'))
    (((continuousOn_id.inv₀ (fun t ht' => (ht t ht').ne')).div_const _).neg)
  rw [reciprocal_block_integral hX hk ha hab.le,
    reciprocalWeight_rpow hX hk.ne', Real.log_rpow hxp] at h
  exact h

theorem upper_weighted_prime_block_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X A k a b : ℝ} (hX : 1 < X) (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ 1/k) (hA : 1/k < A) (hz : 1000 < X^a) :
    (∑ p ∈ primeWindow (X^a) (X^b), upperSieveWeight X A k p/p) ≤
      (Real.log (b/a)+(A*k-1)*Real.log ((A-b)/(A-a)))/(A*Real.log X)+
        5/(a*Real.log X)^3*((1-k*a)/((A-a)*Real.log X)) := by
  have hxp : 0 < X := by linarith
  have hby := Real.rpow_le_rpow_of_exponent_le hX.le hb
  have ht (t : ℝ) (ht : t ∈ Icc (X^a) (X^b)) : 0 < t :=
    (Real.rpow_pos_of_pos hxp a).trans_le ht.1
  have h := nonnegative_weighted_prime_bound hgreaves hprime hz
    (Real.rpow_lt_rpow_of_exponent_lt hX hab)
    (fun t ht' => upperSieveWeight_nonneg hX hk hA (ht t ht') (ht'.2.trans hby))
    (fun t ht' u hu htu => (strictAntiOn_upperSieveWeight hX hk hA).antitoneOn
      ⟨ht'.1,ht'.2.trans hby⟩ ⟨hu.1,hu.2.trans hby⟩ htu)
    (fun t ht' => hasDerivAt_upperSieveWeight hX hk.ne' (ht t ht')
      ((logRatio_mem_Icc hX ht').2.trans_lt (hb.trans_lt hA)))
    (continuousOn_upperSieveWeightDeriv hX (hb.trans_lt hA))
  rwa [weighted_log_integral hX hk.ne' ha hab.le (hb.trans_lt hA),
    upperSieveWeight_lower_endpoint hX hk.ne', Real.log_rpow hxp] at h

theorem rational_prime_block_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X A k a b : ℝ} (hX : 1 < X) (hk : 0 < k) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ 1/k) (hA : 1/k < A) (hz : 1000 < X^a) :
    (∑ p ∈ primeWindow (X^a) (X^b),
      logWeight (X^(1/k)) p/((p : ℝ)*(A-logRatio X p))) ≤
      rationalBlockBound X A k a b := by
  have h := mul_le_mul_of_nonneg_left
    (upper_weighted_prime_block_bound hgreaves hprime hX hk ha hab hb hA hz)
    (Real.log_pos hX).le
  rw [Finset.mul_sum] at h
  have he : ∀ p ∈ primeWindow (X^a) (X^b),
      Real.log X*(upperSieveWeight X A k p/p) =
        logWeight (X^(1/k)) p/((p : ℝ)*(A-logRatio X p)) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
    have hpA := (logRatio_mem_Icc hX
      ⟨(mem_primeWindow.mp hp).2.1,(mem_primeWindow.mp hp).2.2.le⟩).2.trans_lt (hb.trans_lt hA)
    have hwgt : logWeight (X^(1/k)) p = 1-k*logRatio X p := by
      dsimp [logWeight,logRatio]
      rw [Real.log_rpow (by linarith : 0 < X)]
      field_simp [(Real.log_pos hX).ne',hk.ne']
      <;> ring
    rw [upperSieveWeight_eq_betaWeight hX hk.ne' hp0,hwgt]
    dsimp [betaWeight]
    field_simp [(Real.log_pos hX).ne',hp0.ne',(sub_pos.mpr hpA).ne']
    <;> ring
  simp_rw [Finset.sum_congr rfl he] at h
  convert h using 1
  dsimp [rationalBlockBound]
  field_simp [(Real.log_pos hX).ne',ha.ne',
    ((one_div_pos.mpr hk).trans hA).ne',(sub_pos.mpr (hab.trans_le hb |>.trans hA)).ne']
  <;> ring

end Subcubic
