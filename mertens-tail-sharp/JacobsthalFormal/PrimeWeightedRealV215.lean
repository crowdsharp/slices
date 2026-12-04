import JacobsthalFormal.PrimeWeightedLowerCoreV224
import JacobsthalFormal.PrimePowerUpperCertificateV215
import JacobsthalFormal.SupportAbelBoundsV215
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- The log-weighted prime measure, including the prime two. -/
def primeLogWeight (p : ℕ) : ℝ := if p.Prime then Real.log (p:ℝ)/(p:ℝ) else 0

theorem primeLogWeight_cumulative (t : ℝ) :
    supportCumulative primeLogWeight t =
      ∑ p ∈ (Finset.range (⌊t⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ) := by
  simp only [supportCumulative, primeLogWeight, Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_Icc, Finset.mem_range]
  omega

/-- No rounding loss remains: the positive Stirling endpoint absorbs the floor gap. -/
theorem primeLogWeight_cumulative_lower {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t - 1 - (primePowerCorrection m+primePowerTailPotential m) ≤
      supportCumulative primeLogWeight t := by
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hnR : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
  have ht0 : 0<t := by linarith
  have h := prime_weighted_sum_lower_uniform hm ⌊t⌋₊ hn
  have hl := Real.log_le_sub_one_of_pos (div_pos ht0 hnR)
  rw [Real.log_div ht0.ne' hnR.ne'] at hl
  have hf : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one t
  have hg : t/(⌊t⌋₊:ℝ)-1 ≤ 1/(⌊t⌋₊:ℝ) := by
    apply (le_div_iff₀ hnR).mpr
    have he : (t/(⌊t⌋₊:ℝ)-1)*(⌊t⌋₊:ℝ)=t-(⌊t⌋₊:ℝ) := by field_simp
    rw [he]
    linarith
  rw [primeLogWeight_cumulative]
  linarith

theorem primeLogWeight_cumulative_upper {t : ℝ} (ht : 36288 ≤ t) :
    supportCumulative primeLogWeight t ≤ Real.log t - 337/1000 := by
  have hn : 36288 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hn0 : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
  have h := prime_weighted_sum_upper_tail hn
  have hl := Real.log_le_log hn0 (Nat.floor_le (by linarith : 0 ≤ t))
  rw [primeLogWeight_cumulative]
  linarith

def primeLogTailWidth (m : ℕ) : ℝ := 663/1000+primePowerCorrection m+primePowerTailPotential m

/-- Global comparison for increasing weights, with a tunable elementary error. -/
theorem primeLogWeighted_upper_increasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*primeLogWeight k) ≤
      (∫ t in a..b, f t/t) + primeLogTailWidth m*f b := by
  have hlog : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).differentiableAt
  have hdlog : ContinuousOn (deriv Real.log) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).deriv
  have h := support_abel_upper_increasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hlog hdf hdlog hfa hfb hinc
    (fun t ht => by have h := primeLogWeight_cumulative_lower hm (show 1≤t by linarith [ht.1]); linarith)
    (by have h := primeLogWeight_cumulative_upper (ha.trans hab); linarith)
  convert h using 1
  simp only [Real.deriv_log, mul_one_div, primeLogTailWidth]
  congr 1 <;> ring

theorem primeLogWeighted_upper_decreasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*primeLogWeight k) ≤
      (∫ t in a..b, f t/t) + primeLogTailWidth m*f a := by
  have hlog : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).differentiableAt
  have hdlog : ContinuousOn (deriv Real.log) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).deriv
  have h := support_abel_upper_decreasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hlog hdf hdlog hfa hfb hdec
    (fun t ht => by have h := primeLogWeight_cumulative_upper (ha.trans ht.1); linarith)
    (by have h := primeLogWeight_cumulative_lower hm (show 1≤a by linarith); linarith)
  convert h using 1
  simp only [Real.deriv_log, mul_one_div, primeLogTailWidth]
  congr 1 <;> ring
end
end JacobsthalFormal
