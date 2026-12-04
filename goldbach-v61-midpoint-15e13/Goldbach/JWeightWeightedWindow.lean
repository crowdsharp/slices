import Goldbach.WindowAbel
import Goldbach.JWeightPrimeWindow

/-! Weighted J-prime windows compared with the density 2/(t log t).
Uniform reciprocal-prime bounds remain explicit analytic hypotheses. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

def primeJCoefficient (n : ℕ) : ℝ := if n.Prime then LogDP.jWeight n else 0

def weightedJWindow (z U : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primeJWindow z U, LogDP.jWeight p * f p

theorem primeJWindow_eq_filtered_prefix (z U : ℝ) :
    primeJWindow z U = (Finset.Icc 0 ⌊U⌋₊).filter (fun (p : ℕ) => z ≤ (p : ℝ) ∧ p.Prime) := by
  ext p
  simp only [primeJWindow, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le, Nat.zero_le, true_and]
  tauto

theorem cumulative_primeJ_eq (z U : ℝ) :
    WindowAbel.cumulative primeJCoefficient z U = firstMass (primeJWindow z U) LogDP.jWeight := by
  unfold WindowAbel.cumulative AbelTail.partialSum WindowAbel.cutCoeff primeJCoefficient firstMass
  rw [primeJWindow_eq_filtered_prefix, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hz : z ≤ (p : ℝ) <;> by_cases hp : p.Prime <;> simp [hz,hp]

theorem weighted_primeJ_eq (z U : ℝ) (f : ℝ → ℝ) :
    WindowAbel.weighted primeJCoefficient f z U = weightedJWindow z U f := by
  unfold WindowAbel.weighted AbelTail.partialSum WindowAbel.cutCoeff primeJCoefficient weightedJWindow
  rw [primeJWindow_eq_filtered_prefix, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hz : z ≤ (p : ℝ) <;> by_cases hp : p.Prime <;> simp [hz,hp,mul_comm]

def jWindowModel (z t : ℝ) : ℝ := 2*(Real.log (Real.log t)-Real.log (Real.log z))

theorem jWindowModel_self (z : ℝ) : jWindowModel z z = 0 := by simp [jWindowModel]

theorem jWindowModel_eq_log_ratio {z t : ℝ} (hz : 1 < z) (ht : 1 < t) :
    jWindowModel z t = 2*Real.log (Real.log t/Real.log z) := by
  rw [Real.log_div (ne_of_gt (Real.log_pos ht)) (ne_of_gt (Real.log_pos hz))]
  rfl

theorem hasDerivAt_jWindowModel (z : ℝ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (jWindowModel z) (2/(t*Real.log t)) t := by
  have ht0 : 0 < t := by linarith
  convert (((Real.hasDerivAt_log (ne_of_gt ht0)).log (ne_of_gt (Real.log_pos ht))).sub_const
    (Real.log (Real.log z))).const_mul 2 using 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

theorem continuousOn_jWindowDensity {z U : ℝ} (hz : 1 < z) :
    ContinuousOn (fun t : ℝ => 2/(t*Real.log t)) (Icc z U) := by
  have ht0 : ∀ t ∈ Icc z U, 0 < t := fun t ht => lt_trans (by norm_num) (hz.trans_le ht.1)
  have hl := continuousOn_id.log (fun t ht => ne_of_gt (ht0 t ht))
  exact continuousOn_const.div (continuousOn_id.mul hl)
    (fun t ht => mul_ne_zero (ne_of_gt (ht0 t ht)) (ne_of_gt (Real.log_pos (hz.trans_le ht.1))))

theorem integral_jWindowDensity {z U : ℝ} (hz : 1 < z) (hzU : z ≤ U) :
    (∫ t in z..U, 2/(t*Real.log t)) = jWindowModel z U := by
  have hi : IntervalIntegrable (fun t : ℝ => 2/(t*Real.log t)) volume z U :=
    ((continuousOn_jWindowDensity hz).mono (by rw [uIcc_of_le hzU])).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_jWindowModel z (hz.trans_le
      (by simpa only [uIcc_of_le hzU] using ht : t ∈ Icc z U).1)) hi
  simpa only [jWindowModel_self, sub_zero] using he

/-- A decreasing nonnegative weight transfers a uniform window discrepancy
with the exact one-coordinate factor f(z). -/
theorem weightedJWindow_error_of_discrepancy {z U ε : ℝ} (hz : 1 < z) (hzU : z ≤ U)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc z U, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc z U))
    (hfb : 0 ≤ f U) (hneg : ∀ t ∈ Icc z U, f' t ≤ 0)
    (herr : ∀ t ∈ Icc z U, |firstMass (primeJWindow z t) LogDP.jWeight-jWindowModel z t| ≤ ε) :
    |weightedJWindow z U f - (∫ t in z..U, f t*(2/(t*Real.log t)))| ≤ ε*f z := by
  have h := WindowAbel.weighted_error_le_left primeJCoefficient (by linarith : 0 ≤ z) hzU hf
    (fun t ht => hasDerivAt_jWindowModel z (hz.trans_le ht.1)) hf'
    (continuousOn_jWindowDensity hz) (jWindowModel_self z) hfb hneg
    (fun t ht => by simpa only [cumulative_primeJ_eq] using herr t ht)
  simpa only [weighted_primeJ_eq] using h

/-- The actual reciprocal-prime envelope supplies every cumulative-window premise. -/
theorem weightedJWindow_error_of_reciprocal_envelope {z U C : ℝ} (hz : 3 < z) (hzU : z ≤ U)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc z U, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc z U))
    (hfb : 0 ≤ f U) (hneg : ∀ t ∈ Icc z U, f' t ≤ 0)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |weightedJWindow z U f - (∫ t in z..U, f t*(2/(t*Real.log t)))| ≤ jWeightLogError z*f z := by
  apply weightedJWindow_error_of_discrepancy (by linarith : 1 < z) hzU hf hf' hfb hneg
  intro t ht
  rw [jWindowModel_eq_log_ratio (by linarith : 1 < z) (by linarith [ht.1] : 1 < t)]
  exact primeJWindow_log_discrepancy hz ht.1 (hRS z ⟨le_rfl,hzU⟩) (hRS t ht)

theorem weightedJWindow_const (z U K : ℝ) :
    weightedJWindow z U (fun _ => K) = K*firstMass (primeJWindow z U) LogDP.jWeight := by
  simp only [weightedJWindow, firstMass, Finset.mul_sum, mul_comm]

end ArithmeticSupports
end Goldbach
