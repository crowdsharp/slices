import Subcubic.Wheel210LargePrime
import Oppermann.WeightedPrimeSums

/-! The logarithmic prime sum, including both large-prime endpoints.
Only the existing published prime-input propositions are used. -/
namespace Subcubic.Wheel210
open Oppermann
open scoped BigOperators

noncomputable def subtractionWeight (W t : ℝ) : ℝ :=
  Real.log W - Real.log t + 35/8

noncomputable def logarithmicPrimeBound (W z V : ℝ) : ℝ :=
  (Real.log W+35/8)*(Real.log (Real.log W)-Real.log (Real.log z)) -
    Real.log W+Real.log z + V/(Real.log z)^3*subtractionWeight W z

theorem subtractionWeight_nonneg {W t : ℝ} (ht : 0 < t) (htW : t ≤ W) :
    0 ≤ subtractionWeight W t := by
  have h := Real.log_le_log ht htW
  unfold subtractionWeight
  linarith

theorem subtractionWeight_antitone {W a b : ℝ} (ha : 0 < a) :
    AntitoneOn (subtractionWeight W) (Set.Icc a b) := by
  intro t ht u hu htu
  have h := Real.log_le_log (ha.trans_le ht.1) htu
  unfold subtractionWeight
  linarith

theorem subtractionWeight_hasDerivAt {W t : ℝ} (ht : 0 < t) :
    HasDerivAt (subtractionWeight W) (-t⁻¹) t := by
  unfold subtractionWeight
  exact ((Real.hasDerivAt_log ht.ne').const_sub (Real.log W)).add_const (35/8)

theorem subtractionWeight_integral {W z : ℝ} (hz : 1 < z) (hzW : z ≤ W) :
    (∫ t in z..W, subtractionWeight W t/(t*Real.log t)) =
      (Real.log W+35/8)*(Real.log (Real.log W)-Real.log (Real.log z)) -
        Real.log W+Real.log z := by
  have ht (t : ℝ) (h : t ∈ Set.Icc z W) : 1 < t := hz.trans_le h.1
  have hcLog : ContinuousOn Real.log (Set.Icc z W) :=
    fun t h => (Real.continuousAt_log (by linarith [ht t h] : t ≠ 0)).continuousWithinAt
  have hc : ContinuousOn (fun t => subtractionWeight W t/(t*Real.log t)) (Set.Icc z W) := by
    exact ((continuousOn_const.sub hcLog).add continuousOn_const).div
      (continuousOn_id.mul hcLog) (fun t h => mul_ne_zero (by linarith [ht t h]) (Real.log_pos (ht t h)).ne')
  have hd : ∀ t ∈ Set.uIcc z W, HasDerivAt
      (fun t => (Real.log W+35/8)*Real.log (Real.log t)-Real.log t)
      (subtractionWeight W t/(t*Real.log t)) t := by
    intro t h
    rw [Set.uIcc_of_le hzW] at h
    have ht0 : t ≠ 0 := by linarith [ht t h]
    have hL := (Real.log_pos (ht t h)).ne'
    convert ((hasDerivAt_logLog (ht t h)).const_mul (Real.log W+35/8)).sub (Real.hasDerivAt_log ht0) using 1
    unfold subtractionWeight logDensity
    field_simp
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hzW)]
  ring

theorem logarithmic_prime_sum_half_open (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ} (hz : 1000 < z) (hzW : z < W) :
    (∑ p ∈ primeWindow z W, subtractionWeight W p/p) ≤ logarithmicPrimeBound W z 5 := by
  have h := nonnegative_weighted_prime_bound hgreaves hprime hz hzW
    (fun t ht => subtractionWeight_nonneg (by linarith [ht.1]) ht.2)
    (subtractionWeight_antitone (W := W) (by linarith : 0 < z))
    (fun t ht => subtractionWeight_hasDerivAt (by linarith [ht.1]))
    ((continuousOn_id.inv₀ (fun t ht => by change t ≠ 0; linarith [ht.1])).neg)
  rw [subtractionWeight_integral (by linarith : 1 < z) hzW.le] at h
  exact h

theorem logarithmicPrimeBound_continuousAt {W : ℝ} (hW : 1 < W) (z V : ℝ) :
    ContinuousAt (fun Y => logarithmicPrimeBound Y z V) W := by
  have hc : ContinuousAt Real.log W := Real.continuousAt_log (by linarith)
  have hcc := hc.log (Real.log_pos hW).ne'
  exact (((((hc.add continuousAt_const).mul (hcc.sub continuousAt_const)).sub hc).add
    continuousAt_const).add (continuousAt_const.mul ((hc.sub continuousAt_const).add continuousAt_const)))

/-- Passing to upper endpoints above W retains a possible prime at W. -/
theorem logarithmic_prime_sum_closed (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {W z : ℝ} (hz : 1000 < z) (hzW : z ≤ W) :
    (∑ p ∈ largePrimes W z, subtractionWeight W p/p) ≤ logarithmicPrimeBound W z 5 := by
  have hW0 : 0 ≤ W := by linarith
  have hb : ∀ Y, W < Y →
      (∑ p ∈ largePrimes W z, subtractionWeight W p/p) ≤ logarithmicPrimeBound Y z 5 := by
    intro Y hWY
    have hsub : largePrimes W z ⊆ primeWindow z Y := by
      intro p hp
      obtain ⟨hpp,hpz,hpW⟩ := (mem_largePrimes hW0).mp hp
      exact mem_primeWindow.mpr ⟨hpp,hpz,hpW.trans_lt hWY⟩
    apply le_trans _ (logarithmic_prime_sum_half_open hgreaves hprime hz (hzW.trans_lt hWY))
    calc
      _ ≤ ∑ p ∈ largePrimes W z, subtractionWeight Y p/p := by
        apply Finset.sum_le_sum
        intro p hp
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
        have h := Real.log_le_log (by linarith : 0 < W) hWY.le
        unfold subtractionWeight
        linarith
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hnot
        have hh := mem_primeWindow.mp hp
        exact div_nonneg (subtractionWeight_nonneg (by exact_mod_cast hh.1.pos) hh.2.2.le) (Nat.cast_nonneg p)
  have htend : Filter.Tendsto (fun Y => logarithmicPrimeBound Y z 5)
      (nhdsWithin W (Set.Ioi W)) (nhds (logarithmicPrimeBound W z 5)) :=
    (logarithmicPrimeBound_continuousAt (by linarith : 1 < W) z 5).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (x := nhdsWithin W (Set.Ioi W)) htend
    (Filter.eventually_of_mem self_mem_nhdsWithin hb)

end Subcubic.Wheel210
