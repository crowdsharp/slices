import Goldbach.PrimeWindowSteps
import Goldbach.HigherOrderJ0

/-! The actual discontinuous J0 cofactor is a finite positive step sum.
This proves its one-coordinate discrepancy bound without smoothness premises. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

theorem J0_step_cutoff_ge {W z : ℝ} (hW : 0 ≤ W) (hz : 0 < z)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊W/z⌋₊) : z ≤ W/(n : ℝ) := by
  have hn1 := (Finset.mem_Icc.mp hn).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle := (Nat.le_floor_iff (div_nonneg hW hz.le)).mp (Finset.mem_Icc.mp hn).2
  apply (le_div_iff₀ hn0).mpr
  simpa only [mul_comm] using (le_div_iff₀ hz).mp hle

theorem J0_step_filter {W z t : ℝ} (hW : 0 ≤ W) (hz : 0 < z) (hzt : z ≤ t) :
    (Finset.Icc 1 ⌊W/z⌋₊).filter (fun (n : ℕ) => t ≤ W/(n : ℝ)) =
      Finset.Icc 1 ⌊W/t⌋₊ := by
  have ht : 0 < t := hz.trans_le hzt
  have hwt := div_nonneg hW ht.le
  have hfloor := Nat.floor_mono (div_le_div_of_nonneg_left hW hz hzt)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1,_⟩,hcut⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ⟨hn1,(Nat.le_floor_iff hwt).mpr ?_⟩
    apply (le_div_iff₀ ht).mpr
    simpa only [mul_comm] using (le_div_iff₀ hn0).mp hcut
  · rintro ⟨hn1,hnf⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ⟨⟨hn1,hnf.trans hfloor⟩,(le_div_iff₀ hn0).mpr ?_⟩
    simpa only [mul_comm] using (le_div_iff₀ ht).mp ((Nat.le_floor_iff hwt).mp hnf)

/-- The finite support is determined at the left endpoint; all later jumps
are represented by closed upper steps with cutoff W/n. -/
theorem J0_step_representation {W z t : ℝ} (hW : 0 ≤ W) (hz : 0 < z) (hzt : z ≤ t) :
    J0Inclusive (W/t) = stepKernel (Finset.Icc 1 ⌊W/z⌋₊)
      TwinJacobsthal.gContourArithmetic (fun n => W/(n : ℝ)) t := by
  simp only [stepKernel, upperStep, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, J0_step_filter hW hz hzt]
  rfl

theorem weighted_J0_eq_steps {W z U : ℝ} (hW : 0 ≤ W) (hz : 0 < z) (hzu : z ≤ U) :
    weightedJWindow z U (fun t => J0Inclusive (W/t)) =
      weightedJWindow z U (stepKernel (Finset.Icc 1 ⌊W/z⌋₊)
        TwinJacobsthal.gContourArithmetic (fun n => W/(n : ℝ))) := by
  apply Finset.sum_congr rfl
  intro p hp
  dsimp only
  rw [J0_step_representation hW hz ((mem_primeJWindow (hz.le.trans hzu)).mp hp).2.1]

theorem J0_cofactor_integrable {W z U : ℝ} (hW : 0 ≤ W) (hz : 1 < z) (hzu : z ≤ U) :
    IntervalIntegrable (fun t => J0Inclusive (W/t)*jDensity t) volume z U := by
  have h := stepKernel_mul_integrable (Finset.Icc 1 ⌊W/z⌋₊)
    TwinJacobsthal.gContourArithmetic (fun n => W/(n : ℝ)) hz hzu
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hzu] at h ⊢
  apply h.congr_fun _ measurableSet_Icc
  intro t ht
  dsimp only
  rw [J0_step_representation hW (by linarith : 0 < z) ht.1]

theorem integral_J0_eq_steps {W z U : ℝ} (hW : 0 ≤ W) (hz : 0 < z) (hzu : z ≤ U) :
    (∫ t in z..U, J0Inclusive (W/t)*jDensity t) =
      ∫ t in z..U, stepKernel (Finset.Icc 1 ⌊W/z⌋₊)
        TwinJacobsthal.gContourArithmetic (fun n => W/(n : ℝ)) t*jDensity t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have htz := (by simpa only [uIcc_of_le hzu] using ht : t ∈ Icc z U).1
  dsimp only
  rw [J0_step_representation hW hz htz]

theorem weighted_J0_window_exact {W z U : ℝ} (hW : 0 ≤ W) (hz : 0 < z) (hzu : z ≤ U) :
    weightedJWindow z U (fun t => J0Inclusive (W/t)) =
      ∑ n ∈ Finset.Icc 1 ⌊W/z⌋₊, TwinJacobsthal.gContourArithmetic n *
        firstMass (primeJWindow z (min U (W/(n : ℝ)))) LogDP.jWeight := by
  rw [weighted_J0_eq_steps hW hz hzu, weighted_stepKernel]
  apply Finset.sum_congr rfl
  intro n hn
  rw [weighted_upperStep hz.le hzu (J0_step_cutoff_ge hW hz hn)]

theorem integral_J0_window_exact {W z U : ℝ} (hW : 0 ≤ W) (hz : 1 < z) (hzu : z ≤ U) :
    (∫ t in z..U, J0Inclusive (W/t)*jDensity t) =
      ∑ n ∈ Finset.Icc 1 ⌊W/z⌋₊, TwinJacobsthal.gContourArithmetic n *
        jWindowModel z (min U (W/(n : ℝ))) := by
  rw [integral_J0_eq_steps hW (by linarith : 0 < z) hzu, integral_stepKernel _ _ _ hz hzu]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_upperStep hz hzu (J0_step_cutoff_ge hW (by linarith : 0 < z) hn)]

/-- The exact J0 kernel, including all jumps, costs epsilon*J0(W/z). -/
theorem J0_cofactor_error_of_discrepancy {W z U ε : ℝ}
    (hW : 0 ≤ W) (hz : 1 < z) (hzu : z ≤ U)
    (herr : ∀ t ∈ Icc z U, |firstMass (primeJWindow z t) LogDP.jWeight-jWindowModel z t| ≤ ε) :
    |weightedJWindow z U (fun t => J0Inclusive (W/t))-
      (∫ t in z..U, J0Inclusive (W/t)*jDensity t)| ≤ ε*J0Inclusive (W/z) := by
  have hz0 : 0 < z := by linarith
  rw [weighted_J0_eq_steps hW hz0 hzu, integral_J0_eq_steps hW hz0 hzu,
    J0_step_representation hW hz0 le_rfl]
  exact stepKernel_error _ _ _ hz hzu (fun n _ => gArithmetic_nonneg n)
    (fun _ hn => J0_step_cutoff_ge hW hz0 hn) herr

theorem J0_cofactor_error_of_reciprocal_envelope {W z U C : ℝ}
    (hW : 0 ≤ W) (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |weightedJWindow z U (fun t => J0Inclusive (W/t))-
      (∫ t in z..U, J0Inclusive (W/t)*jDensity t)| ≤ jWeightLogError z*J0Inclusive (W/z) := by
  apply J0_cofactor_error_of_discrepancy hW (by linarith : 1 < z) hzu
  intro t ht
  rw [jWindowModel_eq_log_ratio (by linarith : 1 < z) (by linarith [ht.1] : 1 < t)]
  exact primeJWindow_log_discrepancy hz ht.1 (hRS z ⟨le_rfl,hzu⟩) (hRS t ht)

end ArithmeticSupports
end Goldbach
