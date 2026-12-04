import TwinBrunSieve.ConvolutionRemainder
import TwinBrunSieve.LinearKernel
import Mathlib.NumberTheory.AbelSummation

namespace TwinBrunSieve.Certificate76
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 2000000

noncomputable def weightedFiveRoughJ (θ Q : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (fiveRoughSieve q : ℝ)*linearWeight θ ((q : ℝ)/Q)

noncomputable def linearWeightSlope (θ v : ℝ) : ℝ := -4*θ/(kernelDenom θ v)^2

theorem sum_Icc_zero_eq_one_of_zero {c : ℕ → ℝ} (hc : c 0 = 0) (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N, c k) = ∑ k ∈ Finset.Icc 1 N, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N),Finset.sum_cons,hc,zero_add]
  rw [← Nat.Icc_succ_left]

theorem fiveRoughJ_cast_sum (u : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (fiveRoughSieve k : ℝ)) = (fiveRoughJ u : ℝ) := by
  rw [sum_Icc_zero_eq_one_of_zero (by simp)]
  simp only [fiveRoughJ,Rat.cast_sum]

theorem linearWeightSlope_continuousOn {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) :
    ContinuousOn (linearWeightSlope θ) (Set.Ici 0) := by
  apply continuousOn_const.div
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
  intro v hv
  exact pow_ne_zero 2 (kernelDenom_pos hθ hθ2 hv).ne'

theorem linearWeightSlope_nonpos {θ v : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hv : 0 ≤ v) :
    linearWeightSlope θ v ≤ 0 := by
  unfold linearWeightSlope
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem scaledWeight_hasDerivAt {θ Q u : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2)
    (hQ : 0 < Q) (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ => linearWeight θ (t/Q)) (linearWeightSlope θ (u/Q)/Q) u := by
  have h := (linearWeight_hasDerivAt hθ hθ2 (div_nonneg hu hQ.le)).comp u
    ((hasDerivAt_id u).div_const Q)
  simpa only [linearWeightSlope,id_eq,div_eq_mul_inv,one_mul] using h

theorem scaledWeightSlope_continuousOn {θ Q : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2)
    (hQ : 0 < Q) :
    ContinuousOn (fun u : ℝ => linearWeightSlope θ (u/Q)/Q) (Set.Ici 0) := by
  apply ContinuousOn.div_const
  apply (linearWeightSlope_continuousOn hθ hθ2).comp
    (continuousOn_id.div_const Q)
  intro u hu
  exact div_nonneg hu hQ.le

theorem fiveRoughJ_mul_scaledSlope_integrable {θ Q : ℝ}
    (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    IntervalIntegrable (fun u : ℝ => (fiveRoughJ u : ℝ)*linearWeightSlope θ (u/Q)/Q)
      volume 1 Q := by
  have hQ0 : 0 < Q := by linarith
  have hc := (scaledWeightSlope_continuousOn hθ hθ2 hQ0).mono
    (show Set.Icc 1 Q ⊆ Set.Ici (0 : ℝ) by intro u hu; exact le_trans zero_le_one hu.1)
  have hi := integrableOn_mul_sum_Icc (fun n => (fiveRoughSieve n : ℝ))
    (m:=0) (by norm_num : (0 : ℝ) ≤ 1) hc.integrableOn_Icc
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hQ).mpr
  convert hi using 1
  funext u
  rw [fiveRoughJ_cast_sum]
  ring

/-- Exact Abel identity for every real cutoff Q>=1, including integer cutoffs. -/
theorem weightedFiveRoughJ_abel {θ Q : ℝ} (hθ : 0 < θ) (hθ2 : θ < 2) (hQ : 1 ≤ Q) :
    weightedFiveRoughJ θ Q = (fiveRoughJ Q : ℝ)*linearWeight θ 1-
      ∫ u in (1 : ℝ)..Q, (fiveRoughJ u : ℝ)*linearWeightSlope θ (u/Q)/Q := by
  have hQ0 : 0 < Q := by linarith
  have hd (u : ℝ) (hu : u ∈ Set.Icc 1 Q) :=
    scaledWeight_hasDerivAt hθ hθ2 hQ0 (show 0 ≤ u by linarith [hu.1])
  have hc := (scaledWeightSlope_continuousOn hθ hθ2 hQ0).mono
    (show Set.Icc 1 Q ⊆ Set.Ici (0 : ℝ) by intro u hu; exact le_trans zero_le_one hu.1)
  have hderiv : ContinuousOn (deriv (fun u : ℝ => linearWeight θ (u/Q))) (Set.Icc 1 Q) := by
    apply hc.congr
    intro u hu
    exact (hd u hu).deriv
  have h := sum_mul_eq_sub_integral_mul₀ (fun n => (fiveRoughSieve n : ℝ))
    (f:=fun u : ℝ => linearWeight θ (u/Q)) (by simp) Q
    (fun u hu => (hd u hu).differentiableAt) hderiv.integrableOn_Icc
  simp only [fiveRoughJ_cast_sum,div_self hQ0.ne'] at h
  rw [← intervalIntegral.integral_of_le hQ] at h
  have hleft : (∑ k ∈ Finset.Icc 0 ⌊Q⌋₊,
      linearWeight θ ((k : ℝ)/Q)*(fiveRoughSieve k : ℝ)) = weightedFiveRoughJ θ Q := by
    rw [sum_Icc_zero_eq_one_of_zero (by simp)]
    unfold weightedFiveRoughJ
    apply Finset.sum_congr rfl
    intro k hk
    exact mul_comm _ _
  rw [hleft] at h
  rw [h]
  congr 1
  · exact mul_comm _ _
  · apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc 1 Q := by simpa [Set.uIcc_of_le hQ] using hu
    dsimp only
    rw [(hd u hu').deriv]
    ring
end TwinBrunSieve.Certificate76
