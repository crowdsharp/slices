import Oppermann.WeightedPrimeSums
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Finite atomic partial summation for a decreasing C1 weight. All endpoint
conventions are explicit, including an atom at the lower endpoint. -/
namespace Subcubic
open MeasureTheory Set Filter
open scoped BigOperators Topology

theorem antitone_Icc_derivative_nonpos {φ : ℝ → ℝ} {d a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hanti : AntitoneOn φ (Icc a b))
    (hd : HasDerivAt φ d x) : d ≤ 0 := by
  by_cases hxb : x < b
  · apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxb)] with t ht
    have hh : φ (x+t) ≤ φ x := hanti hx ⟨by linarith [hx.1,ht.1],by linarith [ht.2]⟩ (by linarith [ht.1])
    simpa only [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr hh)
  · have hax : a < x := by linarith [hx.2]
    apply le_of_tendsto hd.tendsto_slope_zero_left
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hax)] with t ht
    have hh : φ x ≤ φ (x+t) := hanti ⟨by linarith [ht.1],by linarith [hx.2,ht.2]⟩ hx (by linarith [ht.2])
    simpa only [smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr ht.2.le) (sub_nonneg.mpr hh)

theorem intervalIntegrable_strict_step {f : ℝ → ℝ} {a b p : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => if p < t then f t else 0) volume a b := by
  classical
  exact ⟨by simpa only [Set.indicator, Set.mem_Ioi] using hf.1.indicator measurableSet_Ioi,
    by simpa only [Set.indicator, Set.mem_Ioi] using hf.2.indicator measurableSet_Ioi⟩

theorem integral_strict_step_neg_derivative {φ φ' : ℝ → ℝ} {a b p : ℝ}
    (hp : p ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Icc a b)) :
    (∫ t in a..b, if p < t then -φ' t else 0) = φ p - φ b := by
  classical
  have hab : a ≤ b := hp.1.trans hp.2
  have hf : IntervalIntegrable φ' volume a b := hc.intervalIntegrable_of_Icc hab
  have hi : IntervalIntegrable (Set.indicator {t : ℝ | t ≤ p} φ') volume a b :=
    ⟨hf.1.indicator measurableSet_Iic,hf.2.indicator measurableSet_Iic⟩
  have he : (fun t => if p < t then -φ' t else 0) =
      (fun t => (Set.indicator {t : ℝ | t ≤ p} φ') t - φ' t) := by
    funext t
    by_cases h : p < t
    · simp [h,not_le.mpr h,Set.indicator]
    · simp [h,le_of_not_gt h,Set.indicator]
  rw [he, intervalIntegral.integral_sub hi hf, intervalIntegral.integral_indicator hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hp.1] using fun t ht => hd t ⟨ht.1,ht.2.trans hp.2⟩)
    ((hc.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa only [uIcc_of_le hab] using hd) hf]
  ring

theorem finite_atomic_partial_summation {ι : Type*} (S : Finset ι)
    (c loc : ι → ℝ) {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ i ∈ S, loc i ∈ Icc a b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Icc a b)) :
    (∑ i ∈ S, c i * φ (loc i)) = φ b * (∑ i ∈ S, c i) +
      ∫ t in a..b, ∑ i ∈ S, c i * (if loc i < t then -φ' t else 0) := by
  classical
  have hi : ∀ i ∈ S, IntervalIntegrable
      (fun t => c i * (if loc i < t then -φ' t else 0)) volume a b := by
    intro i _
    exact (intervalIntegrable_strict_step (hc.neg.intervalIntegrable_of_Icc hab)).const_mul _
  rw [intervalIntegral.integral_finset_sum hi]
  simp_rw [intervalIntegral.integral_const_mul]
  have he : (∑ i ∈ S, c i * (∫ t in a..b, if loc i < t then -φ' t else 0)) =
      ∑ i ∈ S, c i * (φ (loc i)-φ b) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_strict_step_neg_derivative (hloc i hi) hd hc]
  rw [he]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem finite_decreasing_weight_bound {ι : Type*} (S : Finset ι)
    (c loc : ι → ℝ) {φ φ' B g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hloc : ∀ i ∈ S, a ≤ loc i ∧ loc i < b)
    (hprefix : ∀ t ∈ Icc a b, (∑ i ∈ S, if loc i < t then c i else 0) ≤ B t)
    (hφb : 0 ≤ φ b) (hanti : AntitoneOn φ (Icc a b))
    (hφd : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hφc : ContinuousOn φ' (Icc a b))
    (hBd : ∀ t ∈ Icc a b, HasDerivAt B (g t) t)
    (hgc : ContinuousOn g (Icc a b)) :
    (∑ i ∈ S, c i * φ (loc i)) ≤ (∫ t in a..b, φ t * g t) + B a * φ a := by
  classical
  have hφ : ContinuousOn φ (Icc a b) := fun t ht => (hφd t ht).continuousAt.continuousWithinAt
  have hB : ContinuousOn B (Icc a b) := fun t ht => (hBd t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Icc a b, φ' t ≤ 0 :=
    fun t ht => antitone_Icc_derivative_nonpos hab ht hanti (hφd t ht)
  have hsum : (∑ i ∈ S, c i) ≤ B b := by
    have h := hprefix b ⟨hab.le,le_rfl⟩
    simpa only [show (∑ i ∈ S, if loc i < b then c i else 0) = ∑ i ∈ S, c i by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [if_pos (hloc i hi).2]] using h
  have hi : ∀ i ∈ S, IntervalIntegrable
      (fun t => c i * (if loc i < t then -φ' t else 0)) volume a b := by
    intro i _
    exact (intervalIntegrable_strict_step (hφc.neg.intervalIntegrable_of_Icc hab.le)).const_mul _
  have hisum : IntervalIntegrable
      (fun t => ∑ i ∈ S, c i * (if loc i < t then -φ' t else 0)) volume a b := by
    convert IntervalIntegrable.sum S hi using 1
    funext t
    simp only [Finset.sum_apply]
  have hbound := intervalIntegral.integral_mono_on hab.le hisum
    ((hφc.neg.mul hB).intervalIntegrable_of_Icc hab.le) (by
      intro t ht
      have h := mul_le_mul_of_nonneg_right (hprefix t ht) (neg_nonneg.mpr (hderiv t ht))
      rw [Finset.sum_mul] at h
      convert h using 1
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hlt : loc i < t <;> simp [hlt]
      · ring)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa only [uIcc_of_le hab.le] using hφ)
    (by simpa only [uIcc_of_le hab.le] using hB)
    (by simpa only [min_eq_left hab.le,max_eq_right hab.le] using fun t ht =>
      hφd t (Ioo_subset_Icc_self ht))
    (by simpa only [min_eq_left hab.le,max_eq_right hab.le] using fun t ht =>
      hBd t (Ioo_subset_Icc_self ht))
    (hφc.intervalIntegrable_of_Icc hab.le) (hgc.intervalIntegrable_of_Icc hab.le)
  have hneg : (∫ t in a..b, -φ' t * B t) = -(∫ t in a..b, φ' t * B t) := by
    simp_rw [neg_mul]
    exact intervalIntegral.integral_neg
  rw [finite_atomic_partial_summation S c loc hab.le
    (fun i hi => ⟨(hloc i hi).1,(hloc i hi).2.le⟩) hφd hφc]
  have hlast := mul_le_mul_of_nonneg_left hsum hφb
  rw [hneg] at hbound
  linarith only [hbound,hlast,hparts]

end Subcubic
