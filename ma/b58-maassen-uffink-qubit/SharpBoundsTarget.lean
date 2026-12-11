import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Maassen–Uffink Entropic Uncertainty on a Qubit (`X, Z` bases):
    for `x² + z² ≤ 1` with `|x| < 1, |z| < 1`, `C ≤ H_bin((1+x)/2) + H_bin((1+z)/2)` (exact `log 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x z : ℝ, x ^ 2 + z ^ 2 ≤ 1 → |x| < 1 → |z| < 1 →
    let hb := fun t : ℝ => -(((1 + t) / 2) * Real.log ((1 + t) / 2) + ((1 - t) / 2) * Real.log ((1 - t) / 2))
    C ≤ hb x + hb z

end SharpBounds

namespace SharpBounds

open Set Filter
open scoped Topology

private noncomputable def entropyLoss (x : ℝ) : ℝ :=
  Real.log 2 - Real.binEntropy ((1+x)/2)

private noncomputable def entropySlope (x : ℝ) : ℝ :=
  (Real.log (1+x) - Real.log (1-x))/2

set_option maxHeartbeats 800000 in
private theorem loss_deriv {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt entropyLoss (entropySlope x) x := by
  have hx₁ : 0 < 1+x := by linarith [hx.1]
  have hx₂ : 0 < 1-x := by linarith [hx.2]
  have hp : HasDerivAt (fun x : ℝ => (1+x)/2) (1/2) x := by
    simpa using ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).div_const 2
  have h := (Real.hasDerivAt_binEntropy
    (p := (1+x)/2) (by linarith) (by linarith)).comp x hp
  have hd : -(deriv (fun p => Real.binEntropy p) ((1+x)/2) * (1/2)) = entropySlope x := by
    rw [(Real.hasDerivAt_binEntropy
      (p := (1+x)/2) (by linarith) (by linarith)).deriv]
    unfold entropySlope
    rw [show 1-(1+x)/2 = (1-x)/2 by ring,
      Real.log_div hx₁.ne' (by norm_num),Real.log_div hx₂.ne' (by norm_num)]
    ring
  have h' := h.const_sub (Real.log 2)
  rw [← hd]
  rw [(Real.hasDerivAt_binEntropy (p := (1+x)/2) (by linarith) (by linarith)).deriv]
  exact h'

private theorem slope_deriv {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt entropySlope (1/(1-x^2)) x := by
  have hplus : HasDerivAt (fun y : ℝ => 1+y) 1 x := by
    have h := (hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ => 1+y) (0+1) x at h
    rwa [zero_add] at h
  have hminus : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    have h := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun y : ℝ => 1-y) (0-1) x at h
    rwa [zero_sub] at h
  have hx₁ : 1+x ≠ 0 := by linarith [hx.1]
  have hx₂ : 1-x ≠ 0 := by linarith [hx.2]
  have ht := ((Real.hasDerivAt_log hx₁).comp x hplus).sub
    ((Real.hasDerivAt_log hx₂).comp x hminus)
  have he : ((1+x)⁻¹*1-(1-x)⁻¹*(-1))/2 = (1:ℝ)/(1-x^2) := by
    rw [show 1-x^2 = (1+x)*(1-x) by ring]
    field_simp [hx₁,hx₂] <;> ring
  rw [← he]
  exact ht.div_const 2

private theorem slope_le {x : ℝ} (hx : x ∈ Ico 0 1) :
    entropySlope x ≤ x/(1-x^2) := by
  have h := Real.log_div_le_sum_range_add hx.1 hx.2 0
  rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])] at h
  norm_num at h
  unfold entropySlope
  linarith only [h]

private noncomputable def deficit (x : ℝ) : ℝ :=
  x*entropySlope x - 2*entropyLoss x

private theorem deficit_deriv {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt deficit (x/(1-x^2)-entropySlope x) x := by
  have h := ((hasDerivAt_id x).mul (slope_deriv hx)).sub ((loss_deriv hx).const_mul 2)
  have he : 1 * entropySlope x + x * (1 / (1-x^2)) - 2 * entropySlope x =
      x/(1-x^2)-entropySlope x := by ring
  rw [← he]
  exact h

private theorem deficit_nonneg {x : ℝ} (hx : x ∈ Ico 0 1) : 0 ≤ deficit x := by
  have hderiv (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :=
    deficit_deriv (show t ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [ht.1],ht.2⟩)
  have hmono : MonotoneOn deficit (Ico (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t/(1-t^2)-entropySlope t) (convex_Ico 0 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact sub_nonneg.mpr (slope_le (interior_subset ht))
  have hzero : deficit 0 = 0 := by
    rw [deficit,entropyLoss,show (1+(0:ℝ))/2 = (2:ℝ)⁻¹ by norm_num, Real.binEntropy_two_inv]
    ring
  simpa only [hzero] using hmono (by norm_num : (0:ℝ) ∈ Ico 0 1) hx hx.1

private theorem loss_continuous : Continuous entropyLoss := by
  have h : Continuous (fun y : ℝ => (1+y)/2) := (continuous_const.add continuous_id).div_const 2
  exact continuous_const.sub (Real.binEntropy_continuous.comp h)

private theorem loss_controlled_pos {x : ℝ} (hx : x ∈ Ioo 0 1) :
    entropyLoss x ≤ x^2*Real.log 2 := by
  let f (y : ℝ) := entropyLoss y / y^2
  have hf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f ((t*deficit t)/(t^2)^2) t := by
    have hi : t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
    have h := (loss_deriv hi).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht.1.ne')
    have he : (entropySlope t*t^2 - entropyLoss t*((2:ℕ)*t^(2-1)*1))/(t^2)^2 =
        (t*deficit t)/(t^2)^2 := by
      norm_num [deficit]
      ring
    rw [← he]
    exact h
  have hmono : MonotoneOn f (Ioo (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => (t*deficit t)/(t^2)^2) (convex_Ioo 0 1)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
      exact div_nonneg (mul_nonneg ht'.1.le (deficit_nonneg ⟨ht'.1.le,ht'.2⟩)) (sq_nonneg _)
  have hcont : ContinuousAt f 1 :=
    loss_continuous.continuousAt.div (by fun_prop) (by norm_num)
  have ht : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) := by
    have h : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (f 1)) :=
      hcont.continuousWithinAt (s := Iio (1:ℝ))
    have he : f 1 = Real.log 2 := by norm_num [f,entropyLoss]
    rwa [he] at h
  have hfx : f x ≤ Real.log 2 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact hmono hx ⟨hx.1.trans hy.1,hy.2⟩ hy.1.le
  simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hx.1)).mp hfx

private theorem loss_controlled {x : ℝ} (hx : |x| < 1) :
    entropyLoss x ≤ x^2*Real.log 2 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have he : entropyLoss (-x) = entropyLoss x := by
      unfold entropyLoss
      rw [show (1 + -x)/2 = 1-(1+x)/2 by ring,Real.binEntropy_one_sub]
    simpa only [he,neg_sq] using loss_controlled_pos
      (x := -x) ⟨by linarith,by linarith [(abs_lt.mp hx).1]⟩
  · rw [entropyLoss,show (1+(0:ℝ))/2 = (2:ℝ)⁻¹ by norm_num,Real.binEntropy_two_inv]
    ring_nf
    exact le_rfl
  · exact loss_controlled_pos ⟨hpos,(abs_lt.mp hx).2⟩

private theorem logTwoLower : (69314718055994530941:ℝ)/100000000000000000000 ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 25
  rw [show (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem target_bound : target_pred (69314718055994530941/100000000000000000000) := by
  intro x z hn hx hz
  have hs := mul_le_mul_of_nonneg_right hn (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have h₁ := loss_controlled hx
  have h₂ := loss_controlled hz
  unfold entropyLoss at h₁ h₂
  have hc : Real.log 2 ≤ Real.binEntropy ((1+x)/2) + Real.binEntropy ((1+z)/2) := by
    linarith only [h₁,h₂,hs]
  suffices h : ∀ t : ℝ, Real.binEntropy ((1+t)/2) =
      -(((1+t)/2)*Real.log ((1+t)/2) + ((1-t)/2)*Real.log ((1-t)/2)) by
    simpa only [h] using logTwoLower.trans hc
  intro t
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,show 1-(1+t)/2 = (1-t)/2 by ring]
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
