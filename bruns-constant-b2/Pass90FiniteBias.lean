import Pass90BiasAlgebra
import Pass90RegularSlack

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set Certificate76

private theorem side_head {x y s Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 270 ≤ Real.log y)
    (hs : 1/10000 ≤ s) (hs1 : s ≤ 1) (hZ : countAtShift (53/5) y ≤ Z) :
    intervalMass x (s*y)  ≤  (s+79/10000)*Z := by
  let l := Real.log y
  have hs0 : 0<s := by linarith
  have h := sublength_inputs hy hl hs
  have hu := (Certificate90.printed_bound_every_origin hx h.1).le
  have hlog := Real.log_pos (show 1<s*y by linarith only [h.1])
  have hp : 0<l := by dsimp [l]; linarith
  have hC := twinConstant_pos
  have hf : intervalMass x (s*y)  ≤  8*twinConstant*(s*y)/(Real.log (s*y)*(Real.log (s*y)+97/10)) := by
    apply hu.trans
    apply div_le_div_of_nonneg_left (by positivity) (mul_pos hlog (by linarith))
    exact mul_le_mul_of_nonneg_left (add_le_add_left h.2 _) hlog.le
  rw [Real.log_mul hs0.ne' hy.ne',add_comm (Real.log s) (Real.log y)] at hf
  have hD : 0<(l+Real.log s)*(l+Real.log s+97/10) := by
    rw [Real.log_mul hs0.ne' hy.ne'] at hlog
    dsimp only [l]; exact mul_pos (by linarith) (by linarith)
  have hB : 0 ≤ countAtShift (53/5) y := by unfold countAtShift; positivity
  have hRatio := side_ratio_bound hl hs hs1
  calc
    _  ≤  _ := hf
    _ = (s*l*(l+53/5)/((l+Real.log s)*(l+Real.log s+97/10)))*countAtShift (53/5) y := by
      change 8*twinConstant*(s*y)/((l+Real.log s)*(l+Real.log s+97/10)) =
        _*(8*twinConstant*y/(l*(l+53/5)))
      have h' : l+53/5 ≠ 0 := by positivity
      generalize (l+Real.log s)*(l+Real.log s+97/10) = den at hD ⊢
      generalize l+53/5 = a at h' ⊢
      field_simp [hp.ne',h',hD.ne'] <;> ring
    _  ≤  (s+79/10000)*countAtShift (53/5) y := mul_le_mul_of_nonneg_right hRatio hB
    _  ≤  _ := mul_le_mul_of_nonneg_left hZ (by positivity)

theorem finite_side_excess {x y s Z : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 270 ≤ Real.log y)
    (hs : s∈Icc (0:ℝ) 1) (hZ : countAtShift (53/5) y ≤ Z) :
    intervalMass x (s*y)  ≤  (s+8/1000)*Z := by
  have hC := twinConstant_pos
  have hlog : 0<Real.log y := by linarith
  have hz : 0 ≤ Z := (show 0  ≤  countAtShift (53/5) y by unfold countAtShift; positivity).trans hZ
  by_cases h : 1/10000 ≤ s
  · exact (side_head hx hy hl h hs.2 hZ).trans
      (mul_le_mul_of_nonneg_right (by linarith) hz)
  · have hm := Certificate83.count_mono (show x+s*y  ≤  x+(1/10000)*y by
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) hy.le])
    have hsub : intervalMass x (s*y)  ≤  intervalMass x ((1/10000)*y) :=
      Nat.cast_le.mpr (Nat.sub_le_sub_right hm _)
    apply hsub.trans ((side_head hx hy hl (le_refl (1/10000)) (by norm_num) hZ).trans _)
    exact mul_le_mul_of_nonneg_right (by linarith only [hs.1]) hz

theorem finite_discrepancy {x y : ℝ} (hx : 0 ≤ x) (hy : 0<y) (hl : 270 ≤ Real.log y)
    (hZ : countAtShift (53/5) y  ≤  intervalMass x y) : twinDiscrepancy x y  ≤  8/1000 := by
  let Z := intervalMass x y
  have hC := twinConstant_pos
  have hlog : 0<Real.log y := by linarith
  have hz : 0<Z := (show 0<countAtShift (53/5) y by unfold countAtShift; positivity).trans_le hZ
  have hd (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : |twinShare x y t-t| ≤ 8/1000 := by
    have hs := finite_side_excess hx hy hl ⟨ht.1.le,ht.2.le⟩ hZ
    have hc := finite_side_excess (x:=x+t*y) (by nlinarith only [hx,mul_nonneg ht.1.le hy.le])
      hy hl (s:=1-t) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩ hZ
    have he := intervalMass_add (x:=x) (mul_nonneg ht.1.le hy.le) (mul_nonneg (sub_nonneg.mpr ht.2.le) hy.le)
    rw [show t*y+(1-t)*y=y by ring] at he
    rw [twinShare_eq hx hy ⟨ht.1.le,ht.2.le⟩,abs_le]
    change _ ≤ intervalMass x (t*y)/Z - t ∧ intervalMass x (t*y)/Z -t ≤ _
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hz]
      change Z = _ at he
      change _ ≤ _*Z at hc
      nlinarith only [he,hc]
    · rw [sub_le_iff_le_add,div_le_iff₀ hz]
      change _ ≤ _*Z at hs
      linarith only [hs]
  unfold twinDiscrepancy
  calc
    _  ≤  ∫ _ in Ioo (0:ℝ) 1, (8/1000:ℝ) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hd t ht
    _ = _ := by simp [Real.volume_Ioo]
end TwinBrunSieve.Certificate90Fourier
