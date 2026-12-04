import TwinJacobsthal.Pass103Enclosure
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace TwinJacobsthal.Pass107
open Pass103 MeasureTheory Set
noncomputable section

theorem model_cont (C : ℝ) : Continuous (model C) := (state_cont C 4).mul (continuous_id.pow 2)

theorem model_renewal (C : ℝ) {x : ℝ} (hx : 1≤x) (h5 : x≤5) :
    x*model C x=(∫ u in (0:ℝ)..x,model C u)+2*(∫ u in (x-1)..x,model C u) := by
  let A := fun y : ℝ => ∫ u in (0:ℝ)..y,model C u
  have hd (y : ℝ) : HasDerivAt A (model C y) y := intervalIntegral.integral_hasDerivAt_right
    ((model_cont C).intervalIntegrable ..) (model_cont C).stronglyMeasurable.stronglyMeasurableAtFilter (model_cont C).continuousAt
  have hA : Continuous A := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have A1 : A 1=C/3 := by
    have hh : A 1=∫ u in (0:ℝ)..1,C*u^2 := intervalIntegral.integral_congr (by
      intro u hu; rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hu
      rw [model,state_initial _ _ hu.2])
    rw [hh,intervalIntegral.integral_const_mul,integral_pow]; norm_num; ring
  have h1 : model C 1=C := by simp [model,state_initial _ _ le_rfl]
  let f := fun y : ℝ => y*model C y-3*A y+2*A (y-1)
  have base : f 1=0 := by simp [f,A1,h1,show A 0=0 by simp [A]]; ring
  have he : f x=0 := by
    rcases eq_or_lt_of_le hx with rfl|hl
    · exact base
    have hc : Continuous f := (continuous_id.mul (model_cont C) |>.sub (continuous_const.mul hA)).add
      (continuous_const.mul (hA.comp (continuous_id.sub continuous_const)))
    have df (u : ℝ) (hu : u∈Ioo 1 x) : HasDerivAt f 0 u := by
      have hpos : 0<u := by linarith [hu.1]
      have hj := (state_deriv (C:=C) (u:=u) ⟨hu.1,hu.2.trans_le h5⟩).mul ((hasDerivAt_id u).pow 2)
      have hj' : HasDerivAt (model C) (2*(model C u-model C (u-1))/u) u := by
        convert hj using 1
        dsimp [model]; field_simp [hpos.ne']; ring
      convert ((((hasDerivAt_id u).mul hj').sub ((hd u).const_mul 3)).add
        (((hd (u-1)).comp u ((hasDerivAt_id u).sub_const 1)).const_mul 2)) using 1
      dsimp; field_simp [hpos.ne']; ring
    obtain ⟨v,_,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hl hc.continuousOn df
    have H := (eq_div_iff (sub_ne_zero.mpr hl.ne')).mp hh
    linarith only [H,base]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (a:=(0:ℝ)) (b:=x-1) (c:=x)
    ((model_cont C).intervalIntegrable ..) ((model_cont C).intervalIntegrable ..)
  change A (x-1)+_ = A x at hsplit
  change x*model C x-3*A x+2*A (x-1)=0 at he
  change x*model C x=A x+_
  linarith only [he,hsplit]

end
end TwinJacobsthal.Pass107
