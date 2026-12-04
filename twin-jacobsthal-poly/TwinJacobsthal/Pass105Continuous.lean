import TwinJacobsthal.Pass104Formula

namespace TwinJacobsthal.Pass105
open Set Pass103 Pass104
noncomputable section

private theorem from_deriv {a b : ℝ} (hab : a≤b) (f : ℝ → ℝ) (df : ℝ → ℝ)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x∈Ioo a b, HasDerivAt f (df x) x)
    (hn : ∀ x∈Ioo a b, 0≤df x) : f a≤f b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc ?_ ?_ ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  · intro x hx; rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx; rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hn x hx

theorem moment_bounds {x : ℝ} (hx : 1≤x) :
    0≤momentShape x ∧ momentShape x≤(2/3)*(x-1)^3 := by
  let f := fun u : ℝ => Real.log u-3/2+2/u-1/(2*u^2)
  let g := fun u : ℝ => u/3+1/2-1/u+1/(6*u^2)-Real.log u
  have hf (u : ℝ) (hu : 0<u) : HasDerivAt f ((u-1)^2/u^3) u := by
    convert ((((Real.hasDerivAt_log hu.ne').sub_const _).add ((hasDerivAt_const u (2:ℝ)).div (hasDerivAt_id u) hu.ne')).sub
      ((hasDerivAt_const u (1:ℝ)).div (((hasDerivAt_id u).pow 2).const_mul 2) (by dsimp; positivity))) using 1
    dsimp; field_simp; ring
  have hg (u : ℝ) (hu : 0<u) : HasDerivAt g ((u-1)^3/(3*u^3)) u := by
    convert ((((((hasDerivAt_id u).div_const 3).add_const (1/2:ℝ)).sub
      ((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id u) hu.ne')).add
      ((hasDerivAt_const u (1:ℝ)).div (((hasDerivAt_id u).pow 2).const_mul 6) (by dsimp; positivity))).sub
      (Real.hasDerivAt_log hu.ne')) using 1
    dsimp; field_simp; ring
  have hF := from_deriv hx f _ (fun t ht => (hf t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hf t (by linarith [ht.1])) (fun t ht => by exact div_nonneg (sq_nonneg _) (pow_nonneg (by linarith [ht.1]) _))
  have hG := from_deriv hx g _ (fun t ht => (hg t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hg t (by linarith [ht.1])) (fun t ht => by exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.1.le) _) (mul_nonneg (by norm_num) (pow_nonneg (by linarith [ht.1]) _)))
  rw [show f 1=0 by norm_num [f]] at hF
  rw [show g 1=0 by norm_num [g]] at hG
  have h1 : f x*(2*x^2)=momentShape x := by unfold f momentShape; field_simp [show x≠0 by linarith]; ring
  have h2 : g x*(2*x^2)=(2/3)*(x-1)^3-momentShape x := by unfold g momentShape; field_simp [show x≠0 by linarith]; ring
  constructor
  · rw [←h1]; exact mul_nonneg hF (by positivity)
  · apply sub_nonneg.mp; rw [←h2]; exact mul_nonneg hG (by positivity)

private def baseState (C u : ℝ) := C*(4-2*Real.log u-4/u+1/u^2)
private def correction (C u : ℝ) := C*(u-2)^4/(6*u^2)

private theorem base_deriv (C u : ℝ) (hu : 0<u) :
    HasDerivAt (baseState C) (-2*C*(u-1)^2/u^3) u := by
  convert (((((hasDerivAt_const u (4:ℝ)).sub ((Real.hasDerivAt_log hu.ne').const_mul 2)).sub
    ((hasDerivAt_const u (4:ℝ)).div (hasDerivAt_id u) hu.ne')).add
    ((hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_id u).pow 2) (pow_ne_zero _ hu.ne'))).const_mul C) using 1
  dsimp; field_simp; ring

private theorem correction_deriv (C u : ℝ) (hu : 0<u) :
    HasDerivAt (correction C) (C*(u-2)^3*(u+2)/(3*u^3)) u := by
  convert (((((hasDerivAt_id u).sub_const 2).pow 4).const_mul C).div
    (((hasDerivAt_id u).pow 2).const_mul 6) (by dsimp; positivity)) using 1
  dsimp; field_simp; ring

theorem continuous_pair_bounds {C x : ℝ} (hC : 0≤C) (hx : 2≤x) (hu : x≤3) :
    C*(x^2-momentShape x) ≤ model C x ∧
    model C x ≤ C*(x^2-momentShape x)+C*(x-2)^4/6 := by
  let f := fun u => state C 4 u-baseState C u
  have hf (u : ℝ) (h : u∈Ioo 2 x) : HasDerivAt f (2*C*momentShape (u-1)/u^3) u := by
    have hh := state_deriv (C:=C) (u:=u) ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [model_first_interval C (by linarith [h.1]) (by linarith [h.2])] at hh
    convert hh.sub (base_deriv C u (by linarith [h.1])) using 1; ring
  have hc : ContinuousOn f (Icc 2 x) := (state_cont _ _).continuousOn.sub (fun u h =>
    (base_deriv C u (by linarith [h.1])).continuousAt.continuousWithinAt)
  have hl := from_deriv hx f _ hc hf (fun u h => by
    have hm := (moment_bounds (x:=u-1) (by linarith [h.1])).1
    have hp : 0<u := by linarith [h.1]
    positivity)
  have hcc : ContinuousOn (correction C) (Icc 2 x) := fun u h => (correction_deriv C u (by linarith [h.1])).continuousAt.continuousWithinAt
  have hg := from_deriv hx (fun u => correction C u-f u) _ (hcc.sub hc)
    (fun u h => (correction_deriv C u (by linarith [h.1])).sub (hf u h)) (fun u h => by
      have ht : 0≤u-2 := by linarith [h.1]
      have hm := (moment_bounds (x:=u-1) (by linarith [h.1])).2
      have hm' := mul_le_mul_of_nonneg_left hm hC
      have hp : 0<u := by linarith
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ (pow_pos hp _) (by positivity)]
      have hh := mul_le_mul_of_nonneg_right h.1.le (mul_nonneg hC (pow_nonneg ht 3))
      nlinarith only [mul_le_mul_of_nonneg_right hm' (pow_nonneg hp.le 3),
        mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 3)])
  have he (u : ℝ) (h : 0<u) : baseState C u*u^2=C*(u^2-momentShape u) := by
    unfold baseState momentShape; field_simp; ring
  have htwo := model_first_interval C (x:=2) (by norm_num) le_rfl
  rw [model,←he 2 (by norm_num)] at htwo
  have hzero : f 2=0 := by dsimp [f]; linarith only [htwo]
  change correction C 2-f 2 ≤ correction C x-f x at hg
  rw [hzero] at hl hg
  norm_num [correction] at hg
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg x)
  have h2 := mul_le_mul_of_nonneg_right hg (sq_nonneg x)
  dsimp [f] at h1 h2
  have he' : C*(x-2)^4/(6*x^2)*x^2=C*(x-2)^4/6 := by field_simp [show x≠0 by linarith] <;> ring
  change _ ≤ state C 4 x*x^2 ∧ state C 4 x*x^2 ≤ _
  rw [←he x (by linarith)]
  constructor <;> linarith only [h1,h2,he']

end
end TwinJacobsthal.Pass105
