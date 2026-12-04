import Subcubic.ExtendedSieveForms

namespace Subcubic.Pass97
open Set MeasureTheory

private theorem comparison {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hstart : f a ≤ g a)
    (h : ∀ t ∈ Icc a b, ∃ p q : ℝ, HasDerivAt f p t ∧ HasDerivAt g q t ∧ p ≤ q) :
    f b ≤ g b := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : ∃ v : ℝ, 0 ≤ v ∧ HasDerivAt (fun u => g u-f u) v t := by
    obtain ⟨p,q,hp,hq,hle⟩ := h t ht
    exact ⟨q-p, sub_nonneg.mpr hle, hq.sub hp⟩
  have hm : MonotoneOn (fun t => g t - f t) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht; obtain ⟨_,_,hv⟩ := hd t ht; exact hv.continuousAt.continuousWithinAt
    · intro t ht; obtain ⟨_,_,hv⟩ := hd t (interior_subset ht); exact hv.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨_,hp,hv⟩ := hd t (interior_subset ht); rwa [hv.deriv]
  have hh := hm (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hab
  dsimp at hh
  linarith

private noncomputable def logPoly (t : ℝ) : ℝ :=
  1*t^1/1 - 1*t^2/2 + 1*t^3/3 - 1*t^4/4
private noncomputable def logPolySlope (t : ℝ) : ℝ :=
  1*t^0/1 - 2*t^1/2 + 3*t^2/3 - 4*t^3/4
private theorem logPolyDeriv (t : ℝ) : HasDerivAt logPoly (logPolySlope t) t := by
  convert (((((((hasDerivAt_id t).pow 1).const_mul (1:ℝ)).div_const 1).sub ((((hasDerivAt_id t).pow 2).const_mul (1:ℝ)).div_const 2)).add ((((hasDerivAt_id t).pow 3).const_mul (1:ℝ)).div_const 3)).sub ((((hasDerivAt_id t).pow 4).const_mul (1:ℝ)).div_const 4)) using 1 <;> dsimp [logPoly, logPolySlope] <;> ring

private noncomputable def innerPoly (t : ℝ) : ℝ :=
  1*t^2/4 - 1*t^3/6 + 5*t^4/48 - 1*t^5/15
private noncomputable def innerPolySlope (t : ℝ) : ℝ :=
  2*t^1/4 - 3*t^2/6 + 20*t^3/48 - 5*t^4/15
private theorem innerPolyDeriv (t : ℝ) : HasDerivAt innerPoly (innerPolySlope t) t := by
  convert (((((((hasDerivAt_id t).pow 2).const_mul (1:ℝ)).div_const 4).sub ((((hasDerivAt_id t).pow 3).const_mul (1:ℝ)).div_const 6)).add ((((hasDerivAt_id t).pow 4).const_mul (5:ℝ)).div_const 48)).sub ((((hasDerivAt_id t).pow 5).const_mul (1:ℝ)).div_const 15)) using 1 <;> dsimp [innerPoly, innerPolySlope] <;> ring

noncomputable def correction (t : ℝ) : ℝ :=
  1*t^3/36 - 1*t^4/48 + 1*t^5/80 - 31*t^6/4320
private noncomputable def correctionSlope (t : ℝ) : ℝ :=
  3*t^2/36 - 4*t^3/48 + 5*t^4/80 - 186*t^5/4320
private theorem correctionDeriv (t : ℝ) : HasDerivAt correction (correctionSlope t) t := by
  convert (((((((hasDerivAt_id t).pow 3).const_mul (1:ℝ)).div_const 36).sub ((((hasDerivAt_id t).pow 4).const_mul (1:ℝ)).div_const 48)).add ((((hasDerivAt_id t).pow 5).const_mul (1:ℝ)).div_const 80)).sub ((((hasDerivAt_id t).pow 6).const_mul (31:ℝ)).div_const 4320)) using 1 <;> dsimp [correction, correctionSlope] <;> ring


private theorem logPoly_le {v : ℝ} (hv : 0 ≤ v) : logPoly v ≤ Real.log (1+v) := by
  apply comparison (g := fun t => Real.log (1+t)) hv (by norm_num [logPoly])
  intro t ht
  have hpos : 0 < 1+t := by linarith only [ht.1]
  refine ⟨_,_,logPolyDeriv t, ((hasDerivAt_id t).const_add 1).log hpos.ne', ?_⟩
  change logPolySlope t ≤ 1/(1+t)
  apply (le_div_iff₀ hpos).mpr
  unfold logPolySlope; nlinarith only [sq_nonneg (t^2)]

private theorem inner_lower {u : ℝ} (hu : 3 ≤ u) : 1 + innerPoly (u-3) ≤ sieveNumerator u := by
  apply comparison (f := fun t => 1+innerPoly (t-3)) hu (by norm_num [innerPoly, sieveNumerator_three])
  intro t ht
  have h := (innerPolyDeriv (t-3)).comp t ((hasDerivAt_id t).sub_const 3)
  refine ⟨_,_,h.const_add 1,sieveNumerator_hasDerivAt ht.1,?_⟩
  change innerPolySlope (t-3)*1 ≤ Real.log (t-1-1)/(t-1)
  apply (le_div_iff₀ (by linarith only [ht.1])).mpr
  have hlog := logPoly_le (v := t-3) (by linarith only [ht.1])
  rw [show 1+(t-3) = t-1-1 by ring] at hlog
  apply le_trans _ hlog
  unfold innerPolySlope logPoly
  nlinarith only [pow_nonneg (show 0 ≤ t-3 by linarith only [ht.1]) 5]

theorem extended_lower_polynomial {s : ℝ} (hs : 4 ≤ s) :
    (Real.log (s-1)+correction (s-4))/s ≤ extendedSievef s := by
  let g := fun v : ℝ => Real.log v + correction (v-3)
  let d := fun v : ℝ => 1/v + correctionSlope (v-3)
  have hge : (3:ℝ) ≤ s-1 := by linarith
  have hder (t : ℝ) (ht : t ∈ Icc 3 (s-1)) : HasDerivAt g (d t) t := by
    have hd := ((hasDerivAt_id t).log (by linarith only [ht.1] : t ≠ 0)).add
      ((correctionDeriv (t-3)).comp t ((hasDerivAt_id t).sub_const 3))
    simpa [g,d,Function.comp_def] using hd
  have hcont : ContinuousOn d (Icc 3 (s-1)) := by
    unfold d correctionSlope; fun_prop (disch := intro t ht; linarith only [ht.1])
  have hcontF : ContinuousOn extendedSieveF (Icc 3 (s-1)) :=
    fun _ ht => (extendedSieveF_hasDerivAt ht.1).continuousAt.continuousWithinAt
  have hcomp : ∀ t ∈ Icc 3 (s-1), d t ≤ extendedSieveF t := by
    intro t ht
    apply (le_div_iff₀ (by linarith only [ht.1] : 0<t)).mpr
    have hn := inner_lower ht.1
    apply le_trans _ hn
    have ht0 : t ≠ 0 := by linarith only [ht.1]
    dsimp [d]; rw [add_mul, one_div_mul_cancel ht0]
    unfold innerPoly correctionSlope
    nlinarith only [pow_nonneg (show 0 ≤ t-3 by linarith only [ht.1]) 6]
  have hI := intervalIntegral.integral_mono_on (μ := volume) hge (hcont.intervalIntegrable_of_Icc hge)
    (hcontF.intervalIntegrable_of_Icc hge) hcomp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (f' := d)
    (by rw [uIcc_of_le hge]; exact hder) (hcont.intervalIntegrable_of_Icc hge)] at hI
  unfold extendedSievef
  apply div_le_div_of_nonneg_right _ (by linarith only [hs])
  dsimp [g] at hI
  rw [show s-1-3 = s-4 by ring, sub_self, show correction 0 = 0 by norm_num [correction]] at hI
  linarith only [hI]

end Subcubic.Pass97
