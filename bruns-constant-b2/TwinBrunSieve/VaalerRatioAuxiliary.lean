import TwinBrunSieve.VaalerFullEnergyIntegral

/-! A trigonometric lower bound and an increasing auxiliary derivative ratio
used to prove monotonicity of the Vaaler derivative divided by frequency. -/
namespace TwinBrunSieve
open Set

/-- A quadratic lower bound obtained by integrating the cosine chord bound. -/
theorem sine_quadratic_lower_half {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ Real.pi/2) :
    x-x^2/Real.pi ≤ Real.sin x := by
  let f : ℝ → ℝ := fun u => Real.sin u-u+u^2/Real.pi
  have hd : ∀ u : ℝ, HasDerivAt f (Real.cos u-1+2*u/Real.pi) u := by
    intro u
    convert ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).add
      (((hasDerivAt_id u).pow 2).div_const Real.pi) using 1
    dsimp only [id_eq]
    ring
  have hm : MonotoneOn f (Icc 0 (Real.pi/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (fun u _ => (hd u).continuousAt.continuousWithinAt)
    · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Icc (0 : ℝ) (Real.pi/2) := interior_subset hu
      rw [(hd u).deriv]
      have h := Real.one_sub_mul_le_cos hu'.1 hu'.2
      rw [show (2/Real.pi)*u = 2*u/Real.pi by ring] at h
      linarith
  have h := hm ⟨le_rfl,by positivity⟩ ⟨hx,hhalf⟩ hx
  dsimp [f] at h
  norm_num at h
  linarith

/-- Reflection extends the same parabola across the full sine arch. -/
theorem sine_quadratic_lower {x : ℝ} (hx : 0 ≤ x) (hpi : x ≤ Real.pi) :
    x-x^2/Real.pi ≤ Real.sin x := by
  by_cases hh : x ≤ Real.pi/2
  · exact sine_quadratic_lower_half hx hh
  · have h := sine_quadratic_lower_half (x := Real.pi-x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h
    have he : (Real.pi-x)-(Real.pi-x)^2/Real.pi = x-x^2/Real.pi := by
      field_simp
      ring
    rwa [he] at h

noncomputable def vaalerRatioDenom (v : ℝ) : ℝ := v*(Real.sin (Real.pi*v))^2
noncomputable def vaalerRatioDenomSlope (v : ℝ) : ℝ :=
  Real.sin (Real.pi*v)*(Real.sin (Real.pi*v)+2*Real.pi*v*Real.cos (Real.pi*v))
noncomputable def vaalerAuxRatio (v : ℝ) : ℝ :=
  -2*Real.pi^2*(1-2*v)*Real.sin (Real.pi*v)/
    (Real.sin (Real.pi*v)+2*Real.pi*v*Real.cos (Real.pi*v))
noncomputable def vaalerAuxNumerator (v : ℝ) : ℝ :=
  (Real.sin (Real.pi*v))^2+Real.pi*Real.sin (Real.pi*v)*Real.cos (Real.pi*v)-
    Real.pi^2*v*(1-2*v)

theorem vaalerRatioDenom_hasDerivAt (v : ℝ) :
    HasDerivAt vaalerRatioDenom (vaalerRatioDenomSlope v) v := by
  have hi := hasDerivAt_id v
  convert hi.mul (((hi.const_mul Real.pi).sin).pow 2) using 1
  dsimp [vaalerRatioDenomSlope]
  ring

theorem vaalerRatioDenom_pos {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    0 < vaalerRatioDenom v := by
  have hs := vaaler_sin_pos (show v ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
  exact mul_pos hv.1 (sq_pos_of_pos hs)

theorem vaalerAuxDenom_pos {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    0 < Real.sin (Real.pi*v)+2*Real.pi*v*Real.cos (Real.pi*v) := by
  have hv0 := hv.1
  have hs := vaaler_sin_pos (show v ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
  have hc : 0 ≤ Real.cos (Real.pi*v) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos,hv.2]⟩
  exact add_pos_of_pos_of_nonneg hs (mul_nonneg (by positivity) hc)

theorem vaalerRatioDenomSlope_pos {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    0 < vaalerRatioDenomSlope v := by
  exact mul_pos (vaaler_sin_pos ⟨hv.1,by linarith [hv.2]⟩) (vaalerAuxDenom_pos hv)

/-- The parabola bound makes the auxiliary derivative numerator positive. -/
theorem vaalerAuxNumerator_pos {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    0 < vaalerAuxNumerator v := by
  have hv0 := hv.1
  have hs := vaaler_sin_pos (show v ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
  have h := sine_quadratic_lower (x := 2*(Real.pi*v))
    (by positivity) (by nlinarith [Real.pi_pos,hv.2])
  rw [Real.sin_two_mul] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.pi_pos.le)
  have he : Real.pi*(2*(Real.pi*v)-(2*(Real.pi*v))^2/Real.pi) =
      2*Real.pi^2*v*(1-2*v) := by field_simp; ring
  rw [he] at h'
  unfold vaalerAuxNumerator
  nlinarith [sq_pos_of_pos hs]

theorem vaalerAuxRatio_hasDerivAt {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    HasDerivAt vaalerAuxRatio
      (4*Real.pi^2*vaalerAuxNumerator v/
        (Real.sin (Real.pi*v)+2*Real.pi*v*Real.cos (Real.pi*v))^2) v := by
  have hi := hasDerivAt_id v
  have hp := hi.const_mul Real.pi
  have hn := ne_of_gt (vaalerAuxDenom_pos hv)
  have h := (((((hi.const_mul 2).const_sub 1).const_mul (-2*Real.pi^2)).mul hp.sin).div
    (hp.sin.add (((hi.const_mul (2*Real.pi)).mul hp.cos))) hn)
  convert h using 1
  dsimp [vaalerAuxNumerator]
  congr 1
  linear_combination (4*Real.pi^4*v*(1-2*v))*(Real.sin_sq_add_cos_sq (Real.pi*v))

theorem vaalerAuxRatio_strictMonoOn : StrictMonoOn vaalerAuxRatio (Ioc 0 (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun v hv => (vaalerAuxRatio_hasDerivAt hv).continuousAt.continuousWithinAt
  · intro v hv
    have hv' : v ∈ Ioc (0 : ℝ) (1/2) := interior_subset hv
    rw [(vaalerAuxRatio_hasDerivAt hv').deriv]
    exact div_pos (mul_pos (by positivity) (vaalerAuxNumerator_pos hv'))
      (sq_pos_of_pos (vaalerAuxDenom_pos hv'))

/-- The auxiliary ratio is exactly the ratio of numerator and denominator derivatives. -/
theorem vaalerAuxRatio_eq_derivative_ratio {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) :
    vaalerAuxRatio v =
      (-2*Real.pi^2*(1-2*v)*(Real.sin (Real.pi*v))^2)/vaalerRatioDenomSlope v := by
  have hs := ne_of_gt (vaaler_sin_pos ⟨hv.1,by linarith [hv.2]⟩)
  have hd := ne_of_gt (vaalerAuxDenom_pos hv)
  unfold vaalerAuxRatio vaalerRatioDenomSlope
  field_simp
  ring

end TwinBrunSieve
