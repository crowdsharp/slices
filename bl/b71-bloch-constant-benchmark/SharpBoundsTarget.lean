import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz

/-
Analytic proof adapted from Toru Tanaka, truth-mines/bloch-constant-lower-bound,
commit 24658abb7fa1845a88efe8856f1c9f7f659114b5.

MIT License

Copyright (c) 2026 Toru Tanaka

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section


/-!
# Public Definition for the Bloch Constant Lower Bound Formalization

This module contains the exact public definition of `blochConstant` ($\mathcal{B}$) shared
byte-for-byte with `Challenge.lean` and matching `FormalConjectures/Wikipedia/Bloch.lean`.
-/


set_option autoImplicit false

namespace BlochConstantLowerBound

open Metric Set

/-- The **Bloch constant** $\mathcal{B}$ is the supremum of radii `B` such that every holomorphic
function `f` on the open unit disk with `deriv f 0 = 1` maps some open subdomain `S ⊆ ball 0 1`
injectively onto an open disk of radius `B`. -/
noncomputable def blochConstant : ℝ :=
  sSup {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S}

end BlochConstantLowerBound
end

section


/-!
# Fundamental Properties and Normalized Derivative Class for Bloch's Constant

Re-exports `blochConstant` ($\mathcal{B}$) from `ChallengeDefs`, defines the normalized Bloch
derivative class `IsNormalizedBlochDeriv`, proves disk-inclusion radius geometry, and establishes
the baseline bounds $0 \le \mathcal{B} \le 1$.
-/


set_option autoImplicit false

namespace BlochConstantLowerBound

open Metric Set

/-- A function `f : ℂ → ℂ` belongs to the **normalized Bloch derivative class** $\mathcal{B}_{\mathrm{norm}}$
if `f` is holomorphic on `ball 0 1`, `f 0 = 1`, and `(1 - ‖z‖^2) * ‖f z‖ ≤ 1` for all `z ∈ ball 0 1`. -/
structure IsNormalizedBlochDeriv (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  map_zero : f 0 = 1
  hyperbolic_bound : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 1

/-- If a nonempty open ball `ball x r` (`0 < r`) in `ℂ` is contained in `ball y d`, then
`‖x - y‖ + r ≤ d`. -/
theorem norm_sub_add_radius_le_of_ball_subset_ball {x y : ℂ} {r d : ℝ}
    (hr : 0 < r) (hsub : ball x r ⊆ ball y d) :
    ‖x - y‖ + r ≤ d := by
  by_contra hlt
  push Not at hlt
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, zero_add] at hlt
    have hd_lt : max 0 d < r := max_lt hr hlt
    let t : ℝ := (max 0 d + r) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith [le_max_left (0 : ℝ) d]
    have ht_lt_r : t < r := by dsimp [t]; linarith
    have ht_gt_d : d < t := by dsimp [t]; linarith [le_max_right (0 : ℝ) d]
    have hmem : x + (t : ℂ) ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_r
    have hin : x + (t : ℂ) ∈ ball x d := hsub hmem
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at hin
    linarith
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let u : ℂ := ((‖x - y‖ : ℂ))⁻¹ * (x - y)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    let δ : ℝ := min (r / 2) ((‖x - y‖ + r - d) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let t : ℝ := r - δ
    have ht_pos : 0 < t := by
      have : δ ≤ r / 2 := min_le_left _ _
      dsimp [t]; linarith
    have ht_lt_r : t < r := by dsimp [t]; linarith
    have hmem : x + (t : ℂ) * u ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      exact ht_lt_r
    have hin : x + (t : ℂ) * u ∈ ball y d := hsub hmem
    rw [mem_ball, dist_eq_norm] at hin
    have hvec : x + (t : ℂ) * u - y = ((‖x - y‖ + t : ℝ) : ℂ) * u := by
      dsimp [u]
      have hneC : ((‖x - y‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have h1 : x - y = ((‖x - y‖ : ℝ) : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hneC, one_mul]
      calc x + (t : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) - y
          = (x - y) + (t : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by ring
        _ = ((‖x - y‖ : ℝ) : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) +
              (t : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by nth_rw 1 [h1]
        _ = ((‖x - y‖ + t : ℝ) : ℂ) * (((‖x - y‖ : ℝ) : ℂ)⁻¹ * (x - y)) := by push_cast; ring
    have hsum_pos : 0 < ‖x - y‖ + t := by linarith
    rw [hvec, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le, hu_norm,
      mul_one] at hin
    have hδ_le : δ ≤ (‖x - y‖ + r - d) / 2 := min_le_right _ _
    dsimp [t] at hin
    linarith

/-- Radius monotonicity for nested balls in `ℂ`. -/
theorem radius_le_of_ball_subset_ball {x y : ℂ} {r d : ℝ}
    (hr : 0 < r) (hsub : ball x r ⊆ ball y d) :
    r ≤ d := by
  have h := norm_sub_add_radius_le_of_ball_subset_ball hr hsub
  linarith [norm_nonneg (x - y)]

lemma zero_mem_blochSet :
    (0 : ℝ) ∈ {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} :=
  fun _ _ _ => ⟨∅, isOpen_empty, empty_subset _, 0, by simp, injOn_empty _⟩

lemma blochSet_bddAbove :
    BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} := by
  refine ⟨1, fun B hB => ?_⟩
  rcases hB id differentiableOn_id (by simp) with ⟨S, _, hS, x, hball, _⟩
  rw [image_id] at hball
  by_cases hpos : 0 < B
  · exact radius_le_of_ball_subset_ball hpos (hball ▸ hS)
  · linarith

/-- `0 ≤ blochConstant`. -/
theorem blochConstant_nonneg : 0 ≤ blochConstant :=
  le_csSup blochSet_bddAbove zero_mem_blochSet

/-- `blochConstant ≤ 1` ($\mathcal{B} \le 1$). -/
theorem blochConstant_le_one : blochConstant ≤ 1 := by
  refine csSup_le ⟨0, zero_mem_blochSet⟩ fun B hB => ?_
  rcases hB id differentiableOn_id (by simp) with ⟨S, _, hS, x, hball, _⟩
  rw [image_id] at hball
  by_cases hpos : 0 < B
  · exact radius_le_of_ball_subset_ball hpos (hball ▸ hS)
  · linarith

end BlochConstantLowerBound
end

section


/-!
# Bonk's Sharp Distortion Theorem for Normalized Bloch Derivatives

Proves Bonk's sharp real-part distortion inequality (Bonk, *Proc. Amer. Math. Soc.* 110, 1990):
for every `f` in the normalized Bloch derivative class `IsNormalizedBlochDeriv f` and every
`z ∈ Metric.ball (0 : ℂ) (1 / Real.sqrt 3)`,
$$\operatorname{Re} f(z) \ge \frac{1 - \sqrt{3}\|z\|}{(1 - \|z\|/\sqrt{3})^3} > 0.$$

The proof is completely self-contained and uses the horodisk parametrization
$z(\zeta) = \frac{\sqrt{3}}{4}(1 + \zeta)$ on $|\zeta| \le 1$, where the boundary algebraic
identity $1 - \|z(\zeta)\|^2 = \|(3 - \zeta)/4\|^2 = \frac{5 - 3\operatorname{Re}\zeta}{8}$ on
$\|\zeta\| = 1$ allows applying the Maximum Modulus Principle to
$H(\zeta) = f(z(\zeta))\bigl(\frac{3 - \zeta}{4}\bigr)^2$, followed by a boundary Julia–Carathéodory
slope inequality at $\zeta = -1$ derived directly from the centered Schwarz lemma.
-/


set_option autoImplicit false

namespace BlochConstantLowerBound

open Metric Set Filter

lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- `IsNormalizedBlochDeriv` is invariant under unit-circle rotations `z ↦ f (u * z)`. -/
theorem IsNormalizedBlochDeriv.rotate {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    IsNormalizedBlochDeriv (fun z => f (u * z)) where
  differentiableOn := by
    refine hf.differentiableOn.comp (differentiableOn_id.const_mul u) ?_
    intro z hz
    simp only [mem_ball, dist_zero_right, norm_mul, hu, one_mul] at hz ⊢
    exact hz
  map_zero := by simp [hf.map_zero]
  hyperbolic_bound := by
    intro z hz
    have huz : u * z ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_mul, hu, one_mul] at hz ⊢
      exact hz
    have h := hf.hyperbolic_bound (u * z) huz
    simpa [norm_mul, hu] using h

/-- Every normalized Bloch derivative `f` satisfies `deriv f 0 = 0`, because `(1 - ‖z‖^2)‖f z‖`
attains its maximum value `1` at `z = 0`. -/
theorem IsNormalizedBlochDeriv.deriv_zero {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    deriv f 0 = 0 := by
  set d := deriv f 0
  by_contra hd
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let u : ℂ := ((‖d‖⁻¹ : ℝ) : ℂ) * star d
  have hu_norm : ‖u‖ = 1 := by
    change ‖((‖d‖⁻¹ : ℝ) : ℂ) * star d‖ = 1
    rw [norm_mul, Complex.norm_real, norm_star, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  have hdu_re : (u * d).re = ‖d‖ := by
    have hsq : d.re * d.re + d.im * d.im = ‖d‖ ^ 2 := by
      linarith [complex_norm_sq_eq d]
    change ((((‖d‖⁻¹ : ℝ) : ℂ) * star d) * d).re = ‖d‖
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, add_zero]
    calc (‖d‖⁻¹ * d.re) * d.re - (‖d‖⁻¹ * -d.im) * d.im
        = ‖d‖⁻¹ * (d.re * d.re + d.im * d.im) := by ring
      _ = ‖d‖⁻¹ * ‖d‖ ^ 2 := by rw [hsq]
      _ = ‖d‖ := by field_simp [hd_pos.ne']
  have hf0_at : HasDerivAt f d 0 :=
    (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have h0u : ((0 : ℝ) : ℂ) * u = 0 := by simp
  have hf0 : HasDerivAt f d (((0 : ℝ) : ℂ) * u) := h0u.symm ▸ hf0_at
  let γ : ℝ → ℝ := fun r => (f ((r : ℂ) * u)).re
  have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * u) u 0 := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u
    have heq : Complex.ofRealCLM 1 * u = u := by simp
    rw [heq] at h1
    exact h1
  have hcompC : HasDerivAt (fun r : ℝ => f ((r : ℂ) * u)) (u * d) 0 := by
    have hc := (hf0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hlin
    change HasDerivAt (f ∘ fun r : ℝ => (r : ℂ) * u) ((ContinuousLinearMap.toSpanSingleton ℂ d) u) 0 at hc
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc
    exact hc
  have hγ : HasDerivAt γ (u * d).re 0 := by
    have hc := (Complex.reCLM.hasFDerivAt (x := f (((0 : ℝ) : ℂ) * u))).comp_hasDerivAt
      (0 : ℝ) hcompC
    exact hc
  have hγ0 : γ 0 = 1 := by simp [γ, hf.map_zero]
  have hslope_le : slope γ 0 ≤ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] (fun r : ℝ => r / (1 - r ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    rcases hr with ⟨hr0, hr1⟩
    have hmem : (r : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, hu_norm, mul_one]
      exact hr1
    have hb := hf.hyperbolic_bound ((r : ℂ) * u) hmem
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hu_norm, mul_one] at hb
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    have hre_le : γ r ≤ 1 / (1 - r ^ 2) := by
      have h1 : (1 - r ^ 2) * γ r ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1mr2.le).trans hb
      exact (le_div_iff₀' h1mr2).mpr h1
    rw [slope_def_field, hγ0, sub_zero]
    calc (γ r - 1) / r ≤ (1 / (1 - r ^ 2) - 1) / r :=
          div_le_div_of_nonneg_right (sub_le_sub_right hre_le 1) hr0.le
      _ = r / (1 - r ^ 2) := by field_simp [hr0.ne', h1mr2.ne']; ring
  have htend_rhs : Tendsto (fun r : ℝ => r / (1 - r ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : ContinuousAt (fun r : ℝ => r / (1 - r ^ 2)) 0 := by
      refine ContinuousAt.div continuousAt_id ?_ ?_
      · exact continuousAt_const.sub (continuousAt_id.pow 2)
      · change (1 : ℝ) - (0 : ℝ)^2 ≠ 0
        norm_num
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_lhs : Tendsto (slope γ 0) (nhdsWithin 0 (Ioi 0)) (nhds (u * d).re) :=
    hγ.tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
  have hle : (u * d).re ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hslope_le
  linarith

/-- Horodisk map $z(\zeta) = \frac{\sqrt{3}}{4}(1 + \zeta)$ sending $\overline{\mathbb{D}}$ strictly
inside the unit disk $\mathbb{D}$. -/
noncomputable def bonkSubdisk (ζ : ℂ) : ℂ :=
  ((Real.sqrt 3 / 4 : ℝ) : ℂ) * (1 + ζ)

/-- Auxiliary bounded holomorphic function $H(\zeta) = f(z(\zeta))\bigl(\frac{3 - \zeta}{4}\bigr)^2$. -/
noncomputable def bonkAux (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  f (bonkSubdisk ζ) * ((3 - ζ) / 4) ^ 2

private lemma sqrt_three_lt_seven_fourths : Real.sqrt 3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma bonkSubdisk_mem_unit_ball {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (6 / 5)) :
    bonkSubdisk ζ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at hζ ⊢
  unfold bonkSubdisk
  have hs3_nonneg : 0 ≤ Real.sqrt 3 / 4 := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs3_nonneg]
  have h1 : ‖1 + ζ‖ ≤ 1 + ‖ζ‖ := by simpa using norm_add_le (1 : ℂ) ζ
  have hs3 : Real.sqrt 3 < 7 / 4 := sqrt_three_lt_seven_fourths
  nlinarith

private lemma bonkAux_differentiableOn {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    DifferentiableOn ℂ (bonkAux f) (ball 0 (6 / 5)) := by
  have hsub : Differentiable ℂ bonkSubdisk :=
    (differentiable_const (1 : ℂ) |>.add differentiable_id).const_mul _
  have hf_comp : DifferentiableOn ℂ (fun ζ => f (bonkSubdisk ζ)) (ball 0 (6 / 5)) :=
    hf.differentiableOn.comp hsub.differentiableOn (fun _ hz => bonkSubdisk_mem_unit_ball hz)
  have hpoly : Differentiable ℂ (fun ζ : ℂ => ((3 - ζ) / 4) ^ 2) :=
    (((differentiable_const (3 : ℂ)).sub differentiable_id).div_const 4).pow 2
  exact hf_comp.mul hpoly.differentiableOn

private lemma bonkAux_norm_le_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    ‖bonkAux f ζ‖ ≤ 1 := by
  have hsub_cl : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (6 / 5) :=
    closedBall_subset_ball (by norm_num)
  have hdiff : DiffContOnCl ℂ (bonkAux f) (ball (0 : ℂ) 1) :=
    ((bonkAux_differentiableOn hf).mono (by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hsub_cl)).diffContOnCl
  have hfront : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖bonkAux f w‖ ≤ 1 := by
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 := complex_norm_sq_eq w
      rw [hw] at h1
      linarith
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hz_sq : ‖bonkSubdisk w‖ ^ 2 = (3 + 3 * w.re) / 8 := by
      rw [complex_norm_sq_eq]
      unfold bonkSubdisk
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_mul, sub_zero,
        zero_add, add_zero]
      calc (Real.sqrt 3 / 4 * (1 + w.re)) ^ 2 + (Real.sqrt 3 / 4 * w.im) ^ 2
          = ((Real.sqrt 3) ^ 2 / 16) * ((1 + w.re) ^ 2 + w.im ^ 2) := by ring
        _ = (3 / 16) * ((1 + w.re) ^ 2 + w.im ^ 2) := by rw [hs3_sq]
        _ = (3 + 3 * w.re) / 8 := by linarith [hw_sq]
    have hfac_sq : ‖(3 - w) / 4‖ ^ 2 = 1 - ‖bonkSubdisk w‖ ^ 2 := by
      rw [hz_sq, complex_norm_sq_eq]
      have hre : ((3 - w) / 4).re = (3 - w.re) / 4 := by
        change ((3 - w) * (4⁻¹ : ℂ)).re = (3 - w.re) / 4
        simp [div_eq_mul_inv]
      have him : ((3 - w) / 4).im = -w.im / 4 := by
        change ((3 - w) * (4⁻¹ : ℂ)).im = -w.im / 4
        simp [div_eq_mul_inv]
      rw [hre, him]
      linarith [hw_sq]
    unfold bonkAux
    rw [norm_mul, norm_pow, hfac_sq, mul_comm]
    exact hf.hyperbolic_bound (bonkSubdisk w)
      (bonkSubdisk_mem_unit_ball (hsub_cl (sphere_subset_closedBall (by rwa [mem_sphere_zero_iff_norm]))))
  have hcl : ζ ∈ closure (ball (0 : ℂ) 1) := by
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hcl

private lemma bonkAux_hasDerivAt_neg_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    HasDerivAt (bonkAux f) (-1 / 2 : ℂ) (-1 : ℂ) := by
  have hsub_val : bonkSubdisk (-1 : ℂ) = 0 := by simp [bonkSubdisk]
  have hsub_d : HasDerivAt bonkSubdisk ((Real.sqrt 3 / 4 : ℝ) : ℂ) (-1 : ℂ) := by
    unfold bonkSubdisk
    have h1 := ((hasDerivAt_id (-1 : ℂ)).const_add 1).const_mul ((Real.sqrt 3 / 4 : ℝ) : ℂ)
    rw [mul_one] at h1
    exact h1
  have hf_d : HasDerivAt f 0 (bonkSubdisk (-1 : ℂ)) := by
    rw [hsub_val]
    have h0 := (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rwa [hf.deriv_zero] at h0
  have hcomp_d : HasDerivAt (f ∘ bonkSubdisk) 0 (-1 : ℂ) := by
    have hc := hf_d.comp (-1 : ℂ) hsub_d
    rw [zero_mul] at hc
    exact hc
  have hlin_d : HasDerivAt (fun ζ : ℂ => (3 - ζ) / 4) (-1 / 4 : ℂ) (-1 : ℂ) := by
    convert ((hasDerivAt_id (-1 : ℂ)).const_sub 3).div_const 4 using 1
    norm_num
  have hpoly_d : HasDerivAt (fun ζ : ℂ => ((3 - ζ) / 4) ^ 2) (-1 / 2 : ℂ) (-1 : ℂ) := by
    convert hlin_d.pow 2 using 1
    norm_num
  have hprod : HasDerivAt (fun ζ => (f ∘ bonkSubdisk) ζ * ((3 - ζ) / 4) ^ 2)
      (0 * ((3 - (-1 : ℂ)) / 4) ^ 2 + (f ∘ bonkSubdisk) (-1 : ℂ) * (-1 / 2 : ℂ)) (-1 : ℂ) :=
    hcomp_d.mul hpoly_d
  change HasDerivAt (fun ζ => (f ∘ bonkSubdisk) ζ * ((3 - ζ) / 4) ^ 2) (-1 / 2 : ℂ) (-1 : ℂ)
  convert hprod using 1
  simp only [Function.comp_apply, hsub_val, hf.map_zero]
  norm_num

set_option maxHeartbeats 3200000 in
private lemma bonkAux_re_ge_on_real {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {t : ℝ} (ht_gt : -1 < t) (ht_lt : t < 1) :
    (1 - 3 * t) / (3 - t) ≤ (bonkAux f (t : ℂ)).re := by
  let φ : ℂ → ℂ := fun w => (w + (t : ℂ)) / (1 + (t : ℂ) * w)
  have hφ_denom : ∀ {w : ℂ}, ‖w‖ ≤ 1 → 1 + (t : ℂ) * w ≠ 0 := by
    intro w hw hzero
    have habs : |t| < 1 := abs_lt.mpr ⟨ht_gt, ht_lt⟩
    have h1 : ‖(t : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |t| * ‖w‖ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg t)
        _ = |t| := mul_one _
        _ < 1 := habs
    have h2 : ‖(t : ℂ) * w‖ = 1 := by
      have htw : (t : ℂ) * w = -1 := eq_neg_of_add_eq_zero_right hzero
      rw [htw, norm_neg, norm_one]
    linarith
  have hφ_maps : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → φ w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw ⊢
    have hden_pos : 0 < ‖1 + (t : ℂ) * w‖ :=
      norm_pos_iff.mpr (hφ_denom hw.le)
    change ‖(w + (t : ℂ)) / (1 + (t : ℂ) * w)‖ < 1
    rw [norm_div, div_lt_one hden_pos]
    have hid : ‖1 + (t : ℂ) * w‖ ^ 2 - ‖w + (t : ℂ)‖ ^ 2 = (1 - t ^ 2) * (1 - ‖w‖ ^ 2) := by
      simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, zero_add]
      ring
    have hpos : 0 < ‖1 + (t : ℂ) * w‖ ^ 2 - ‖w + (t : ℂ)‖ ^ 2 := by
      rw [hid]
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith
      have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      positivity
    nlinarith [norm_nonneg (w + (t : ℂ))]
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    refine (differentiableOn_id.add (differentiableOn_const _)).div
      ((differentiableOn_const _).add (differentiableOn_id.const_mul _)) ?_
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    exact hφ_denom hw.le
  let Ft : ℂ → ℂ := fun w => bonkAux f (φ w)
  have hsub_b : ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) (6 / 5) := ball_subset_ball (by norm_num)
  have hFt_diff : DifferentiableOn ℂ Ft (ball 0 1) :=
    ((bonkAux_differentiableOn hf).mono hsub_b).comp hφ_diff (fun _ hw => hφ_maps hw)
  have hFt_le : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → ‖Ft w‖ ≤ 1 :=
    fun hw => bonkAux_norm_le_one hf (ball_subset_closedBall (hφ_maps hw))
  have h1mt : (1 : ℝ) - t ≠ 0 := by linarith
  have h1mtC : (1 : ℂ) - (t : ℂ) ≠ 0 := by
    exact_mod_cast h1mt
  have hφ_neg1 : φ (-1 : ℂ) = -1 := by
    dsimp [φ]
    have hden : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) = 1 - (t : ℂ) := by ring
    rw [hden]
    field_simp [h1mtC]
    ring
  have hφ_d_neg1 : HasDerivAt φ (((1 + t) / (1 - t) : ℝ) : ℂ) (-1 : ℂ) := by
    have hnum : HasDerivAt (fun w : ℂ => w + (t : ℂ)) 1 (-1 : ℂ) :=
      (hasDerivAt_id (-1 : ℂ)).add_const (t : ℂ)
    have hden : HasDerivAt (fun w : ℂ => 1 + (t : ℂ) * w) (t : ℂ) (-1 : ℂ) := by
      simpa using ((hasDerivAt_id (-1 : ℂ)).const_mul (t : ℂ)).const_add 1
    have hden_ne : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) ≠ 0 := by
      have : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) = 1 - (t : ℂ) := by ring
      rwa [this]
    have hq := hnum.div hden hden_ne
    convert hq using 1
    push_cast
    have hd2 : (1 : ℂ) + (t : ℂ) * (-1 : ℂ) = 1 - (t : ℂ) := by ring
    rw [hd2]
    field_simp [h1mtC]
    ring
  have hFt_neg1 : Ft (-1 : ℂ) = 1 := by
    dsimp [Ft]
    rw [hφ_neg1]
    unfold bonkAux bonkSubdisk
    rw [show (1 : ℂ) + (-1 : ℂ) = 0 by ring, mul_zero, hf.map_zero]
    norm_num
  let slopeFt : ℝ := -(1 + t) / (2 * (1 - t))
  have hFt_d_neg1 : HasDerivAt Ft (slopeFt : ℂ) (-1 : ℂ) := by
    have hb : HasDerivAt (bonkAux f) (-1 / 2 : ℂ) (φ (-1 : ℂ)) := by
      rw [hφ_neg1]
      exact bonkAux_hasDerivAt_neg_one hf
    have hc : HasDerivAt (bonkAux f ∘ φ) ((-1 / 2 : ℂ) * (((1 + t) / (1 - t) : ℝ) : ℂ)) (-1 : ℂ) :=
      hb.comp (-1 : ℂ) hφ_d_neg1
    change HasDerivAt (bonkAux f ∘ φ) ((-(1 + t) / (2 * (1 - t)) : ℝ) : ℂ) (-1 : ℂ)
    convert hc using 1
    push_cast
    field_simp [h1mtC]
  set a : ℂ := Ft 0
  have ha_eq : a = bonkAux f (t : ℂ) := by
    dsimp [a, Ft, φ]
    simp
  have ha_lt_one : ‖a‖ < 1 := by
    have ha_le : ‖a‖ ≤ 1 := hFt_le (mem_ball_self zero_lt_one)
    refine lt_of_le_of_ne ha_le ?_
    intro ha_norm1
    have han : AnalyticOnNhd ℂ Ft (ball 0 1) := hFt_diff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
      ⟨w₀, hconst⟩ | hopen
    · have hw0 : w₀ = a := (hconst 0 (mem_ball_self zero_lt_one)).symm
      have hFt_on_r : ∀ r ∈ Ioo (0 : ℝ) 1, Ft (-(r : ℂ)) = a := by
        intro r hr
        have hmem : -(r : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hr.1.le]
          exact hr.2
        exact (hconst _ hmem).trans hw0
      have htend_neg1 : Tendsto (fun r : ℝ => -(r : ℂ)) (nhdsWithin 1 (Iio 1)) (nhds (-1 : ℂ)) :=
        ((Complex.continuous_ofReal.neg).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have hFt_cont : Tendsto (fun r : ℝ => Ft (-(r : ℂ))) (nhdsWithin 1 (Iio 1)) (nhds 1) := by
        rw [← hFt_neg1]
        exact hFt_d_neg1.continuousAt.tendsto.comp htend_neg1
      have hFt_const_lim :
          Tendsto (fun r : ℝ => Ft (-(r : ℂ))) (nhdsWithin 1 (Iio 1)) (nhds a) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact (hFt_on_r r hr).symm
      have ha1 : a = 1 := tendsto_nhds_unique hFt_const_lim hFt_cont
      let γF : ℝ → ℝ := fun x => (Ft (-(x : ℂ))).re
      have hslope_zero :
          ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), slope γF 1 r = 0 := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        dsimp [γF]
        rw [slope_def_field, hFt_on_r r hr, show (-(1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num]
        simp [hFt_neg1, ha1]
      have hlin_neg : HasDerivAt (fun x : ℝ => -(x : ℂ)) (-1 : ℂ) 1 :=
        (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).neg
      have hcompR : HasDerivAt (fun x : ℝ => Ft (-(x : ℂ))) (-(slopeFt : ℂ)) 1 := by
        have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by norm_num
        have hFt' : HasDerivAt Ft (slopeFt : ℂ) (-((1 : ℝ) : ℂ)) := by rwa [h1]
        have hc := (hFt'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1 : ℝ) hlin_neg
        change HasDerivAt (Ft ∘ fun x : ℝ => -(x : ℂ))
          ((ContinuousLinearMap.toSpanSingleton ℂ (slopeFt : ℂ)) (-1)) 1 at hc
        rw [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul] at hc
        exact hc
      have hreR : HasDerivAt γF (-slopeFt) 1 := by
        have hc := (Complex.reCLM.hasFDerivAt (x := Ft (-((1 : ℝ) : ℂ)))).comp_hasDerivAt
          (1 : ℝ) hcompR
        have heq : Complex.reCLM (-(slopeFt : ℂ)) = -slopeFt := by simp
        rw [heq] at hc
        exact hc
      have htend_s :
          Tendsto (slope γF 1) (nhdsWithin 1 (Iio 1)) (nhds (-slopeFt)) :=
        hreR.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ hx => ne_of_lt hx)
      have htend_0 :
          Tendsto (slope γF 1) (nhdsWithin 1 (Iio 1)) (nhds 0) :=
        tendsto_const_nhds.congr' (hslope_zero.mono fun _ h => h.symm)
      have hzero_s : -slopeFt = 0 := tendsto_nhds_unique htend_s htend_0
      dsimp [slopeFt] at hzero_s
      have : 1 + t = 0 := by
        have h2ne : 2 * (1 - t) ≠ 0 := by linarith
        have := (div_eq_zero_iff.mp (neg_eq_zero.mp (by linarith : -(-(1 + t) / (2 * (1 - t))) = 0)))
        rcases this with h | h
        · linarith
        · exact absurd h h2ne
      linarith
    · have hisOpen : IsOpen (Ft '' ball 0 1) := hopen (ball 0 1) Subset.rfl isOpen_ball
      have ha_mem : a ∈ Ft '' ball 0 1 := ⟨0, mem_ball_self zero_lt_one, rfl⟩
      rcases Metric.isOpen_iff.mp hisOpen a ha_mem with ⟨ε, hε, hball⟩
      have hpt : a + ((ε / 2 : ℝ) : ℂ) * a ∈ ball a ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), ha_norm1, mul_one]
        linarith
      rcases hball hpt with ⟨w, hw, hw_eq⟩
      have hle := hFt_le hw
      rw [hw_eq] at hle
      have heq : a + ((ε / 2 : ℝ) : ℂ) * a = ((1 + ε / 2 : ℝ) : ℂ) * a := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), ha_norm1,
        mul_one] at hle
      linarith
  let τ : ℂ → ℂ := fun u => (u - a) / (1 - star a * u)
  have hτ_denom : ∀ {u : ℂ}, ‖u‖ ≤ 1 → 1 - star a * u ≠ 0 := by
    intro u hu hzero
    have h1 : ‖star a * u‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖a‖ * ‖u‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg a)
        _ = ‖a‖ := mul_one _
        _ < 1 := ha_lt_one
    have h2 : ‖star a * u‖ = 1 := by
      have hsu : star a * u = 1 := (sub_eq_zero.mp hzero).symm
      rw [hsu, norm_one]
    linarith
  have hτ_le : ∀ {u : ℂ}, ‖u‖ ≤ 1 → ‖τ u‖ ≤ 1 := by
    intro u hu
    have hden_pos : 0 < ‖1 - star a * u‖ := norm_pos_iff.mpr (hτ_denom hu)
    change ‖(u - a) / (1 - star a * u)‖ ≤ 1
    rw [norm_div, div_le_one hden_pos]
    have hid : ‖1 - star a * u‖ ^ 2 - ‖u - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have hnonneg : 0 ≤ ‖1 - star a * u‖ ^ 2 - ‖u - a‖ ^ 2 := by
      rw [hid]
      have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have hu2 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      positivity
    nlinarith [norm_nonneg (u - a)]
  let G : ℂ → ℂ := fun w => τ (Ft w)
  have hG0 : G 0 = 0 := by simp [G, τ, a]
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) := by
    intro w hw
    have hu_le : ‖Ft w‖ ≤ 1 := hFt_le hw
    have hτ_at : DifferentiableAt ℂ τ (Ft w) :=
      (differentiableAt_id.sub (differentiableAt_const a)).div
        ((differentiableAt_const 1).sub ((differentiableAt_const (star a)).mul differentiableAt_id))
        (hτ_denom hu_le)
    exact (hτ_at.comp w (hFt_diff.differentiableAt (isOpen_ball.mem_nhds hw))).differentiableWithinAt
  have hG_maps : MapsTo G (ball 0 1) (closedBall (G 0) 1) := by
    rw [hG0]
    intro w hw
    rw [mem_closedBall_zero_iff]
    exact hτ_le (hFt_le hw)
  have hG_schwarz : ∀ r ∈ Ioo (0 : ℝ) 1, ‖G (-(r : ℂ))‖ ≤ r := by
    intro r hr
    have hmem : -(r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG_diff hG_maps hmem
    rw [hG0, dist_zero_right, dist_zero_right, div_one, one_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le] at h
    exact h
  have h1ma_ne : 1 - a ≠ 0 := by
    intro h
    have : a = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at ha_lt_one
    exact lt_irrefl 1 ha_lt_one
  have h1m_stara_ne : 1 - star a ≠ 0 := by
    have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
    simpa using hτ_denom h1
  have hG_neg1 : G (-1 : ℂ) = (1 - a) / (1 - star a) := by
    simp [G, hFt_neg1, τ]
  have hG_neg1_norm : ‖G (-1 : ℂ)‖ = 1 := by
    rw [hG_neg1, norm_div]
    have hst : ‖1 - star a‖ = ‖1 - a‖ := by
      have : 1 - star a = star (1 - a) := by simp
      rw [this, norm_star]
    rw [hst, div_self (norm_ne_zero_iff.mpr h1ma_ne)]
  have hτ_d1 : HasDerivAt τ (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) 1 := by
    have hnum : HasDerivAt (fun u : ℂ => u - a) 1 1 := (hasDerivAt_id 1).sub_const a
    have hden : HasDerivAt (fun u : ℂ => 1 - star a * u) (-star a) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).const_mul (star a)).const_sub 1
    have hden1 : 1 - star a * (1 : ℂ) ≠ 0 := by simpa using h1m_stara_ne
    have hq := hnum.div hden hden1
    convert hq using 1
    have hnorm_a : ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [Complex.ofReal_sub, Complex.ofReal_one, hnorm_a]
    simp only [mul_one, one_mul]
    apply congrArg (fun z : ℂ => z / (1 - star a)^2)
    ring
  let g' : ℂ := (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) * (slopeFt : ℂ)
  have hG_d_neg1 : HasDerivAt G g' (-1 : ℂ) := by
    have hτ' : HasDerivAt τ (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) (Ft (-1 : ℂ)) := by
      rwa [hFt_neg1]
    exact hτ'.comp (-1 : ℂ) hFt_d_neg1
  let ψ : ℝ → ℝ := fun r => (star (G (-1 : ℂ)) * G (-(r : ℂ))).re
  have hψ1 : ψ 1 = 1 := by
    change (star (G (-1 : ℂ)) * G (-((1 : ℝ) : ℂ))).re = 1
    have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by norm_num
    rw [h1]
    have hmul : star (G (-1 : ℂ)) * G (-1 : ℂ) = ((‖G (-1 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [hmul, hG_neg1_norm]
    norm_num
  have hlin_neg : HasDerivAt (fun r : ℝ => -(r : ℂ)) (-1 : ℂ) 1 :=
    (Complex.ofRealCLM.hasDerivAt (x := (1 : ℝ))).neg
  have hG_compR : HasDerivAt (fun r : ℝ => G (-(r : ℂ))) (-g') 1 := by
    have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by norm_num
    have hG' : HasDerivAt G g' (-((1 : ℝ) : ℂ)) := by rwa [h1]
    have hc := (hG'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1 : ℝ) hlin_neg
    change HasDerivAt (G ∘ fun r : ℝ => -(r : ℂ))
      ((ContinuousLinearMap.toSpanSingleton ℂ g') (-1)) 1 at hc
    rw [ContinuousLinearMap.toSpanSingleton_apply, neg_one_smul] at hc
    exact hc
  have hmul_compR :
      HasDerivAt (fun r : ℝ => star (G (-1 : ℂ)) * G (-(r : ℂ))) (-(star (G (-1 : ℂ)) * g')) 1 := by
    have hc := hG_compR.const_mul (star (G (-1 : ℂ)))
    have heq : star (G (-1 : ℂ)) * (-g') = -(star (G (-1 : ℂ)) * g') := by ring
    rw [heq] at hc
    exact hc
  have hψ_d1 : HasDerivAt ψ (-(star (G (-1 : ℂ)) * g').re) 1 := by
    have hc := (Complex.reCLM.hasFDerivAt
      (x := star (G (-1 : ℂ)) * G (-((1 : ℝ) : ℂ)))).comp_hasDerivAt (1 : ℝ) hmul_compR
    have heq : Complex.reCLM (-(star (G (-1 : ℂ)) * g')) = -(star (G (-1 : ℂ)) * g').re := by
      simp
    rw [heq] at hc
    exact hc
  have hslope_ge : ∀ᶠ r in nhdsWithin (1 : ℝ) (Iio 1), 1 ≤ slope ψ 1 r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hψ_le : ψ r ≤ r := by
      calc ψ r ≤ ‖star (G (-1 : ℂ)) * G (-(r : ℂ))‖ := Complex.re_le_norm _
        _ = ‖G (-1 : ℂ)‖ * ‖G (-(r : ℂ))‖ := by rw [norm_mul, norm_star]
        _ = ‖G (-(r : ℂ))‖ := by rw [hG_neg1_norm, one_mul]
        _ ≤ r := hG_schwarz r hr
    have hr1_neg : r - 1 < 0 := sub_neg.mpr hr.2
    rw [slope_def_field, hψ1]
    rw [le_div_iff_of_neg hr1_neg]
    linarith
  have htend_ψ : Tendsto (slope ψ 1) (nhdsWithin 1 (Iio 1)) (nhds (-(star (G (-1 : ℂ)) * g').re)) :=
    hψ_d1.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ hx => ne_of_lt hx)
  have hbound : 1 ≤ -(star (G (-1 : ℂ)) * g').re :=
    ge_of_tendsto htend_ψ hslope_ge
  have hprod_eq :
      star (G (-1 : ℂ)) * g' =
        (((1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * slopeFt : ℝ) : ℂ) := by
    change star (G (-1 : ℂ)) * ((((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a) ^ 2) * (slopeFt : ℂ)) = _
    rw [hG_neg1, star_div₀, star_sub, star_sub, star_one, star_star]
    have hdenom_norm : (1 - a) * (1 - star a) = ((‖1 - a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      have : (1 - a) * star (1 - a) = (Complex.normSq (1 - a) : ℂ) := Complex.mul_conj (1 - a)
      simpa using this
    have h1ma2_ne : ((‖1 - a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr h1ma_ne)
    push_cast
    calc (1 - star a) / (1 - a) * (((1 - ‖a‖ ^ 2 : ℂ) / (1 - star a) ^ 2) * (slopeFt : ℂ))
        = (1 - ‖a‖ ^ 2 : ℂ) / ((1 - a) * (1 - star a)) * (slopeFt : ℂ) := by
            field_simp [h1ma_ne, h1m_stara_ne]
      _ = (1 - ‖a‖ ^ 2 : ℂ) / ((‖1 - a‖ ^ 2 : ℝ) : ℂ) * (slopeFt : ℂ) := by rw [hdenom_norm]
      _ = _ := by push_cast; rfl
  rw [hprod_eq, Complex.ofReal_re] at hbound
  dsimp [slopeFt] at hbound
  have h_julia : 2 * (1 - t) / (1 + t) ≤ (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 := by
    have h1pt_pos : 0 < 1 + t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    have hsimp : -((1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * (-(1 + t) / (2 * (1 - t)))) =
        ((1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2) * ((1 + t) / (2 * (1 - t))) := by ring
    rw [hsimp] at hbound
    rw [div_le_iff₀ h1pt_pos]
    have h2 : 2 * (1 - t) ≤ (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * (1 + t) := by
      have := mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ 2 * (1 - t))
      calc 2 * (1 - t) = 1 * (2 * (1 - t)) := by ring
        _ ≤ (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * ((1 + t) / (2 * (1 - t))) * (2 * (1 - t)) := this
        _ = (1 - ‖a‖ ^ 2) / ‖1 - a‖ ^ 2 * (1 + t) := by field_simp [h1mt_pos.ne']
    exact h2
  have h1ma_pos : 0 < ‖1 - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1ma_ne)
  have h1pt_pos : 0 < 1 + t := by linarith
  have hcross : 2 * (1 - t) * ‖1 - a‖ ^ 2 ≤ (1 - ‖a‖ ^ 2) * (1 + t) := by
    have := (div_le_div_iff₀ h1pt_pos h1ma_pos).mp h_julia
    linarith
  rw [complex_norm_sq_eq (1 - a), complex_norm_sq_eq a] at hcross
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hcross
  have hare_lt : a.re < 1 := by
    have : a.re ≤ ‖a‖ := Complex.re_le_norm a
    linarith
  have h1mare_pos : 0 < 1 - a.re := by linarith
  have hquad : 2 * (1 - t) * (1 - a.re) ^ 2 ≤ (1 - a.re ^ 2) * (1 + t) := by
    nlinarith [sq_nonneg a.im]
  have hlin_a : 2 * (1 - t) * (1 - a.re) ≤ (1 + a.re) * (1 + t) := by
    have hfac : (1 - a.re ^ 2) * (1 + t) = ((1 + a.re) * (1 + t)) * (1 - a.re) := by ring
    have hfac2 : 2 * (1 - t) * (1 - a.re) ^ 2 = (2 * (1 - t) * (1 - a.re)) * (1 - a.re) := by ring
    rw [hfac, hfac2] at hquad
    exact le_of_mul_le_mul_right hquad h1mare_pos
  have h3mt_pos : 0 < 3 - t := by linarith
  rw [div_le_iff₀ h3mt_pos, ← ha_eq]
  linarith

/-- **Bonk's Sharp Distortion Theorem** (1990): for every normalized Bloch derivative
`f ∈ IsNormalizedBlochDeriv` and every `z` with `‖z‖ < 1 / √3`,
$$\operatorname{Re} f(z) \ge \frac{1 - \sqrt{3}\|z\|}{(1 - \|z\|/\sqrt{3})^3}.$$ -/
theorem bonk_re_lower_bound {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 3)) :
    (1 - Real.sqrt 3 * ‖z‖) / (1 - ‖z‖ / Real.sqrt 3) ^ 3 ≤ (f z).re := by
  rw [mem_ball, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · subst hz0
    simp [hf.map_zero]
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hu_norm : ‖u‖ = 1 := by
      change ‖((‖z‖⁻¹ : ℝ) : ℂ) * z‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hu_mul : u * (‖z‖ : ℂ) = z := by
      dsimp [u]
      have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      calc (((‖z‖⁻¹ : ℝ) : ℂ) * z) * (‖z‖ : ℂ)
          = (((‖z‖⁻¹ : ℝ) : ℂ) * (‖z‖ : ℂ)) * z := by ring
        _ = 1 * z := by
            congr 1
            push_cast
            exact inv_mul_cancel₀ hne
        _ = z := one_mul z
    let t : ℝ := 4 * ‖z‖ / Real.sqrt 3 - 1
    have ht_gt : -1 < t := by
      dsimp [t]
      have : 0 < 4 * ‖z‖ / Real.sqrt 3 := by positivity
      linarith
    have ht_lt_third : t < 1 / 3 := by
      dsimp [t]
      have h1 : ‖z‖ * Real.sqrt 3 < 1 := (lt_div_iff₀ hs3_pos).mp hz
      have h2 : 4 * ‖z‖ < 4 / Real.sqrt 3 := by
        rw [lt_div_iff₀ hs3_pos]
        linarith
      have h3 : (4 / Real.sqrt 3) / Real.sqrt 3 = 4 / 3 := by
        rw [div_div, ← sq, hs3_sq]
      have h4 : 4 * ‖z‖ / Real.sqrt 3 < 4 / 3 := by
        rw [← h3]
        exact div_lt_div_of_pos_right h2 hs3_pos
      linarith
    have ht_lt : t < 1 := by linarith
    have hrot : IsNormalizedBlochDeriv (fun w => f (u * w)) := hf.rotate hu_norm
    have haux := bonkAux_re_ge_on_real hrot ht_gt ht_lt
    have hsub_t : bonkSubdisk (t : ℂ) = (‖z‖ : ℂ) := by
      unfold bonkSubdisk
      dsimp [t]
      push_cast
      have hs3C : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
      field_simp [hs3C]
      ring
    have hfac_t : ((3 - (t : ℂ)) / 4) ^ 2 = (((1 - ‖z‖ / Real.sqrt 3) ^ 2 : ℝ) : ℂ) := by
      have h1 : 3 - t = 4 * (1 - ‖z‖ / Real.sqrt 3) := by dsimp [t]; ring
      have h1C : (3 : ℂ) - (t : ℂ) = 4 * (1 - (‖z‖ : ℂ) / (Real.sqrt 3 : ℂ)) := by
        exact_mod_cast h1
      rw [h1C]
      push_cast
      ring
    have hbonk_eq :
        (bonkAux (fun w => f (u * w)) (t : ℂ)).re =
          (f z).re * (1 - ‖z‖ / Real.sqrt 3) ^ 2 := by
      unfold bonkAux
      rw [hsub_t, hfac_t]
      dsimp only
      rw [hu_mul, mul_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, mul_comm]
    rw [hbonk_eq] at haux
    have hden_pos : 0 < 1 - ‖z‖ / Real.sqrt 3 := by
      have : 3 - t = 4 * (1 - ‖z‖ / Real.sqrt 3) := by dsimp [t]; ring
      linarith
    have h3mt : 3 - t = 4 * (1 - ‖z‖ / Real.sqrt 3) := by dsimp [t]; ring
    have h1m3t : 1 - 3 * t = 4 * (1 - Real.sqrt 3 * ‖z‖) := by
      dsimp [t]
      have hsq3 : (3 : ℝ) / Real.sqrt 3 = Real.sqrt 3 := by
        rw [div_eq_iff hs3_pos.ne', ← sq, hs3_sq]
      calc 1 - 3 * (4 * ‖z‖ / Real.sqrt 3 - 1)
          = 4 - 4 * ((3 / Real.sqrt 3) * ‖z‖) := by ring
        _ = 4 * (1 - Real.sqrt 3 * ‖z‖) := by rw [hsq3]; ring
    have hfrac : (1 - 3 * t) / (3 - t) = (1 - Real.sqrt 3 * ‖z‖) / (1 - ‖z‖ / Real.sqrt 3) := by
      rw [h1m3t, h3mt]
      field_simp [hden_pos.ne']
    rw [hfrac] at haux
    have hsq_pos : 0 < (1 - ‖z‖ / Real.sqrt 3) ^ 2 := sq_pos_of_pos hden_pos
    have hdiv := (div_le_iff₀ hsq_pos).mpr haux
    convert hdiv using 1
    field_simp [hden_pos.ne']

/-- Strictly positive real part on the universal Bonk disk `‖z‖ < 1 / √3` for every
`f ∈ IsNormalizedBlochDeriv`. -/
theorem bonk_re_pos {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / Real.sqrt 3)) :
    0 < (f z).re := by
  have hle := bonk_re_lower_bound hf hz
  rw [mem_ball, dist_zero_right] at hz
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hnum_pos : 0 < 1 - Real.sqrt 3 * ‖z‖ := by
    have : Real.sqrt 3 * ‖z‖ < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hs3_pos).mp hz
    linarith
  have hden_pos : 0 < 1 - ‖z‖ / Real.sqrt 3 := by
    have : ‖z‖ < Real.sqrt 3 := by
      have h1 : 1 / Real.sqrt 3 < Real.sqrt 3 := by
        rw [div_lt_iff₀ hs3_pos, ← sq, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have : ‖z‖ / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr this
    linarith
  exact lt_of_lt_of_le (div_pos hnum_pos (pow_pos hden_pos 3)) hle

end BlochConstantLowerBound
end

section


/-!
# Normal-Family-Free Hyperbolic Reduction, Schlicht-Disk Criterion, and Ahlfors's Bound

Establishes the analytic bridge from arbitrary holomorphic functions `F` on `ball (0 : ℂ) 1` with
`deriv F 0 = 1` to normalized Bloch functions `G` with `G 0 = 0` and
`IsNormalizedBlochDeriv (deriv G)`:

1. `le_blochConstant_of_normalized`: normal-family-free reduction via radial rescaling `s ∈ (0, 1)`
   and interior maximization of `(1 - ‖z‖^2)‖F_s'(z)‖` on `closedBall 0 1`, avoiding Montel's
   theorem completely.
2. `schlicht_disk_of_pos_re_deriv`: Noshiro–Warschawski univalence on `ball 0 r` (`0 < r < 1`)
   combined with open-mapping connectedness and radial integral boundary projection to produce a
   shifted schlicht disk `ball c ρ` inside `G '' ball 0 r`.
3. `ahlfors_bloch_lower_bound`: unconditional proof of Ahlfors's classical theorem
   $\frac{\sqrt{3}}{4} \le \mathcal{B}$ by integrating Bonk's sharp distortion inequality.
-/


set_option autoImplicit false

namespace BlochConstantLowerBound

open Metric Set Filter

/-- Möbius disk automorphism $\psi_b(w) = \frac{w + b}{1 + \bar{b} w}$ sending $0 \mapsto b$. -/
noncomputable def diskAut (b w : ℂ) : ℂ :=
  (w + b) / (1 + star b * w)

lemma diskAut_denom_ne_zero {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + star b * w ≠ 0 := by
  intro hzero
  have h1 : ‖star b * w‖ < 1 := by
    rw [norm_mul, norm_star]
    calc ‖b‖ * ‖w‖ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg b)
      _ = ‖b‖ := mul_one _
      _ < 1 := hb
  have h2 : ‖star b * w‖ = 1 := by
    have hbw : star b * w = -1 := eq_neg_of_add_eq_zero_right hzero
    rw [hbw, norm_neg, norm_one]
  linarith

lemma diskAut_norm_sq_sub {b w : ℂ} :
    ‖1 + star b * w‖ ^ 2 - ‖w + b‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma diskAut_mem_ball {b w : ℂ} (hb : ‖b‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskAut b w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at hw ⊢
  have hden_pos : 0 < ‖1 + star b * w‖ := norm_pos_iff.mpr (diskAut_denom_ne_zero hb hw.le)
  unfold diskAut
  rw [norm_div, div_lt_one hden_pos]
  have hpos : 0 < ‖1 + star b * w‖ ^ 2 - ‖w + b‖ ^ 2 := by
    rw [diskAut_norm_sq_sub]
    have hb2 : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
    have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity
  nlinarith [norm_nonneg (w + b)]

lemma one_sub_norm_diskAut_sq {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - ‖diskAut b w‖ ^ 2 = (1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + star b * w‖ ^ 2 := by
  have hden_ne : ‖1 + star b * w‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (diskAut_denom_ne_zero hb hw))
  unfold diskAut
  rw [norm_div, div_pow, one_sub_div hden_ne, diskAut_norm_sq_sub]

lemma diskAut_hasDerivAt {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    HasDerivAt (diskAut b) (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 + star b * w) ^ 2) w := by
  have hnum : HasDerivAt (fun z : ℂ => z + b) 1 w := (hasDerivAt_id w).add_const b
  have hden : HasDerivAt (fun z : ℂ => 1 + star b * z) (star b) w := by
    simpa using ((hasDerivAt_id w).const_mul (star b)).const_add 1
  have hden_ne : 1 + star b * w ≠ 0 := diskAut_denom_ne_zero hb hw
  have hq := hnum.div hden hden_ne
  unfold diskAut
  convert hq using 1
  have hnorm_b : ((‖b‖ ^ 2 : ℝ) : ℂ) = star b * b := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    rfl
  rw [Complex.ofReal_sub, Complex.ofReal_one, hnorm_b]
  congr 1
  ring

lemma diskAut_differentiableAt {b w : ℂ} (hb : ‖b‖ < 1) (hw : ‖w‖ ≤ 1) :
    DifferentiableAt ℂ (diskAut b) w :=
  (diskAut_hasDerivAt hb hw).differentiableAt

lemma diskAut_inv_left {b w : ℂ} (hb : ‖b‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) :
    diskAut (-b) (diskAut b w) = w := by
  rw [mem_ball, dist_zero_right] at hw
  have hden1 : 1 + star b * w ≠ 0 := diskAut_denom_ne_zero hb hw.le
  have h1mb2 : (1 : ℂ) - star b * b ≠ 0 := by
    have hnorm_b : ((‖b‖ ^ 2 : ℝ) : ℂ) = star b * b := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      rfl
    rw [← hnorm_b]
    have hpos : (1 : ℝ) - ‖b‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg b]
    exact_mod_cast hpos
  unfold diskAut
  rw [star_neg]
  have hden2 : 1 + -star b * ((w + b) / (1 + star b * w)) =
      (1 - star b * b) / (1 + star b * w) := by
    rw [mul_div_assoc', one_add_div hden1]
    congr 1
    ring
  have hnum2 : (w + b) / (1 + star b * w) + -b =
      (w * (1 - star b * b)) / (1 + star b * w) := by
    rw [← sub_eq_add_neg, div_sub' hden1]
    congr 1
    ring
  rw [hden2, hnum2, div_div_div_cancel_right₀ hden1, mul_div_cancel_right₀ w h1mb2]

lemma diskAut_inv_right {b z : ℂ} (hb : ‖b‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    diskAut b (diskAut (-b) z) = z := by
  have hnb : ‖-b‖ < 1 := by simpa using hb
  simpa using diskAut_inv_left hnb hz

/-- Normal-family-free reduction of `blochConstant` to normalized functions `G` on `ball 0 1`
with `G 0 = 0` and `IsNormalizedBlochDeriv (deriv G)`. -/
theorem le_blochConstant_of_normalized {B : ℝ} (hB : 0 < B)
    (h : ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) → G 0 = 0 →
      IsNormalizedBlochDeriv (deriv G) →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, G '' S = ball x B ∧ InjOn G S) :
    B ≤ blochConstant := by
  suffices hs_all : ∀ s ∈ Ioo (0 : ℝ) 1, s * B ≤ blochConstant by
    by_contra hlt
    push Not at hlt
    have hB_nonneg : 0 ≤ blochConstant := blochConstant_nonneg
    let s : ℝ := max (1 / 2) ((blochConstant + B) / (2 * B))
    have hs_gt : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hs_lt : s < 1 := by
      refine max_lt (by norm_num) ?_
      rw [div_lt_one (by positivity)]
      linarith
    have hs_le : s * B ≤ blochConstant := hs_all s ⟨hs_gt, hs_lt⟩
    have hs_ge : (blochConstant + B) / 2 ≤ s * B := by
      have h1 : (blochConstant + B) / (2 * B) ≤ s := le_max_right _ _
      calc (blochConstant + B) / 2
          = ((blochConstant + B) / (2 * B)) * B := by field_simp [hB.ne']
        _ ≤ s * B := mul_le_mul_of_nonneg_right h1 hB.le
    linarith
  intro s ⟨hs0, hs1⟩
  refine le_csSup blochSet_bddAbove ?_
  intro F hF hdF
  let Fs : ℂ → ℂ := fun z => ((s⁻¹ : ℝ) : ℂ) * F ((s : ℂ) * z)
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hFs_hasDeriv : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / s) →
      HasDerivAt Fs (deriv F ((s : ℂ) * z)) z := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    have hsz : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact (lt_div_iff₀' hs0).mp hz
    have hF_at : HasDerivAt F (deriv F ((s : ℂ) * z)) ((s : ℂ) * z) :=
      (hF.differentiableAt (isOpen_ball.mem_nhds hsz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => (s : ℂ) * w) (s : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (s : ℂ)
    have hc := (hF_at.comp z hlin).const_mul ((s⁻¹ : ℝ) : ℂ)
    change HasDerivAt Fs (((s⁻¹ : ℝ) : ℂ) * (deriv F ((s : ℂ) * z) * (s : ℂ))) z at hc
    have heq : ((s⁻¹ : ℝ) : ℂ) * (deriv F ((s : ℂ) * z) * (s : ℂ)) = deriv F ((s : ℂ) * z) := by
      push_cast
      field_simp [hsC_ne]
    rwa [heq] at hc
  have hFs_diff : DifferentiableOn ℂ Fs (ball 0 (1 / s)) :=
    fun _ hz => (hFs_hasDeriv hz).differentiableAt.differentiableWithinAt
  have hFs_deriv_eq : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / s) → deriv Fs z = deriv F ((s : ℂ) * z) :=
    fun hz => (hFs_hasDeriv hz).deriv
  have h1_lt_invs : (1 : ℝ) < 1 / s := (one_lt_div hs0).mpr hs1
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1 / s) :=
    closedBall_subset_ball h1_lt_invs
  have hdFs_cont : ContinuousOn (deriv Fs) (closedBall 0 1) :=
    ((hFs_diff.analyticOnNhd isOpen_ball).deriv.continuousOn).mono hcl_sub
  let Φ : ℂ → ℝ := fun z => (1 - ‖z‖ ^ 2) * ‖deriv Fs z‖
  have hΦ_cont : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul hdFs_cont.norm
  rcases (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hΦ_cont with ⟨b, hb_cl, hb_max⟩
  rw [isMaxOn_iff] at hb_max
  have hΦ0 : Φ 0 = 1 := by
    have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (1 / s) := mem_ball_self (by positivity)
    simp [Φ, hFs_deriv_eq h0mem, hdF]
  set M : ℝ := Φ b
  have hM_ge_one : 1 ≤ M := by
    rw [← hΦ0]
    exact hb_max 0 (mem_closedBall_self zero_le_one)
  have hb_lt_one : ‖b‖ < 1 := by
    rw [mem_closedBall_zero_iff] at hb_cl
    refine lt_of_le_of_ne hb_cl ?_
    intro hnorm1
    have : M = 0 := by simp [M, Φ, hnorm1]
    linarith
  have hdFs_b_ne : deriv Fs b ≠ 0 := by
    intro hzero
    have : M = 0 := by simp [M, Φ, hzero]
    linarith
  let A : ℂ := ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) * deriv Fs b
  have h1mb2_pos : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hA_norm : ‖A‖ = M := by
    dsimp [A, M, Φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mb2_pos.le]
  have hA_ne : A ≠ 0 := by
    rw [← norm_ne_zero_iff, hA_norm]
    linarith
  let G : ℂ → ℂ := fun w => (Fs (diskAut b w) - Fs b) / A
  have hG0 : G 0 = 0 := by simp [G, diskAut]
  have hG_hasDeriv : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      HasDerivAt G (deriv Fs (diskAut b w) / (deriv Fs b * (1 + star b * w) ^ 2)) w := by
    intro w hw
    have hw_le : ‖w‖ ≤ 1 := by
      rw [mem_ball, dist_zero_right] at hw
      exact hw.le
    have hbw_mem : diskAut b w ∈ ball (0 : ℂ) (1 / s) :=
      hcl_sub (ball_subset_closedBall (diskAut_mem_ball hb_lt_one hw))
    have hFs_w : HasDerivAt Fs (deriv Fs (diskAut b w)) (diskAut b w) := by
      rw [hFs_deriv_eq hbw_mem]
      exact hFs_hasDeriv hbw_mem
    have hcomp := ((hFs_w.comp w (diskAut_hasDerivAt hb_lt_one hw_le)).sub_const (Fs b)).div_const A
    change HasDerivAt G ((deriv Fs (diskAut b w) *
      (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 + star b * w) ^ 2)) / A) w at hcomp
    have h1mbC : ((1 - ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mb2_pos.ne'
    have hdenw : 1 + star b * w ≠ 0 := diskAut_denom_ne_zero hb_lt_one hw_le
    have heq : (deriv Fs (diskAut b w) * (((1 - ‖b‖ ^ 2 : ℝ) : ℂ) / (1 + star b * w) ^ 2)) / A =
        deriv Fs (diskAut b w) / (deriv Fs b * (1 + star b * w) ^ 2) := by
      dsimp [A]
      field_simp [h1mbC, hdFs_b_ne, hdenw]
    rwa [heq] at hcomp
  have hG_diff : DifferentiableOn ℂ G (ball 0 1) :=
    fun _ hw => (hG_hasDeriv hw).differentiableAt.differentiableWithinAt
  have hG_norm_bloch : IsNormalizedBlochDeriv (deriv G) := by
    refine ⟨(hG_diff.analyticOnNhd isOpen_ball).deriv.differentiableOn, ?_, ?_⟩
    · rw [(hG_hasDeriv (mem_ball_self zero_lt_one)).deriv]
      simp [diskAut, div_self hdFs_b_ne]
    · intro w hw
      rw [(hG_hasDeriv hw).deriv]
      have hw_le : ‖w‖ ≤ 1 := by
        rw [mem_ball, dist_zero_right] at hw
        exact hw.le
      have hbw_cl : diskAut b w ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (diskAut_mem_ball hb_lt_one hw)
      have hden_pos : 0 < ‖1 + star b * w‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (diskAut_denom_ne_zero hb_lt_one hw_le))
      have hid := one_sub_norm_diskAut_sq hb_lt_one hw_le
      have hM_pos : 0 < M := by linarith
      calc (1 - ‖w‖ ^ 2) * ‖deriv Fs (diskAut b w) / (deriv Fs b * (1 + star b * w) ^ 2)‖
          = (1 - ‖w‖ ^ 2) * (‖deriv Fs (diskAut b w)‖ /
              (‖deriv Fs b‖ * ‖1 + star b * w‖ ^ 2)) := by
              rw [norm_div, norm_mul, norm_pow]
        _ = (((1 - ‖b‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 + star b * w‖ ^ 2) *
              ‖deriv Fs (diskAut b w)‖) / ((1 - ‖b‖ ^ 2) * ‖deriv Fs b‖) := by
              field_simp [h1mb2_pos.ne', norm_ne_zero_iff.mpr hdFs_b_ne, hden_pos.ne']
        _ = Φ (diskAut b w) / M := by
              rw [← hid]
        _ ≤ M / M := div_le_div_of_nonneg_right (hb_max _ hbw_cl) hM_pos.le
        _ = 1 := div_self hM_pos.ne'
  rcases h G hG_diff hG0 hG_norm_bloch with ⟨S, hS_open, hS_sub, c, hGS_eq, hG_inj⟩
  let Ψ : ℂ → ℂ := fun z => diskAut (-b) (((s⁻¹ : ℝ) : ℂ) * z)
  let Ξ : ℂ → ℂ := fun w => (s : ℂ) * diskAut b w
  let x₀ : ℂ := (s : ℂ) * (Fs b + A * c)
  let U : Set ℂ := {z : ℂ | (z ∈ ball (0 : ℂ) s ∧ Ψ z ∈ S) ∧ F z ∈ ball x₀ (s * B)}
  have hΨ_mem_ball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) s → ((s⁻¹ : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
    exact (inv_mul_lt_iff₀ hs0).mpr (by simpa using hz)
  have hΨ_contAt : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) s → ContinuousAt Ψ z := by
    intro z hz
    have hnb : ‖-b‖ < 1 := by simpa using hb_lt_one
    have hmem := hΨ_mem_ball hz
    rw [mem_ball, dist_zero_right] at hmem
    have hd_aut : DifferentiableAt ℂ (diskAut (-b)) (((s⁻¹ : ℝ) : ℂ) * z) :=
      diskAut_differentiableAt hnb hmem.le
    exact hd_aut.continuousAt.comp (continuousAt_const.mul continuousAt_id)
  have hballs_sub : ball (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := ball_subset_ball hs1.le
  have hU_sub : U ⊆ ball (0 : ℂ) 1 := fun _ hz => hballs_sub hz.1.1
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨⟨hz_s, hz_S⟩, hz_F⟩
    have h1 : ∀ᶠ y in nhds z, y ∈ ball (0 : ℂ) s := isOpen_ball.mem_nhds hz_s
    have h2 : ∀ᶠ y in nhds z, Ψ y ∈ S := (hΨ_contAt hz_s).eventually (hS_open.mem_nhds hz_S)
    have hF_contAt : ContinuousAt F z :=
      (hF.differentiableAt (isOpen_ball.mem_nhds (hballs_sub hz_s))).continuousAt
    have h3 : ∀ᶠ y in nhds z, F y ∈ ball x₀ (s * B) :=
      hF_contAt.eventually (isOpen_ball.mem_nhds hz_F)
    exact Metric.eventually_nhds_iff.mp ((h1.and h2).and h3)
  have hΞ_mem_s : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → Ξ w ∈ ball (0 : ℂ) s := by
    intro w hw
    have hbw := diskAut_mem_ball hb_lt_one hw
    rw [mem_ball, dist_zero_right] at hbw ⊢
    dsimp [Ξ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    nlinarith [norm_nonneg (diskAut b w)]
  have hΞΨ : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) s → Ξ (Ψ z) = z := by
    intro z hz
    dsimp [Ξ, Ψ]
    rw [diskAut_inv_right hb_lt_one (hΨ_mem_ball hz)]
    push_cast
    field_simp [hsC_ne]
  have hΨΞ : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → Ψ (Ξ w) = w := by
    intro w hw
    dsimp [Ψ, Ξ]
    have hmul : ((s⁻¹ : ℝ) : ℂ) * ((s : ℂ) * diskAut b w) = diskAut b w := by
      push_cast
      field_simp [hsC_ne]
    rw [hmul, diskAut_inv_left hb_lt_one hw]
  have hFΞ : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → F (Ξ w) = (s : ℂ) * (Fs b + A * G w) := by
    intro w _
    dsimp [Ξ, G, Fs]
    push_cast
    field_simp [hsC_ne, hA_ne]
    ring
  have hF_inj : InjOn F U := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hw₁ : Ψ z₁ ∈ ball (0 : ℂ) 1 := hS_sub hz₁.1.2
    have hw₂ : Ψ z₂ ∈ ball (0 : ℂ) 1 := hS_sub hz₂.1.2
    have heq₁ : F z₁ = (s : ℂ) * (Fs b + A * G (Ψ z₁)) := by
      rw [← hΞΨ hz₁.1.1, hFΞ hw₁, hΨΞ hw₁]
    have heq₂ : F z₂ = (s : ℂ) * (Fs b + A * G (Ψ z₂)) := by
      rw [← hΞΨ hz₂.1.1, hFΞ hw₂, hΨΞ hw₂]
    rw [heq₁, heq₂] at hEq
    have hEq2 : Fs b + A * G (Ψ z₁) = Fs b + A * G (Ψ z₂) := mul_left_cancel₀ hsC_ne hEq
    have hEq3 : G (Ψ z₁) = G (Ψ z₂) := mul_left_cancel₀ hA_ne (add_left_cancel hEq2)
    have hΨ_eq : Ψ z₁ = Ψ z₂ := hG_inj hz₁.1.2 hz₂.1.2 hEq3
    rw [← hΞΨ hz₁.1.1, ← hΞΨ hz₂.1.1, hΨ_eq]
  have hFU_eq : F '' U = ball x₀ (s * B) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      rw [mem_ball, dist_eq_norm] at hy
      let wG : ℂ := ((s : ℂ) * A)⁻¹ * (y - (s : ℂ) * Fs b)
      have hwG_mem : wG ∈ ball c B := by
        rw [mem_ball, dist_eq_norm]
        have hsub : wG - c = ((s : ℂ) * A)⁻¹ * (y - x₀) := by
          dsimp [wG, x₀]
          field_simp [hsC_ne, hA_ne]
          ring
        have hM_pos : 0 < M := by linarith
        rw [hsub, norm_mul, norm_inv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, hA_norm]
        calc (s * M)⁻¹ * ‖y - x₀‖ < (s * M)⁻¹ * (s * B) :=
              mul_lt_mul_of_pos_left hy (inv_pos.mpr (mul_pos hs0 hM_pos))
          _ = B / M := by field_simp [hs0.ne', hM_pos.ne']
          _ ≤ B / 1 := div_le_div_of_nonneg_left hB.le zero_lt_one hM_ge_one
          _ = B := div_one B
      rw [← hGS_eq] at hwG_mem
      rcases hwG_mem with ⟨w, hwS, hGw⟩
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hS_sub hwS
      refine ⟨Ξ w, ⟨⟨hΞ_mem_s hw_ball, ?_⟩, ?_⟩, ?_⟩
      · rwa [hΨΞ hw_ball]
      · have hFy : F (Ξ w) = y := by
          rw [hFΞ hw_ball, hGw]
          dsimp [wG]
          field_simp [hsC_ne, hA_ne]
          ring
        rw [hFy, mem_ball, dist_eq_norm]
        exact hy
      · rw [hFΞ hw_ball, hGw]
        dsimp [wG]
        field_simp [hsC_ne, hA_ne]
        ring
  exact ⟨U, hU_open, hU_sub, x₀, hFU_eq, hF_inj⟩

/-- **Schlicht-Disk Criterion** (Lemma 2.3): if `G` is holomorphic on `ball 0 1` with `G 0 = 0`,
`deriv G 0 = 1`, and `0 < (deriv G z).re` for all `z ∈ ball 0 r` (`0 < r < 1`), and if a center
`c : ℂ` satisfies `‖c‖ < r_min` where `r_min` bounds every radial integral from below and `ρ > 0`
bounds every shifted radial integral `(∫_0^r Re G'(t u) dt) - Re(c * star u)` from below on the
unit circle `u ∈ sphere 0 1`, then `G` maps an open subset `S ⊆ ball 0 1` injectively onto
`ball c ρ`. -/
theorem schlicht_disk_of_pos_re_deriv {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0) (hdG0 : deriv G 0 = 1)
    {r ρ r_min : ℝ} {c : ℂ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ : 0 < ρ) (hc : ‖c‖ < r_min)
    (hpos : ∀ z ∈ ball (0 : ℂ) r, 0 < (deriv G z).re)
    (hmin : ∀ u ∈ sphere (0 : ℂ) 1,
      r_min ≤ ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re)
    (hshift : ∀ u ∈ sphere (0 : ℂ) 1,
      ρ ≤ (∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re) - (c * star u).re) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ G '' S = ball c ρ ∧ InjOn G S := by
  have hr_sub : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := ball_subset_ball hr1.le
  have hcl_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr1
  have han : AnalyticOnNhd ℂ G (ball 0 1) := hG.analyticOnNhd isOpen_ball
  have hdG_cont : ContinuousOn (deriv G) (ball 0 1) := han.deriv.continuousOn
  have hInj : InjOn G (ball 0 r) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_contra hne
    have hv_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let v : ℂ := z₂ - z₁
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hseg : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → z₁ + (t : ℂ) * v ∈ ball (0 : ℂ) r := by
      intro t ⟨ht0, ht1⟩
      have hcomb : z₁ + (t : ℂ) * v = (1 - t) • z₁ + t • z₂ := by
        dsimp [v]
        push_cast
        ring
      rw [hcomb]
      exact (convex_ball (0 : ℂ) r) hz₁ hz₂ (sub_nonneg.mpr ht1) ht0 (by ring)
    let g : ℝ → ℝ := fun t => (star v * G (z₁ + (t : ℂ) * v)).re
    let g' : ℝ → ℝ := fun t => ‖v‖ ^ 2 * (deriv G (z₁ + (t : ℂ) * v)).re
    have hg_deriv : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → HasDerivAt g (g' t) t := by
      intro t ht
      have hmem1 : z₁ + (t : ℂ) * v ∈ ball (0 : ℂ) 1 := hr_sub (hseg ht)
      have hG_at : HasDerivAt G (deriv G (z₁ + (t : ℂ) * v)) (z₁ + (t : ℂ) * v) :=
        (hG.differentiableAt (isOpen_ball.mem_nhds hmem1)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => z₁ + (x : ℂ) * v) v t := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z₁
        have heq : Complex.ofRealCLM 1 * v = v := by simp
        rw [heq] at h1
        exact h1
      have hc1 := (hG_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      change HasDerivAt (G ∘ fun x : ℝ => z₁ + (x : ℂ) * v)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G (z₁ + (t : ℂ) * v))) v) t at hc1
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc1
      have hc2 := hc1.const_mul (star v)
      have hc3 := (Complex.reCLM.hasFDerivAt
        (x := star v * G (z₁ + (t : ℂ) * v))).comp_hasDerivAt t hc2
      have hvv : star v * (v * deriv G (z₁ + (t : ℂ) * v)) =
          ((‖v‖ ^ 2 : ℝ) : ℂ) * deriv G (z₁ + (t : ℂ) * v) := by
        have hnorm_v : ((‖v‖ ^ 2 : ℝ) : ℂ) = star v * v := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          rfl
        rw [hnorm_v, mul_assoc]
      have hre_eq : Complex.reCLM (star v * (v * deriv G (z₁ + (t : ℂ) * v))) = g' t := by
        change (star v * (v * deriv G (z₁ + (t : ℂ) * v))).re = g' t
        rw [hvv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_eq] at hc3
      exact hc3
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      fun _ ht => (hg_deriv ht).continuousAt.continuousWithinAt
    have hg01 : g 0 = g 1 := by
      change (star v * G (z₁ + ((0 : ℝ) : ℂ) * v)).re = (star v * G (z₁ + ((1 : ℝ) : ℂ) * v)).re
      have h0 : z₁ + ((0 : ℝ) : ℂ) * v = z₁ := by simp
      have h1 : z₁ + ((1 : ℝ) : ℂ) * v = z₂ := by dsimp [v]; simp
      rw [h0, h1, hEq]
    rcases exists_hasDerivAt_eq_zero zero_lt_one hg_cont hg01
        (fun _ ht => hg_deriv ⟨ht.1.le, ht.2.le⟩) with ⟨t₀, ht₀, hzero⟩
    have hgt : 0 < g' t₀ :=
      mul_pos hv_sq_pos (hpos _ (hseg ⟨ht₀.1.le, ht₀.2.le⟩))
    linarith
  let Ω : Set ℂ := G '' ball 0 r
  let K : Set ℂ := G '' closedBall 0 r
  have hΩ_open : IsOpen Ω := by
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
      ⟨w₀, hconst⟩ | hopen
    · exfalso
      have hev : G =ᶠ[nhds (0 : ℂ)] fun _ => w₀ := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
        exact hconst z hz
      have hd0 : deriv G 0 = 0 := by
        rw [hev.deriv_eq]
        exact deriv_const (0 : ℂ) w₀
      rw [hdG0] at hd0
      exact one_ne_zero hd0
    · exact hopen (ball 0 r) hr_sub isOpen_ball
  have hK_closed : IsClosed K :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hG.continuousOn.mono hcl_sub)).isClosed
  have hΩ_sub_K : Ω ⊆ K := image_mono ball_subset_closedBall
  have hball_sub_Ω : ∀ {x₀ : ℂ} {R : ℝ}, x₀ ∈ Ω → 0 < R →
      (∀ w ∈ sphere (0 : ℂ) r, R ≤ ‖G w - x₀‖) → ball x₀ R ⊆ Ω := by
    intro x₀ R hx₀ hR hsph
    let D : Set ℂ := ball x₀ R
    have hDK_sub : D ∩ K ⊆ D ∩ Ω := by
      rintro y ⟨hyD, z, hz_cl, rfl⟩
      refine ⟨hyD, ?_⟩
      rw [mem_closedBall_zero_iff] at hz_cl
      rcases lt_or_eq_of_le hz_cl with hlt | heq
      · exact ⟨z, by rwa [mem_ball, dist_zero_right], rfl⟩
      · exfalso
        have hge : R ≤ ‖G z - x₀‖ := hsph z (by rwa [mem_sphere_zero_iff_norm])
        rw [mem_ball, dist_eq_norm] at hyD
        linarith
    intro y hyD
    by_contra hy_not_Ω
    have hy_not_K : y ∈ Kᶜ := by
      intro hyK
      exact hy_not_Ω (hDK_sub ⟨hyD, hyK⟩).2
    have hcover : D ⊆ (D ∩ Ω) ∪ Kᶜ := by
      intro w hwD
      by_cases hwK : w ∈ K
      · exact Or.inl (hDK_sub ⟨hwD, hwK⟩)
      · exact Or.inr hwK
    rcases (convex_ball x₀ R).isPreconnected (D ∩ Ω) (Kᶜ)
        (isOpen_ball.inter hΩ_open) hK_closed.isOpen_compl hcover
        ⟨x₀, mem_ball_self hR, mem_ball_self hR, hx₀⟩
        ⟨y, hyD, hy_not_K⟩ with ⟨w, _, hwDΩ, hwKc⟩
    exact hwKc (hΩ_sub_K hwDΩ.2)
  have hrad_proj : ∀ {w : ℂ}, w ∈ sphere (0 : ℂ) r →
      ∃ u ∈ sphere (0 : ℂ) 1,
        w = (r : ℂ) * u ∧
        (star u * G w).re = ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    let u : ℂ := ((r⁻¹ : ℝ) : ℂ) * w
    have hu_norm : ‖u‖ = 1 := by
      change ‖((r⁻¹ : ℝ) : ℂ) * w‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hw,
        inv_mul_cancel₀ hr0.ne']
    have hwu : w = (r : ℂ) * u := by
      dsimp [u]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      calc w = 1 * w := (one_mul w).symm
        _ = ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) * w := by
            congr 1; push_cast; exact (mul_inv_cancel₀ hrC).symm
        _ = (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) * w) := mul_assoc _ _ _
    refine ⟨u, by rwa [mem_sphere_zero_iff_norm], hwu, ?_⟩
    let h_rad : ℝ → ℝ := fun t => (star u * G ((t : ℂ) * u)).re
    let h_rad' : ℝ → ℝ := fun t => (deriv G ((t : ℂ) * u)).re
    have h_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt h_rad (h_rad' t) t := by
      intro t ht
      rw [uIcc_of_le hr0.le] at ht
      have htu_mem : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        linarith [ht.2]
      have hG_at : HasDerivAt G (deriv G ((t : ℂ) * u)) ((t : ℂ) * u) :=
        (hG.differentiableAt (isOpen_ball.mem_nhds htu_mem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u t := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
        have heq : Complex.ofRealCLM 1 * u = u := by simp
        rw [heq] at h1
        exact h1
      have hc1 := (hG_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      change HasDerivAt (G ∘ fun x : ℝ => (x : ℂ) * u)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((t : ℂ) * u))) u) t at hc1
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc1
      have hc2 := hc1.const_mul (star u)
      have hc3 := (Complex.reCLM.hasFDerivAt
        (x := star u * G ((t : ℂ) * u))).comp_hasDerivAt t hc2
      have huu : star u * (u * deriv G ((t : ℂ) * u)) = deriv G ((t : ℂ) * u) := by
        have h1 : star u * u = 1 := by
          have : ((‖u‖ ^ 2 : ℝ) : ℂ) = star u * u := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
            rfl
          rw [← this, hu_norm]
          norm_num
        rw [← mul_assoc, h1, one_mul]
      have hre_eq : Complex.reCLM (star u * (u * deriv G ((t : ℂ) * u))) = h_rad' t := by
        change (star u * (u * deriv G ((t : ℂ) * u))).re = h_rad' t
        rw [huu]
      rw [hre_eq] at hc3
      exact hc3
    have h_cont : ContinuousOn h_rad' (uIcc (0 : ℝ) r) := by
      rw [uIcc_of_le hr0.le]
      have hmap_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) :=
        (Complex.continuous_ofReal.continuousOn).mul continuousOn_const
      have hmap_sub : MapsTo (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) (ball 0 1) := by
        intro t ht
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        linarith [ht.2]
      exact Complex.continuous_re.comp_continuousOn (hdG_cont.comp hmap_cont hmap_sub)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (h_cont.intervalIntegrable)
    have hr0_val : h_rad 0 = 0 := by simp [h_rad, hG0]
    have hrr_val : h_rad r = (star u * G w).re := by simp [h_rad, ← hwu]
    linarith
  have h0_mem_Ω : (0 : ℂ) ∈ Ω := ⟨0, mem_ball_self hr0, hG0⟩
  have hrmin_pos : 0 < r_min := lt_of_le_of_lt (norm_nonneg c) hc
  have hc_mem_Ω : c ∈ Ω := by
    have hsub0 : ball (0 : ℂ) r_min ⊆ Ω := by
      refine hball_sub_Ω h0_mem_Ω hrmin_pos ?_
      intro w hw
      rcases hrad_proj hw with ⟨u, hu_sph, _, hproj⟩
      have hu_norm : ‖u‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
      rw [sub_zero]
      calc r_min ≤ ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := hmin u hu_sph
        _ = (star u * G w).re := hproj.symm
        _ ≤ ‖star u * G w‖ := Complex.re_le_norm _
        _ = ‖G w‖ := by rw [norm_mul, norm_star, hu_norm, one_mul]
    exact hsub0 (by rwa [mem_ball, dist_zero_right])
  have hball_c_sub : ball c ρ ⊆ Ω := by
    refine hball_sub_Ω hc_mem_Ω hρ ?_
    intro w hw
    rcases hrad_proj hw with ⟨u, hu_sph, _, hproj⟩
    have hu_norm : ‖u‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
    have hc_re : (star u * c).re = (c * star u).re := by rw [mul_comm]
    calc ρ ≤ (∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re) - (c * star u).re :=
          hshift u hu_sph
      _ = (star u * G w).re - (star u * c).re := by rw [hproj, hc_re]
      _ = (star u * (G w - c)).re := by rw [mul_sub, Complex.sub_re]
      _ ≤ ‖star u * (G w - c)‖ := Complex.re_le_norm _
      _ = ‖G w - c‖ := by rw [norm_mul, norm_star, hu_norm, one_mul]
  let S : Set ℂ := {z ∈ ball (0 : ℂ) r | G z ∈ ball c ρ}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z ⟨hz_r, hz_G⟩
    have h1 : ∀ᶠ y in nhds z, y ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds hz_r
    have hG_contAt : ContinuousAt G z :=
      (hG.differentiableAt (isOpen_ball.mem_nhds (hr_sub hz_r))).continuousAt
    have h2 : ∀ᶠ y in nhds z, G y ∈ ball c ρ := hG_contAt.eventually (isOpen_ball.mem_nhds hz_G)
    exact Metric.eventually_nhds_iff.mp (h1.and h2)
  have hS_sub : S ⊆ ball (0 : ℂ) 1 := fun _ hz => hr_sub hz.1
  have hGS_eq : G '' S = ball c ρ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz.2
    · intro hy
      rcases hball_c_sub hy with ⟨z, hz_r, rfl⟩
      exact ⟨z, ⟨hz_r, hy⟩, rfl⟩
  exact ⟨S, hS_open, hS_sub, hGS_eq, hInj.mono (fun _ hz => hz.1)⟩

/-- **Ahlfors's Lower Bound for Bloch's Constant** (1938): $\frac{\sqrt{3}}{4} \le \mathcal{B}$. -/
theorem ahlfors_bloch_lower_bound : Real.sqrt 3 / 4 ≤ blochConstant := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let Λ : ℝ → ℝ := fun t => t * (1 - 2 * t / Real.sqrt 3) / (1 - t / Real.sqrt 3) ^ 2
  have hΛ_deriv : ∀ {t : ℝ}, t < Real.sqrt 3 →
      HasDerivAt Λ ((1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) t := by
    intro t ht
    have hden_pos : 0 < 1 - t / Real.sqrt 3 := by
      have : t / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr ht
      linarith
    have hnum_d :=
      (hasDerivAt_id t).mul
        ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).const_mul 2).div_const (Real.sqrt 3)))
    have hbase_d : HasDerivAt (fun x : ℝ => 1 - x / Real.sqrt 3) (0 - 1 / Real.sqrt 3) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (Real.sqrt 3))
    have hden_d : HasDerivAt (fun x : ℝ => (1 - x / Real.sqrt 3) ^ 2)
        (2 * (1 - t / Real.sqrt 3) * (-1 / Real.sqrt 3)) t := by
      convert hbase_d.pow 2 using 1
      ring
    have hden_ne : (1 - t / Real.sqrt 3) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
    have hq := hnum_d.div hden_d hden_ne
    change HasDerivAt Λ _ t at hq
    convert hq using 1
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    have hs3_cube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
      calc (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hs3_sq]
    field_simp [hden_pos.ne', hs3_pos.ne']
    ring_nf
    rw [hs3_cube, hs3_sq]
    ring
  have h_for_r : ∀ r ∈ Ioo (0 : ℝ) (1 / Real.sqrt 3), Λ r ≤ blochConstant := by
    intro r ⟨hr0, hr_lt⟩
    have hr_lt_s3 : r < Real.sqrt 3 := by
      have : 1 / Real.sqrt 3 < Real.sqrt 3 := by
        rw [div_lt_iff₀ hs3_pos, ← sq, hs3_sq]; norm_num
      linarith
    have hr1 : r < 1 := by
      have : 1 / Real.sqrt 3 < 1 := by
        rw [div_lt_one hs3_pos]
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hΛr_pos : 0 < Λ r := by
      dsimp [Λ]
      have h1 : 2 * r / Real.sqrt 3 < 2 / 3 := by
        have h2 : 2 * r < 2 / Real.sqrt 3 := by
          calc 2 * r < 2 * (1 / Real.sqrt 3) := by linarith
            _ = 2 / Real.sqrt 3 := by ring
        calc 2 * r / Real.sqrt 3 < (2 / Real.sqrt 3) / Real.sqrt 3 :=
              div_lt_div_of_pos_right h2 hs3_pos
          _ = 2 / 3 := by rw [div_div, ← sq, hs3_sq]
      have h2 : 0 < 1 - r / Real.sqrt 3 := by
        have : r / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hr_lt_s3
        linarith
      have h3 : 0 < 1 - 2 * r / Real.sqrt 3 := by linarith
      positivity
    refine le_blochConstant_of_normalized hΛr_pos ?_
    intro G hG hG0 hf_norm
    have h_int_ge : ∀ u ∈ sphere (0 : ℂ) 1,
        Λ r ≤ ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := by
      intro u hu_sph
      have hu_norm : ‖u‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hu_sph
      have h_ftc : ∫ t in (0 : ℝ)..r, (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3 = Λ r := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) r,
            HasDerivAt Λ ((1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) t := by
          intro t ht
          rw [uIcc_of_le hr0.le] at ht
          exact hΛ_deriv (lt_of_le_of_lt ht.2 hr_lt_s3)
        have hcont_low : ContinuousOn
            (fun t : ℝ => (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) (uIcc (0 : ℝ) r) := by
          rw [uIcc_of_le hr0.le]
          refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
            ((continuousOn_const.sub (continuousOn_id.div_const _)).pow 3) ?_
          intro t ht
          have hlt : t / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr (lt_of_le_of_lt ht.2 hr_lt_s3)
          exact pow_ne_zero 3 (sub_pos.mpr hlt).ne'
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_low.intervalIntegrable
        have hΛ0 : Λ 0 = 0 := by simp [Λ]
        linarith
      rw [← h_ftc]
      have hcont_low : ContinuousOn
          (fun t : ℝ => (1 - Real.sqrt 3 * t) / (1 - t / Real.sqrt 3) ^ 3) (Icc (0 : ℝ) r) := by
        refine ContinuousOn.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
          ((continuousOn_const.sub (continuousOn_id.div_const _)).pow 3) ?_
        intro t ht
        have hlt : t / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr (lt_of_le_of_lt ht.2 hr_lt_s3)
        exact pow_ne_zero 3 (sub_pos.mpr hlt).ne'
      have hcont_hi : ContinuousOn (fun t : ℝ => (deriv G ((t : ℂ) * u)).re) (Icc (0 : ℝ) r) := by
        have hmap_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) :=
          (Complex.continuous_ofReal.continuousOn).mul continuousOn_const
        have hmap_sub : MapsTo (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) (ball 0 1) := by
          intro t ht
          rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1, hu_norm, mul_one]
          linarith [ht.2]
        exact Complex.continuous_re.comp_continuousOn
          (hf_norm.differentiableOn.continuousOn.comp hmap_cont hmap_sub)
      refine intervalIntegral.integral_mono_on hr0.le
        (hcont_low.intervalIntegrable_of_Icc hr0.le)
        (hcont_hi.intervalIntegrable_of_Icc hr0.le) ?_
      intro t ht
      have htu_mem : (t : ℂ) * u ∈ ball (0 : ℂ) (1 / Real.sqrt 3) := by
        rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hr_lt
      have hbonk := bonk_re_lower_bound hf_norm htu_mem
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one] at hbonk
    rcases schlicht_disk_of_pos_re_deriv hG hG0 hf_norm.map_zero hr0 hr1 hΛr_pos
        (by simpa using hΛr_pos : ‖(0 : ℂ)‖ < Λ r)
        (fun z hz => bonk_re_pos hf_norm (ball_subset_ball hr_lt.le hz))
        h_int_ge
        (fun u hu => by simpa using h_int_ge u hu) with ⟨S, hSo, hSs, hGS, hGi⟩
    exact ⟨S, hSo, hSs, 0, hGS, hGi⟩
  have htend_Λ : Tendsto Λ (nhdsWithin (1 / Real.sqrt 3) (Iio (1 / Real.sqrt 3)))
      (nhds (Real.sqrt 3 / 4)) := by
    have hcont : ContinuousAt Λ (1 / Real.sqrt 3) := by
      dsimp [Λ]
      refine ContinuousAt.div
        (continuousAt_id.mul (continuousAt_const.sub ((continuousAt_id.const_mul 2).div_const _)))
        ((continuousAt_const.sub (continuousAt_id.div_const _)).pow 2) ?_
      have : (1 : ℝ) - (1 / Real.sqrt 3) / Real.sqrt 3 = 2 / 3 := by
        rw [div_div, ← sq, hs3_sq]; norm_num
      change ((1 : ℝ) - (1 / Real.sqrt 3) / Real.sqrt 3)^2 ≠ 0
      rw [this]
      norm_num
    have hval : Λ (1 / Real.sqrt 3) = Real.sqrt 3 / 4 := by
      dsimp [Λ]
      have h1 : (1 / Real.sqrt 3) / Real.sqrt 3 = 1 / 3 := by
        rw [div_div, ← sq, hs3_sq]
      have h2 : 2 * (1 / Real.sqrt 3) / Real.sqrt 3 = 2 / 3 := by
        rw [mul_one_div, div_div, ← sq, hs3_sq]
      rw [h1, h2]
      field_simp [hs3_pos.ne']
      linarith [hs3_sq]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in nhdsWithin (1 / Real.sqrt 3) (Iio (1 / Real.sqrt 3)), Λ r ≤ blochConstant := by
    filter_upwards [Ioo_mem_nhdsLT (div_pos zero_lt_one hs3_pos)] with r hr
    exact h_for_r r hr
  exact le_of_tendsto htend_Λ hev

end BlochConstantLowerBound
end


namespace SharpBounds

/-- Ahlfors–Bloch constant lower benchmark `√3 / 4 ≥ C` (`≈ 0.433012`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) →
    f 0 = 0 → deriv f 0 = 1 →
      ∃ (w : ℂ) (r : ℝ), C ≤ r ∧ ∃ U ⊆ Metric.ball (0 : ℂ) 1,
        IsOpen U ∧ Set.InjOn f U ∧ Metric.ball w r ⊆ f '' U

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4330127 / 10000000 : ℝ) := by
  intro f hf hzero hd
  have hs : (4330127 / 10000000 : ℝ) < Real.sqrt 3 / 4 := by
    have h : (4 * (4330127 / 10000000) : ℝ) < Real.sqrt 3 := by
      apply (Real.lt_sqrt (by norm_num)).2
      norm_num
    linarith only [h]
  have hlt := hs.trans_le BlochConstantLowerBound.ahlfors_bloch_lower_bound
  unfold BlochConstantLowerBound.blochConstant at hlt
  let radii : Set ℝ := {r | ∀ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball 0 1) → deriv g 0 = 1 →
    ∃ U, IsOpen U ∧ U ⊆ Metric.ball 0 1 ∧
      ∃ w, g '' U = Metric.ball w r ∧ Set.InjOn g U}
  change (4330127 / 10000000 : ℝ) < sSup radii at hlt
  have hn : radii.Nonempty := by
    refine ⟨0, ?_⟩
    intro g hg hdg
    refine ⟨∅, isOpen_empty, Set.empty_subset _, 0, ?_, Set.injOn_empty g⟩
    simp
  obtain ⟨r, hr, hcr⟩ := exists_lt_of_lt_csSup hn hlt
  obtain ⟨U, hUo, hUs, w, hw, hinj⟩ := hr f hf hd
  exact ⟨w, r, hcr.le, U, hUs, hUo, hinj, hw.symm.subset⟩

end SharpBounds

#print axioms SharpBounds.target_bound
