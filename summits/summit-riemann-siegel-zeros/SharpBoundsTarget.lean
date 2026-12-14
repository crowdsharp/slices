module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.Interval.Set.Monotone
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

set_option maxHeartbeats 1600000

/- Adapted from Salvatore Mercuri's zeta, 4704234df2d97563936adcaf0b89e2f8955389f9.
   https://github.com/smmercuri/zeta . Apache-2.0 terms follow.
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ t : ℝ, 200 ≤ t → ∃ M : ℕ, M = Nat.floor (Real.sqrt (t / (2 * Real.pi))) ∧ abs (‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ - abs (2 * ((Finset.Icc 1 M).sum (fun n => Real.cos ((t / 2) * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 - t * Real.log (n : ℝ)) / Real.sqrt (n : ℝ))))) ≤ 2 * ((t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)))

end SharpBounds

/- Source module Zeta.Analysis.Calculus.IteratedDeriv. -/
section MercuriSource0

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Iterated derivatives along an explicit chain of derivatives

Peeling one `iteratedDeriv` off a function whose derivative is known in closed form.

## Main results

* `iteratedDeriv_succ_of_hasDerivAt`: if `g` is the derivative of `f` at every point, then
  `iteratedDeriv (n + 1) f = iteratedDeriv n g`.
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : 𝕜 → F}

/-- **Peeling one derivative off an iterated derivative**, given the derivative `g` of `f` in
closed form. -/
theorem iteratedDeriv_succ_of_hasDerivAt (h : ∀ x, HasDerivAt f (g x) x) (n : ℕ) :
    iteratedDeriv (n + 1) f = iteratedDeriv n g := by
  rw [iteratedDeriv_succ', funext fun x ↦ (h x).deriv]

end MercuriSource0

/- Source module Zeta.Analysis.Complex.RealDeriv. -/
section MercuriSource1

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Iterated derivatives of the restriction to `ℝ` of an entire function

The iterated form of `HasDerivAt.real_of_complex` for an entire function.

## Main results

* `Differentiable.iteratedDeriv_re_of_complex`: for entire `e`, the `n`-th derivative of
  `fun x : ℝ ↦ (e x).re` is the real part of the `n`-th derivative of `e`.
-/

open Complex

/-- The iterated derivatives along the real axis of the real part of an entire function are the
real parts of its iterated derivatives. -/
theorem Differentiable.iteratedDeriv_re_of_complex {e : ℂ → ℂ} (he : Differentiable ℂ e) (n : ℕ)
    (x : ℝ) : iteratedDeriv n (fun y : ℝ ↦ (e y).re) x = (iteratedDeriv n e x).re := by
  induction n generalizing e with
  | zero => simp
  | succ n ih =>
      have hderiv : Differentiable ℂ (_root_.deriv e) := he.deriv
      have hstep : _root_.deriv (fun y : ℝ ↦ (e y).re) = fun y : ℝ ↦ (_root_.deriv e y).re :=
        funext fun y ↦ ((he _).hasDerivAt.real_of_complex).deriv
      rw [iteratedDeriv_succ', hstep, ih hderiv, ← iteratedDeriv_succ']

end MercuriSource1

/- Source module Zeta.Analysis.SpecialFunctions.Gaussian. -/
section MercuriSource2

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Gaussian majorants and the absolute moments of a Gaussian

Two gaps in Mathlib's Gaussian API, both needed by the Riemann–Siegel estimates: the majorant
`w ↦ exp (-πw² + b|w|)` (`riemann_siegel.tex`, `thm:rs_remainder_bound`), a Gaussian with two
peaks at `±b/2π`, so its integral is at most *twice* `exp (b²/4π)`; and the absolute moments
`∫ |w|^n e^{-bw²} dw` and their tails (`riemann_siegel_first.tex`, `lem:rsf_inner`).

## Main results

* `Real.exp_neg_pi_mul_sq_add_mul_abs_le`: the pointwise majorant by two translated Gaussians;
* `integrable_exp_neg_pi_mul_sq_add_mul_abs`: integrability;
* `integral_exp_neg_pi_mul_sq_add_mul_abs_le`: `∫ exp (-πw² + b|w|) dw ≤ 2 exp (b²/4π)`;
* `integrable_rpow_abs_mul_exp_neg_mul_sq`,
  `integrable_rpow_abs_mul_exp_neg_pi_mul_sq_add_mul_abs`: the same Gaussians still integrate
  against an integrable power singularity `|w|^q`, `q > -1`, at the origin;
* `integral_Ioi_pow_add_two_mul_exp_neg_mul_sq`: the recursion
  `∫_{w > 0} w^{n+2} e^{-bw²} = ((n+1)/2b) ∫_{w > 0} w^n e^{-bw²}`;
* `integral_abs_mul_exp_neg_mul_sq`, `integral_sq_mul_exp_neg_mul_sq`,
  `integral_abs_pow_three_mul_exp_neg_mul_sq`: `∫ |w| e^{-bw²} dw = 1/b`,
  `∫ w² e^{-bw²} dw = √(π/b)/2b` and `∫ |w|³ e^{-bw²} dw = 1/b²`;
* `integral_pow_four_mul_exp_neg_mul_sq`, `integral_pow_six_mul_exp_neg_mul_sq`:
  `∫ w⁴ e^{-bw²} dw = 3√(π/b)/4b²` and `∫ w⁶ e^{-bw²} dw = 15√(π/b)/8b³`;
* `integral_exp_neg_mul_sq_mul_poly`: a Gaussian against an arbitrary cubic in `|w|`;
* `integrable_exp_neg_mul_sq_mul_even_poly`, `integral_exp_neg_mul_sq_mul_even_poly`,
  `integral_exp_neg_mul_sq_mul_even_poly_comp_add_right`: a Gaussian against an arbitrary even
  polynomial of degree six, at the origin and translated;
* `integrable_exp_neg_mul_sq_mul_even_quartic`,
  `integral_exp_neg_mul_sq_mul_even_quartic_comp_add_right`: the same in degree four;
* `integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs`,
  `integrable_pow_add_mul_abs_mul_exp_neg_mul_sq_add_mul_abs`: the Gaussian with a linear term in
  `|w|` integrates against a power of `|w|`, and against a power of an affine function of `|w|`;
* `integral_abs_pow_add_two_mul_exp_neg_mul_sq`: the recursion
  `∫ |w|^{n+2} e^{-bw²} = ((n+1)/2b) ∫ |w|^n e^{-bw²}` on the whole line;
* `integral_abs_pow_even_mul_exp_neg_mul_sq`,
  `integral_abs_pow_odd_mul_exp_neg_mul_sq`: the closed forms
  `∫ |w|^{2m} e^{-bw²} dw = ((2m)!/(4^m m!)) √(π/b)/b^m` and
  `∫ |w|^{2m+1} e^{-bw²} dw = m!/b^{m+1}`;
* `integral_Ioi_exp_neg_mul_sq_le`, `integral_compl_Icc_exp_neg_mul_sq_le`: the tails
  `∫_{w > c} e^{-bw²} dw ≤ e^{-bc²}/(2bc)` and `∫_{|w| > c} e^{-bw²} dw ≤ e^{-bc²}/(bc)`;
* `integral_Ioi_pow_three_mul_exp_neg_mul_sq`, `integral_compl_Icc_abs_mul_exp_neg_mul_sq`,
  `integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq`,
  `integral_compl_Icc_sq_mul_exp_neg_mul_sq_le`: the higher tails
  `∫_{|w| > c} |w| e^{-bw²} dw = e^{-bc²}/b`, `∫_{|w| > c} |w|³ e^{-bw²} dw = e^{-bc²}(c²/b + 1/b²)`
  and `∫_{|w| > c} w² e^{-bw²} dw ≤ e^{-bc²}(c/b + 1/b²c)`;
* `integral_compl_Icc_exp_neg_mul_sq_mul_poly_le`,
  `integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le`: the tail of a Gaussian against
  an arbitrary cubic in `|w|`, at the origin and translated;
* `integral_compl_Icc_exp_neg_mul_sq_comp_add_right_le`: the tail of a translated Gaussian alone,
  `∫_{|w| > W} e^{-b(w + d)²} dw ≤ e^{-bA²}/bA` at the surviving radius `A ≤ W - |d|`;
* `integral_compl_Icc_eq_two_mul_integral_Ioi`: the tail of an even function outside a symmetric
  interval is twice its tail on the half-line.
-/

open MeasureTheory Real

open scoped Nat

namespace Real

/-- A Gaussian carrying a linear term in `|w|` is dominated by the two Gaussians centred at its
peaks `±b/2π`. -/
theorem exp_neg_pi_mul_sq_add_mul_abs_le (b w : ℝ) :
    exp (-(π * w ^ 2) + b * |w|)
      ≤ exp (b ^ 2 / (4 * π)) *
        (exp (-π * (w - b / (2 * π)) ^ 2) + exp (-π * (w + b / (2 * π)) ^ 2)) := by
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  rcases abs_cases w with ⟨hw, -⟩ | ⟨hw, -⟩
  · have key : -(π * w ^ 2) + b * |w| = b ^ 2 / (4 * π) + -π * (w - b / (2 * π)) ^ 2 := by
      rw [hw]; field_simp; ring
    rw [key, exp_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le
  · have key : -(π * w ^ 2) + b * |w| = b ^ 2 / (4 * π) + -π * (w + b / (2 * π)) ^ 2 := by
      rw [hw]; field_simp; ring
    rw [key, exp_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (exp_pos _).le

end Real

private theorem integrable_exp_neg_pi_mul_sub_sq (c : ℝ) :
    Integrable fun w : ℝ ↦ exp (-π * (w - c) ^ 2) :=
  (integrable_exp_neg_mul_sq pi_pos).comp_sub_right c

private theorem integrable_exp_neg_pi_mul_add_sq (c : ℝ) :
    Integrable fun w : ℝ ↦ exp (-π * (w + c) ^ 2) := by
  simpa [sub_neg_eq_add] using integrable_exp_neg_pi_mul_sub_sq (-c)

private theorem integral_exp_neg_pi_mul_sub_sq (c : ℝ) :
    ∫ w : ℝ, exp (-π * (w - c) ^ 2) = 1 := by
  rw [show (∫ w : ℝ, exp (-π * (w - c) ^ 2))
      = ∫ w : ℝ, (fun u : ℝ ↦ exp (-π * u ^ 2)) (w - c) from rfl,
    integral_sub_right_eq_self (fun u : ℝ ↦ exp (-π * u ^ 2)) c, integral_gaussian,
    div_self pi_ne_zero, sqrt_one]

private theorem integral_exp_neg_pi_mul_add_sq (c : ℝ) :
    ∫ w : ℝ, exp (-π * (w + c) ^ 2) = 1 := by
  simpa [sub_neg_eq_add] using integral_exp_neg_pi_mul_sub_sq (-c)

private theorem integrable_majorant (b : ℝ) :
    Integrable fun w : ℝ ↦ exp (b ^ 2 / (4 * π)) *
      (exp (-π * (w - b / (2 * π)) ^ 2) + exp (-π * (w + b / (2 * π)) ^ 2)) :=
  ((integrable_exp_neg_pi_mul_sub_sq _).add (integrable_exp_neg_pi_mul_add_sq _)).const_mul _

/-- The Gaussian with a linear term in `|w|` is integrable. -/
theorem integrable_exp_neg_pi_mul_sq_add_mul_abs (b : ℝ) :
    Integrable fun w : ℝ ↦ exp (-(π * w ^ 2) + b * |w|) := by
  refine (integrable_majorant b).mono' (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_neg_pi_mul_sq_add_mul_abs_le b w

/-- An explicit bound for the integral of a Gaussian with a linear term in `|w|`. -/
theorem integral_exp_neg_pi_mul_sq_add_mul_abs_le (b : ℝ) :
    ∫ w : ℝ, exp (-(π * w ^ 2) + b * |w|) ≤ 2 * exp (b ^ 2 / (4 * π)) := by
  calc ∫ w : ℝ, exp (-(π * w ^ 2) + b * |w|)
      ≤ ∫ w : ℝ, exp (b ^ 2 / (4 * π)) *
          (exp (-π * (w - b / (2 * π)) ^ 2) + exp (-π * (w + b / (2 * π)) ^ 2)) :=
        integral_mono (integrable_exp_neg_pi_mul_sq_add_mul_abs b) (integrable_majorant b)
          (exp_neg_pi_mul_sq_add_mul_abs_le b)
    _ = 2 * exp (b ^ 2 / (4 * π)) := by
        rw [integral_const_mul, integral_add (integrable_exp_neg_pi_mul_sub_sq _)
          (integrable_exp_neg_pi_mul_add_sq _), integral_exp_neg_pi_mul_sub_sq,
          integral_exp_neg_pi_mul_add_sq]
        ring

/-- A Gaussian integrates against a power singularity at the origin when that singularity is
itself integrable. -/
theorem integrable_rpow_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {q : ℝ} (hq : -1 < q) :
    Integrable fun w : ℝ ↦ |w| ^ q * exp (-b * w ^ 2) := by
  have hIoi : IntegrableOn (fun w : ℝ ↦ |w| ^ q * exp (-b * w ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hq).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun w : ℝ ↦ |w| ^ q * exp (-b * w ^ 2)) (Set.Iio 0) := by
    simpa using hIoi.comp_neg
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

/-- The Gaussian with a linear term in `|w|` integrates against a power singularity at the
origin. -/
theorem integrable_rpow_abs_mul_exp_neg_pi_mul_sq_add_mul_abs {q : ℝ} (hq : -1 < q) (b : ℝ) :
    Integrable fun w : ℝ ↦ |w| ^ q * exp (-(π * w ^ 2) + b * |w|) := by
  have hmaj : Integrable fun w : ℝ ↦ exp (b ^ 2 / (2 * π)) * (|w| ^ q * exp (-(π / 2) * w ^ 2)) :=
    (integrable_rpow_abs_mul_exp_neg_mul_sq (by positivity) hq).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ ↦ |w| ^ q * exp (-(π * w ^ 2) + b * |w|)) volume := by
    have h1 := (integrable_rpow_abs_mul_exp_neg_mul_sq pi_pos hq).aestronglyMeasurable
    have h2 : Continuous fun w : ℝ ↦ exp (b * |w|) := by fun_prop
    refine (h1.mul h2.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← exp_add, show -π * w ^ 2 + b * |w| = -(π * w ^ 2) + b * |w| by ring]
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun w ↦ ?_)
  -- `b|w| ≤ (π/2)w² + b²/2π`, by completing the square
  have hkey : -(π * w ^ 2) + b * |w| ≤ b ^ 2 / (2 * π) + -(π / 2) * w ^ 2 := by
    rw [← sub_nonneg, ← sq_abs w,
      show b ^ 2 / (2 * π) + -(π / 2) * |w| ^ 2 - (-(π * |w| ^ 2) + b * |w|)
        = (π * |w| - b) ^ 2 / (2 * π) by field_simp; ring]
    positivity
  rw [norm_of_nonneg (by positivity)]
  calc |w| ^ q * exp (-(π * w ^ 2) + b * |w|)
      ≤ |w| ^ q * exp (b ^ 2 / (2 * π) + -(π / 2) * w ^ 2) := by gcongr
    _ = exp (b ^ 2 / (2 * π)) * (|w| ^ q * exp (-(π / 2) * w ^ 2)) := by
        rw [exp_add]; ring

section Moments

variable {b : ℝ}

/-- A Gaussian integrates against any natural power on the half-line. -/
theorem integrableOn_pow_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun w : ℝ ↦ w ^ n * exp (-b * w ^ 2)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_sq hb
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))

/-- A Gaussian integrates against any natural power of `|·|`. -/
theorem integrable_abs_pow_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    Integrable fun w : ℝ ↦ |w| ^ n * exp (-b * w ^ 2) := by
  simpa using integrable_rpow_abs_mul_exp_neg_mul_sq hb
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))

/-- A Gaussian carrying a linear term in `|w|` integrates against any natural power of `|·|`. -/
theorem integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs (hb : 0 < b) (c : ℝ) (n : ℕ) :
    Integrable fun w : ℝ ↦ |w| ^ n * exp (-b * w ^ 2 + c * |w|) := by
  have hmaj : Integrable fun w : ℝ ↦ exp (c ^ 2 / (2 * b)) * (|w| ^ n * exp (-(b / 2) * w ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq (by positivity) n).const_mul _
  refine hmaj.mono' (by fun_prop) (.of_forall fun w ↦ ?_)
  -- `c|w| ≤ (b/2)w² + c²/2b`, by completing the square
  have hkey : -b * w ^ 2 + c * |w| ≤ c ^ 2 / (2 * b) + -(b / 2) * w ^ 2 := by
    rw [← sub_nonneg, ← sq_abs w,
      show c ^ 2 / (2 * b) + -(b / 2) * |w| ^ 2 - (-b * |w| ^ 2 + c * |w|)
        = (b * |w| - c) ^ 2 / (2 * b) by field_simp; ring]
    positivity
  rw [norm_of_nonneg (by positivity)]
  calc |w| ^ n * exp (-b * w ^ 2 + c * |w|)
      ≤ |w| ^ n * exp (c ^ 2 / (2 * b) + -(b / 2) * w ^ 2) := by gcongr
    _ = exp (c ^ 2 / (2 * b)) * (|w| ^ n * exp (-(b / 2) * w ^ 2)) := by rw [exp_add]; ring

/-- A Gaussian carrying a linear term in `|w|` integrates against any power of an affine
function of `|w|`. -/
theorem integrable_pow_add_mul_abs_mul_exp_neg_mul_sq_add_mul_abs (hb : 0 < b) {A β : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (c : ℝ) (n : ℕ) :
    Integrable fun w : ℝ ↦ (A + β * |w|) ^ n * exp (-b * w ^ 2 + c * |w|) := by
  have h0 : Integrable fun w : ℝ ↦ exp (-b * w ^ 2 + c * |w|) := by
    simpa using integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs hb c 0
  have hn : Integrable fun w : ℝ ↦ |w| ^ n * exp (-b * w ^ 2 + c * |w|) :=
    integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs hb c n
  have hmaj : Integrable fun w : ℝ ↦ 2 ^ (n - 1) * (A ^ n * exp (-b * w ^ 2 + c * |w|)
      + β ^ n * (|w| ^ n * exp (-b * w ^ 2 + c * |w|))) :=
    ((h0.const_mul (A ^ n)).add (hn.const_mul (β ^ n))).const_mul _
  refine hmaj.mono' (by fun_prop) (.of_forall fun w ↦ ?_)
  rw [norm_of_nonneg (by positivity)]
  calc (A + β * |w|) ^ n * exp (-b * w ^ 2 + c * |w|)
      ≤ 2 ^ (n - 1) * (A ^ n + (β * |w|) ^ n) * exp (-b * w ^ 2 + c * |w|) := by
        gcongr
        exact add_pow_le hA (by positivity) n
    _ = 2 ^ (n - 1) * (A ^ n * exp (-b * w ^ 2 + c * |w|)
          + β ^ n * (|w| ^ n * exp (-b * w ^ 2 + c * |w|))) := by rw [mul_pow]; ring

/-- A Gaussian beats any polynomial at infinity. -/
private theorem tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero (hb : 0 < b) (n : ℕ) :
    Filter.Tendsto (fun w : ℝ ↦ w ^ n * exp (-b * w ^ 2)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : ℝ ↦ exp (-(1 / 2) * x)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2) * x) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)
    exact tendsto_exp_atBot.comp h
  refine ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb
    ((n : ℝ))).isBigO.trans_tendsto hexp).congr fun x ↦ ?_
  rw [rpow_natCast]

/-- The first moment of a Gaussian on a half-line. -/
theorem integral_Ioi_mul_exp_neg_mul_sq (hb : 0 < b) (c : ℝ) :
    ∫ w in Set.Ioi c, w * exp (-b * w ^ 2) = exp (-b * c ^ 2) / (2 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w : ℝ ↦ -exp (-b * w ^ 2))
      (2 * b * (w * exp (-b * w ^ 2))) w := by
    intro w
    have h2 : HasDerivAt (fun w : ℝ ↦ exp (-b * w ^ 2))
        (exp (-b * w ^ 2) * (-b * (2 * w))) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (-b)).exp
    rw [show 2 * b * (w * exp (-b * w ^ 2)) = -(exp (-b * w ^ 2) * (-b * (2 * w))) by ring]
    exact h2.neg
  have hlim : Filter.Tendsto (fun w : ℝ ↦ -exp (-b * w ^ 2)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb 0).neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := c)
    (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x)
    ((integrable_mul_exp_neg_mul_sq hb).const_mul (2 * b)).integrableOn hlim
  rw [integral_const_mul, zero_sub, neg_neg] at key
  rw [eq_div_iff (by positivity : (2 : ℝ) * b ≠ 0)]
  linear_combination key

/-- The integration-by-parts recursion for the moments of a Gaussian on the half-line. -/
theorem integral_Ioi_pow_add_two_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ), w ^ (n + 2) * exp (-b * w ^ 2)
      = ((n : ℝ) + 1) / (2 * b) * ∫ w in Set.Ioi (0 : ℝ), w ^ n * exp (-b * w ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w : ℝ ↦ -(w ^ (n + 1) * exp (-b * w ^ 2)))
      (2 * b * (w ^ (n + 2) * exp (-b * w ^ 2))
        - ((n : ℝ) + 1) * (w ^ n * exp (-b * w ^ 2))) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ (n + 1)) (((n : ℝ) + 1) * w ^ n) w := by
      simpa using hasDerivAt_pow (n + 1) w
    have h2 : HasDerivAt (fun w : ℝ ↦ exp (-b * w ^ 2))
        (exp (-b * w ^ 2) * (-b * (2 * w))) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (-b)).exp
    rw [show 2 * b * (w ^ (n + 2) * exp (-b * w ^ 2))
        - ((n : ℝ) + 1) * (w ^ n * exp (-b * w ^ 2))
        = -(((n : ℝ) + 1) * w ^ n * exp (-b * w ^ 2)
          + w ^ (n + 1) * (exp (-b * w ^ 2) * (-b * (2 * w)))) by ring]
    exact (h1.mul h2).neg
  have hint : IntegrableOn (fun w : ℝ ↦ 2 * b * (w ^ (n + 2) * exp (-b * w ^ 2))
      - ((n : ℝ) + 1) * (w ^ n * exp (-b * w ^ 2))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_mul_sq hb (n + 2)).const_mul _).sub
      ((integrableOn_pow_mul_exp_neg_mul_sq hb n).const_mul _)
  have hlim : Filter.Tendsto (fun w : ℝ ↦ -(w ^ (n + 1) * exp (-b * w ^ 2)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb (n + 1)).neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x) hint hlim
  rw [integral_sub ((integrableOn_pow_mul_exp_neg_mul_sq hb (n + 2)).const_mul _)
    ((integrableOn_pow_mul_exp_neg_mul_sq hb n).const_mul _), integral_const_mul,
    integral_const_mul] at key
  rw [show -((0 : ℝ) ^ (n + 1) * exp (-b * (0 : ℝ) ^ 2)) = 0 by simp, sub_zero] at key
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 : ℝ) * b ≠ 0)]
  linear_combination key

/-- The absolute moments of a Gaussian are twice its moments on the half-line. -/
private theorem integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul (n : ℕ) :
    ∫ w : ℝ, |w| ^ n * exp (-b * w ^ 2)
      = 2 * ∫ w in Set.Ioi (0 : ℝ), w ^ n * exp (-b * w ^ 2) := by
  have h := integral_comp_abs (f := fun u : ℝ ↦ u ^ n * exp (-b * u ^ 2))
  simp only [sq_abs] at h
  exact h

/-- The first absolute moment of a Gaussian. -/
theorem integral_abs_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, |w| * exp (-b * w ^ 2) = 1 / b := by
  have h := integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul (b := b) 1
  simp only [pow_one] at h
  rw [h, integral_Ioi_mul_exp_neg_mul_sq hb 0, show -b * (0 : ℝ) ^ 2 = 0 by ring, Real.exp_zero]
  field_simp

/-- The integration-by-parts recursion for the absolute moments of a Gaussian. -/
theorem integral_abs_pow_add_two_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    ∫ w : ℝ, |w| ^ (n + 2) * exp (-b * w ^ 2)
      = ((n : ℝ) + 1) / (2 * b) * ∫ w : ℝ, |w| ^ n * exp (-b * w ^ 2) := by
  rw [integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul,
    integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul,
    integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb n]
  ring

/-- The even absolute moments of a Gaussian. -/
theorem integral_abs_pow_even_mul_exp_neg_mul_sq (hb : 0 < b) (m : ℕ) :
    ∫ w : ℝ, |w| ^ (2 * m) * exp (-b * w ^ 2)
      = (2 * m)! / (4 ^ m * m !) * (√(π / b) / b ^ m) := by
  induction m with
  | zero => simpa using integral_gaussian b
  | succ m ih =>
      have hb0 : b ≠ 0 := hb.ne'
      have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hfac : ((2 * m + 2)! : ℝ) = ((2 : ℝ) * m + 2) * (2 * m + 1) * (2 * m)! := by
        rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_abs_pow_add_two_mul_exp_neg_mul_sq hb,
        ih, hfac, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- The odd absolute moments of a Gaussian. -/
theorem integral_abs_pow_odd_mul_exp_neg_mul_sq (hb : 0 < b) (m : ℕ) :
    ∫ w : ℝ, |w| ^ (2 * m + 1) * exp (-b * w ^ 2) = m ! / b ^ (m + 1) := by
  induction m with
  | zero => simpa using integral_abs_mul_exp_neg_mul_sq hb
  | succ m ih =>
      have hb0 : b ≠ 0 := hb.ne'
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring,
        integral_abs_pow_add_two_mul_exp_neg_mul_sq hb, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- The second moment of a Gaussian. -/
theorem integral_sq_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, w ^ 2 * exp (-b * w ^ 2) = √(π / b) / (2 * b) := by
  have h := integral_abs_pow_even_mul_exp_neg_mul_sq hb 1
  simp only [show 2 * 1 = 2 from rfl, sq_abs, pow_one, Nat.factorial] at h
  rw [h]
  push_cast
  field_simp
  ring

private theorem even_four : Even 4 := ⟨2, rfl⟩

private theorem even_six : Even 6 := ⟨3, rfl⟩

/-- The fourth moment of a Gaussian. -/
theorem integral_pow_four_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, w ^ 4 * exp (-b * w ^ 2) = 3 * √(π / b) / (4 * b ^ 2) := by
  have h := integral_abs_pow_even_mul_exp_neg_mul_sq hb 2
  simp only [show 2 * 2 = 4 from rfl, even_four.pow_abs] at h
  rw [h, show ((4 : ℕ)! : ℝ) = 24 by norm_num [Nat.factorial],
    show ((2 : ℕ)! : ℝ) = 2 by norm_num [Nat.factorial]]
  field_simp
  ring

/-- The sixth moment of a Gaussian. -/
theorem integral_pow_six_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, w ^ 6 * exp (-b * w ^ 2) = 15 * √(π / b) / (8 * b ^ 3) := by
  have h := integral_abs_pow_even_mul_exp_neg_mul_sq hb 3
  simp only [show 2 * 3 = 6 from rfl, even_six.pow_abs] at h
  rw [h, show ((6 : ℕ)! : ℝ) = 720 by norm_num [Nat.factorial],
    show ((3 : ℕ)! : ℝ) = 6 by norm_num [Nat.factorial]]
  field_simp
  ring

/-- The third absolute moment of a Gaussian. -/
theorem integral_abs_pow_three_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, |w| ^ 3 * exp (-b * w ^ 2) = 1 / b ^ 2 := by
  simpa using integral_abs_pow_odd_mul_exp_neg_mul_sq hb 1

/-- The Gaussian tail on a half-line. -/
theorem integral_Ioi_exp_neg_mul_sq_le (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∫ w in Set.Ioi c, exp (-b * w ^ 2) ≤ exp (-b * c ^ 2) / (2 * b * c) := by
  have h1 : IntegrableOn (fun w : ℝ ↦ exp (-b * w ^ 2)) (Set.Ioi c) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have h2 : IntegrableOn (fun w : ℝ ↦ c⁻¹ * (w * exp (-b * w ^ 2))) (Set.Ioi c) :=
    ((integrable_mul_exp_neg_mul_sq hb).const_mul c⁻¹).integrableOn
  calc ∫ w in Set.Ioi c, exp (-b * w ^ 2)
      ≤ ∫ w in Set.Ioi c, c⁻¹ * (w * exp (-b * w ^ 2)) := by
        refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun w hw ↦ ?_
        have hcw : (1 : ℝ) ≤ c⁻¹ * w := by
          rw [← div_eq_inv_mul]
          exact (one_le_div hc).2 (le_of_lt hw)
        calc exp (-b * w ^ 2) = 1 * exp (-b * w ^ 2) := (one_mul _).symm
          _ ≤ c⁻¹ * w * exp (-b * w ^ 2) :=
              mul_le_mul_of_nonneg_right hcw (exp_pos _).le
          _ = c⁻¹ * (w * exp (-b * w ^ 2)) := by ring
    _ = exp (-b * c ^ 2) / (2 * b * c) := by
        rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hb c]
        field_simp

/-- The third moment of a Gaussian on a half-line. -/
theorem integral_Ioi_pow_three_mul_exp_neg_mul_sq (hb : 0 < b) (c : ℝ) :
    ∫ w in Set.Ioi c, w ^ 3 * exp (-b * w ^ 2)
      = exp (-b * c ^ 2) * (c ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun w : ℝ ↦ -((w ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) * exp (-b * w ^ 2)))
      (w ^ 3 * exp (-b * w ^ 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) (2 * w / (2 * b)) w := by
      simpa using ((hasDerivAt_pow 2 w).div_const (2 * b)).add_const (1 / (2 * b ^ 2))
    have h2 : HasDerivAt (fun w : ℝ ↦ exp (-b * w ^ 2)) (exp (-b * w ^ 2) * (-b * (2 * w))) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (-b)).exp
    refine (h1.mul h2).neg.congr_deriv ?_
    field_simp
    ring
  have hint : Integrable fun w : ℝ ↦ w ^ 3 * exp (-b * w ^ 2) := by
    refine (integrable_abs_pow_mul_exp_neg_mul_sq hb 3).mono' (by fun_prop)
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (exp_pos _).le]
  have hlim : Filter.Tendsto
      (fun w : ℝ ↦ -((w ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) * exp (-b * w ^ 2)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun w : ℝ ↦ exp (-b * w ^ 2)) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb 0
    have h := ((tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb 2).const_mul
      (-(1 / (2 * b)))).add (h0.const_mul (-(1 / (2 * b ^ 2))))
    rw [show -(1 / (2 * b)) * (0 : ℝ) + -(1 / (2 * b ^ 2)) * 0 = 0 by ring] at h
    exact h.congr fun w ↦ by ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := c)
    (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x) hint.integrableOn hlim
  rw [key, zero_sub, neg_neg]
  ring

/-- A point outside `Icc (-c) c` is at distance more than `c` from the origin. -/
private theorem lt_abs_of_mem_compl_Icc {c w : ℝ} (hw : w ∈ (Set.Icc (-c) c)ᶜ) : c < |w| := by
  rwa [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hw

/-- The integral of an even function outside a symmetric interval is twice its tail on the
half-line. -/
theorem integral_compl_Icc_eq_two_mul_integral_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (hfe : ∀ w : ℝ, f (-w) = f w) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, f w = 2 * ∫ w in Set.Ioi c, f w := by
  have hcompl : (Set.Icc (-c) c)ᶜ = Set.Iio (-c) ∪ Set.Ioi c := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    have h1 : w < -c := hw
    have h2 : c < w := hw'
    linarith
  -- the left tail is the right tail reflected
  have hIio : ∫ w in Set.Iio (-c), f w = ∫ w in Set.Ioi c, f w := by
    have h := integral_comp_neg_Iic (-c) f
    rw [neg_neg] at h
    rw [← integral_Iic_eq_integral_Iio, ← h]
    exact setIntegral_congr_fun measurableSet_Iic fun w _ ↦ (hfe w).symm
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn, hIio]
  ring

/-- The Gaussian tail outside a symmetric interval. -/
theorem integral_compl_Icc_exp_neg_mul_sq_le (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, exp (-b * w ^ 2) ≤ exp (-b * c ^ 2) / (b * c) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  rw [integral_compl_Icc_eq_two_mul_integral_Ioi (integrable_exp_neg_mul_sq hb)
    (fun w ↦ by rw [neg_sq]) hc.le]
  have heq : 2 * (exp (-b * c ^ 2) / (2 * b * c)) = exp (-b * c ^ 2) / (b * c) := by
    field_simp
  linarith [integral_Ioi_exp_neg_mul_sq_le hb hc]

/-- The tail of a Gaussian against `|w|`, outside a symmetric interval. -/
theorem integral_compl_Icc_abs_mul_exp_neg_mul_sq (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, |w| * exp (-b * w ^ 2) = exp (-b * c ^ 2) / b := by
  have hb0 : b ≠ 0 := hb.ne'
  have hint : Integrable fun w : ℝ ↦ |w| * exp (-b * w ^ 2) := by
    simpa using integrable_abs_pow_mul_exp_neg_mul_sq hb 1
  have hIoi : ∫ w in Set.Ioi c, |w| * exp (-b * w ^ 2) = ∫ w in Set.Ioi c, w * exp (-b * w ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      rw [abs_of_pos (lt_of_le_of_lt hc hw)]
  rw [integral_compl_Icc_eq_two_mul_integral_Ioi hint (fun w ↦ by rw [abs_neg, neg_sq]) hc, hIoi,
    integral_Ioi_mul_exp_neg_mul_sq hb c]
  field_simp

/-- The tail of a Gaussian against `|w|³`, outside a symmetric interval. -/
theorem integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, |w| ^ 3 * exp (-b * w ^ 2)
      = exp (-b * c ^ 2) * (c ^ 2 / b + 1 / b ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hint : Integrable fun w : ℝ ↦ |w| ^ 3 * exp (-b * w ^ 2) :=
    integrable_abs_pow_mul_exp_neg_mul_sq hb 3
  have hIoi : ∫ w in Set.Ioi c, |w| ^ 3 * exp (-b * w ^ 2)
      = ∫ w in Set.Ioi c, w ^ 3 * exp (-b * w ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      rw [abs_of_pos (lt_of_le_of_lt hc hw)]
  rw [integral_compl_Icc_eq_two_mul_integral_Ioi hint (fun w ↦ by rw [abs_neg, neg_sq]) hc, hIoi,
    integral_Ioi_pow_three_mul_exp_neg_mul_sq hb c]
  ring

/-- **The tail of a Gaussian against `w²`, outside a symmetric interval.** -/
theorem integral_compl_Icc_sq_mul_exp_neg_mul_sq_le (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, w ^ 2 * exp (-b * w ^ 2)
      ≤ exp (-b * c ^ 2) * (c / b + 1 / (b ^ 2 * c)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h2 : IntegrableOn (fun w : ℝ ↦ w ^ 2 * exp (-b * w ^ 2)) (Set.Icc (-c) c)ᶜ := by
    simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).integrableOn
  have h3 : IntegrableOn (fun w : ℝ ↦ c⁻¹ * (|w| ^ 3 * exp (-b * w ^ 2))) (Set.Icc (-c) c)ᶜ :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c⁻¹).integrableOn
  calc ∫ w in (Set.Icc (-c) c)ᶜ, w ^ 2 * exp (-b * w ^ 2)
      ≤ ∫ w in (Set.Icc (-c) c)ᶜ, c⁻¹ * (|w| ^ 3 * exp (-b * w ^ 2)) := by
        refine setIntegral_mono_on h2 h3 measurableSet_Icc.compl fun w hw ↦ ?_
        have hwc : c ≤ |w| := (lt_abs_of_mem_compl_Icc hw).le
        have hpow : w ^ 2 ≤ c⁻¹ * |w| ^ 3 := by
          rw [← sq_abs w, inv_mul_eq_div, le_div_iff₀ hc]
          nlinarith [abs_nonneg w]
        calc w ^ 2 * exp (-b * w ^ 2) ≤ c⁻¹ * |w| ^ 3 * exp (-b * w ^ 2) :=
              mul_le_mul_of_nonneg_right hpow (exp_pos _).le
          _ = c⁻¹ * (|w| ^ 3 * exp (-b * w ^ 2)) := by ring
    _ = c⁻¹ * (exp (-b * c ^ 2) * (c ^ 2 / b + 1 / b ^ 2)) := by
        rw [integral_const_mul, integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq hb hc.le]
    _ = exp (-b * c ^ 2) * (c / b + 1 / (b ^ 2 * c)) := by
        field_simp

/-- The four monomials making up a cubic in `|w|` against a Gaussian. -/
private theorem exp_neg_mul_sq_mul_poly_eq (b c₀ c₁ c₂ c₃ : ℝ) :
    (fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3))
      = fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))
          + c₂ * (w ^ 2 * exp (-b * w ^ 2)) + c₃ * (|w| ^ 3 * exp (-b * w ^ 2)) := by
  funext w
  ring

/-- A Gaussian against a cubic in `|w|` is integrable. -/
theorem integrable_exp_neg_mul_sq_mul_poly (hb : 0 < b) (c₀ c₁ c₂ c₃ : ℝ) :
    Integrable fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3) := by
  rw [exp_neg_mul_sq_mul_poly_eq]
  refine (((((integrable_exp_neg_mul_sq hb).const_mul c₀).add ?_).add ?_).add ?_)
  · simpa using (integrable_abs_pow_mul_exp_neg_mul_sq hb 1).const_mul c₁
  · simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  · exact (integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c₃

/-- A Gaussian against a cubic in `|w|`, in terms of the first three absolute moments. -/
theorem integral_exp_neg_mul_sq_mul_poly (hb : 0 < b) (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ w : ℝ, exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3)
      = c₀ * √(π / b) + c₁ / b + c₂ * (√(π / b) / (2 * b)) + c₃ / b ^ 2 := by
  have e0 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul c₀
  have e1 : Integrable fun w : ℝ ↦ c₁ * (|w| * exp (-b * w ^ 2)) := by
    simpa using (integrable_abs_pow_mul_exp_neg_mul_sq hb 1).const_mul c₁
  have e2 : Integrable fun w : ℝ ↦ c₂ * (w ^ 2 * exp (-b * w ^ 2)) := by
    simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  have e3 : Integrable fun w : ℝ ↦ c₃ * (|w| ^ 3 * exp (-b * w ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c₃
  -- the partial sums are stated in `fun w ↦ …` form, since `Integrable.add` returns the `f + g`
  -- form, which `integral_add` will not match against the integrand below
  have e01 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2)) :=
    e0.add e1
  have e012 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))
      + c₂ * (w ^ 2 * exp (-b * w ^ 2)) := e01.add e2
  rw [exp_neg_mul_sq_mul_poly_eq, integral_add e012 e3, integral_add e01 e2, integral_add e0 e1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_gaussian, integral_abs_mul_exp_neg_mul_sq hb, integral_sq_mul_exp_neg_mul_sq hb,
    integral_abs_pow_three_mul_exp_neg_mul_sq hb]
  ring

/-- **A Gaussian against a cubic in `|w|`, outside a symmetric interval.** -/
theorem integral_compl_Icc_exp_neg_mul_sq_mul_poly_le (hb : 0 < b) {A : ℝ} (hA : 0 < A)
    (hbA : 1 ≤ b * A ^ 2) {c₀ c₁ c₂ c₃ : ℝ} (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) :
    ∫ w in (Set.Icc (-A) A)ᶜ, exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3)
      ≤ exp (-b * A ^ 2) / b * (c₀ / A + c₁ + 2 * c₂ * A + 2 * c₃ * A ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hA0 : A ≠ 0 := hA.ne'
  have hE : (0 : ℝ) < exp (-b * A ^ 2) := exp_pos _
  set s : Set ℝ := (Set.Icc (-A) A)ᶜ with hs
  have e0 : IntegrableOn (fun w : ℝ ↦ c₀ * exp (-b * w ^ 2)) s :=
    ((integrable_exp_neg_mul_sq hb).const_mul c₀).integrableOn
  have e1 : IntegrableOn (fun w : ℝ ↦ c₁ * (|w| * exp (-b * w ^ 2))) s := by
    simpa using ((integrable_abs_pow_mul_exp_neg_mul_sq hb 1).const_mul c₁).integrableOn
  have e2 : IntegrableOn (fun w : ℝ ↦ c₂ * (w ^ 2 * exp (-b * w ^ 2))) s := by
    simpa [sq_abs] using ((integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂).integrableOn
  have e3 : IntegrableOn (fun w : ℝ ↦ c₃ * (|w| ^ 3 * exp (-b * w ^ 2))) s :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c₃).integrableOn
  -- the partial sums are stated in `fun w ↦ …` form, since `Integrable.add` returns the `f + g`
  -- form, which `integral_add`'s rewrite will not match against the integrand below
  have e01 : IntegrableOn (fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))) s :=
    e0.add e1
  have e012 : IntegrableOn (fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))
      + c₂ * (w ^ 2 * exp (-b * w ^ 2))) s := e01.add e2
  -- each of the four monomials against its own tail
  have b0 : ∫ w in s, c₀ * exp (-b * w ^ 2) ≤ c₀ * (exp (-b * A ^ 2) / (b * A)) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_le hb hA) h₀
  have b1 : ∫ w in s, c₁ * (|w| * exp (-b * w ^ 2)) = c₁ * (exp (-b * A ^ 2) / b) := by
    rw [integral_const_mul, integral_compl_Icc_abs_mul_exp_neg_mul_sq hb hA.le]
  have b2 : ∫ w in s, c₂ * (w ^ 2 * exp (-b * w ^ 2))
      ≤ c₂ * (exp (-b * A ^ 2) * (A / b + 1 / (b ^ 2 * A))) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_compl_Icc_sq_mul_exp_neg_mul_sq_le hb hA) h₂
  have b3 : ∫ w in s, c₃ * (|w| ^ 3 * exp (-b * w ^ 2))
      = c₃ * (exp (-b * A ^ 2) * (A ^ 2 / b + 1 / b ^ 2)) := by
    rw [integral_const_mul, integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq hb hA.le]
  -- the two even moments lose a factor of two, and nothing more, once `1 ≤ bA²`
  have hd2 : 1 / (b ^ 2 * A) ≤ A / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith
  have hd3 : 1 / b ^ 2 ≤ A ^ 2 / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith
  have g2 : c₂ * (exp (-b * A ^ 2) * (A / b + 1 / (b ^ 2 * A)))
      ≤ c₂ * (exp (-b * A ^ 2) * (2 * A / b)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE.le) h₂
    rw [show 2 * A / b = A / b + A / b by ring]
    linarith
  have g3 : c₃ * (exp (-b * A ^ 2) * (A ^ 2 / b + 1 / b ^ 2))
      ≤ c₃ * (exp (-b * A ^ 2) * (2 * A ^ 2 / b)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE.le) h₃
    rw [show 2 * A ^ 2 / b = A ^ 2 / b + A ^ 2 / b by ring]
    linarith
  have hsum : c₀ * (exp (-b * A ^ 2) / (b * A)) + c₁ * (exp (-b * A ^ 2) / b)
      + c₂ * (exp (-b * A ^ 2) * (2 * A / b)) + c₃ * (exp (-b * A ^ 2) * (2 * A ^ 2 / b))
      = exp (-b * A ^ 2) / b * (c₀ / A + c₁ + 2 * c₂ * A + 2 * c₃ * A ^ 2) := by
    field_simp
  rw [exp_neg_mul_sq_mul_poly_eq, integral_add e012 e3, integral_add e01 e2, integral_add e0 e1]
  linarith

/-- Translating both the integrand and the region of integration, against a region that is at
least as large. -/
private theorem setIntegral_comp_add_right_le_of_nonneg {f : ℝ → ℝ} (hf : Integrable f)
    (hf0 : ∀ u : ℝ, 0 ≤ f u) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (d : ℝ)
    (hst : ∀ w ∈ s, w + d ∈ t) :
    ∫ w in s, f (w + d) ≤ ∫ u in t, f u := by
  have hR : ∫ w : ℝ, t.indicator f (w + d) = ∫ u : ℝ, t.indicator f u :=
    integral_add_right_eq_self (t.indicator f) d
  rw [← integral_indicator hs, ← integral_indicator ht, ← hR]
  refine integral_mono ((hf.comp_add_right d).indicator hs)
    ((hf.indicator ht).comp_add_right d) fun w ↦ ?_
  by_cases hw : w ∈ s
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hst w hw)]
  · rw [Set.indicator_of_notMem hw]
    exact Set.indicator_nonneg (fun u _ ↦ hf0 u) _

/-- **A Gaussian against a cubic in `|w|`, both centred at `-d`, outside a symmetric interval of
radius `W`**, measured at a radius `A ≤ W - |d|`. -/
theorem integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le (hb : 0 < b) {W d A : ℝ}
    (hA : 0 < A) (hAW : A + |d| ≤ W) (hbA : 1 ≤ b * A ^ 2) {c₀ c₁ c₂ c₃ : ℝ} (h₀ : 0 ≤ c₀)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) :
    ∫ w in (Set.Icc (-W) W)ᶜ, exp (-b * (w + d) ^ 2) *
        (c₀ + c₁ * |w + d| + c₂ * (w + d) ^ 2 + c₃ * |w + d| ^ 3)
      ≤ exp (-b * A ^ 2) / b * (c₀ / A + c₁ + 2 * c₂ * A + 2 * c₃ * A ^ 2) := by
  refine le_trans (setIntegral_comp_add_right_le_of_nonneg
    (integrable_exp_neg_mul_sq_mul_poly hb c₀ c₁ c₂ c₃)
    (fun u ↦ by positivity) measurableSet_Icc.compl measurableSet_Icc.compl d fun w hw ↦ ?_)
    (integral_compl_Icc_exp_neg_mul_sq_mul_poly_le hb hA hbA h₀ h₂ h₃)
  have hwW : W < |w| := lt_abs_of_mem_compl_Icc hw
  have hshift : A < |w + d| := by
    have h := abs_sub_abs_le_abs_sub w (-d)
    rw [abs_neg, sub_neg_eq_add] at h
    linarith
  rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
  exact hshift

/-- **A Gaussian centred at `-d`, outside a symmetric interval of radius `W`.** -/
theorem integral_compl_Icc_exp_neg_mul_sq_comp_add_right_le (hb : 0 < b) {W d A : ℝ} (hA : 0 < A)
    (hAW : A + |d| ≤ W) (hbA : 1 ≤ b * A ^ 2) :
    ∫ w in (Set.Icc (-W) W)ᶜ, exp (-b * (w + d) ^ 2) ≤ exp (-b * A ^ 2) / (b * A) := by
  have h := integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le hb hA hAW hbA
    (c₀ := 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) zero_le_one le_rfl le_rfl le_rfl
  simp only [mul_zero, zero_mul, add_zero, mul_one] at h
  calc ∫ w in (Set.Icc (-W) W)ᶜ, exp (-b * (w + d) ^ 2)
      ≤ exp (-b * A ^ 2) / b * (1 / A) := h
    _ = exp (-b * A ^ 2) / (b * A) := by ring

/-- The four monomials making up an even polynomial of degree six against a Gaussian. -/
private theorem exp_neg_mul_sq_mul_even_poly_eq (b c₀ c₂ c₄ c₆ : ℝ) :
    (fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4 + c₆ * w ^ 6))
      = fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₂ * (w ^ 2 * exp (-b * w ^ 2))
          + c₄ * (w ^ 4 * exp (-b * w ^ 2)) + c₆ * (w ^ 6 * exp (-b * w ^ 2)) := by
  funext w
  ring

/-- A Gaussian against an even polynomial of degree six is integrable. -/
theorem integrable_exp_neg_mul_sq_mul_even_poly (hb : 0 < b) (c₀ c₂ c₄ c₆ : ℝ) :
    Integrable fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4 + c₆ * w ^ 6) := by
  rw [exp_neg_mul_sq_mul_even_poly_eq]
  refine ((((integrable_exp_neg_mul_sq hb).const_mul c₀).add ?_).add ?_).add ?_
  · simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  · simpa [even_four.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 4).const_mul c₄
  · simpa [even_six.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 6).const_mul c₆

/-- A Gaussian against an even polynomial of degree six, in terms of its first four even
moments. -/
theorem integral_exp_neg_mul_sq_mul_even_poly (hb : 0 < b) (c₀ c₂ c₄ c₆ : ℝ) :
    ∫ w : ℝ, exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4 + c₆ * w ^ 6)
      = (c₀ + c₂ / (2 * b) + 3 * c₄ / (4 * b ^ 2) + 15 * c₆ / (8 * b ^ 3)) * √(π / b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have e0 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul c₀
  have e2 : Integrable fun w : ℝ ↦ c₂ * (w ^ 2 * exp (-b * w ^ 2)) := by
    simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  have e4 : Integrable fun w : ℝ ↦ c₄ * (w ^ 4 * exp (-b * w ^ 2)) := by
    simpa [even_four.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 4).const_mul c₄
  have e6 : Integrable fun w : ℝ ↦ c₆ * (w ^ 6 * exp (-b * w ^ 2)) := by
    simpa [even_six.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 6).const_mul c₆
  -- the partial sums are stated in `fun w ↦ …` form, since `Integrable.add` returns the `f + g`
  -- form, which `integral_add`'s rewrite will not match against the integrand below
  have e02 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₂ * (w ^ 2 * exp (-b * w ^ 2)) :=
    e0.add e2
  have e024 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₂ * (w ^ 2 * exp (-b * w ^ 2))
      + c₄ * (w ^ 4 * exp (-b * w ^ 2)) := e02.add e4
  rw [exp_neg_mul_sq_mul_even_poly_eq, integral_add e024 e6, integral_add e02 e4,
    integral_add e0 e2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_gaussian, integral_sq_mul_exp_neg_mul_sq hb,
    integral_pow_four_mul_exp_neg_mul_sq hb, integral_pow_six_mul_exp_neg_mul_sq hb]
  field_simp

/-- A Gaussian against an even polynomial of degree six, both centred at `-d`. -/
theorem integral_exp_neg_mul_sq_mul_even_poly_comp_add_right (hb : 0 < b) (c₀ c₂ c₄ c₆ d : ℝ) :
    ∫ w : ℝ, exp (-b * (w + d) ^ 2) *
        (c₀ + c₂ * (w + d) ^ 2 + c₄ * (w + d) ^ 4 + c₆ * (w + d) ^ 6)
      = (c₀ + c₂ / (2 * b) + 3 * c₄ / (4 * b ^ 2) + 15 * c₆ / (8 * b ^ 3)) * √(π / b) := by
  rw [show (∫ w : ℝ, exp (-b * (w + d) ^ 2) *
        (c₀ + c₂ * (w + d) ^ 2 + c₄ * (w + d) ^ 4 + c₆ * (w + d) ^ 6))
      = ∫ w : ℝ, (fun u : ℝ ↦ exp (-b * u ^ 2) *
        (c₀ + c₂ * u ^ 2 + c₄ * u ^ 4 + c₆ * u ^ 6)) (w + d) from rfl,
    integral_add_right_eq_self (fun u : ℝ ↦ exp (-b * u ^ 2) *
      (c₀ + c₂ * u ^ 2 + c₄ * u ^ 4 + c₆ * u ^ 6)) d,
    integral_exp_neg_mul_sq_mul_even_poly hb]

/-- A Gaussian against an even polynomial of degree four is integrable. -/
theorem integrable_exp_neg_mul_sq_mul_even_quartic (hb : 0 < b) (c₀ c₂ c₄ : ℝ) :
    Integrable fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4) := by
  simpa using integrable_exp_neg_mul_sq_mul_even_poly hb c₀ c₂ c₄ 0

/-- A Gaussian against an even polynomial of degree four, both centred at `-d`. -/
theorem integral_exp_neg_mul_sq_mul_even_quartic_comp_add_right (hb : 0 < b) (c₀ c₂ c₄ d : ℝ) :
    ∫ w : ℝ, exp (-b * (w + d) ^ 2) * (c₀ + c₂ * (w + d) ^ 2 + c₄ * (w + d) ^ 4)
      = (c₀ + c₂ / (2 * b) + 3 * c₄ / (4 * b ^ 2)) * √(π / b) := by
  simpa using integral_exp_neg_mul_sq_mul_even_poly_comp_add_right hb c₀ c₂ c₄ 0 d

end Moments

end MercuriSource2

/- Source module Zeta.Analysis.Complex.SinExp. -/
section MercuriSource3

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Elementary identities for the complex sine and exponential

Facts about `Complex.sin` and `Complex.exp` that are missing from Mathlib: the exponential form
`e^{iz} − e^{−iz} = 2i sin z`, the vanishing of `sin (π ·)` exactly on `ℤ`, and the moduli of
`sin`, `cos` and of the Gaussians `z ↦ exp (π i z²)` and `z ↦ exp (2π i z²)`.
They feed the Riemann–Siegel contour bounds (`riemann_siegel.tex`).

## Main results

* `Complex.exp_mul_I_sub_exp_neg_mul_I`: `e^{iz} − e^{−iz} = 2i sin z`;
* `Complex.exp_neg_two_pi_mul_I_div_sub_eq`: the partial-fraction split
  `e^{−2πiz}/(e^{iπz} − e^{−iπz}) = 1/(e^{iπz} − e^{−iπz}) − e^{−iπz}`;
* `Complex.norm_one_add_I`: `‖1 + i‖ = √2`;
* `Complex.exp_pi_div_four_mul_I`, `Complex.exp_pi_div_four_mul_I_mul_self`,
  `Complex.exp_neg_pi_div_four_mul_I_mul_self`, `Complex.I_mul_exp_neg_pi_div_four_mul_I`,
  `Complex.exp_pi_div_four_mul_I_div_sqrt_two`: the eighth root of unity `e^{iπ/4}` in cartesian
  form, the squares `e^{iπ/4}² = i` and `e^{-iπ/4}² = -i`, the quarter-turn
  `i e^{-iπ/4} = e^{iπ/4}`, and the quotient by `√2`;
* `Complex.exp_neg_pi_div_four_mul_I_mul_re`, `Complex.exp_neg_pi_div_four_mul_I_mul_im`: the
  cartesian coordinates of the rotation `z ↦ e^{-iπ/4} z`;
* `Complex.sin_pi_mul_ne_zero`: `sin (π z) ≠ 0` for `z` off `ℤ`;
* `Complex.norm_sin_sq`, `Complex.norm_cos_sq`: `‖sin z‖² = sin(Re z)² + sinh(Im z)²` and
  `‖cos z‖² = cos(Re z)² + sinh(Im z)²`;
* `Complex.sinh_abs_im_le_norm_sin`: `sinh |Im z| ≤ ‖sin z‖`;
* `Complex.norm_exp_pi_mul_I_mul_sq`, `Complex.norm_exp_two_pi_mul_I_mul_sq`:
  `‖exp (π i z²)‖ = exp (-2π · Re z · Im z)` and `‖exp (2π i z²)‖ = exp (-4π · Re z · Im z)`.
-/

open scoped Real

namespace Complex

/-- The exponential form of the sine: `e^{iz} − e^{−iz} = 2i sin z`. -/
theorem exp_mul_I_sub_exp_neg_mul_I (z : ℂ) : exp (z * I) - exp (-(z * I)) = 2 * I * sin z := by
  rw [show (-(z * I)) = (-z) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  ring

/-- **Partial fractions for the Riemann–Siegel kernel denominator.** -/
theorem exp_neg_two_pi_mul_I_div_sub_eq {z : ℂ} (hz : exp (π * I * z) ≠ exp (-(π * I * z))) :
    exp (-(2 * π * I * z)) / (exp (π * I * z) - exp (-(π * I * z)))
      = 1 / (exp (π * I * z) - exp (-(π * I * z))) - exp (-(π * I * z)) := by
  have hden : exp ((π : ℂ) * I * z) - exp (-(π * I * z)) ≠ 0 := sub_ne_zero_of_ne hz
  have key : exp (-(2 * (π : ℂ) * I * z))
      = 1 - exp (-((π : ℂ) * I * z)) * (exp ((π : ℂ) * I * z) - exp (-((π : ℂ) * I * z))) := by
    rw [mul_sub, ← exp_add, ← exp_add,
      show -((π : ℂ) * I * z) + (π : ℂ) * I * z = 0 by ring, exp_zero,
      show -((π : ℂ) * I * z) + -((π : ℂ) * I * z) = -(2 * (π : ℂ) * I * z) by ring]
    ring
  rw [key, sub_div, mul_div_assoc, div_self hden, mul_one]

/-- The eighth root of unity `e^{iπ/4}` in cartesian form. -/
theorem exp_pi_div_four_mul_I :
    exp ((π / 4 : ℝ) * I) = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * I := by
  rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

/-- The eighth root of unity `e^{-iπ/4}` in cartesian form. -/
theorem exp_neg_pi_div_four_mul_I :
    exp (-((π / 4 : ℝ) * I)) = (Real.sqrt 2 / 2 : ℝ) - (Real.sqrt 2 / 2 : ℝ) * I := by
  rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

/-- The rotation by `π/4` and its inverse. -/
theorem exp_neg_pi_div_four_mul_I_mul_exp :
    exp (-((π / 4 : ℝ) * I)) * exp ((π / 4 : ℝ) * I) = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]

/-- The rotation by `π/4`, followed by its inverse. -/
theorem exp_pi_div_four_mul_I_mul_exp_neg :
    exp ((π / 4 : ℝ) * I) * exp (-((π / 4 : ℝ) * I)) = 1 := by
  rw [mul_comm]
  exact exp_neg_pi_div_four_mul_I_mul_exp

/-- The rotation by `π/4`, applied twice. -/
theorem exp_pi_div_four_mul_I_mul_self :
    exp ((π / 4 : ℝ) * I) * exp ((π / 4 : ℝ) * I) = I := by
  rw [← exp_add, show ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by
    push_cast; ring, exp_pi_div_two_mul_I]

/-- The quarter-turn undoes half the rotation by `π/4`: `i e^{-iπ/4} = e^{iπ/4}`. -/
theorem I_mul_exp_neg_pi_div_four_mul_I :
    I * exp (-((π / 4 : ℝ) * I)) = exp ((π / 4 : ℝ) * I) := by
  linear_combination (-exp (-((π / 4 : ℝ) * I))) * exp_pi_div_four_mul_I_mul_self +
    exp ((π / 4 : ℝ) * I) * exp_pi_div_four_mul_I_mul_exp_neg

/-- The rotation by `-π/4`, applied twice: `e^{-iπ/4} e^{-iπ/4} = -i`. -/
theorem exp_neg_pi_div_four_mul_I_mul_self :
    exp (-((π / 4 : ℝ) * I)) * exp (-((π / 4 : ℝ) * I)) = -I := by
  rw [← exp_add, show -(((π / 4 : ℝ) : ℂ) * I) + -(((π / 4 : ℝ) : ℂ) * I) = -((π : ℂ) / 2 * I) by
    push_cast; ring, exp_neg, exp_pi_div_two_mul_I, inv_I]

/-- The modulus of `1 + i`. -/
theorem norm_one_add_I : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + I)), Complex.sq_norm, Complex.normSq_apply]
  norm_num

/-- The real part of the rotation by `-π/4`. -/
theorem exp_neg_pi_div_four_mul_I_mul_re (z : ℂ) :
    (exp (-((π / 4 : ℝ) * I)) * z).re = Real.sqrt 2 / 2 * (z.re + z.im) := by
  rw [exp_neg_pi_div_four_mul_I]; simp [Complex.mul_re]; ring

/-- The imaginary part of the rotation by `-π/4`. -/
theorem exp_neg_pi_div_four_mul_I_mul_im (z : ℂ) :
    (exp (-((π / 4 : ℝ) * I)) * z).im = Real.sqrt 2 / 2 * (z.im - z.re) := by
  rw [exp_neg_pi_div_four_mul_I]; simp [Complex.mul_im]; ring

/-- The eighth root of unity `e^{iπ/4}` divided by `√2`. -/
theorem exp_pi_div_four_mul_I_div_sqrt_two :
    exp ((π / 4 : ℝ) * I) / (Real.sqrt 2 : ℂ) = (1 + I) / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [exp_pi_div_four_mul_I, div_eq_div_iff h2 two_ne_zero]
  push_cast
  ring

/-- `sin (π z)` does not vanish off the integers. -/
theorem sin_pi_mul_ne_zero {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) : sin (π * z) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  exact sin_ne_zero_iff.2 fun k h ↦ hz k (mul_left_cancel₀ hpi (by rw [h]; ring))

/-- The modulus of the complex sine: `‖sin z‖² = sin(Re z)² + sinh(Im z)²`. -/
theorem norm_sin_sq (z : ℂ) : ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ)
      + ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    rw [sin_eq]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I, mul_pow, mul_pow, Real.cosh_sq]
  nlinarith [Real.sin_sq_add_cos_sq z.re]

/-- The complex sine is bounded below by `sinh` of the distance to the real axis. -/
theorem sinh_abs_im_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖sin z‖ := by
  have h0 : (0 : ℝ) ≤ Real.sinh |z.im| := by
    rw [Real.sinh_eq]
    have := Real.exp_le_exp.2 (neg_le_self (abs_nonneg z.im))
    linarith
  have hsq : Real.sinh |z.im| ^ 2 = Real.sinh z.im ^ 2 := by
    rcases abs_choice z.im with h | h
    · rw [h]
    · rw [h, Real.sinh_neg, neg_sq]
  nlinarith [norm_sin_sq z, sq_nonneg (Real.sin z.re), norm_nonneg (sin z)]

/-- **`sin (π z)` has modulus at least `1`** when `|Im z| ≥ √2/2`. -/
theorem one_le_norm_sin_pi_mul {z : ℂ} (hz : Real.sqrt 2 / 2 ≤ |z.im|) : 1 ≤ ‖sin (π * z)‖ := by
  have hpi := Real.pi_gt_three
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have him : |((π : ℂ) * z).im| = π * |z.im| := by
    rw [show ((π : ℂ) * z).im = π * z.im by simp [Complex.mul_im], abs_mul,
      abs_of_pos Real.pi_pos]
  have h1 : (1 : ℝ) ≤ |((π : ℂ) * z).im| := by
    rw [him]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  exact (h1.trans (Real.self_le_sinh_iff.2 (abs_nonneg _))).trans (sinh_abs_im_le_norm_sin _)

/-- The modulus of the complex cosine: `‖cos z‖² = cos(Re z)² + sinh(Im z)²`. -/
theorem norm_cos_sq (z : ℂ) : ‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ)
      + ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * I := by
    rw [cos_eq]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I, mul_pow, neg_pow, mul_pow, Real.cosh_sq]
  nlinarith [Real.sin_sq_add_cos_sq z.re]

/-- The modulus of the Gaussian `exp (π i z²)`. -/
theorem norm_exp_pi_mul_I_mul_sq (z : ℂ) :
    ‖exp (π * I * z ^ 2)‖ = Real.exp (-(2 * π * z.re * z.im)) := by
  rw [norm_exp]
  congr 1
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- The modulus of the rescaled Gaussian `exp (2π i z²)`. -/
theorem norm_exp_two_pi_mul_I_mul_sq (z : ℂ) :
    ‖exp (2 * π * I * z ^ 2)‖ = Real.exp (-(4 * π * z.re * z.im)) := by
  rw [norm_exp]
  congr 1
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

end Complex

end MercuriSource3

/- Source module Zeta.RiemannSiegel.Line. -/
section MercuriSource4

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The slanted Riemann–Siegel contour

The Riemann–Siegel kernel `Zeta.RiemannSiegel.kernel` is integrated along the line of slope one
`L(a)(w) = (a + w) + i w` through a point `a` of the real axis (`riemann_siegel.tex`,
`sec:rs_contour`). Two features of that contour drive everything downstream.

*Rotation.* Multiplying by `e^{iπ/4}` turns `L(a)` into the vertical line `Re z = a/√2`. That
is what lets the contour-shift argument use axis-parallel rectangles, and what puts the
contour in a half-plane on which Mathlib's principal branch of `x ↦ x^{-s}` may be used after
rotation.

*Half-integer crossings.* When `a` is a half-integer the denominator `2 sin(πx)` of the kernel is
bounded below by `√2` all along `L(a)`, uniformly in `w`: near the real axis because `a + w` stays
within `¼` of a half-integer, and away from it because `sinh` grows.

The uniform bound `√2` is all the order-zero theory uses. The sharp first-order estimates use the
growth itself: away from the real axis the denominator is exponentially large, which makes the
outer tail negligible (`riemann_siegel.tex`, `lem:rs_sin_lower_sharp`). That bound holds for every
`a`, and is trivial at `w = 0`.

## Main results

* `Zeta.RiemannSiegel.line`: the contour `L(a)`;
* `Zeta.RiemannSiegel.line_ne_zero`: `L(a)` misses the origin for `a ≠ 0`;
* `Zeta.RiemannSiegel.line_zero`: `L(0)(w) = √2 w e^{iπ/4}`, the two Hankel rays;
* `Zeta.RiemannSiegel.continuous_line`: `L(a)` is continuous;
* `Zeta.RiemannSiegel.re_exp_pi_div_four_mul_I_mul_line`,
  `Zeta.RiemannSiegel.re_exp_pi_div_four_mul_I_mul_ofReal`: `Re (e^{iπ/4} L(a)(w)) = a/√2`;
* `Zeta.RiemannSiegel.norm_line_ge`, `Zeta.RiemannSiegel.norm_line_le`:
  `a/√2 ≤ |L(a)(w)| ≤ a + 2|w|`;
* `Zeta.RiemannSiegel.norm_line_sub_ofReal_le`: `|L(a)(w) − p| ≤ |a − p| + √2 |w|` for real `p`;
* `Zeta.RiemannSiegel.norm_line_sub_ofReal_sq`, `Zeta.RiemannSiegel.norm_line_sub_ofReal_le'`,
  `Zeta.RiemannSiegel.norm_line_sub_ofReal_ge`: the same distance in terms of the centred
  parameter `w + (a − p)/2`, exactly and as two-sided bounds;
* `Zeta.RiemannSiegel.sinh_le_norm_sin_pi_mul_line`,
  `Zeta.RiemannSiegel.abs_sin_le_norm_sin_pi_mul_line`: the two coordinatewise lower bounds
  `|sin (π L(a)(w))| ≥ sinh (π|w|)` and `≥ |sin (π (a + w))|`, for arbitrary `a`;
* `Zeta.RiemannSiegel.norm_sin_pi_mul_line_ge`, `Zeta.RiemannSiegel.sin_pi_mul_line_ne_zero`:
  `|sin (π L(a)(w))| ≥ √2/2`, and in particular `sin (π L(a)(w)) ≠ 0`, for `a` a half-integer;
* `Zeta.RiemannSiegel.norm_sin_pi_mul_line_ge_min`: `|sin (π L(a)(w))| ≥ min (½, |L(a)(w)|)` for
  `0 ≤ a ≤ ½`, a bound that survives the degeneration `a → 0`;
* `Zeta.RiemannSiegel.mul_exp_le_norm_sin_pi_mul_line`: the exponential lower bound
  `|sin (π L(a)(w))| ≥ (99/200) e^{π|w|}` for `|w| ≥ 1`, for arbitrary `a`.
-/

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

/-- The slanted Riemann–Siegel contour `L(a)(w) = (a + w) + i w`: the line of slope one
through `a`, traversed in the direction `1 + i`. -/
noncomputable def line (a w : ℝ) : ℂ := (a + w : ℝ) + (w : ℝ) * I

@[simp]
theorem line_re (a w : ℝ) : (line a w).re = a + w := by simp [line]

@[simp]
theorem line_im (a w : ℝ) : (line a w).im = w := by simp [line]

/-- The slanted contour misses the origin when `a ≠ 0`. -/
theorem line_ne_zero {a : ℝ} (ha : a ≠ 0) (w : ℝ) : line a w ≠ 0 := by
  simp only [ne_eq, Complex.ext_iff, line_re, line_im, Complex.zero_re, Complex.zero_im, not_and]
  exact fun h hw ↦ ha (by rw [hw] at h; linarith)

/-- Translating the slanted contour by one shifts its parameter by one. -/
theorem line_add_one (a w : ℝ) : line (a + 1) w = line a w + 1 := by
  rw [line, line]; push_cast; ring

@[fun_prop]
theorem continuous_line (a : ℝ) : Continuous (line a) := by
  unfold line; fun_prop

/-- Rotating the slanted contour by `e^{iπ/4}` gives a vertical line. -/
theorem exp_pi_div_four_mul_I_mul_line (a w : ℝ) :
    exp ((π / 4 : ℝ) * I) * line a w
      = (Real.sqrt 2 / 2 : ℝ) * ((a : ℂ) + ((a : ℂ) + 2 * w) * I) := by
  rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, line]
  push_cast
  linear_combination (Real.sqrt 2 : ℂ) * (w : ℂ) * (1 / 2) * Complex.I_sq

/-- The contour through the origin is the diagonal ray, `L(0)(w) = √2 w e^{iπ/4}`. -/
theorem line_zero (w : ℝ) : line 0 w = ((Real.sqrt 2 * w : ℝ) : ℂ) * exp ((π / 4 : ℝ) * I) := by
  refine mul_left_cancel₀ (exp_ne_zero (((π / 4 : ℝ) : ℂ) * I)) ?_
  rw [exp_pi_div_four_mul_I_mul_line, ← mul_assoc,
    mul_comm (exp (((π / 4 : ℝ) : ℂ) * I)) (((Real.sqrt 2 * w : ℝ) : ℂ)), mul_assoc,
    Complex.exp_pi_div_four_mul_I_mul_self]
  push_cast; ring

/-- The rotated contour is vertical, its abscissa independent of `w`. -/
theorem re_exp_pi_div_four_mul_I_mul_line (a w : ℝ) :
    (exp ((π / 4 : ℝ) * I) * line a w).re = a / Real.sqrt 2 := by
  rw [exp_pi_div_four_mul_I_mul_line, Complex.re_ofReal_mul,
    show ((a : ℂ) + ((a : ℂ) + 2 * w) * I).re = a by simp,
    eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)]
  linear_combination (a / 2) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The abscissa of a rotated real point. -/
theorem re_exp_pi_div_four_mul_I_mul_ofReal (r : ℝ) :
    (exp ((π / 4 : ℝ) * I) * (r : ℂ)).re = r / Real.sqrt 2 := by
  simpa [line] using re_exp_pi_div_four_mul_I_mul_line r 0

/-- The square of the modulus along the slanted contour. -/
theorem norm_line_sq (a w : ℝ) : ‖line a w‖ ^ 2 = (a ^ 2 + (a + 2 * w) ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, line_re, line_im]
  ring

/-- The slanted contour stays at distance at least `a/√2` from the origin. -/
theorem norm_line_ge (a w : ℝ) : a / Real.sqrt 2 ≤ ‖line a w‖ :=
  le_of_sq_le_sq (by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_line_sq]
    nlinarith [sq_nonneg (a + 2 * w)]) (norm_nonneg _)

/-- The slanted contour stays at distance at most `a + 2|w|` from the origin. -/
theorem norm_line_le {a : ℝ} (ha0 : 0 ≤ a) (w : ℝ) : ‖line a w‖ ≤ a + 2 * |w| := by
  nlinarith [norm_line_sq a w, norm_nonneg (line a w), sq_abs w, le_abs_self w, abs_nonneg w,
    mul_nonneg ha0 (abs_nonneg w)]

/-- The logarithm of the modulus grows at most linearly along the slanted contour. -/
theorem abs_log_norm_line_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    |Real.log ‖line a w‖| ≤ |Real.log (a / Real.sqrt 2)| + a + 2 * |w| := by
  have hup : Real.log ‖line a w‖ ≤ a + 2 * |w| :=
    (Real.log_le_sub_one_of_pos (norm_pos_iff.2 (line_ne_zero ha0.ne' w))).trans
      (by linarith [norm_line_le ha0.le w])
  have hlow : Real.log (a / Real.sqrt 2) ≤ Real.log ‖line a w‖ :=
    Real.log_le_log (by positivity) (norm_line_ge a w)
  exact abs_le.2 ⟨by linarith [abs_nonneg w, neg_abs_le (Real.log (a / Real.sqrt 2))],
    by linarith [abs_nonneg (Real.log (a / Real.sqrt 2))]⟩

/-- The distance from a real point to the slanted contour grows at most linearly: the point
`L(a)(w)` lies within `√2 |w|` of the base point `a` of the contour. -/
theorem norm_line_sub_ofReal_le (a w p : ℝ) :
    ‖line a w - (p : ℂ)‖ ≤ |a - p| + Real.sqrt 2 * |w| := by
  rw [show line a w - (p : ℂ) = ((a - p : ℝ) : ℂ) + (w : ℂ) * (1 + I) by
    rw [line]; push_cast; ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_one_add_I, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm]

/-- The square of the distance from a real point to the slanted contour, with the square
completed. -/
theorem norm_line_sub_ofReal_sq (a w p : ℝ) :
    ‖line a w - (p : ℂ)‖ ^ 2 = 2 * (w + (a - p) / 2) ^ 2 + (a - p) ^ 2 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, line_re, line_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The distance from a real point to the slanted contour, in terms of the centred parameter
`w + (a − p)/2`. -/
theorem norm_line_sub_ofReal_le' (a w p : ℝ) :
    ‖line a w - (p : ℂ)‖ ≤ Real.sqrt 2 * (|w + (a - p) / 2| + |a - p| / 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_line_sub_ofReal_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_abs (w + (a - p) / 2), sq_abs (a - p), abs_nonneg (w + (a - p) / 2),
    abs_nonneg (a - p)]

/-- The slanted contour stays at distance at least `|a − p|/√2` from a real point `p`. -/
theorem norm_line_sub_ofReal_ge (a w p : ℝ) :
    Real.sqrt 2 / 2 * |a - p| ≤ ‖line a w - (p : ℂ)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_line_sub_ofReal_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_abs (a - p), sq_nonneg (w + (a - p) / 2)]

/-- Exponential lower bound for the kernel denominator (`riemann_siegel.tex`,
`lem:rs_sin_lower_sharp`): along every line of slope one the denominator dominates
`sinh (π|w|)`. -/
theorem sinh_le_norm_sin_pi_mul_line (a w : ℝ) :
    Real.sinh (π * |w|) ≤ ‖sin (π * line a w)‖ := by
  simpa [Complex.mul_im, abs_mul, abs_of_pos Real.pi_pos] using
    Complex.sinh_abs_im_le_norm_sin ((π : ℂ) * line a w)

/-- The real sine at the abscissa is a lower bound for the kernel denominator. -/
theorem abs_sin_le_norm_sin_pi_mul_line (a w : ℝ) :
    |Real.sin (π * (a + w))| ≤ ‖sin (π * line a w)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, Complex.norm_sin_sq,
    show ((π : ℂ) * line a w).re = π * (a + w) by simp [Complex.mul_re]]
  linarith [sq_nonneg (Real.sinh ((π : ℂ) * line a w).im)]

/-- Uniform lower bound for the kernel denominator along a half-integer contour, equivalently
`|e^{iπx} − e^{−iπx}| ≥ √2` along `L(a)`. -/
theorem norm_sin_pi_mul_line_ge {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (w : ℝ) :
    Real.sqrt 2 / 2 ≤ ‖sin (π * line a w)‖ := by
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  rcases le_or_gt (1 / 4 : ℝ) |w| with hw | hw
  · -- far from the real axis: `π |w| ≥ 3/4` already exceeds `√2/2`
    refine le_trans ?_ ((Real.self_le_sinh_iff.2 (by positivity)).trans
      (sinh_le_norm_sin_pi_mul_line a w))
    nlinarith [Real.pi_gt_three]
  -- near the real axis: `a + w` lies within `¼` of the half-integer `a`
  refine le_trans ?_ (abs_sin_le_norm_sin_pi_mul_line a w)
  have hsin : Real.sin (π * (a + w)) = (-1 : ℝ) ^ n * Real.cos (π * w) := by
    rw [ha, show π * ((n : ℝ) + 1 / 2 + w) = π * w + π / 2 + n * π by ring,
      Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (π * w) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (π * w))
      (by linarith [Real.pi_pos] : π / 4 ≤ π)
      (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rwa [Real.cos_pi_div_four, Real.cos_abs] at h
  rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact hcos.trans (le_abs_self _)

/-- The kernel denominator is nonzero along a half-integer contour. -/
theorem sin_pi_mul_line_ne_zero {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (w : ℝ) :
    sin (π * line a w) ≠ 0 :=
  norm_pos_iff.1 <| lt_of_lt_of_le (by positivity) (norm_sin_pi_mul_line_ge ha w)

/-- Lower bound for the kernel denominator along a contour crossing the real axis inside
`[0, ½]`. -/
theorem norm_sin_pi_mul_line_ge_min {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (w : ℝ) :
    min (1 / 2) ‖line a w‖ ≤ ‖sin (π * line a w)‖ := by
  have hpi3 := Real.pi_gt_three
  -- the real sine at the abscissa is one lower bound, `sinh` of the ordinate the other
  have hsin := abs_sin_le_norm_sin_pi_mul_line a w
  have hsinh : π * |w| ≤ ‖sin (π * line a w)‖ :=
    (Real.self_le_sinh_iff.2 (by positivity)).trans (sinh_le_norm_sin_pi_mul_line a w)
  rcases le_or_gt (1 / 4 : ℝ) |w| with hw | hw
  · -- far from the real axis the `sinh` bound alone exceeds `½`
    exact (min_le_left _ _).trans (by nlinarith)
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  rcases le_or_gt |a + w| (1 / 2 : ℝ) with hu | hu
  · -- near the origin: Jordan's inequality against `Re`, and `sinh` against `Im`
    have hj : 2 * |a + w| ≤ ‖sin (π * line a w)‖ := by
      have h := Real.mul_abs_le_abs_sin (x := π * (a + w))
        (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith)
      rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
      exact h.trans hsin
    refine (min_le_right _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [line_re, line_im]
    nlinarith [abs_nonneg w, norm_nonneg (sin (π * line a w))]
  · -- just past the half-integer `½`, where the sine is still at least `½`
    refine (min_le_left _ _).trans (le_trans ?_ ((le_abs_self _).trans hsin))
    have hu' : 1 / 2 < a + w := by rcases abs_cases (a + w) with h | h <;> linarith [h.1]
    have ht : π * (a + w) - π / 2 < 1 := by
      nlinarith [Real.pi_lt_four, mul_lt_mul_of_pos_left
        (show a + w - 1 / 2 < 1 / 4 by linarith) Real.pi_pos]
    rw [← Real.cos_sub_pi_div_two]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := π * (a + w) - π / 2),
      mul_pos Real.pi_pos (show (0 : ℝ) < a + w - 1 / 2 by linarith)]

/-- A constant below the `n`-th power of `2.718` is below `e^x` as soon as `n ≤ x`. -/
theorem le_exp_of_le_pow {n : ℕ} {c x : ℝ} (hc : c ≤ 2.718 ^ n) (hx : (n : ℝ) ≤ x) :
    c ≤ Real.exp x :=
  hc.trans (((pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ Real.exp 1) n).trans_eq
      (Real.exp_one_pow n)).trans (Real.exp_le_exp.2 hx))

/-- The Gaussian factor at a threshold: a constant `c ≤ 2.718ⁿ` is swallowed by `e^{-x}` as
soon as `n ≤ x`. -/
theorem exp_neg_mul_le_one {n : ℕ} {c x : ℝ} (hc : c ≤ 2.718 ^ n) (hx : (n : ℝ) ≤ x) :
    Real.exp (-x) * c ≤ 1 := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [le_exp_of_le_pow hc hx]

/-- The kernel denominator is exponentially large away from the real axis
(`riemann_siegel.tex`, `lem:rs_sin_lower_sharp`). -/
theorem mul_exp_le_norm_sin_pi_mul_line (a : ℝ) {w : ℝ} (hw : 1 ≤ |w|) :
    99 / 200 * Real.exp (π * |w|) ≤ ‖sin (π * line a w)‖ := by
  refine le_trans ?_ (sinh_le_norm_sin_pi_mul_line a w)
  -- the constant `99/200` is `(1 - e^{-2π})/2`, so what has to be checked is `e^{2π|w|} ≥ 100`
  have h100 : (100 : ℝ) ≤ Real.exp (π * |w|) * Real.exp (π * |w|) := by
    rw [← Real.exp_add]
    exact le_exp_of_le_pow (n := 6) (by norm_num) (by push_cast; nlinarith [Real.pi_gt_three])
  rw [Real.sinh_eq, Real.exp_neg]
  nlinarith [Real.exp_pos (π * |w|), mul_inv_cancel₀ (Real.exp_ne_zero (π * |w|))]

end Zeta.RiemannSiegel

end MercuriSource4

/- Source module Zeta.RiemannSiegel.Gaussian. -/
section MercuriSource5

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Gaussians along the slanted Riemann–Siegel contour

A Gaussian `x ↦ e^{iπ(x - c)²}` integrated along the slanted contour `Zeta.RiemannSiegel.line`
evaluates to the single constant `e^{iπ/4}`, whatever the abscissa `a` of the contour and whatever
the centre `c` (`riemann_siegel_zero.tex`, `lem:rsz_gauss_integral`).

This exact evaluation makes the Gaussian expansion of the kernel in
`Zeta/RiemannSiegel/Kernel.lean` usable: on `L(a)` the modulus of each Gaussian is enormous, and the
cancellation recorded here recovers a bounded value.

The first-order formula (`riemann_siegel_first.tex`, `lem:rsf_gauss`) needs the same evaluation for
the rescaled Gaussian `v ↦ e^{2πi(v - c)²}`, whose value `(1 + i)/2 = e^{iπ/4}/√2` is again
independent of both the abscissa and the centre; there the centre is complex. Both are
instances of one evaluation at an arbitrary positive scale `k`.

## Main results

* `Zeta.RiemannSiegel.mul_pi_mul_I_mul_line_sub_sq`: the exponent `kiπ(x - c)²` restricted to `L(a)`
  is a quadratic in the contour parameter, with leading coefficient `-2kπ`;
* `Zeta.RiemannSiegel.integrable_exp_mul_pi_mul_I_mul_line_sub_sq`,
  `Zeta.RiemannSiegel.integral_exp_mul_pi_mul_I_mul_line_sub_sq`:
  `∫_{L(a)} e^{kiπ(x - c)²} dx = e^{iπ/4}/√k`, for `0 < k`;
* `Zeta.RiemannSiegel.integral_exp_pi_mul_I_mul_line_sub_sq`:
  `∫_{L(a)} e^{iπ(x - c)²} dx = e^{iπ/4}`;
* `Zeta.RiemannSiegel.integrable_exp_two_pi_mul_I_mul_line_sub_sq`,
  `Zeta.RiemannSiegel.integral_exp_two_pi_mul_I_mul_line_sub_sq`:
  `∫_{L(a)} e^{2πi(v - c)²} dv = (1 + i)/2`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The exponent of a rescaled Gaussian along the slanted contour is a quadratic in the contour
parameter, with leading coefficient `-2kπ`. -/
theorem mul_pi_mul_I_mul_line_sub_sq (k : ℂ) (a : ℝ) (c : ℂ) (w : ℝ) :
    k * π * I * (line a w - c) ^ 2
      = -2 * k * π * (w : ℂ) ^ 2 + 2 * k * π * I * ((a : ℂ) - c) * (1 + I) * (w : ℂ)
        + k * π * I * ((a : ℂ) - c) ^ 2 := by
  simp only [line, Complex.ofReal_add]
  -- the velocity of `L(a)` is `1 + I`, whose square is `2I`; the coefficient below is the
  -- cofactor of `I² + 1` in the difference of the two sides
  linear_combination (k * (π : ℂ) * (w : ℂ) ^ 2 * (I + 2)) * Complex.I_sq

/-- A rescaled Gaussian is absolutely integrable along the slanted contour. -/
theorem integrable_exp_mul_pi_mul_I_mul_line_sub_sq {k : ℝ} (hk : 0 < k) (a : ℝ) (c : ℂ) :
    Integrable fun w : ℝ ↦ exp ((k : ℂ) * π * I * (line a w - c) ^ 2) := by
  have hb : (-2 * (k : ℂ) * π).re < 0 := by simpa using mul_pos (mul_pos two_pos hk) Real.pi_pos
  exact (integrable_cexp_quadratic' hb _ _).congr
    (.of_forall fun w ↦ (congrArg exp (mul_pi_mul_I_mul_line_sub_sq k a c w)).symm)

/-- A rescaled Gaussian integrates along the slanted contour to `e^{iπ/4}/√k`, whatever the
abscissa `a` of the contour and whatever the centre `c`, which may be complex. -/
theorem integral_exp_mul_pi_mul_I_mul_line_sub_sq {k : ℝ} (hk : 0 < k) (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp ((k : ℂ) * π * I * (line a w - c) ^ 2)
      = exp ((π / 4 : ℝ) * I) / (Real.sqrt k : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (-2 * (k : ℂ) * π).re < 0 := by simpa using mul_pos (mul_pos two_pos hk) Real.pi_pos
  have hval : (k : ℂ) * π * I * ((a : ℂ) - c) ^ 2
      - (2 * k * π * I * ((a : ℂ) - c) * (1 + I)) ^ 2 / (4 * (-2 * (k : ℂ) * π)) = 0 := by
    rw [show (2 * (k : ℂ) * π * I * ((a : ℂ) - c) * (1 + I)) ^ 2
        = -8 * (k : ℂ) ^ 2 * π ^ 2 * I * ((a : ℂ) - c) ^ 2 by
      -- the cofactor of `I² + 1`
      linear_combination (4 * (k : ℂ) ^ 2 * (π : ℂ) ^ 2 * ((a : ℂ) - c) ^ 2 * (I ^ 2 + 2 * I)) *
        Complex.I_sq]
    field_simp
    ring
  have hhalf : ((π : ℂ) / -(-2 * (k : ℂ) * π)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) / (Real.sqrt k : ℂ) := by
    rw [show (π : ℂ) / -(-2 * (k : ℂ) * π) = ((1 / (2 * k) : ℝ) : ℂ) by push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, show Real.sqrt (1 / (2 * k)) = Real.sqrt 2 / 2 / Real.sqrt k by
        rw [show (1 : ℝ) / (2 * k) = (Real.sqrt 2 / 2 / Real.sqrt k) ^ 2 by
          rw [div_pow, div_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp, Real.sqrt_sq (by positivity)]]
    push_cast
    ring
  simp only [mul_pi_mul_I_mul_line_sub_sq]
  rw [integral_cexp_quadratic hb, hhalf, hval, exp_zero, mul_one, exp_pi_div_four_mul_I]
  push_cast
  ring

/-- A Gaussian integrates along the slanted contour to `e^{iπ/4}`, whatever the abscissa `a` of
the contour and whatever the centre `c`, which may be complex: only the reality of `a`, which fixes
the contour, is used. -/
theorem integral_exp_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp (π * I * (line a w - c) ^ 2) = exp ((π / 4 : ℝ) * I) := by
  simpa using integral_exp_mul_pi_mul_I_mul_line_sub_sq one_pos a c

/-- The rescaled Gaussian is absolutely integrable along the slanted contour. -/
theorem integrable_exp_two_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    Integrable fun w : ℝ ↦ exp (2 * π * I * (line a w - c) ^ 2) := by
  simpa using integrable_exp_mul_pi_mul_I_mul_line_sub_sq two_pos a c

/-- The rescaled Gaussian integrates along the slanted contour to `(1 + i)/2`, whatever the
abscissa `a` of the contour and whatever the centre `c`. -/
theorem integral_exp_two_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp (2 * π * I * (line a w - c) ^ 2) = (1 + I) / 2 := by
  rw [← exp_pi_div_four_mul_I_div_sqrt_two]
  simpa using integral_exp_mul_pi_mul_I_mul_line_sub_sq two_pos a c

end Zeta.RiemannSiegel

end MercuriSource5

/- Source module Zeta.RiemannSiegel.Kernel. -/
section MercuriSource6

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel kernel

The **Riemann–Siegel kernel** is
`G(x) = e^{iπx²} / (e^{iπx} − e^{−iπx}) = e^{iπx²} / (2i sin πx)`,
the integrand of the contour integral underlying the Riemann–Siegel formula (`riemann_siegel.tex`,
`sec:rs_kernel`). It is holomorphic off `ℤ` and has a simple pole at *every* integer with the
*same* residue `1/(2πi)`; that uniformity is what makes a contour shift across `1, …, ν` produce
the unweighted partial sum `∑_{n ≤ ν} n^{-s}`.

The quasi-periodicity `G(x + 1) − G(x) = e^{iπx(x+1)}` says the increment across one period is a
pure Gaussian.

## Main results

* `Zeta.RiemannSiegel.kernel`: the kernel `G`;
* `Zeta.RiemannSiegel.differentiableAt_kernel`: `G` is holomorphic off `ℤ`;
* `Zeta.RiemannSiegel.tendsto_sub_mul_kernel`: `G` has a simple pole of residue `1/(2πi)` at every
  integer;
* `Zeta.RiemannSiegel.kernel_neg`: `G` is odd;
* `Zeta.RiemannSiegel.kernel_eq_tsum_of_im_neg`, `Zeta.RiemannSiegel.kernel_eq_neg_tsum_of_im_pos`:
  the Gaussian expansions of `G` on the two open half-planes;
* `Zeta.RiemannSiegel.kernel_add_one`, `Zeta.RiemannSiegel.kernel_add_one_sub_kernel`: the
  quasi-periodicity of `G`.
-/

open Complex Filter Topology

open scoped Real

namespace Zeta.RiemannSiegel

/-- The **Riemann–Siegel kernel** `G(x) = e^{iπx²} / (e^{iπx} − e^{−iπx})`. -/
noncomputable def kernel (x : ℂ) : ℂ :=
  exp (π * I * x ^ 2) / (exp (π * I * x) - exp (-(π * I * x)))

/-- The Riemann–Siegel kernel in terms of the sine. -/
theorem kernel_eq_div_two_mul_I_mul_sin (x : ℂ) :
    kernel x = exp (π * I * x ^ 2) / (2 * I * sin (π * x)) := by
  rw [kernel, show ((π : ℂ) * I * x) = (π * x) * I by ring, exp_mul_I_sub_exp_neg_mul_I]

/-- The Riemann–Siegel kernel is holomorphic off `ℤ`. -/
theorem differentiableAt_kernel {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : DifferentiableAt ℂ kernel x := by
  rw [funext kernel_eq_div_two_mul_I_mul_sin]
  exact DifferentiableAt.div (by fun_prop) (by fun_prop)
    (by simpa [I_ne_zero] using sin_pi_mul_ne_zero hx)

/-- Quasi-periodicity of the Riemann–Siegel kernel. -/
theorem kernel_add_one (x : ℂ) : kernel (x + 1) = exp (2 * π * I * x) * kernel x := by
  rw [kernel_eq_div_two_mul_I_mul_sin, kernel_eq_div_two_mul_I_mul_sin,
    show ((π : ℂ) * (x + 1)) = π * x + π by ring, sin_add_pi,
    show ((π : ℂ) * I * (x + 1) ^ 2) = 2 * π * I * x + π * I * x ^ 2 + π * I by ring,
    exp_add, exp_add, exp_pi_mul_I]
  ring

/-- The increment of the Riemann–Siegel kernel across one period is a Gaussian. -/
theorem kernel_add_one_sub_kernel {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    kernel (x + 1) - kernel x = exp (π * I * x * (x + 1)) := by
  have hs : (2 : ℂ) * I * sin ((π : ℂ) * x) ≠ 0 := by
    simpa [I_ne_zero] using sin_pi_mul_ne_zero hx
  rw [kernel_add_one, kernel_eq_div_two_mul_I_mul_sin, ← sub_one_mul, ← mul_div_assoc,
    div_eq_iff hs, ← exp_mul_I_sub_exp_neg_mul_I, sub_mul, mul_sub, ← exp_add, ← exp_add,
    ← exp_add, show (2 * (π : ℂ) * I * x + π * I * x ^ 2) = π * I * x * (x + 1) + π * x * I by
      ring, show ((π : ℂ) * I * x * (x + 1) + -((π : ℂ) * x * I)) = π * I * x ^ 2 by ring, one_mul]

/-- The Riemann–Siegel kernel is odd. -/
theorem kernel_neg (x : ℂ) : kernel (-x) = -kernel x := by
  rw [kernel, kernel, neg_sq, show (π : ℂ) * I * -x = -((π : ℂ) * I * x) by ring, neg_neg,
    ← neg_sub, div_neg]

/-- Gaussian expansion of the Riemann–Siegel kernel in the lower half-plane, with every
coefficient the same constant `e^{-iπ/4}`. -/
theorem kernel_eq_tsum_of_im_neg {x : ℂ} (hx : x.im < 0) :
    kernel x
      = exp (-((π / 4 : ℝ) * I)) * ∑' k : ℕ, exp (π * I * (x - (2 * k + 1) / 2) ^ 2) := by
  have hq : ‖exp (-(2 * (π : ℂ) * I * x))‖ < 1 := by
    rw [Complex.norm_exp, show (-(2 * (π : ℂ) * I * x)).re = 2 * π * x.im by
      simp [Complex.mul_re, Complex.mul_im]]
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
  -- `(2k+1)² = 4k(k+1) + 1 ≡ 1 (mod 8)`, so `e^{-iπ/4}` cancels every coefficient
  have hterm (k : ℕ) : exp (-((π / 4 : ℝ) * I)) * exp ((π : ℂ) * I * (x - (2 * k + 1) / 2) ^ 2)
      = exp ((π : ℂ) * I * x ^ 2) * exp (-((π : ℂ) * I * x))
        * exp (-(2 * (π : ℂ) * I * x)) ^ k := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    have hm' : (k : ℂ) * ((k : ℂ) + 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    rw [← Complex.exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,
      show (-((π / 4 : ℝ) * I) + (π : ℂ) * I * (x - (2 * k + 1) / 2) ^ 2)
        = ((π : ℂ) * I * x ^ 2 + -((π : ℂ) * I * x) + k * -(2 * (π : ℂ) * I * x))
          + (m : ℂ) * (2 * π * I) from by push_cast; linear_combination ((π : ℂ) * I) * hm',
      exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [kernel, show exp ((π : ℂ) * I * x) - exp (-((π : ℂ) * I * x))
      = exp ((π : ℂ) * I * x) * (1 - exp (-(2 * (π : ℂ) * I * x))) from by
        rw [mul_sub, mul_one, ← exp_add]; ring_nf,
    ← tsum_mul_left, tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq,
    Complex.exp_neg ((π : ℂ) * I * x), div_eq_mul_inv, mul_inv]
  ring

/-- Gaussian expansion of the Riemann–Siegel kernel in the upper half-plane. -/
theorem kernel_eq_neg_tsum_of_im_pos {x : ℂ} (hx : 0 < x.im) :
    kernel x
      = -(exp (-((π / 4 : ℝ) * I)) * ∑' k : ℕ, exp (π * I * (x + (2 * k + 1) / 2) ^ 2)) := by
  have h := kernel_eq_tsum_of_im_neg (x := -x) (by simpa using hx)
  rw [kernel_neg, tsum_congr fun k : ℕ ↦ congrArg Complex.exp (by ring :
    (π : ℂ) * I * (-x - (2 * (k : ℂ) + 1) / 2) ^ 2 = π * I * (x + (2 * k + 1) / 2) ^ 2)] at h
  linear_combination -h

/-- Every integer is a simple pole of the Riemann–Siegel kernel, with residue `1/(2πi)`. -/
theorem tendsto_sub_mul_kernel (n : ℤ) :
    Tendsto (fun x ↦ (x - n) * kernel x) (𝓝[≠] (n : ℂ)) (𝓝 (1 / (2 * π * I))) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsin : sin ((π : ℂ) * n) = 0 := sin_eq_zero_iff.2 ⟨n, by ring⟩
  -- the Gaussian factor at the pole is `cos (π n)`, since `n² ≡ n (mod 2)`
  have hgauss : exp ((π : ℂ) * I * (n : ℂ) ^ 2) = cos ((π : ℂ) * n) := by
    obtain ⟨m, hm⟩ : Even (n ^ 2 - n) :=
      (by ring : n * (n - 1) = n ^ 2 - n) ▸ Int.even_mul_pred_self n
    have hm' : ((n : ℂ)) ^ 2 - (n : ℂ) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    rw [show ((π : ℂ) * I * (n : ℂ) ^ 2) = ((π : ℂ) * n) * I + (m : ℂ) * (2 * π * I) from by
      linear_combination ((π : ℂ) * I) * hm', exp_add, exp_int_mul_two_pi_mul_I m, exp_mul_I, hsin]
    ring
  have hcos : cos ((π : ℂ) * n) ≠ 0 := hgauss ▸ exp_ne_zero ((π : ℂ) * I * (n : ℂ) ^ 2)
  -- the reciprocal slope of `z ↦ sin (π z)` at `n`, whose derivative `π cos (π n)` is nonzero
  have hinv : Tendsto (fun x : ℂ ↦ (x - n) / sin (π * x)) (𝓝[≠] (n : ℂ))
      (𝓝 (cos ((π : ℂ) * n) * π)⁻¹) := by
    have hderiv : HasDerivAt (fun z : ℂ ↦ sin (π * z)) (cos ((π : ℂ) * n) * π) (n : ℂ) := by
      simpa using (HasDerivAt.const_mul (π : ℂ) (hasDerivAt_id (n : ℂ))).csin
    refine ((hasDerivAt_iff_tendsto_slope.1 hderiv).inv₀ (mul_ne_zero hcos hpi)).congr fun x ↦ ?_
    simp only [slope_def_field, hsin, sub_zero, inv_div]
  rw [show (1 : ℂ) / (2 * π * I)
      = exp ((π : ℂ) * I * (n : ℂ) ^ 2) / (2 * I) * (cos ((π : ℂ) * n) * π)⁻¹ from by
    rw [hgauss]; field_simp]
  exact ((((by fun_prop : Continuous fun x : ℂ ↦ exp ((π : ℂ) * I * x ^ 2) / (2 * I)).tendsto
    (n : ℂ)).mono_left nhdsWithin_le_nhds).mul hinv).congr fun x ↦ by
      rw [kernel_eq_div_two_mul_I_mul_sin]; ring

end Zeta.RiemannSiegel

end MercuriSource6

/- Source module Zeta.Analysis.Complex.Arg. -/
section MercuriSource7

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The argument on the right half-plane

Mathlib computes `Complex.arg` through `Real.arcsin` and knows `Real.tan (arg z) = z.im / z.re`,
but records no formula for `arg` in terms of `Real.arctan`. On the open right half-plane the
argument lies in `(-π/2, π/2)`, where `Real.arctan` inverts `Real.tan`, so the two are related by
the expected formula.

Rotating a point by `e^{iθ}` adds `θ` to its argument, but only up to the branch: mathlib records
this modulo `2π` as an identity of `Real.Angle` (`Complex.arg_mul_coe_angle`). An explicit branch
computation needs the identity of real numbers, under the hypothesis that the sum lies in the
principal range.

## Main results

* `Complex.arg_eq_arctan`: `arg z = arctan (z.im / z.re)` whenever `0 < z.re`;
* `Complex.arg_exp_ofReal_mul_I_mul`: `arg (e^{iθ} x) = arg x + θ` whenever `arg x + θ ∈ (-π, π]`.
-/

open scoped Real

namespace Complex

/-- On the open right half-plane the argument is the arctangent of the slope. -/
theorem arg_eq_arctan {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [← tan_arg z, Real.arctan_tan h₁ h₂]

/-- Rotation adds to the argument, as an identity of real numbers, whenever the rotated argument
stays in the principal range `(-π, π]`. -/
theorem arg_exp_ofReal_mul_I_mul {θ : ℝ} {x : ℂ} (hx : x ≠ 0)
    (hθ : arg x + θ ∈ Set.Ioc (-π) π) : arg (exp ((θ : ℂ) * I) * x) = arg x + θ := by
  have hrot : exp ((θ : ℂ) * I) * x
      = (‖x‖ : ℂ) * (cos ((arg x + θ : ℝ) : ℂ) + sin ((arg x + θ : ℝ) : ℂ) * I) := by
    rw [← exp_mul_I]
    push_cast
    rw [show ((arg x : ℂ) + (θ : ℂ)) * I = (arg x : ℂ) * I + (θ : ℂ) * I by ring, exp_add,
      ← mul_assoc, norm_mul_exp_arg_mul_I, mul_comm]
  rw [hrot, arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hx) hθ]

end Complex

end MercuriSource7

/- Source module Zeta.Analysis.Complex.Cpow. -/
section MercuriSource8

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Powers on the critical line and in polar form

Facts about Mathlib's principal `Complex.cpow` that it does not record: its value at a number in
polar form `r e^{iθ}`, a positive real factor splitting out, and the real part of a unit-phase
Dirichlet term `e^{iθ} x^{-(½+it)}` on the critical line.

## Main results

* `Complex.ofReal_mul_exp_mul_I_cpow`: `(r e^{iθ})^u = r^u e^{iθu}` for `r > 0` and
  `θ ∈ (-π, π]`;
* `Complex.re_exp_mul_I_mul_cpow_neg`:
  `Re (e^{iθ} x^{-(½+it)}) = cos (θ − t log x)/√x` for `x > 0`;
* `Complex.ofReal_mul_cpow`: `(r z)^u = r^u z^u` for `r > 0` real.
-/

open scoped Real

namespace Complex

/-- **The principal power of a complex number in polar form.** -/
theorem ofReal_mul_exp_mul_I_cpow {r θ : ℝ} (hr : 0 < r) (hθ₁ : -π < θ) (hθ₂ : θ ≤ π) (u : ℂ) :
    ((r : ℂ) * exp ((θ : ℝ) * I)) ^ u = (r : ℂ) ^ u * exp ((θ : ℝ) * I * u) := by
  have hx : (r : ℂ) * exp ((θ : ℝ) * I) = exp ((Real.log r : ℂ) + (θ : ℝ) * I) := by
    rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have him : ((Real.log r : ℂ) + ((θ : ℝ) : ℂ) * I).im = θ := by simp
  have h₁ : -π < ((Real.log r : ℂ) + ((θ : ℝ) : ℂ) * I).im := by rw [him]; exact hθ₁
  have h₂ : ((Real.log r : ℂ) + ((θ : ℝ) : ℂ) * I).im ≤ π := by rw [him]; exact hθ₂
  rw [hx, cpow_def_of_ne_zero (exp_ne_zero _), log_exp h₁ h₂,
    cpow_def_of_ne_zero (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0),
    ← Complex.ofReal_log hr.le, ← exp_add]
  congr 1
  ring

/-- **A positive real factor splits out of a principal power.** -/
theorem ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    ((r : ℂ) * z) ^ u = (r : ℂ) ^ u * z ^ u := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hz,
    ← exp_add, log_ofReal_mul hr hz, ofReal_log hr.le]
  ring_nf

/-- The real part of a unit-phase Dirichlet term on the critical line. -/
theorem re_exp_mul_I_mul_cpow_neg {x : ℝ} (hx : 0 < x) (t θ : ℝ) :
    (exp (I * θ) * (x : ℂ) ^ (-(1 / 2 + t * I))).re
      = Real.cos (θ - t * Real.log x) / Real.sqrt x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsqrt : Real.exp (-Real.log x / 2) = (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ← Real.exp_neg]
    congr 1
    ring
  have hz : exp (I * θ) * (x : ℂ) ^ (-(1 / 2 + t * I))
      = exp (((-Real.log x / 2 : ℝ) : ℂ) + ((θ - t * Real.log x : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero hx0, ← ofReal_log hx.le, ← exp_add]
    congr 1
    push_cast
    ring
  rw [hz, exp_re, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, hsqrt]
  ring

end Complex

end MercuriSource8

/- Source module Zeta.RiemannSiegel.Power. -/
section MercuriSource9

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The branch of `x ^ s` along the slanted Riemann–Siegel contour

The Riemann–Siegel integrand carries a factor `x ^ (-s)` which must be interpreted through the
branch of the logarithm that is real on `(0, ∞)` and continuous on the plane cut along the *upward*
imaginary ray `i[0, ∞)` (`riemann_siegel.tex`, `def:rs_power`). Mathlib's principal branch cuts
along the negative real axis, which the slanted contour `Zeta.RiemannSiegel.line` crosses.

Rotating by `e^{iπ/4}` carries the contour into the open right half-plane
(`Zeta.RiemannSiegel.re_exp_pi_div_four_mul_I_mul_line`), where the principal branch is
continuous, so the required branch is defined by rotating, taking mathlib's `cpow`, and rotating
back:
`x ^ s = e^{-iπs/4} (e^{iπ/4} x) ^ s`.

Holomorphy is stated under membership of `Complex.slitPlane`, the hypothesis of the underlying
`Complex.cpow`. The inequality `0 < Re (e^{iπ/4} x)` holds on `L(a)` for `a > 0` but becomes an
equality on the contour `L(0)` through the origin, along which the branch is holomorphic away
from `0`.

## Main results

* `Zeta.RiemannSiegel.slantArg`, `Zeta.RiemannSiegel.slantLog`,
  `Zeta.RiemannSiegel.slantCpow`: the branch of the argument, of the logarithm and of
  `x ↦ x ^ s` adapted to the contour;
* `Zeta.RiemannSiegel.slantCpow_eq_exp_mul_slantLog`: `x ^ s = e^{s Log x}`, for every `x ≠ 0`;
* `Zeta.RiemannSiegel.slantLog_eq_log`: on the right half-plane the branch agrees with mathlib's;
* `Zeta.RiemannSiegel.slantCpow_of_exp_pi_div_four_mul_I_mul_eq`: the branch in polar form,
  `x ^ u = ρ^u e^{i(φ - π/4)u}` when the rotation carries `x` to `ρ e^{iφ}`;
* `Zeta.RiemannSiegel.slantCpow_ofReal`: on `(0, ∞)` the branch agrees with mathlib's;
* `Zeta.RiemannSiegel.slantCpow_ofReal_mul_exp_pi_div_four_mul_I`,
  `Zeta.RiemannSiegel.slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I`: the branch on the two
  halves `ρ e^{iπ/4}` and `ρ e^{-3iπ/4}` of the contour through the origin;
* `Zeta.RiemannSiegel.differentiableAt_slantCpow`: the branch is holomorphic off the rotated branch
  cut;
* `Zeta.RiemannSiegel.norm_slantCpow`: `‖x ^ s‖ = ‖x‖ ^ Re s / exp (slantArg x * Im s)`;
* `Zeta.RiemannSiegel.slantArg_line`, `Zeta.RiemannSiegel.abs_slantArg_line_lt`: along the contour
  the argument is `arctan ((a + 2w)/a) - π/4`, and in particular bounded by `3π/4`;
* `Zeta.RiemannSiegel.slantArg_line_mul_im_le`: the resulting bound on the exponent of the modulus
  of the power.
-/

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

/-- The argument rotated through `π/4`, `slantArg x = arg (e^{iπ/4} x) - π/4`. On the rotated
right half-plane `Re (e^{iπ/4} x) > 0` (which contains the whole contour
`Zeta.RiemannSiegel.line a` for `a > 0`) it is the branch of the argument that is continuous on
the plane cut along the upward imaginary ray `i[0, ∞)`. -/
noncomputable def slantArg (x : ℂ) : ℝ := (exp ((π / 4 : ℝ) * I) * x).arg - π / 4

/-- The branch of the logarithm cut along the upward imaginary ray,
`Log x = log ‖x‖ + i arg_Ω x` with `arg_Ω = Zeta.RiemannSiegel.slantArg`. It is the branch that is
real on `(0, ∞)` and continuous on `ℂ \ i[0, ∞)`. -/
noncomputable def slantLog (x : ℂ) : ℂ := (Real.log ‖x‖ : ℂ) + (slantArg x : ℂ) * I

/-- The branch of `x ↦ x ^ s` cut along the upward imaginary ray, `x ^ s = e^{-iπs/4}
(e^{iπ/4} x) ^ s` with Mathlib's principal `Complex.cpow` on the right. It agrees with the principal
branch on `(0, ∞)`, and on the rotated right half-plane it is the branch determined by
`Zeta.RiemannSiegel.slantArg`. -/
noncomputable def slantCpow (x s : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I * s)) * (exp ((π / 4 : ℝ) * I) * x) ^ s

/-- The slanted power is the exponential of the slanted logarithm, `x ^ s = e^{s Log x}`, for
every `x ≠ 0`: the branch cut of the rotated variable is invisible to both sides. -/
theorem slantCpow_eq_exp_mul_slantLog {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    slantCpow x s = exp (s * slantLog x) := by
  rw [slantCpow, Complex.cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hx), ← exp_add,
    Complex.log, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, slantLog, slantArg]
  congr 1
  push_cast
  ring

/-- On the right half-plane the slanted logarithm is mathlib's principal one. -/
theorem slantLog_eq_log {x : ℂ} (hx : 0 < x.re) : slantLog x = Complex.log x := by
  have hpi := Real.pi_pos
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  rw [slantLog, slantArg, Complex.arg_exp_ofReal_mul_I_mul (fun h ↦ by simp [h] at hx)
    ⟨by linarith, by linarith⟩, add_sub_cancel_right, Complex.log]

/-- The slanted power in polar form: if the rotation carries `x` to `ρ e^{iφ}` with `ρ > 0` and
`φ ∈ (-π, π]`, then `x ^ u = ρ^u e^{i(φ - π/4)u}`. -/
theorem slantCpow_of_exp_pi_div_four_mul_I_mul_eq {x : ℂ} {ρ φ : ℝ} (hρ : 0 < ρ) (hφ₁ : -π < φ)
    (hφ₂ : φ ≤ π) (hx : exp ((π / 4 : ℝ) * I) * x = (ρ : ℂ) * exp ((φ : ℝ) * I)) (u : ℂ) :
    slantCpow x u = (ρ : ℂ) ^ u * exp ((φ - π / 4 : ℝ) * I * u) := by
  rw [slantCpow, hx, Complex.ofReal_mul_exp_mul_I_cpow hρ hφ₁ hφ₂ u, ← mul_assoc,
    mul_comm (exp (-(((π / 4 : ℝ) : ℂ) * I * u))) ((ρ : ℂ) ^ u), mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- On the positive reals the slanted branch agrees with Mathlib's principal one. -/
theorem slantCpow_ofReal {r : ℝ} (hr : 0 < r) (s : ℂ) : slantCpow (r : ℂ) s = (r : ℂ) ^ s := by
  have hpi := Real.pi_pos
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hr (φ := π / 4) (by linarith) (by linarith)
    (mul_comm _ _) s, sub_self, Complex.ofReal_zero, zero_mul, zero_mul, exp_zero, mul_one]

/-- The slanted branch on the outgoing Hankel ray `ρ e^{iπ/4}`, where `arg_Ω` is `π/4`. -/
theorem slantCpow_ofReal_mul_exp_pi_div_four_mul_I {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    slantCpow ((ρ : ℂ) * exp ((π / 4 : ℝ) * I)) u = (ρ : ℂ) ^ u * exp ((π / 4 : ℝ) * I * u) := by
  have hpi := Real.pi_pos
  have hrot : exp ((π / 4 : ℝ) * I) * ((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = (ρ : ℂ) * exp ((π / 2 : ℝ) * I) := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
    linear_combination (ρ : ℂ) * Complex.exp_pi_div_four_mul_I_mul_self
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hρ (by linarith) (by linarith) hrot u,
    show π / 2 - π / 4 = π / 4 by ring]

/-- The slanted branch on the incoming Hankel ray `ρ e^{-3iπ/4}`, where `arg_Ω` is `-3π/4`. -/
theorem slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    slantCpow (-((ρ : ℂ) * exp ((π / 4 : ℝ) * I))) u
      = (ρ : ℂ) ^ u * exp ((-(3 * π / 4) : ℝ) * I * u) := by
  have hpi := Real.pi_pos
  have hrot : exp ((π / 4 : ℝ) * I) * -((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = (ρ : ℂ) * exp ((-(π / 2) : ℝ) * I) := by
    rw [show ((-(π / 2) : ℝ) : ℂ) * I = -((π : ℂ) / 2 * I) by push_cast; ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
    linear_combination (-(ρ : ℂ)) * Complex.exp_pi_div_four_mul_I_mul_self
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hρ (by linarith) (by linarith) hrot u,
    show -(π / 2) - π / 4 = -(3 * π / 4) by ring]

/-- The slanted branch is holomorphic off the rotated branch cut. -/
theorem differentiableAt_slantCpow (s : ℂ) {x : ℂ} (hx : exp ((π / 4 : ℝ) * I) * x ∈ slitPlane) :
    DifferentiableAt ℂ (fun y ↦ slantCpow y s) x :=
  (((by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ exp ((π / 4 : ℝ) * I) * y) x).cpow
    (by fun_prop) hx).const_mul _)

/-- The modulus of the slanted power: `‖x ^ s‖ = ‖x‖ ^ Re s / exp (slantArg x * Im s)`. -/
theorem norm_slantCpow {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    ‖slantCpow x s‖ = ‖x‖ ^ s.re / Real.exp (slantArg x * s.im) := by
  have hre : (-(((π / 4 : ℝ) : ℂ) * I * s)).re = π / 4 * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  -- rotation is an isometry, so the rotated variable has the same modulus
  rw [slantCpow, norm_mul, Complex.norm_cpow_of_ne_zero (mul_ne_zero (exp_ne_zero _) hx),
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, hre, slantArg, sub_mul,
    Real.exp_sub]
  field_simp

/-- The argument along the slanted contour. -/
theorem slantArg_line {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) = Real.arctan ((a + 2 * w) / a) - π / 4 := by
  have hre : (exp ((π / 4 : ℝ) * I) * line a w).re = Real.sqrt 2 / 2 * a := by
    rw [exp_pi_div_four_mul_I_mul_line]; simp
  have him : (exp ((π / 4 : ℝ) * I) * line a w).im = Real.sqrt 2 / 2 * (a + 2 * w) := by
    rw [exp_pi_div_four_mul_I_mul_line]; simp
  rw [slantArg, Complex.arg_eq_arctan (by rw [hre]; positivity), hre, him,
    mul_div_mul_left _ _ (by positivity : Real.sqrt 2 / 2 ≠ 0)]

/-- The slanted contour stays clear of the branch cut: its argument lies in `(-3π/4, 3π/4)`. -/
theorem abs_slantArg_line_lt {a : ℝ} (ha : 0 < a) (w : ℝ) : |slantArg (line a w)| < 3 * π / 4 := by
  rw [slantArg_line ha, abs_lt]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((a + 2 * w) / a)],
    by linarith [Real.arctan_lt_pi_div_two ((a + 2 * w) / a), Real.pi_pos]⟩

/-- The exponential factor contributed by the argument of the power is bounded along the
contour. -/
theorem slantArg_line_mul_im_le (s : ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) * s.im ≤ 3 * π * |s.im| / 4 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  nlinarith [(abs_slantArg_line_lt ha w).le, abs_nonneg s.im, abs_nonneg (slantArg (line a w))]

/-- The slanted logarithm is continuous along the contour. -/
theorem continuous_slantLog_line {a : ℝ} (ha0 : 0 < a) :
    Continuous fun w : ℝ ↦ slantLog (line a w) := by
  have hlog : Continuous fun w : ℝ ↦ Real.log ‖line a w‖ :=
    continuous_iff_continuousAt.2 fun w ↦
      (continuous_line a).norm.continuousAt.log (norm_ne_zero_iff.2 (line_ne_zero ha0.ne' w))
  simp only [slantLog, slantArg_line ha0]
  fun_prop

/-- The slanted logarithm grows at most linearly along the contour. -/
theorem norm_slantLog_line_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖slantLog (line a w)‖ ≤ |Real.log (a / Real.sqrt 2)| + a + 3 * π / 4 + 2 * |w| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_log_norm_line_le ha0 w, (abs_slantArg_line_lt ha0 w).le]

end Zeta.RiemannSiegel

end MercuriSource9

/- Source module Zeta.RiemannSiegel.Integral. -/
section MercuriSource10

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel contour integral

The Riemann–Siegel formula rests on the contour integral `I(s, a) = ∫_{L(a)} x^{-s} G(x) dx` of the
kernel `Zeta.RiemannSiegel.kernel` against the branch `Zeta.RiemannSiegel.slantCpow` of
`x ↦ x^{-s}`, taken along the slanted line `Zeta.RiemannSiegel.line` (`riemann_siegel.tex`,
`def:rs_integral`).

The integral converges absolutely for every `s`: the Gaussian factor `e^{iπx²}` of the kernel
contributes `e^{-2πw(a+w)}`, whose square-exponential decay beats both the polynomial factor
`‖x‖^{-Re s}` and the exponential factor `e^{slantArg x · Im s}` coming from the power (the latter
is bounded outright, since the argument along the contour stays below `3π/4` in modulus). The sharp
estimate on the critical line is in `Zeta/RiemannSiegel/Bound.lean`.

## Main results

* `Zeta.RiemannSiegel.integrand`: the integrand `x ↦ x^{-s} G(x)`;
* `Zeta.RiemannSiegel.contourIntegrand`, `Zeta.RiemannSiegel.norm_contourIntegrand`,
  `Zeta.RiemannSiegel.norm_contourIntegrand_eq_exp`: its restriction
  `w ↦ L(a)(w)^{-s} G(L(a)(w))` to the contour, and two forms of the modulus of that;
* `Zeta.RiemannSiegel.continuous_contourIntegrand`: continuity along a contour missing the
  integers;
* `Zeta.RiemannSiegel.norm_contourIntegrand_le_exp`: a Gaussian majorant, uniform for `s` in a box;
* `Zeta.RiemannSiegel.integrable_contourIntegrand`,
  `Zeta.RiemannSiegel.integrable_contourIntegrand_of_le_half`: absolute convergence;
* `Zeta.RiemannSiegel.norm_kernel_line_le`: a Gaussian bound `‖G(L(a)(w))‖ = O(e^{-πw²})` for the
  kernel alone;
* `Zeta.RiemannSiegel.slantIntegral`: the integral of an arbitrary integrand along `L(a)`;
* `Zeta.RiemannSiegel.contourIntegral`: the contour integral `I(s, a)`.
-/

open Complex MeasureTheory

open scoped Real

namespace Complex

/-- The modulus of a purely imaginary doubling: `‖2i z‖ = 2‖z‖`. -/
theorem norm_two_mul_I_mul (z : ℂ) : ‖2 * I * z‖ = 2 * ‖z‖ := by simp

/-- Pulling the norm inside a `(1 + i)`-scaled integral: `‖(1 + i) ∫ F‖ ≤ √2 ∫ ‖F‖`. -/
theorem norm_one_add_I_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → ℂ) : ‖(1 + I) * ∫ w, F w ∂μ‖ ≤ Real.sqrt 2 * ∫ w, ‖F w‖ ∂μ := by
  rw [norm_mul, norm_one_add_I]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg 2)

end Complex

namespace Zeta.RiemannSiegel

/-- The Riemann–Siegel integrand `x ↦ x^{-s} G(x)`, in which the power is taken in the branch
`Zeta.RiemannSiegel.slantCpow` adapted to the contour. -/
noncomputable def integrand (s x : ℂ) : ℂ :=
  slantCpow x (-s) * kernel x

/-- The integrand of the Riemann–Siegel contour integral, `w ↦ L(a)(w)^{-s} G(L(a)(w))`. -/
noncomputable def contourIntegrand (s : ℂ) (a w : ℝ) : ℂ :=
  integrand s (line a w)

/-- The modulus of the integrand, with the kernel's denominator `2i sin (πx)` split off. -/
theorem norm_contourIntegrand (s : ℂ) (a w : ℝ) :
    ‖contourIntegrand s a w‖
      = ‖slantCpow (line a w) (-s) * exp (π * I * line a w ^ 2)‖ /
        (2 * ‖sin (π * line a w)‖) := by
  rw [contourIntegrand, integrand, kernel_eq_div_two_mul_I_mul_sin, ← mul_div_assoc, norm_div,
    norm_two_mul_I_mul]

/-- The modulus of the integrand as an exponential, the logarithm of the modulus and the
argument of the power having been separated from the Gaussian and from the kernel's denominator. -/
theorem norm_contourIntegrand_eq_exp (s : ℂ) {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖contourIntegrand s a w‖
      = Real.exp (Real.log ‖line a w‖ * (-s).re + slantArg (line a w) * s.im) *
        (Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖)) := by
  have hx0 : line a w ≠ 0 := line_ne_zero ha0.ne' w
  rw [norm_contourIntegrand, norm_mul, norm_slantCpow hx0, Complex.norm_exp_pi_mul_I_mul_sq,
    line_re, line_im, Real.rpow_def_of_pos (norm_pos_iff.2 hx0), Complex.neg_im, mul_neg,
    Real.exp_neg (slantArg (line a w) * s.im), div_inv_eq_mul,
    ← Real.exp_add (Real.log ‖line a w‖ * (-s).re) (slantArg (line a w) * s.im)]
  ring

/-- The integrand is continuous along a contour that misses the integers. -/
theorem continuous_contourIntegrand (s : ℂ) {a : ℝ} (ha0 : 0 < a)
    (hsin : ∀ w : ℝ, sin (π * line a w) ≠ 0) : Continuous (contourIntegrand s a) := by
  have hline := continuous_line a
  have hrot : Continuous fun w : ℝ ↦ exp ((π / 4 : ℝ) * I) * line a w := continuous_const.mul hline
  have hpow : Continuous fun w : ℝ ↦ (exp ((π / 4 : ℝ) * I) * line a w) ^ (-s) :=
    hrot.cpow continuous_const fun w ↦ mem_slitPlane_iff.2 <| Or.inl <| by
      rw [re_exp_pi_div_four_mul_I_mul_line]
      exact div_pos ha0 (Real.sqrt_pos.2 two_pos)
  have hker : Continuous fun w : ℝ ↦ kernel (line a w) := by
    simp only [kernel_eq_div_two_mul_I_mul_sin]
    exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by simpa [I_ne_zero] using hsin w
  unfold contourIntegrand integrand slantCpow
  exact (continuous_const.mul hpow).mul hker

/-- A Gaussian majorant for the Riemann–Siegel integrand, along any contour whose kernel
denominator is bounded below by `c`. The bound is stated through upper bounds `σ, τ` for
`|Re s|, |Im s|`, so that it is uniform for `s` in a box. -/
theorem norm_contourIntegrand_le_exp {s : ℂ} {a c σ τ : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) (hσ : |s.re| ≤ σ) (hτ : |s.im| ≤ τ) (w : ℝ) :
    ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * τ / 4 + (|Real.log (a / Real.sqrt 2)| + a) * σ + 2 * σ ^ 2 / π +
          π * a ^ 2) / (2 * c) * Real.exp (-(π / 2) * w ^ 2) := by
  have hpi := Real.pi_pos
  set L : ℝ := |Real.log (a / Real.sqrt 2)|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hσ
  have habs : |Real.log ‖line a w‖| ≤ L + a + 2 * |w| := abs_log_norm_line_le ha0 w
  -- bound the exponent, term by term
  have harg : slantArg (line a w) * s.im ≤ 3 * π * τ / 4 :=
    (slantArg_line_mul_im_le s ha0 w).trans (by gcongr)
  have hlog : Real.log ‖line a w‖ * (-s).re ≤ (L + a) * σ + 2 * σ ^ 2 / π + π / 2 * w ^ 2 := by
    have h1 : Real.log ‖line a w‖ * (-s).re ≤ |Real.log ‖line a w‖| * |s.re| := by
      simpa [abs_mul] using le_abs_self (Real.log ‖line a w‖ * (-s).re)
    have h2 : |Real.log ‖line a w‖| * |s.re| ≤ (L + a + 2 * |w|) * σ :=
      (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans (by gcongr)
    -- `2A|w| ≤ (π/2)w² + 2A²/π` is `(π|w| - 2A)² ≥ 0` divided by `2π`
    have h3 : 2 * σ * |w| ≤ π / 2 * w ^ 2 + 2 * σ ^ 2 / π := by
      rw [← sq_abs w, ← sub_nonneg, show π / 2 * |w| ^ 2 + 2 * σ ^ 2 / π - 2 * σ * |w|
        = (π * |w| - 2 * σ) ^ 2 / (2 * π) by field_simp; ring]
      positivity
    nlinarith [h1, h2, h3]
  have hgauss : -(2 * π * (a + w) * w) ≤ π * a ^ 2 - π * w ^ 2 := by
    nlinarith [sq_nonneg (a + w)]
  rw [norm_contourIntegrand_eq_exp s ha0, ← mul_div_assoc, div_mul_eq_mul_div, ← Real.exp_add,
    ← Real.exp_add]
  gcongr Real.exp ?_ / ?_ <;> linarith [hsin w]

/-- Absolute convergence of the Riemann–Siegel contour integral, along any contour whose
kernel denominator is bounded below. -/
theorem integrable_contourIntegrand (s : ℂ) {a c : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) : Integrable (contourIntegrand s a) := by
  have hsin0 : ∀ w : ℝ, sin (π * line a w) ≠ 0 := fun w ↦
    norm_pos_iff.1 (lt_of_lt_of_le hc (hsin w))
  exact Integrable.mono' ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < π / 2)).const_mul _)
    (continuous_contourIntegrand s ha0 hsin0).aestronglyMeasurable
    (.of_forall (norm_contourIntegrand_le_exp ha0 hc hsin le_rfl le_rfl))

/-- Absolute convergence along a contour crossing the real axis inside `(0, ½]`. -/
theorem integrable_contourIntegrand_of_le_half (s : ℂ) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Integrable (contourIntegrand s a) :=
  integrable_contourIntegrand s ha0 (c := min (1 / 2) (a / Real.sqrt 2))
    (lt_min (by norm_num) (by positivity))
    fun w ↦ (min_le_min le_rfl (norm_line_ge a w)).trans (norm_sin_pi_mul_line_ge_min ha0.le ha w)

/-- A Gaussian bound for the kernel along a contour crossing the real axis inside `(0, ½]`: the
kernel's Gaussian numerator decays like `e^{-πw²}` while its denominator stays bounded away from
zero. -/
theorem norm_kernel_line_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (w : ℝ) :
    ‖kernel (line a w)‖
      ≤ Real.exp (π * a ^ 2) / (Real.sqrt 2 * a) * Real.exp (-(π * w ^ 2)) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt' one_pos).2 (by norm_num)
  -- on `(0, ½]` the crude bound `a/√2` is the smaller of the two, so the `min` disappears
  have hlow : a / Real.sqrt 2 ≤ ‖sin (π * line a w)‖ :=
    le_trans (le_min (by rw [div_le_iff₀ h2]; nlinarith) (norm_line_ge a w))
      (norm_sin_pi_mul_line_ge_min ha0.le ha w)
  rw [kernel_eq_div_two_mul_I_mul_sin, norm_div, Complex.norm_exp_pi_mul_I_mul_sq, line_re,
    line_im, Complex.norm_two_mul_I_mul,
    show Real.exp (π * a ^ 2) / (Real.sqrt 2 * a) * Real.exp (-(π * w ^ 2))
      = Real.exp (π * a ^ 2 + -(π * w ^ 2)) / (2 * (a / Real.sqrt 2)) by
      rw [Real.exp_add, show 2 * (a / Real.sqrt 2) = 2 / Real.sqrt 2 * a by ring, Real.div_sqrt]
      ring]
  gcongr
  nlinarith [sq_nonneg (a + w), Real.pi_pos]

/-- The integral along the slanted contour `L(a)`, `∫_{L(a)} f = (1 + i) ∫_ℝ f(L(a)(w)) dw`. -/
noncomputable def slantIntegral (f : ℂ → ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, f (line a w)

/-- The Riemann–Siegel contour integral `I(s, a) = ∫_{L(a)} x^{-s} G(x) dx`, parametrised by
the slanted contour `Zeta.RiemannSiegel.line`, whose constant velocity is `1 + i`. -/
noncomputable def contourIntegral (s : ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, contourIntegrand s a w

theorem contourIntegral_eq_slantIntegral (s : ℂ) (a : ℝ) :
    contourIntegral s a = slantIntegral (integrand s) a :=
  rfl

end Zeta.RiemannSiegel

end MercuriSource10

/- Source module Zeta.RiemannSiegel.Model. -/
section MercuriSource11

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel model integral

Replacing the true integrand of `Zeta.RiemannSiegel.contourIntegral` by its Gaussian model at the
saddle leaves the **model integral**

`M(p) = ∫_{L(1/2)} e^{2πi(v − p)²} / (e^{iπv} − e^{−iπv}) dv`

(`riemann_siegel_first.tex`, `def:rsf_model`), which carries the whole of the first-order
correction to the Riemann–Siegel formula. The contour is the half-integer line `L(1/2)`, so the
denominator is bounded below by `Zeta.RiemannSiegel.norm_sin_pi_mul_line_ge` exactly as in the
order-zero chapter, and no new lower bound is needed. The contour parameter is carried along
nonetheless, because the unit shift of `ModelShift.lean` deforms `L(1/2)` out to `L(3/2)`.

The point of this file is the **half shift** `modelIntegral_add_half`, one of the two functional
equations that pin `M` algebraically.

## Main results

* `Zeta.RiemannSiegel.modelFun`, `Zeta.RiemannSiegel.modelIntegrand`,
  `Zeta.RiemannSiegel.modelIntegral`: the model integrand as a function of the complex variable, its
  restriction to `L(a)`, and the model integral `M(p) = modelIntegral p (1/2)`;
* `Zeta.RiemannSiegel.modelFun_add_one`: translation by one reverses the sign;
* `Zeta.RiemannSiegel.integrable_modelIntegrand`: absolute convergence, for every complex `p`;
* `Zeta.RiemannSiegel.norm_exp_two_pi_mul_I_mul_line_sub_sq`,
  `Zeta.RiemannSiegel.norm_exp_two_pi_mul_I_mul_line_sub_sq'`: the modulus of the model Gaussian
  along `L(½)`, with the square completed, and as a Gaussian in the distance to the centre;
* `Zeta.RiemannSiegel.norm_modelIntegral_le`: `|M(p)| ≤ e^{π(1/2 − p)²}/2` for real `p`;
* `Zeta.RiemannSiegel.modelIntegral_add_half`:
  `M(p + 1/2) = i e^{2πip} M(p) − i e^{iπ/8} e^{iπp}/√2`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The **Riemann–Siegel model integrand** `m_p(x) = e^{2πi(x − p)²} / (e^{iπx} − e^{−iπx})`, whose
denominator is that of the Riemann–Siegel kernel `Zeta.RiemannSiegel.kernel`. -/
noncomputable def modelFun (p x : ℂ) : ℂ :=
  exp (2 * π * I * (x - p) ^ 2) / (exp (π * I * x) - exp (-(π * I * x)))

/-- The **integrand of the Riemann–Siegel model integral** along the contour `L(a)`. -/
noncomputable def modelIntegrand (p : ℂ) (a w : ℝ) : ℂ :=
  modelFun p (line a w)

/-- The **Riemann–Siegel model integral** `M(p) = ∫_{L(1/2)} m_p(v) dv`, taken here along the
contour `L(a)`, whose constant velocity is `1 + i`. -/
noncomputable def modelIntegral (p : ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, modelIntegrand p a w

theorem modelIntegral_eq_slantIntegral (p : ℂ) (a : ℝ) :
    modelIntegral p a = slantIntegral (modelFun p) a :=
  rfl

/-- The model integrand with its denominator written as a sine. -/
theorem modelFun_eq_div_two_mul_I_mul_sin (p x : ℂ) :
    modelFun p x = exp (2 * π * I * (x - p) ^ 2) / (2 * I * sin (π * x)) := by
  rw [modelFun, show ((π : ℂ) * I * x) = ((π : ℂ) * x) * I by ring, exp_mul_I_sub_exp_neg_mul_I]

/-- The model integrand as a Gaussian multiple of the Riemann–Siegel kernel. -/
theorem modelFun_eq_mul_kernel (p x : ℂ) :
    modelFun p x = exp (2 * π * I * (x - p) ^ 2 - π * I * x ^ 2) * kernel x := by
  rw [modelFun, kernel, ← mul_div_assoc, ← exp_add,
    show 2 * (π : ℂ) * I * (x - p) ^ 2 - π * I * x ^ 2 + π * I * x ^ 2
      = 2 * π * I * (x - p) ^ 2 by ring]

/-- Translating the model integrand by one reverses its sign and shifts `p` by one. -/
theorem modelFun_add_one (p x : ℂ) : modelFun p (x + 1) = -modelFun (p - 1) x := by
  have hden : exp ((π : ℂ) * I * (x + 1)) - exp (-((π : ℂ) * I * (x + 1)))
      = -(exp ((π : ℂ) * I * x) - exp (-((π : ℂ) * I * x))) := by
    rw [show ((π : ℂ) * I * (x + 1)) = π * I * x + π * I by ring, exp_add,
      show (-((π : ℂ) * I * x + π * I)) = -(π * I * x) + -(π * I) by ring, exp_add,
      exp_pi_mul_I, show exp (-((π : ℂ) * I)) = -1 by rw [exp_neg, exp_pi_mul_I]; norm_num]
    ring
  rw [modelFun, modelFun, hden, show (x + 1 - p) ^ 2 = (x - (p - 1)) ^ 2 by ring, div_neg]

/-- The model integrand is dominated by its Gaussian numerator, wherever the kernel denominator
is bounded below. -/
theorem norm_modelFun_le (p : ℂ) {x : ℂ} {c : ℝ} (hc : 0 < c) (hx : c ≤ ‖sin (π * x)‖) :
    ‖modelFun p x‖ ≤ ‖exp (2 * π * I * (x - p) ^ 2)‖ / (2 * c) := by
  rw [modelFun_eq_div_two_mul_I_mul_sin, norm_div, Complex.norm_two_mul_I_mul]
  gcongr

/-- The model integrand is dominated by its Gaussian numerator along a half-integer contour. -/
theorem norm_modelIntegrand_le (p : ℂ) {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (w : ℝ) :
    ‖modelIntegrand p a w‖ ≤ ‖exp (2 * π * I * (line a w - p) ^ 2)‖ / Real.sqrt 2 := by
  rw [modelIntegrand, show Real.sqrt 2 = 2 * (Real.sqrt 2 / 2) by ring]
  exact norm_modelFun_le p (by positivity) (norm_sin_pi_mul_line_ge ha w)

/-- The model integrand is continuous along a half-integer contour. -/
theorem continuous_modelIntegrand (p : ℂ) {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) :
    Continuous (modelIntegrand p a) := by
  have hline := continuous_line a
  have h : modelIntegrand p a
      = fun w : ℝ ↦ exp (2 * π * I * (line a w - p) ^ 2) / (2 * I * sin (π * line a w)) :=
    funext fun w ↦ modelFun_eq_div_two_mul_I_mul_sin p (line a w)
  rw [h]
  exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by
    simpa [I_ne_zero] using sin_pi_mul_line_ne_zero ha w

/-- Absolute convergence of the model integral, for every complex `p`. -/
theorem integrable_modelIntegrand (p : ℂ) {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) :
    Integrable (modelIntegrand p a) :=
  Integrable.mono' ((integrable_exp_two_pi_mul_I_mul_line_sub_sq a p).norm.div_const _)
    (continuous_modelIntegrand p ha).aestronglyMeasurable
    (.of_forall (norm_modelIntegrand_le p ha))

/-- The modulus of the model Gaussian along the half-integer contour, with the square
completed: a Gaussian in the contour parameter, of peak `e^{π(½ − p)²}` and centre
`−(½ − p)/2`. -/
theorem norm_exp_two_pi_mul_I_mul_line_sub_sq (p w : ℝ) :
    ‖exp (2 * π * I * (line (1 / 2) w - (p : ℂ)) ^ 2)‖
      = Real.exp (π * (1 / 2 - p) ^ 2) * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) := by
  rw [Complex.norm_exp_two_pi_mul_I_mul_sq, Complex.sub_re, Complex.sub_im, line_re, line_im,
    ofReal_re, ofReal_im,
    show -(4 * π * (1 / 2 + w - p) * (w - 0))
      = π * (1 / 2 - p) ^ 2 + -(4 * π) * (w + (1 / 2 - p) / 2) ^ 2 by ring, Real.exp_add]

/-- The modulus of the model Gaussian along the half-integer contour, as a Gaussian in the
distance to the centre (`riemann_siegel_first.tex`, `lem:rsf_kernel_gauss`). -/
theorem norm_exp_two_pi_mul_I_mul_line_sub_sq' (p w : ℝ) :
    ‖exp (2 * π * I * (line (1 / 2) w - (p : ℂ)) ^ 2)‖
      = Real.exp (2 * π * (1 / 2 - p) ^ 2) *
          Real.exp (-(2 * π) * ‖line (1 / 2) w - (p : ℂ)‖ ^ 2) := by
  rw [norm_exp_two_pi_mul_I_mul_line_sub_sq, norm_line_sub_ofReal_sq, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-- An explicit bound for the model integral at a real point. -/
theorem norm_modelIntegral_le (p : ℝ) :
    ‖modelIntegral p (1 / 2)‖ ≤ Real.exp (π * (1 / 2 - p) ^ 2) / 2 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  have hgauss : ∫ w : ℝ, Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) = 1 / 2 := by
    rw [integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(4 * π) * u ^ 2)) ((1 / 2 - p) / 2),
      integral_gaussian, show π / (4 * π) = (1 / 2 : ℝ) ^ 2 by
        rw [div_eq_iff (by positivity)]; ring, Real.sqrt_sq (by norm_num)]
  calc ‖modelIntegral (p : ℂ) (1 / 2)‖
      ≤ Real.sqrt 2 * ∫ w : ℝ, ‖modelIntegrand (p : ℂ) (1 / 2) w‖ :=
        norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * ∫ w : ℝ,
          ‖exp (2 * π * I * (line (1 / 2) w - (p : ℂ)) ^ 2)‖ / Real.sqrt 2 :=
        mul_le_mul_of_nonneg_left (integral_mono (integrable_modelIntegrand _ hhalf).norm
          ((integrable_exp_two_pi_mul_I_mul_line_sub_sq (1 / 2) (p : ℂ)).norm.div_const _)
          (norm_modelIntegrand_le _ hhalf)) hs2.le
    _ = Real.exp (π * (1 / 2 - p) ^ 2) / 2 := by
        simp only [norm_exp_two_pi_mul_I_mul_line_sub_sq p, mul_div_right_comm]
        rw [integral_const_mul, hgauss]
        field_simp

/-- The half shift for the model integral:
`M(p + 1/2) = i e^{2πip} M(p) − i e^{iπ/8} e^{iπp}/√2`, for every complex `p`. -/
theorem modelIntegral_add_half (p : ℂ) :
    modelIntegral (p + 1 / 2) (1 / 2)
      = I * exp (2 * π * I * p) * modelIntegral p (1 / 2)
        - I * exp ((π / 8 : ℝ) * I) * exp (π * I * p) / (Real.sqrt 2 : ℂ) := by
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  set C : ℂ := exp (-((π / 8 : ℝ) * I)) * exp (-((π : ℂ) * I * p)) with hC
  -- the auxiliary Gaussian, a pure Gaussian centred at `p + 1/4`
  have hgpt (w : ℝ) : C * exp (2 * π * I * (line (1 / 2) w - (p + 1 / 4)) ^ 2)
      = exp (2 * π * I * (line (1 / 2) w - p) ^ 2) * exp (-((π : ℂ) * I * line (1 / 2) w)) := by
    rw [hC, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have hCval : ((1 + I) * ∫ w : ℝ, C * exp (2 * π * I * (line (1 / 2) w - (p + 1 / 4)) ^ 2))
      = C * ((1 + I) / 2) := by
    rw [integral_const_mul, mul_left_comm, integral_exp_two_pi_mul_I_mul_line_sub_sq]
  -- the Gaussian quasi-period, followed by partial fractions
  have hsplit (w : ℝ) : modelIntegrand (p + 1 / 2) (1 / 2) w
      = I * exp (2 * π * I * p) * (modelIntegrand p (1 / 2) w -
        C * exp (2 * π * I * (line (1 / 2) w - (p + 1 / 4)) ^ 2)) := by
    have hne : exp ((π : ℂ) * I * line (1 / 2) w) ≠ exp (-((π : ℂ) * I * line (1 / 2) w)) := by
      rw [← sub_ne_zero,
        show ((π : ℂ) * I * line (1 / 2) w) = ((π : ℂ) * line (1 / 2) w) * I by ring,
        exp_mul_I_sub_exp_neg_mul_I]
      simpa [I_ne_zero] using sin_pi_mul_line_ne_zero hhalf w
    have hquasi : exp (2 * (π : ℂ) * I * (line (1 / 2) w - (p + 1 / 2)) ^ 2)
        = exp ((π : ℂ) / 2 * I) * exp (2 * π * I * p) *
            exp (2 * π * I * (line (1 / 2) w - p) ^ 2) *
            exp (-(2 * π * I * line (1 / 2) w)) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      ring
    rw [modelIntegrand, modelIntegrand, modelFun, modelFun, hquasi, exp_pi_div_two_mul_I,
      mul_div_assoc, exp_neg_two_pi_mul_I_div_sub_eq hne, hgpt w]
    ring
  have hMain : modelIntegral (p + 1 / 2) (1 / 2)
      = I * exp (2 * π * I * p) * (modelIntegral p (1 / 2) - C * ((1 + I) / 2)) := by
    rw [← hCval]
    simp only [modelIntegral, hsplit]
    rw [integral_const_mul, integral_sub (integrable_modelIntegrand p hhalf)
      ((integrable_exp_two_pi_mul_I_mul_line_sub_sq (1 / 2) (p + 1 / 4)).const_mul _)]
    ring
  -- the two rotations `e^{2πip} e^{-iπp} = e^{iπp}` and `e^{-iπ/8} e^{iπ/4} = e^{iπ/8}`
  have hexp : exp (2 * (π : ℂ) * I * p) * exp (-((π / 8 : ℝ) * I)) * exp (-((π : ℂ) * I * p)) *
      exp ((π / 4 : ℝ) * I) = exp ((π / 8 : ℝ) * I) * exp ((π : ℂ) * I * p) := by
    simp only [← exp_add]
    congr 1
    push_cast
    ring
  rw [hMain, mul_sub, hC, ← exp_pi_div_four_mul_I_div_sqrt_two]
  linear_combination (-I / (Real.sqrt 2 : ℂ)) * hexp

end Zeta.RiemannSiegel

end MercuriSource11

/- Source module Zeta.RiemannSiegel.Moment. -/
section MercuriSource12

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The weighted moments of the Riemann–Siegel model integral

The sharp first-order estimate replaces the crude bound `|e^Δ − 1| ≤ …` of
`Zeta.RiemannSiegel.norm_integral_inner_le` by an exact evaluation of the `ζ`-linear part of
`e^Δ − 1`, whose coefficients are the **weighted model moments**

`N_n(p) = ∫_{L(1/2)} (v − p)^n e^{2πi(v − p)²} / (e^{iπv} − e^{−iπv}) dv`

(`riemann_siegel_first.tex`, `def:rsf_moment`), of which `N_0` is the model integral
`Zeta.RiemannSiegel.modelIntegral` itself.

The estimates of this file are stated uniformly in the centre `p`, through an upper bound `P` for
`‖p‖`: the majorant is then independent of `p` on any ball, which is what differentiation under
the integral sign in `p` needs.

## Main results

* `Zeta.RiemannSiegel.modelMomentIntegrand`, `Zeta.RiemannSiegel.modelMoment`: the weighted
  integrand along `L(a)` and its integral `N_n(p)`;
* `Zeta.RiemannSiegel.modelMoment_zero`: `N_0 = M`;
* `Zeta.RiemannSiegel.norm_modelMomentIntegrand_le`: a Gaussian majorant depending on `p` only
  through a bound `‖p‖ ≤ P`;
* `Zeta.RiemannSiegel.integrable_modelMomentIntegrand`: absolute convergence, for every complex
  `p` and every order `n`;
* `Zeta.RiemannSiegel.hasDerivAt_modelMoment`: the recursion `N_n' = −n N_{n−1} − 4πi N_{n+1}`;
* `Zeta.RiemannSiegel.iteratedDeriv_three_modelIntegral`: `M''' = 48π² N₁ + 64π³ i N₃`;
* `Zeta.RiemannSiegel.neg_half_modelMoment_one_sub_eq`: `−N₁/2 − (2πi/3) N₃ = −M'''/(96π²)`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The **integrand of the weighted Riemann–Siegel model moment** along the contour `L(a)`: the
model integrand `Zeta.RiemannSiegel.modelIntegrand` weighted by `(v − p)^n`. -/
noncomputable def modelMomentIntegrand (n : ℕ) (p : ℂ) (a w : ℝ) : ℂ :=
  (line a w - p) ^ n * modelIntegrand p a w

/-- The **weighted Riemann–Siegel model moment**
`N_n(p) = ∫_{L(1/2)} (v − p)^n e^{2πi(v − p)²} / (e^{iπv} − e^{−iπv}) dv`, taken here along the
contour `L(a)`, whose constant velocity is `1 + i`. -/
noncomputable def modelMoment (n : ℕ) (p : ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, modelMomentIntegrand n p a w

/-- **The zeroth moment is the model integral.** -/
theorem modelMoment_zero (p : ℂ) (a : ℝ) : modelMoment 0 p a = modelIntegral p a := by
  simp only [modelMoment, modelMomentIntegrand, modelIntegral, pow_zero, one_mul]

/-- **The weighted model integrand is continuous along a half-integer contour.** -/
theorem continuous_modelMomentIntegrand (n : ℕ) (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    Continuous (modelMomentIntegrand n p a) :=
  (((continuous_line a).sub continuous_const).pow n).mul (continuous_modelIntegrand p ha)

/-- **A Gaussian majorant for the weighted model integrand**, depending on the centre `p` only
through an upper bound `P` for `‖p‖`. -/
theorem norm_modelMomentIntegrand_le (n : ℕ) {p : ℂ} {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2)
    {P : ℝ} (hP : ‖p‖ ≤ P) (w : ℝ) :
    ‖modelMomentIntegrand n p a w‖
      ≤ Real.exp (4 * π * P * (|a| + P)) / Real.sqrt 2 *
        ((|a| + P + Real.sqrt 2 * |w|) ^ n *
          Real.exp (-(4 * π) * w ^ 2 + 4 * π * (|a| + 2 * P) * |w|)) := by
  have hP0 : 0 ≤ P := (norm_nonneg p).trans hP
  have hre := abs_le.mp ((Complex.abs_re_le_norm p).trans hP)
  have him := abs_le.mp ((Complex.abs_im_le_norm p).trans hP)
  have h1 : ‖line a w - p‖ ≤ |a| + P + Real.sqrt 2 * |w| := by
    calc ‖line a w - p‖ ≤ ‖line a w‖ + ‖p‖ := norm_sub_le _ _
      _ ≤ |a| + Real.sqrt 2 * |w| + P := by gcongr; simpa using norm_line_sub_ofReal_le a w 0
      _ = |a| + P + Real.sqrt 2 * |w| := by ring
  have h2 : ‖exp (2 * π * I * (line a w - p) ^ 2)‖
      ≤ Real.exp (4 * π * P * (|a| + P)) *
        Real.exp (-(4 * π) * w ^ 2 + 4 * π * (|a| + 2 * P) * |w|) := by
    rw [Complex.norm_exp_two_pi_mul_I_mul_sq, ← Real.exp_add, Complex.sub_re, Complex.sub_im,
      line_re, line_im]
    refine Real.exp_le_exp.2 ?_
    have hw1 : -(w * (a - p.re - p.im)) ≤ (|a| + 2 * P) * |w| :=
      (neg_le_abs _).trans <| by
        rw [abs_mul, mul_comm (|a| + 2 * P) |w|]
        gcongr
        exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩
    have hw2 : p.im * (a - p.re) ≤ P * (|a| + P) :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul ((Complex.abs_im_le_norm p).trans hP)
          (abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩) (abs_nonneg _) hP0
    have key : -((a + w - p.re) * (w - p.im))
        ≤ -w ^ 2 + (|a| + 2 * P) * |w| + P * (|a| + P) := by linarith
    linarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 4 * π)]
  calc ‖modelMomentIntegrand n p a w‖ = ‖line a w - p‖ ^ n * ‖modelIntegrand p a w‖ := by
        rw [modelMomentIntegrand, norm_mul, norm_pow]
    _ ≤ (|a| + P + Real.sqrt 2 * |w|) ^ n *
          (Real.exp (4 * π * P * (|a| + P)) *
            Real.exp (-(4 * π) * w ^ 2 + 4 * π * (|a| + 2 * P) * |w|) / Real.sqrt 2) := by
        gcongr
        exact (norm_modelIntegrand_le p ha w).trans (by gcongr)
    _ = Real.exp (4 * π * P * (|a| + P)) / Real.sqrt 2 *
          ((|a| + P + Real.sqrt 2 * |w|) ^ n *
            Real.exp (-(4 * π) * w ^ 2 + 4 * π * (|a| + 2 * P) * |w|)) := by ring

/-- **Absolute convergence of the weighted model moment**, for every complex `p` and every
order `n`. -/
theorem integrable_modelMomentIntegrand (n : ℕ) (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    Integrable (modelMomentIntegrand n p a) := by
  have hmaj : Integrable fun w : ℝ ↦ Real.exp (4 * π * ‖p‖ * (|a| + ‖p‖)) / Real.sqrt 2 *
      ((|a| + ‖p‖ + Real.sqrt 2 * |w|) ^ n *
        Real.exp (-(4 * π) * w ^ 2 + 4 * π * (|a| + 2 * ‖p‖) * |w|)) :=
    (integrable_pow_add_mul_abs_mul_exp_neg_mul_sq_add_mul_abs (b := 4 * π) (by positivity)
      (by positivity) (Real.sqrt_nonneg 2) _ n).const_mul _
  exact hmaj.mono' (continuous_modelMomentIntegrand n p ha).aestronglyMeasurable
    (.of_forall fun w ↦ norm_modelMomentIntegrand_le n ha le_rfl w)

/-- **The derivative of the weighted model integrand in its centre `p`**, in terms of the
neighbouring integrands. -/
theorem hasDerivAt_modelMomentIntegrand (n : ℕ) (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2)
    (w : ℝ) :
    HasDerivAt (fun q : ℂ ↦ modelMomentIntegrand n q a w)
      (-(n : ℂ) * modelMomentIntegrand (n - 1) p a w
        - 4 * π * I * modelMomentIntegrand (n + 1) p a w) p := by
  -- at `n = 0` the term with the truncated subtraction `n − 1` carries the factor `n = 0`
  have hD : (2 : ℂ) * I * sin (π * line a w) ≠ 0 := by
    simpa [I_ne_zero] using sin_pi_mul_line_ne_zero ha w
  have hfun : ∀ (k : ℕ) (q : ℂ), modelMomentIntegrand k q a w
      = (line a w - q) ^ k * exp (2 * π * I * (line a w - q) ^ 2) /
          (2 * I * sin (π * line a w)) := fun k q ↦ by
    rw [modelMomentIntegrand, modelIntegrand, modelFun_eq_div_two_mul_I_mul_sin]
    ring
  have hg : HasDerivAt (fun q : ℂ ↦ line a w - q) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (line a w)
  have hpow : HasDerivAt (fun q : ℂ ↦ (line a w - q) ^ n)
      (-(n : ℂ) * (line a w - p) ^ (n - 1)) p := (hg.pow n).congr_deriv (by ring)
  -- the step is type-ascribed, so that the beta-redexes the derivative rules leave behind are
  -- discharged by defeq
  have hquad : HasDerivAt (fun q : ℂ ↦ 2 * (π : ℂ) * I * (line a w - q) ^ 2)
      (-(4 * (π : ℂ) * I) * (line a w - p)) p :=
    ((hg.pow 2).const_mul (2 * (π : ℂ) * I)).congr_deriv (by push_cast; ring)
  simp only [hfun]
  refine ((hpow.mul hquad.cexp).div_const (2 * I * sin (π * line a w))).congr_deriv ?_
  field_simp
  ring

/-- **The derivative of the weighted model moment in its centre `p`**:
`N_n' = −n N_{n−1} − 4πi N_{n+1}`. -/
theorem hasDerivAt_modelMoment (n : ℕ) (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    HasDerivAt (fun q : ℂ ↦ modelMoment n q a)
      (-(n : ℂ) * modelMoment (n - 1) p a - 4 * π * I * modelMoment (n + 1) p a) p := by
  -- differentiation under the integral sign, against a majorant valid on the whole unit ball
  -- about `p` and integrable at every order
  obtain ⟨maj, hmajint, hmajle⟩ : ∃ maj : ℕ → ℝ → ℝ, (∀ k, Integrable (maj k)) ∧
      ∀ (k : ℕ) (q : ℂ), ‖q‖ ≤ ‖p‖ + 1 → ∀ w : ℝ, ‖modelMomentIntegrand k q a w‖ ≤ maj k w :=
    ⟨fun k w ↦ Real.exp (4 * π * (‖p‖ + 1) * (|a| + (‖p‖ + 1))) / Real.sqrt 2 *
        ((|a| + (‖p‖ + 1) + Real.sqrt 2 * |w|) ^ k *
          Real.exp (-(4 * π) * w ^ 2 + 4 * π * (|a| + 2 * (‖p‖ + 1)) * |w|)),
      fun k ↦ (integrable_pow_add_mul_abs_mul_exp_neg_mul_sq_add_mul_abs (b := 4 * π)
        (A := |a| + (‖p‖ + 1)) (β := Real.sqrt 2) (by positivity) (by positivity)
        (Real.sqrt_nonneg 2) _ k).const_mul _,
      fun k q hq w ↦ norm_modelMomentIntegrand_le k ha hq w⟩
  have hcoeff : ‖4 * (π : ℂ) * I‖ = 4 * π := by
    simp [abs_of_pos Real.pi_pos]
  have hbound : ∀ w : ℝ, ∀ q ∈ Metric.ball p 1,
      ‖-(n : ℂ) * modelMomentIntegrand (n - 1) q a w
        - 4 * π * I * modelMomentIntegrand (n + 1) q a w‖
        ≤ (n : ℝ) * maj (n - 1) w + 4 * π * maj (n + 1) w := by
    intro w q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have hqP : ‖q‖ ≤ ‖p‖ + 1 := by linarith [norm_le_insert' q p]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_natCast, norm_mul, hcoeff]
    gcongr <;> exact hmajle _ q hqP w
  have hkey := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := p)
    (F := fun (q : ℂ) (w : ℝ) ↦ modelMomentIntegrand n q a w)
    (F' := fun (q : ℂ) (w : ℝ) ↦ -(n : ℂ) * modelMomentIntegrand (n - 1) q a w
      - 4 * π * I * modelMomentIntegrand (n + 1) q a w)
    (bound := fun w ↦ (n : ℝ) * maj (n - 1) w + 4 * π * maj (n + 1) w)
    (s := Metric.ball p 1) (Metric.ball_mem_nhds p one_pos)
    (Filter.Eventually.of_forall fun q ↦
      (continuous_modelMomentIntegrand n q ha).aestronglyMeasurable)
    (integrable_modelMomentIntegrand n p ha)
    (((continuous_const.mul (continuous_modelMomentIntegrand (n - 1) p ha)).sub
      (continuous_const.mul (continuous_modelMomentIntegrand (n + 1) p ha))).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)
    (((hmajint _).const_mul _).add ((hmajint _).const_mul _))
    (Filter.Eventually.of_forall fun w q _ ↦ hasDerivAt_modelMomentIntegrand n q ha w)
  have hsplit : ∫ w : ℝ, (-(n : ℂ) * modelMomentIntegrand (n - 1) p a w
      - 4 * π * I * modelMomentIntegrand (n + 1) p a w)
      = -(n : ℂ) * (∫ w : ℝ, modelMomentIntegrand (n - 1) p a w)
        - 4 * π * I * ∫ w : ℝ, modelMomentIntegrand (n + 1) p a w := by
    rw [integral_sub ((integrable_modelMomentIntegrand _ p ha).const_mul _)
      ((integrable_modelMomentIntegrand _ p ha).const_mul _), integral_const_mul,
      integral_const_mul]
  simp only [modelMoment]
  exact ((hkey.2.congr_deriv hsplit).const_mul (1 + I)).congr_deriv (by ring)

/-- **The weighted model moments are entire in their centre.** -/
theorem differentiable_modelMoment (n : ℕ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    Differentiable ℂ fun q : ℂ ↦ modelMoment n q a :=
  fun p ↦ (hasDerivAt_modelMoment n p ha).differentiableAt

/-- **The derivative of the model integral in its centre**: `M' = −4πi N₁`. -/
theorem hasDerivAt_modelIntegral (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    HasDerivAt (fun q : ℂ ↦ modelIntegral q a) (-(4 * π * I) * modelMoment 1 p a) p := by
  have h := hasDerivAt_modelMoment 0 p ha
  simp only [modelMoment_zero] at h
  exact h.congr_deriv (by push_cast; ring)

/-- **The third derivative of the model integral in its centre**
(`riemann_siegel_first.tex`, `lem:rsf_moment_deriv`): `M''' = 48π² N₁ + 64π³ i N₃`. -/
theorem iteratedDeriv_three_modelIntegral (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q a) p
      = 48 * π ^ 2 * modelMoment 1 p a + 64 * π ^ 3 * I * modelMoment 3 p a := by
  have e₁ : iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q a)
      = iteratedDeriv 2 fun q : ℂ ↦ -(4 * π * I) * modelMoment 1 q a :=
    iteratedDeriv_succ_of_hasDerivAt (fun q ↦ hasDerivAt_modelIntegral q ha) 2
  have e₂ : (iteratedDeriv 2 fun q : ℂ ↦ -(4 * π * I) * modelMoment 1 q a)
      = iteratedDeriv 1 fun q : ℂ ↦
          4 * π * I * modelIntegral q a - 16 * π ^ 2 * modelMoment 2 q a := by
    refine iteratedDeriv_succ_of_hasDerivAt (fun q ↦ ?_) 1
    refine ((hasDerivAt_modelMoment 1 q ha).const_mul (-(4 * (π : ℂ) * I))).congr_deriv ?_
    simp only [Nat.sub_self, modelMoment_zero]
    push_cast
    linear_combination (16 * (π : ℂ) ^ 2 * modelMoment 2 q a) * Complex.I_sq
  have e₃ : (iteratedDeriv 1 fun q : ℂ ↦
        4 * π * I * modelIntegral q a - 16 * π ^ 2 * modelMoment 2 q a)
      = iteratedDeriv 0 fun q : ℂ ↦
          48 * π ^ 2 * modelMoment 1 q a + 64 * π ^ 3 * I * modelMoment 3 q a := by
    refine iteratedDeriv_succ_of_hasDerivAt (fun q ↦ ?_) 0
    refine (((hasDerivAt_modelIntegral q ha).const_mul (4 * (π : ℂ) * I)).sub
      ((hasDerivAt_modelMoment 2 q ha).const_mul (16 * (π : ℂ) ^ 2))).congr_deriv ?_
    push_cast
    linear_combination (-(16 * (π : ℂ) ^ 2 * modelMoment 1 q a)) * Complex.I_sq
  rw [e₁, e₂, e₃, iteratedDeriv_zero]

/-- **The linear coefficient of the sharp first-order estimate is a third derivative**
(`riemann_siegel_first.tex`, `lem:rsf_c1`):
`−N₁/2 − (2πi/3) N₃ = −M'''/(96π²)`. -/
theorem neg_half_modelMoment_one_sub_eq (p : ℂ) {a : ℝ} {m : ℤ} (ha : a = m + 1 / 2) :
    -(1 / 2) * modelMoment 1 p a - 2 * π * I / 3 * modelMoment 3 p a
      = -iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q a) p / (96 * π ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [iteratedDeriv_three_modelIntegral p ha]
  field_simp
  ring

end Zeta.RiemannSiegel

end MercuriSource12

/- Source module Zeta.Analysis.SpecialFunctions.GammaFactor. -/
section MercuriSource13

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The functional-equation factor of the Riemann zeta function

The factor `χ` with `ζ(s) = χ(s) ζ(1-s)` (`riemann_siegel_zero.tex`, `def:rsz_mirror`), defined as
the quotient `Γ_ℝ(1-s)/Γ_ℝ(s)` of Deligne's archimedean factors
(`Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.lean`). It is not defined by the classical product
`2^s π^{s-1} sin(πs/2) Γ(1-s)`: `Complex.Gamma` takes the junk value `0` at its poles, so the
product vanishes at every even `s ≥ 2` (yet `χ(2) = -2π²`). The quotient's only junk values are at
the poles `s = 1, 3, 5, …` of `Γ((1-s)/2)`. Hence the cosine identity excludes `s = 1, 3, 5, …` and
the product identity excludes `s = 2, 4, 6, …`.

## Main results

* `Complex.chi`: the factor itself;
* `Complex.chi_eq_cpow_mul_Gamma_div_Gamma`: `χ(s) = π^{s-1/2} Γ((1-s)/2) / Γ(s/2)`;
* `Complex.inv_Gammaℂ`: `Γ_ℂ(s)⁻¹ = (2π)^s / (2Γ(s))`;
* `Complex.chi_mul_cos`: `χ(s) cos(πs/2) = (2π)^s / (2Γ(s))`, off `{1, 3, 5, …}`;
* `Complex.chi_eq_two_cpow_mul_cpow_mul_sin_mul_Gamma`:
  `χ(s) = 2^s π^{s-1} sin(πs/2) Γ(1-s)`, off `{2, 4, 6, …}`;
* `Complex.differentiableAt_chi`: `χ` is holomorphic off `{1, 3, 5, …}`.
-/

open scoped Real

namespace Complex

/-- The **functional-equation factor** `χ(s) = Γ_ℝ(1-s) / Γ_ℝ(s)` of the Riemann zeta function,
the factor for which `ζ(s) = χ(s) ζ(1-s)`. -/
noncomputable def chi (s : ℂ) : ℂ :=
  Gammaℝ (1 - s) / Gammaℝ s

/-- **The `Γ`-quotient form of `χ`**, `χ(s) = π^{s-1/2} Γ((1-s)/2) / Γ(s/2)`. -/
theorem chi_eq_cpow_mul_Gamma_div_Gamma (s : ℂ) :
    chi s = (π : ℂ) ^ (s - 1 / 2) * Gamma ((1 - s) / 2) / Gamma (s / 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [chi, Gammaℝ_def, Gammaℝ_def, ← div_mul_div_comm, ← cpow_sub _ _ hπ,
    show -(1 - s) / 2 - -s / 2 = s - 1 / 2 by ring, mul_div_assoc]

/-- **The reciprocal of Deligne's complex archimedean factor**,
`Γ_ℂ(s)⁻¹ = (2π)^s / (2 Γ(s))`. -/
theorem inv_Gammaℂ (s : ℂ) : (Gammaℂ s)⁻¹ = (2 * π) ^ s / (2 * Gamma s) := by
  rw [Gammaℂ_def, cpow_neg, mul_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_inv]
  ring

/-- **The identity `χ(s) cos(πs/2) = (2π)^s / (2 Γ(s))`**, off `s = 1, 3, 5, …`. -/
theorem chi_mul_cos {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * n + 1) :
    chi s * cos ((π : ℂ) * s / 2) = (2 * π) ^ s / (2 * Gamma s) := by
  rw [chi, ← inv_Gammaℂ]
  by_cases hcos : cos ((π : ℂ) * s / 2) = 0
  · -- `s` is an odd integer; it cannot be positive, so `Γ(s) = 0` and both sides vanish
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hcos
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hsk : s = 2 * (k : ℂ) + 1 :=
      mul_left_cancel₀ hπ (by linear_combination 2 * hk : (π : ℂ) * s = (π : ℂ) * (2 * k + 1))
    rcases le_or_gt 0 k with hk0 | hk0
    · lift k to ℕ using hk0 with n
      exact absurd hsk (hs n)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m + 1) := ⟨(-k - 1).toNat, by omega⟩
      have hGamma : Gamma s = 0 := by
        refine (Gamma_eq_zero_iff s).2 ⟨2 * m + 1, ?_⟩
        rw [hsk]
        push_cast
        ring
      rw [hcos, mul_zero, Gammaℂ_def, hGamma, mul_zero, inv_zero]
  · -- off the odd integers the reflection formula may be inverted
    have hodd : ∀ n : ℕ, s ≠ -(2 * n + 1) := by
      intro n hsn
      refine hcos ?_
      rw [cos_eq_zero_iff]
      exact ⟨-(n + 1), by rw [hsn]; push_cast; ring⟩
    have hinv : Gammaℝ (1 - s) / Gammaℝ s = (Gammaℂ s * cos ((π : ℂ) * s / 2))⁻¹ := by
      rw [← Gammaℝ_div_Gammaℝ_one_sub hodd, inv_div]
    rw [hinv, mul_inv, inv_mul_cancel_right₀ hcos]

/-- **The classical product formula `χ(s) = 2^s π^{s-1} sin(πs/2) Γ(1-s)`**, off `s = 2, 4, 6, …`.
-/
theorem chi_eq_two_cpow_mul_cpow_mul_sin_mul_Gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * (n + 1)) :
    chi s = 2 ^ s * (π : ℂ) ^ (s - 1) * sin ((π : ℂ) * s / 2) * Gamma (1 - s) := by
  have hodd : ∀ n : ℕ, (1 : ℂ) - s ≠ -(2 * n + 1) := fun n h ↦ hs n (by linear_combination -h)
  have key := Gammaℝ_div_Gammaℝ_one_sub hodd
  rw [show (1 : ℂ) - (1 - s) = s by ring] at key
  have h2 : (2 : ℂ) ^ (s - 1) * 2 = 2 ^ s := by
    nth_rewrite 2 [show (2 : ℂ) = 2 ^ (1 : ℂ) by rw [cpow_one]]
    rw [← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  rw [chi, key, Gammaℂ_def, show (π : ℂ) * (1 - s) / 2 = π / 2 - π * s / 2 by ring,
    cos_pi_div_two_sub, show -(1 - s) = s - 1 by ring,
    show ((2 : ℂ) * π) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) by norm_num,
    mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
  push_cast
  rw [← h2]
  ring

/-- **`χ` is holomorphic off `s = 1, 3, 5, …`.** -/
theorem differentiableAt_chi {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * n + 1) : DifferentiableAt ℂ chi s := by
  have hfun : chi = fun z : ℂ ↦ (π : ℂ) ^ (z - 1 / 2) * Gamma ((1 - z) / 2) * (Gamma (z / 2))⁻¹ :=
    funext fun z ↦ by rw [chi_eq_cpow_mul_Gamma_div_Gamma, div_eq_mul_inv]
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (π : ℂ) ^ (z - 1 / 2)) s :=
    (differentiableAt_id.sub_const _).const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma ((1 - z) / 2)) s :=
    (differentiableAt_Gamma _ fun m hm ↦ hs m (by linear_combination -2 * hm)).comp s
      (((differentiableAt_const 1).sub differentiableAt_id).div_const 2)
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (Gamma (z / 2))⁻¹) s :=
    (differentiable_one_div_Gamma _).comp s (differentiableAt_id.div_const 2)
  rw [hfun]
  exact (h1.mul h2).mul h3

end Complex

end MercuriSource13

/- Source module Zeta.Analysis.Complex.ArgVariation. -/
section MercuriSource14

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Continuous argument variation along a path

For a continuous nowhere-zero `φ : ℝ → ℂ`, a *continuous logarithm* of `φ` on `[a, b]` is a
`g : ℝ → ℂ`, continuous on `[a, b]`, with `exp (g u) = φ u` there; the *argument variation* of
`φ` is `Im (g b) - Im (g a)`, independent of the choice of `g`.

## Main definitions

- `IsContLog`: the predicate "`g` is a continuous logarithm of `φ` on `[a, b]`".
- `argVariation`: the argument variation `Δ arg φ` (junk value `0` when no continuous logarithm
  exists).
- `lineSeg`: the affine segment `z₀ → z₁` parametrised over `[0, 1]`, the path primitive along
  which argument variation is computed.

## Main results

- `exists_isContLog`, `exists_isContLog_of_ne_zero`: existence of a continuous logarithm, with or
  without a prescribed left value.
- `IsContLog.sub_const`, `IsContLog.im_sub_eq`: uniqueness up to an additive constant, and
  well-definedness of the variation.
- `argVariation_mul`, `argVariation_trans`, `argVariation_reverse`, `argVariation_comp`:
  multiplicativity, concatenation additivity, reversal, reparametrisation invariance.
- `argVariation_eq_arg_sub_arg`: slit-plane evaluation.
- `argVariation_eq_im_integral`: the logarithmic-derivative integral formula.
-/

open scoped Topology

variable {a b : ℝ}

/-- `g : ℝ → ℂ` is a *continuous logarithm* of `φ` on `[a, b]` if it is continuous on
`[a, b]` and `exp (g u) = φ u` there. -/
def IsContLog (a b : ℝ) (φ g : ℝ → ℂ) : Prop :=
  ContinuousOn g (Set.Icc a b) ∧ ∀ u ∈ Set.Icc a b, Complex.exp (g u) = φ u

namespace IsContLog

/-- `φ` is automatically continuous on `[a, b]` if it has a continuous logarithm there. -/
theorem continuousOn {φ g : ℝ → ℂ} (hg : IsContLog a b φ g) :
    ContinuousOn φ (Set.Icc a b) :=
  (Complex.continuous_exp.comp_continuousOn hg.1).congr fun u hu => (hg.2 u hu).symm

/-- `φ` is automatically nowhere zero on `[a, b]` if it has a continuous logarithm there. -/
theorem ne_zero {φ g : ℝ → ℂ} (hg : IsContLog a b φ g) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    φ u ≠ 0 := by
  rw [← hg.2 u hu]; exact Complex.exp_ne_zero _

end IsContLog

/-- The subtype `↥(Set.Icc a b)` is simply connected when `a ≤ b`. This cannot be a global
instance: for `b < a` the subtype is empty, hence not simply connected. -/
theorem simplyConnectedSpace_Icc (hab : a ≤ b) :
    SimplyConnectedSpace ↥(Set.Icc a b) := by
  have : ContractibleSpace ↥(Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, Set.left_mem_Icc.mpr hab⟩
  infer_instance

/-- The subtype `↥(Set.Icc a b)` is locally path connected. -/
instance instLocallyPathConnectedSpaceIcc :
    LocallyPathConnectedSpace ↥(Set.Icc a b) :=
  (convex_Icc a b).locallyPathConnectedSpace

/-- **Existence of a continuous logarithm** with prescribed value at the left endpoint.
If `φ` is continuous and nowhere zero on `[a, b]` and `exp c = φ a`, then there is a
continuous logarithm `g` of `φ` on `[a, b]` with `g a = c`. -/
theorem exists_isContLog (hab : a ≤ b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : ∀ u ∈ Set.Icc a b, φ u ≠ 0)
    {c : ℂ} (hc : Complex.exp c = φ a) :
    ∃ g : ℝ → ℂ, IsContLog a b φ g ∧ g a = c := by
  have := simplyConnectedSpace_Icc hab
  -- The bundled restriction of `φ` to the interval subtype.
  let f : C(↥(Set.Icc a b), ℂ) := ⟨(Set.Icc a b).domRestrict φ, hφ.domRestrict⟩
  have hs : ∀ x : ↥(Set.Icc a b), f x ∈ ({0}ᶜ : Set ℂ) := fun x =>
    Set.mem_compl_singleton_iff.mpr (h0 x.1 x.2)
  have he : Complex.exp c = f ⟨a, Set.left_mem_Icc.mpr hab⟩ := hc
  obtain ⟨F, ⟨hFa, hFp⟩, -⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f he hs
  refine ⟨fun u => F (Set.projIcc a b hab u), ⟨?_, ?_⟩, ?_⟩
  · exact (F.continuous.comp continuous_projIcc).continuousOn
  · intro u hu
    change Complex.exp (F (Set.projIcc a b hab u)) = φ u
    have hcong := congrFun hFp (Set.projIcc a b hab u)
    simp only [Function.comp_apply] at hcong
    rw [hcong, Set.projIcc_of_mem hab hu]
    rfl
  · change F (Set.projIcc a b hab a) = c
    rw [Set.projIcc_of_mem hab (Set.left_mem_Icc.mpr hab)]
    exact hFa

/-- **Existence of a continuous logarithm** for a continuous nowhere-zero `φ` on `[a, b]`,
with no constraint on the endpoint value. -/
theorem exists_isContLog_of_ne_zero (hab : a ≤ b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : ∀ u ∈ Set.Icc a b, φ u ≠ 0) :
    ∃ g, IsContLog a b φ g :=
  let ⟨g, hg, _⟩ := exists_isContLog hab hφ h0 (Complex.exp_log (h0 a (Set.left_mem_Icc.mpr hab)))
  ⟨g, hg⟩

/-- **Uniqueness up to an additive constant.** Two continuous logarithms of the same `φ`
on `[a, b]` differ by the constant `g₁ a - g₂ a`. -/
theorem IsContLog.sub_const (hab : a ≤ b) {φ g₁ g₂ : ℝ → ℂ}
    (h1 : IsContLog a b φ g₁) (h2 : IsContLog a b φ g₂) :
    ∀ u ∈ Set.Icc a b, g₁ u - g₂ u = g₁ a - g₂ a := by
  have := simplyConnectedSpace_Icc hab
  have hamem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  set k : ℂ := g₁ a - g₂ a with hk
  -- the restricted continuous logarithms as bundled maps
  let f : C(↥(Set.Icc a b), ℂ) := ⟨(Set.Icc a b).domRestrict φ, h1.continuousOn.domRestrict⟩
  let F₁ : C(↥(Set.Icc a b), ℂ) := ⟨(Set.Icc a b).domRestrict g₁, h1.1.domRestrict⟩
  let F₂ : C(↥(Set.Icc a b), ℂ) :=
    ⟨fun x => (Set.Icc a b).domRestrict g₂ x + k, (h2.1.domRestrict).add continuous_const⟩
  have hexpk : Complex.exp k = 1 := by
    rw [hk, Complex.exp_sub, h1.2 a hamem, h2.2 a hamem, div_self (h1.ne_zero hamem)]
  have hP1 : F₁ ⟨a, hamem⟩ = g₁ a ∧ Complex.exp ∘ ⇑F₁ = ⇑f := by
    refine ⟨rfl, funext fun x => ?_⟩
    simpa [F₁, f] using h1.2 x.1 x.2
  have hP2 : F₂ ⟨a, hamem⟩ = g₁ a ∧ Complex.exp ∘ ⇑F₂ = ⇑f := by
    refine ⟨by simp only [F₂, ContinuousMap.coe_mk, Set.domRestrict_apply, hk]; ring,
      funext fun x => ?_⟩
    simp only [F₂, f, Function.comp_apply, ContinuousMap.coe_mk, Set.domRestrict_apply,
      Complex.exp_add, hexpk, mul_one]
    exact h2.2 x.1 x.2
  have huniq := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (e₀ := g₁ a) (a₀ := ⟨a, hamem⟩) (h1.2 a hamem)
    (fun x => Set.mem_compl_singleton_iff.mpr (h1.ne_zero x.2))
  have hF : F₁ = F₂ := huniq.unique hP1 hP2
  intro u hu
  have := DFunLike.congr_fun hF ⟨u, hu⟩
  simp only [F₁, F₂, ContinuousMap.coe_mk, Set.domRestrict_apply] at this
  rw [this]; ring

/-- **Well-definedness of the argument variation.** The quantity `Im (g b) - Im (g a)`
does not depend on the choice of continuous logarithm `g`. -/
theorem IsContLog.im_sub_eq (hab : a ≤ b) {φ g₁ g₂ : ℝ → ℂ}
    (h1 : IsContLog a b φ g₁) (h2 : IsContLog a b φ g₂) :
    (g₁ b).im - (g₁ a).im = (g₂ b).im - (g₂ a).im := by
  have key := h1.sub_const hab h2 b (Set.right_mem_Icc.mpr hab)
  have hsub : (g₁ b - g₂ b).im = (g₁ a - g₂ a).im := by rw [key]
  simp only [Complex.sub_im] at hsub
  linarith

open Classical in
/-- The **argument variation** `Δ arg φ = Im (g b) - Im (g a)` of `φ` over `[a, b]`, for any
continuous logarithm `g` of `φ`. Junk value `0` when no continuous logarithm exists. -/
noncomputable def argVariation (a b : ℝ) (φ : ℝ → ℂ) : ℝ :=
  if h : ∃ g, IsContLog a b φ g then (h.choose b).im - (h.choose a).im else 0

/-- The argument variation computed from any continuous logarithm. -/
theorem argVariation_eq_of_isContLog (hab : a ≤ b) {φ g : ℝ → ℂ}
    (hg : IsContLog a b φ g) : argVariation a b φ = (g b).im - (g a).im := by
  have hex : ∃ g, IsContLog a b φ g := ⟨g, hg⟩
  rw [argVariation, dite_eq_left hex]
  exact IsContLog.im_sub_eq hab hex.choose_spec hg

/-- **Congruence.** If `φ` and `ψ` agree on `[a, b]`, their argument variations agree. -/
theorem argVariation_congr (hab : a ≤ b) {φ ψ : ℝ → ℂ}
    (h : Set.EqOn φ ψ (Set.Icc a b)) : argVariation a b φ = argVariation a b ψ := by
  by_cases hex : ∃ g, IsContLog a b φ g
  · obtain ⟨g, hg⟩ := hex
    have hg' : IsContLog a b ψ g := ⟨hg.1, fun u hu => (hg.2 u hu).trans (h hu)⟩
    rw [argVariation_eq_of_isContLog hab hg, argVariation_eq_of_isContLog hab hg']
  · have hex' : ¬ ∃ g, IsContLog a b ψ g := fun ⟨g, hg⟩ =>
      hex ⟨g, hg.1, fun u hu => (hg.2 u hu).trans (h hu).symm⟩
    unfold argVariation
    rw [dite_eq_right hex, dite_eq_right hex']

/-- **Multiplicativity in the integrand.** -/
theorem argVariation_mul (hab : a ≤ b) {φ ψ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0φ : ∀ u ∈ Set.Icc a b, φ u ≠ 0)
    (hψ : ContinuousOn ψ (Set.Icc a b)) (h0ψ : ∀ u ∈ Set.Icc a b, ψ u ≠ 0) :
    argVariation a b (φ * ψ) = argVariation a b φ + argVariation a b ψ := by
  obtain ⟨g, hg⟩ := exists_isContLog_of_ne_zero hab hφ h0φ
  obtain ⟨h, hh⟩ := exists_isContLog_of_ne_zero hab hψ h0ψ
  have hgh : IsContLog a b (φ * ψ) (g + h) := by
    refine ⟨hg.1.add hh.1, fun u hu => ?_⟩
    simp only [Pi.add_apply, Complex.exp_add, hg.2 u hu, hh.2 u hu, Pi.mul_apply]
  rw [argVariation_eq_of_isContLog hab hgh, argVariation_eq_of_isContLog hab hg,
    argVariation_eq_of_isContLog hab hh]
  simp only [Pi.add_apply, Complex.add_im]
  ring

/-- **Additivity under concatenation.** -/
theorem argVariation_trans {m : ℝ} (ham : a ≤ m) (hmb : m ≤ b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : ∀ u ∈ Set.Icc a b, φ u ≠ 0) :
    argVariation a b φ = argVariation a m φ + argVariation m b φ := by
  have hab : a ≤ b := ham.trans hmb
  obtain ⟨g, hg⟩ := exists_isContLog_of_ne_zero hab hφ h0
  have hsub_am : Set.Icc a m ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hmb
  have hsub_mb : Set.Icc m b ⊆ Set.Icc a b := Set.Icc_subset_Icc ham le_rfl
  have hg_am : IsContLog a m φ g := ⟨hg.1.mono hsub_am, fun u hu => hg.2 u (hsub_am hu)⟩
  have hg_mb : IsContLog m b φ g := ⟨hg.1.mono hsub_mb, fun u hu => hg.2 u (hsub_mb hu)⟩
  rw [argVariation_eq_of_isContLog hab hg, argVariation_eq_of_isContLog ham hg_am,
    argVariation_eq_of_isContLog hmb hg_mb]
  ring

/-- **Reversal.** Traversing `[a, b]` backwards negates the argument variation. -/
theorem argVariation_reverse (hab : a ≤ b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : ∀ u ∈ Set.Icc a b, φ u ≠ 0) :
    argVariation a b (fun u => φ (a + b - u)) = - argVariation a b φ := by
  obtain ⟨g, hg⟩ := exists_isContLog_of_ne_zero hab hφ h0
  have hmap : Set.MapsTo (fun u : ℝ => a + b - u) (Set.Icc a b) (Set.Icc a b) := by
    intro u hu
    simp only [Set.mem_Icc] at hu ⊢
    constructor <;> linarith [hu.1, hu.2]
  have hcont : Continuous (fun u : ℝ => a + b - u) := by fun_prop
  have hg' : IsContLog a b (fun u => φ (a + b - u)) (fun u => g (a + b - u)) := by
    refine ⟨hg.1.comp hcont.continuousOn hmap, fun u hu => hg.2 (a + b - u) (hmap hu)⟩
  rw [argVariation_eq_of_isContLog hab hg', argVariation_eq_of_isContLog hab hg]
  rw [show a + b - b = a by ring, show a + b - a = b by ring]
  ring

/-- **Invariance under endpoint-preserving reparametrisation.** For `σ : [a', b'] → [a, b]`
continuous with `σ a' = a` and `σ b' = b`, and `φ` continuous and nowhere zero on `[a, b]`,
`argVariation a' b' (fun v => φ (σ v)) = argVariation a b φ`. -/
theorem argVariation_comp {a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b')
    {σ : ℝ → ℝ} (hσc : ContinuousOn σ (Set.Icc a' b'))
    (hσmap : Set.MapsTo σ (Set.Icc a' b') (Set.Icc a b))
    (hσa : σ a' = a) (hσb : σ b' = b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : ∀ u ∈ Set.Icc a b, φ u ≠ 0) :
    argVariation a' b' (fun v => φ (σ v)) = argVariation a b φ := by
  obtain ⟨g, hg⟩ := exists_isContLog_of_ne_zero hab hφ h0
  have hg' : IsContLog a' b' (fun v => φ (σ v)) (fun v => g (σ v)) :=
    ⟨hg.1.comp hσc hσmap, fun v hv => hg.2 (σ v) (hσmap hv)⟩
  rw [argVariation_eq_of_isContLog hab' hg', argVariation_eq_of_isContLog hab hg, hσa, hσb]

/-- **Slit-plane evaluation.** If the path stays in the slit plane, the argument variation
is the difference of principal arguments. -/
theorem argVariation_eq_arg_sub_arg (hab : a ≤ b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (hsp : ∀ u ∈ Set.Icc a b, φ u ∈ Complex.slitPlane) :
    argVariation a b φ = (φ b).arg - (φ a).arg := by
  have hlog : IsContLog a b φ (fun u => Complex.log (φ u)) :=
    ⟨hφ.clog hsp, fun u hu => Complex.exp_log (Complex.slitPlane_ne_zero (hsp u hu))⟩
  rw [argVariation_eq_of_isContLog hab hlog, Complex.log_im, Complex.log_im]

/-- `Complex.exp` is injective on any ball of radius `π`. -/
private theorem injOn_exp_ball (z₀ : ℂ) :
    Set.InjOn Complex.exp (Metric.ball z₀ Real.pi) := by
  intro z hz w hw hzw
  have h1 : Complex.exp (z - w) = 1 := by
    rw [Complex.exp_sub, hzw, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hd : ‖z - w‖ < 2 * Real.pi := by
    calc ‖z - w‖ = ‖(z - z₀) - (w - z₀)‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖w - z₀‖ := norm_sub_le _ _
      _ < Real.pi + Real.pi := by
          rw [mem_ball_iff_norm] at hz hw; exact add_lt_add hz hw
      _ = 2 * Real.pi := by ring
  have him : (z - w).im = 2 * Real.pi * n := by
    rw [hn]; simp only [Complex.mul_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  have hbound : |2 * Real.pi * (n : ℝ)| ≤ ‖z - w‖ := him ▸ Complex.abs_im_le_norm _
  have hn0 : n = 0 := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hbound
    have : |n| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(n : ℝ)| < 1)
    have := abs_lt.mp this; omega
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul] at hn
  exact sub_eq_zero.mp hn

/-- **A continuous logarithm is a primitive of `φ'/φ`.** If `φ` is differentiable at an
interior point `u₀` of `[a, b]` with derivative `φ'`, then any continuous logarithm `g` of
`φ` is differentiable there with `g'(u₀) = φ'/φ(u₀)`. -/
theorem IsContLog.hasDerivAt {φ g : ℝ → ℂ} (hg : IsContLog a b φ g)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo a b) {φ' : ℂ} (hφ' : HasDerivAt φ φ' u₀) :
    HasDerivAt g (φ' / φ u₀) u₀ := by
  have hu₀I : u₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hu₀
  have hw₀ : φ u₀ ≠ 0 := hg.ne_zero hu₀I
  -- choose a rotation `r ∈ {1, -1}` bringing `φ u₀` into the slit plane
  obtain ⟨r, hr0, hrsp⟩ : ∃ r : ℂ, r ≠ 0 ∧ r * φ u₀ ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hw₀ with h | h
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using h⟩
  -- the explicit slit-plane branch `L` and its derivative
  set L : ℝ → ℂ := fun u => Complex.log (r * φ u) - Complex.log r with hL_def
  have hL : HasDerivAt L (φ' / φ u₀) u₀ := by
    have h3 := ((Complex.hasDerivAt_log hrsp).comp u₀ (hφ'.const_mul r)).sub_const (Complex.log r)
    rw [inv_mul_eq_div, mul_div_mul_left _ _ hr0] at h3
    exact h3
  -- `L` exponentiates to `φ` wherever `r * φ` stays in the slit plane
  have hLexp : ∀ u, r * φ u ∈ Complex.slitPlane → Complex.exp (L u) = φ u := by
    intro u hu
    rw [hL_def, Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero hu),
      Complex.exp_log hr0, mul_comm, mul_div_assoc, div_self hr0, mul_one]
  -- neighbourhoods: `r * φ` stays in the slit plane, and `Icc a b` is a neighbourhood of `u₀`
  have hφc : ContinuousAt φ u₀ := hφ'.continuousAt
  have hIccnhds : Set.Icc a b ∈ 𝓝 u₀ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu₀) Set.Ioo_subset_Icc_self
  have hgc : ContinuousAt g u₀ := hg.1.continuousAt hIccnhds
  have hsp_nhds : ∀ᶠ u in 𝓝 u₀, r * φ u ∈ Complex.slitPlane :=
    (hφc.const_mul r).eventually_mem (Complex.isOpen_slitPlane.mem_nhds hrsp)
  -- both `g` and `L + k₀` exponentiate to `φ` and tend to `g u₀`, so they agree near `u₀`
  set k₀ : ℂ := g u₀ - L u₀ with hk₀
  have hLkval : L u₀ + k₀ = g u₀ := by rw [hk₀]; ring
  have hLkc : ContinuousAt (fun u => L u + k₀) u₀ := hL.continuousAt.add continuousAt_const
  have hg_ball : ∀ᶠ u in 𝓝 u₀, g u ∈ Metric.ball (g u₀) Real.pi :=
    hgc.eventually_mem (Metric.ball_mem_nhds _ Real.pi_pos)
  have hLk_ball : ∀ᶠ u in 𝓝 u₀, (fun u => L u + k₀) u ∈ Metric.ball (g u₀) Real.pi := by
    apply hLkc.eventually_mem
    apply Metric.isOpen_ball.mem_nhds
    show L u₀ + k₀ ∈ Metric.ball (g u₀) Real.pi
    rw [hLkval]; exact Metric.mem_ball_self Real.pi_pos
  have hg_exp : ∀ᶠ u in 𝓝 u₀, Complex.exp (g u) = φ u := by
    filter_upwards [hIccnhds] with u hu using hg.2 u hu
  have hexpk : Complex.exp k₀ = 1 := by
    rw [hk₀, Complex.exp_sub, hg.2 u₀ hu₀I, hLexp u₀ hrsp, div_self hw₀]
  have hev : g =ᶠ[𝓝 u₀] (fun u => L u + k₀) := by
    filter_upwards [hg_ball, hLk_ball, hg_exp, hsp_nhds] with u hu1 hu2 hu3 hu4
    apply injOn_exp_ball (g u₀) hu1 hu2
    rw [hu3]
    simp only [Complex.exp_add, hLexp u hu4, hexpk, mul_one]
  exact (hL.add_const k₀).congr_of_eventuallyEq hev

/-- **Logarithmic-derivative integral formula.** If `φ` is nowhere zero and continuously
differentiable on `[a, b]` with derivative `φ'`, then the argument variation is the
imaginary part of the integral of the logarithmic derivative `φ'/φ`. -/
theorem argVariation_eq_im_integral (hab : a ≤ b) {φ φ' : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc a b)) (h0 : ∀ u ∈ Set.Icc a b, φ u ≠ 0)
    (hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt φ (φ' u) u)
    (hint : ContinuousOn (fun u => φ' u / φ u) (Set.Icc a b)) :
    argVariation a b φ = (∫ u in a..b, φ' u / φ u).im := by
  obtain ⟨g, hg⟩ := exists_isContLog_of_ne_zero hab hφ h0
  have hgderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt g (φ' u / φ u) u :=
    fun u hu => hg.hasDerivAt hu (hderiv u hu)
  have hftc : ∫ u in a..b, φ' u / φ u = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hg.1
      (fun u hu => (hgderiv u hu).hasDerivWithinAt) (hint.intervalIntegrable_of_Icc hab)
  rw [argVariation_eq_of_isContLog hab hg, hftc, Complex.sub_im]

/-- The affine segment from `z₀` to `z₁`, parametrised over `[0, 1]`. -/
noncomputable def lineSeg (z₀ z₁ : ℂ) (u : ℝ) : ℂ := z₀ + (u : ℂ) * (z₁ - z₀)

/-- The segment starts at `z₀`. -/
@[simp] theorem lineSeg_zero (z₀ z₁ : ℂ) : lineSeg z₀ z₁ 0 = z₀ := by simp [lineSeg]

/-- The segment ends at `z₁`. -/
@[simp] theorem lineSeg_one (z₀ z₁ : ℂ) : lineSeg z₀ z₁ 1 = z₁ := by
  simp only [lineSeg, Complex.ofReal_one, one_mul]; ring

/-- The real part along the segment. -/
theorem lineSeg_re (z₀ z₁ : ℂ) (u : ℝ) :
    (lineSeg z₀ z₁ u).re = z₀.re + u * (z₁.re - z₀.re) := by
  simp [lineSeg, Complex.add_re, Complex.mul_re, Complex.sub_re]

/-- The imaginary part along the segment. -/
theorem lineSeg_im (z₀ z₁ : ℂ) (u : ℝ) :
    (lineSeg z₀ z₁ u).im = z₀.im + u * (z₁.im - z₀.im) := by
  simp [lineSeg, Complex.add_im, Complex.mul_im, Complex.sub_im]

/-- The segment is continuous in its parameter. -/
theorem continuous_lineSeg (z₀ z₁ : ℂ) : Continuous (lineSeg z₀ z₁) := by
  unfold lineSeg; fun_prop

/-- Subtracting a constant `c` from the segment shifts both endpoints by `c`. -/
theorem lineSeg_sub_const (z₀ z₁ c : ℂ) :
    (fun u => lineSeg z₀ z₁ u - c) = lineSeg (z₀ - c) (z₁ - c) := by
  funext u; simp only [lineSeg]; ring

end MercuriSource14

/- Source module Zeta.Theta. -/
section MercuriSource15

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel theta function, `S(T)`, and the polynomial argument

The analytic ingredients of the exact Riemann–von Mangoldt formula `N(T) = θ(T)/π + 1 + S(T)`,
built from the continuous argument variation `argVariation` of
`Zeta/Analysis/Complex/ArgVariation.lean` along the contour `L_T : 2 → 2 + iT → ½ + iT`.

## Main definitions

- `argVariationContourL`: the argument variation `Δ_{L_T} arg f` along `L_T`.
- `riemannSiegelTheta`: the Riemann–Siegel theta function `θ(T)`.
- `argZeta`: the function `S(T) = (1/π) Δ_{L_T} arg ζ`.

## Main results

- `argVariation_const`: the argument variation of a nonzero constant is `0`.
- `argVariation_poly_L`: along `L_T` the polynomial factor `½ s (s - 1)` has argument
  variation `π`.
-/

open Complex

namespace Complex

/-- For `z` in the upper half plane, `arg z + arg (-conj z) = π`. -/
theorem arg_add_arg_neg_conj {z : ℂ} (hz : 0 < z.im) :
    z.arg + (-(starRingEnd ℂ z)).arg = Real.pi := by
  have hpi : z.arg ≠ Real.pi := fun h ↦ hz.ne' (Complex.arg_eq_pi_iff.mp h).2
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hz), Complex.arg_conj,
    ite_eq_right hpi]
  ring

end Complex

variable {a b : ℝ}

/-- The argument variation of a nonzero constant is `0`. -/
theorem argVariation_const (hab : a ≤ b) {c : ℂ} (hc : c ≠ 0) :
    argVariation a b (fun _ ↦ c) = 0 := by
  rw [argVariation_eq_of_isContLog hab
    (g := fun _ ↦ Complex.log c) ⟨continuousOn_const, fun _ _ ↦ Complex.exp_log hc⟩]
  ring

/-- Argument variation along an affine segment that stays in the slit plane is the
difference of the principal arguments of the endpoints. -/
theorem argVariation_lineSeg {z₀ z₁ : ℂ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg z₀ z₁ u ∈ Complex.slitPlane) :
    argVariation 0 1 (lineSeg z₀ z₁) = z₁.arg - z₀.arg := by
  simpa using
    argVariation_eq_arg_sub_arg zero_le_one (continuous_lineSeg z₀ z₁).continuousOn h

/-- The argument variation `Δ_{L_T} arg f` of `f` along the contour `L_T : 2 → 2 + iT → ½ + iT`,
the sum of the variations over its two affine segments. -/
noncomputable def argVariationContourL (f : ℂ → ℂ) (T : ℝ) : ℝ :=
  argVariation 0 1 (fun u ↦ f (lineSeg 2 (2 + Complex.I * T) u)) +
    argVariation 0 1 (fun u ↦ f (lineSeg (2 + Complex.I * T) (1 / 2 + Complex.I * T) u))

/-- The **Riemann–Siegel theta function**
`θ(T) = Δ_{γ_Γ} arg Γ − (T/2) log π`, where `γ_Γ(u) = ¼ + iu/2` is the vertical segment
from `¼` to `¼ + iT/2`, on which `Γ ≠ 0`. -/
noncomputable def riemannSiegelTheta (T : ℝ) : ℝ :=
  argVariation 0 T (fun u ↦ Complex.Gamma (1 / 4 + Complex.I * (u / 2))) -
    (T / 2) * Real.log Real.pi

/-- The function **`S(T) = (1/π) Δ_{L_T} arg ζ`**, the continuous variation of `arg ζ`
along `L_T : 2 → 2 + iT → ½ + iT`. -/
noncomputable def argZeta (T : ℝ) : ℝ := (1 / Real.pi) * argVariationContourL riemannZeta T

/-- The argument variation of the polynomial factor `½ s (s - 1)` over a single affine
segment that, together with its translate by `1`, stays in the slit plane. -/
theorem argVariation_poly_seg {z₀ z₁ : ℂ}
    (hs : ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg z₀ z₁ u ∈ Complex.slitPlane)
    (hs1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg (z₀ - 1) (z₁ - 1) u ∈ Complex.slitPlane) :
    argVariation 0 1 (fun u ↦ (1 / 2) * (lineSeg z₀ z₁ u * (lineSeg z₀ z₁ u - 1)))
      = (z₁.arg - z₀.arg) + ((z₁ - 1).arg - (z₀ - 1).arg) := by
  have hc2 : (1 / 2 : ℂ) ≠ 0 := one_div_ne_zero two_ne_zero
  have hsub : (fun u ↦ lineSeg z₀ z₁ u - 1) = lineSeg (z₀ - 1) (z₁ - 1) :=
    lineSeg_sub_const z₀ z₁ 1
  have hcont : ContinuousOn (lineSeg z₀ z₁) (Set.Icc (0 : ℝ) 1) :=
    (continuous_lineSeg z₀ z₁).continuousOn
  have hcont1 : ContinuousOn (fun u ↦ lineSeg z₀ z₁ u - 1) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_lineSeg z₀ z₁).sub continuous_const).continuousOn
  have h0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg z₀ z₁ u ≠ 0 :=
    fun u hu ↦ Complex.slitPlane_ne_zero (hs u hu)
  have h1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg z₀ z₁ u - 1 ≠ 0 := fun u hu ↦ by
    rw [congrFun hsub u]; exact Complex.slitPlane_ne_zero (hs1 u hu)
  change argVariation 0 1
    ((fun _ ↦ (1 / 2 : ℂ)) * (lineSeg z₀ z₁ * fun u ↦ lineSeg z₀ z₁ u - 1)) = _
  rw [argVariation_mul zero_le_one continuousOn_const (fun _ _ ↦ hc2) (hcont.mul hcont1)
        (fun u hu ↦ mul_ne_zero (h0 u hu) (h1 u hu)),
    argVariation_const zero_le_one hc2, zero_add,
    argVariation_mul zero_le_one hcont h0 hcont1 h1,
    argVariation_lineSeg hs, hsub, argVariation_lineSeg hs1]

/-- Argument of the polynomial factor: for `T > 0`, `Δ_{L_T} arg (½ s (s - 1)) = π`. -/
theorem argVariation_poly_L {T : ℝ} (hT : 0 < T) :
    argVariationContourL (fun s ↦ (1 / 2) * (s * (s - 1))) T = Real.pi := by
  -- slit-plane membership via a constant real part `> 0` …
  have memRe : ∀ {z₀ z₁ : ℂ} {r : ℝ}, 0 < r → z₀.re = r → z₁.re = r →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg z₀ z₁ u ∈ Complex.slitPlane :=
    fun hr h0 h1 u _ ↦ Complex.mem_slitPlane_iff.2 <| .inl <| by
      rw [lineSeg_re, h0, h1]; simpa using hr
  -- … or via a constant nonzero imaginary part
  have memIm : ∀ {z₀ z₁ : ℂ} {y : ℝ}, y ≠ 0 → z₀.im = y → z₁.im = y →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, lineSeg z₀ z₁ u ∈ Complex.slitPlane :=
    fun hy h0 h1 u _ ↦ Complex.mem_slitPlane_iff.2 <| .inr <| by
      rw [lineSeg_im, h0, h1]; simpa using hy
  simp only [argVariationContourL]
  rw [argVariation_poly_seg (memRe (r := 2) two_pos (by norm_num) (by simp))
        (memRe (r := 1) one_pos (by norm_num) (by norm_num)),
      argVariation_poly_seg (memIm (y := T) hT.ne' (by simp) (by simp))
        (memIm (y := T) hT.ne' (by simp) (by simp))]
  -- evaluate the boundary arguments and telescope
  have hzsub : (1 / 2 + Complex.I * (T : ℂ)) - 1 =
      -(starRingEnd ℂ (1 / 2 + Complex.I * (T : ℂ))) := by
    norm_num [Complex.ext_iff]
  have hz_im : (0 : ℝ) < (1 / 2 + Complex.I * (T : ℂ)).im := by simpa using hT
  rw [hzsub, Complex.ofNat_arg, show (2 : ℂ) - 1 = 1 by norm_num, Complex.arg_one]
  linarith [arg_add_arg_neg_conj hz_im]

end MercuriSource15

/- Source module Zeta.Gamma.HalfPlane. -/
section MercuriSource16

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# `Γ` and `ψ` on the right half-plane

Regularity of `Complex.Gamma` and `ψ = Complex.digamma = logDeriv Γ` on the open right half-plane
`{z : ℂ | 0 < z.re}`, in the half-plane forms mathlib does not provide.

## Main results

* `Complex.ne_neg_natCast_of_re_pos`: the pole-avoidance side condition;
* `Complex.differentiableAt_Gamma_of_re_pos`, `Complex.differentiableOn_Gamma_re_pos`,
  `Complex.analyticOnNhd_Gamma_re_pos`: regularity of `Γ` on `{0 < re}`;
* `Complex.differentiableOn_digamma_re_pos`, `Complex.differentiableAt_digamma`:
  regularity of `ψ` on `{0 < re}`;
* `Complex.isPreconnected_re_pos`: the half-plane itself.
-/

namespace Complex

/-- A complex number with positive real part is never a non-positive integer. -/
theorem ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  rintro rfl; exact absurd hz (by simp)

/-- `Γ` is differentiable at every point of the right half-plane. -/
theorem differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z :=
  Complex.differentiableAt_Gamma z (ne_neg_natCast_of_re_pos hz)

/-- The right half-plane is preconnected (indeed convex). -/
theorem isPreconnected_re_pos : IsPreconnected {z : ℂ | 0 < z.re} :=
  (convex_halfSpace_re_gt 0).isPreconnected

/-- `Complex.Gamma` is holomorphic on the right half-plane. -/
theorem differentiableOn_Gamma_re_pos : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ (differentiableAt_Gamma_of_re_pos hz).differentiableWithinAt

/-- `Complex.Gamma` is analytic on (a neighbourhood of each point of) the right half-plane. -/
theorem analyticOnNhd_Gamma_re_pos : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
  differentiableOn_Gamma_re_pos.analyticOnNhd (isOpen_re_gt 0)

/-- `Complex.digamma = Γ'/Γ` is holomorphic on the right half-plane. -/
theorem differentiableOn_digamma_re_pos :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  rw [Complex.digamma_def]
  exact (differentiableOn_Gamma_re_pos.deriv (isOpen_re_gt 0)).div differentiableOn_Gamma_re_pos
    fun _ hz ↦ Complex.Gamma_ne_zero_of_re_pos hz

/-- On the right half-plane `{Re > 0}`,
`ψ = Complex.digamma` is complex-differentiable. -/
theorem differentiableAt_digamma {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.digamma s :=
  (differentiableOn_digamma_re_pos.analyticOnNhd (isOpen_re_gt 0) s hs).differentiableAt

end Complex

end MercuriSource16

/- Source module Zeta.RiemannXi. -/
section MercuriSource17

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann ξ function

The entire completion `ξ(s) = ½ s (s - 1) Λ(s)` of `ζ`, with `Λ = completedRiemannZeta`.
It is defined through the entire normalisation `Λ₀ = completedRiemannZeta₀`, since the literal
expression does not extend continuously through Lean's junk values at the poles `s = 0, 1`.

## Main definitions

- `riemannXi`: the Riemann ξ function.

## Main results

- `riemannXi_eq_mul_completedRiemannZeta`: away from `s = 0, 1`, `ξ(s) = ½ s (s - 1) Λ(s)`.
- `differentiable_riemannXi`, `analyticOnNhd_riemannXi`: `ξ` is entire.
- `riemannXi_one_sub`: the functional equation `ξ(1 - s) = ξ(s)`.
- `riemannXi_conj`: the conjugation symmetry `ξ(conj s) = conj (ξ s)`.
- `riemannXi_eq_zero_iff`: on the critical strip `0 < Re s < 1`, `ξ(s) = 0 ↔ ζ(s) = 0`.
- `meromorphicOrderAt_riemannXi_eq_riemannZeta`: on the critical strip the meromorphic orders
  of `ξ` and `ζ` agree.
- `Complex.analyticAt_Gammaℝ`, `completedRiemannZeta₀_conj`: conjugation
  symmetry and analyticity of the underlying completed-zeta objects.
-/

open Complex

namespace Complex

/-- The real Gamma factor `Γ_ℝ(s) = π^{-s/2} Γ(s/2)` is analytic on the right half-plane
`Re s > 0`. -/
theorem analyticAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (Complex.isOpen_re_gt 0) s hs
  have hz2 : 0 < (z / 2).re := by
    have hz0 : (0 : ℝ) < z.re := hz
    rw [div_ofNat_re]; linarith
  exact (DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
    (Or.inl (by exact_mod_cast Real.pi_ne_zero)) |>.mul
      ((Complex.differentiableAt_Gamma_of_re_pos hz2).comp z
        (differentiableAt_id.div_const 2))).differentiableWithinAt

/-- The real Gamma factor `Γ_ℝ` is non-vanishing off the real axis. -/
theorem Gammaℝ_ne_zero_of_im_ne_zero {s : ℂ} (h : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  rw [Ne, Gammaℝ_eq_zero_iff]
  rintro ⟨n, rfl⟩
  simp at h

end Complex

/-- The completed zeta factors as `Λ(s) = ζ(s) Γ_ℝ(s)` wherever `s ≠ 0` and `Γ_ℝ(s) ≠ 0`. -/
private theorem completedRiemannZeta_eq_riemannZeta_mul_Gammaℝ {s : ℂ} (hs : s ≠ 0)
    (hΓ : Gammaℝ s ≠ 0) : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
  rw [riemannZeta_def_of_ne_zero hs, div_mul_cancel₀ _ hΓ]

/-- Conjugation symmetry of the entire completed zeta `Λ₀`, in the form
`conj (Λ₀(conj s)) = Λ₀(s)`. -/
private theorem conj_completedRiemannZeta₀_conj (s : ℂ) :
    starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ s)) = completedRiemannZeta₀ s := by
  have hd : Differentiable ℂ fun z ↦ starRingEnd ℂ (completedRiemannZeta₀ (starRingEnd ℂ z)) :=
    fun z ↦ by
      simpa [Function.comp_def] using
        (differentiable_completedZeta₀ (starRingEnd ℂ z)).conj_conj
  refine (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_completedZeta₀.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (Set.mem_univ 2) ?_ (Set.mem_univ s)
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Complex.re ⁻¹' Set.Ioi 1,
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num), fun t ht ↦ ?_⟩
  have ht : 1 < t.re := ht
  have htc : 1 < (starRingEnd ℂ t).re := by rwa [conj_re]
  have ht0 : t ≠ 0 := fun h ↦ by norm_num [h] at ht
  have htc0 : starRingEnd ℂ t ≠ 0 := by simpa using ht0
  have hΓc : Gammaℝ (starRingEnd ℂ t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hΓt : Gammaℝ t ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have e (X : ℂ) : completedRiemannZeta₀ X = completedRiemannZeta X + 1 / X + 1 / (1 - X) := by
    linear_combination -completedRiemannZeta_eq X
  simp only [e, completedRiemannZeta_eq_riemannZeta_mul_Gammaℝ htc0 hΓc,
    completedRiemannZeta_eq_riemannZeta_mul_Gammaℝ ht0 hΓt, map_add, map_mul, map_div₀, map_one,
    map_sub, riemannZeta_conj, Gammaℝ_conj, conj_conj]

/-- Conjugation symmetry of the entire completed zeta `Λ₀`: `Λ₀(conj s) = conj (Λ₀ s)`. -/
theorem completedRiemannZeta₀_conj (s : ℂ) :
    completedRiemannZeta₀ (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta₀ s) := by
  rw [← conj_completedRiemannZeta₀_conj s, conj_conj]

/-- **The Riemann ξ function** `ξ(s) = ½ s (s - 1) Λ(s)`, in the manifestly entire form
`ξ(s) = ½ s (s - 1) Λ₀(s) + ½`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2) * (s * (s - 1)) * completedRiemannZeta₀ s + 1 / 2

/-- Away from the poles `s = 0, 1` of `Λ`, the ξ function is `½ s (s - 1) Λ(s)`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) :
    riemannXi s = (1 / 2) * (s * (s - 1)) * completedRiemannZeta s := by
  have h₁ : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs₁)
  rw [riemannXi, completedRiemannZeta_eq]
  field_simp
  ring

/-- The Riemann ξ function is entire. -/
theorem differentiable_riemannXi : Differentiable ℂ riemannXi :=
  (((differentiable_id.mul (differentiable_id.sub_const 1)).const_mul (1 / 2)).mul
    differentiable_completedZeta₀).add_const (1 / 2)

/-- The Riemann ξ function is analytic on a neighbourhood of every point. -/
theorem analyticOnNhd_riemannXi : AnalyticOnNhd ℂ riemannXi Set.univ :=
  differentiable_riemannXi.differentiableOn.analyticOnNhd isOpen_univ

/-- The functional equation for ξ: `ξ(1 - s) = ξ(s)`. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  simp only [riemannXi, completedRiemannZeta₀_one_sub]
  ring

/-- The value of ξ at the pole `s = 0` of `Λ`. -/
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by simp [riemannXi]

/-- The value of ξ at the pole `s = 1` of `Λ`. -/
theorem riemannXi_one : riemannXi 1 = 1 / 2 := by simp [riemannXi]

/-- Conjugation symmetry of the Riemann ξ function: `ξ(conj s) = conj (ξ s)`. -/
theorem riemannXi_conj (s : ℂ) : riemannXi (starRingEnd ℂ s) = starRingEnd ℂ (riemannXi s) := by
  simp [riemannXi, completedRiemannZeta₀_conj, map_ofNat]

/-- Away from the poles `s = 0, 1` of `Λ`, with `Γ_ℝ(s) ≠ 0`, ξ factors as the prefactor
`½ s (s - 1) Γ_ℝ(s)` times ζ. -/
theorem riemannXi_eq_prefactor_mul {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hΓ : Gammaℝ s ≠ 0) :
    riemannXi s = (1 / 2) * (s * (s - 1)) * Gammaℝ s * riemannZeta s := by
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1,
    completedRiemannZeta_eq_riemannZeta_mul_Gammaℝ hs0 hΓ]
  ring

/-- Points of the critical strip `0 < Re s < 1` avoid the poles `0` and `1` of `Λ`. -/
private theorem ne_zero_and_ne_one {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : s ≠ 0 ∧ s ≠ 1 :=
  ⟨fun h ↦ by simp [h] at h0, fun h ↦ by simp [h] at h1⟩

/-- On the critical strip `0 < Re s < 1`, ξ factors as the analytic non-vanishing prefactor
`½ s (s - 1) Γ_ℝ(s)` times ζ. -/
private theorem riemannXi_eq_prefactor_mul_riemannZeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannXi s = (1 / 2) * (s * (s - 1)) * Gammaℝ s * riemannZeta s :=
  riemannXi_eq_prefactor_mul (ne_zero_and_ne_one h0 h1).1 (ne_zero_and_ne_one h0 h1).2
    (Gammaℝ_ne_zero_of_re_pos h0)

/-- **The non-vanishing of the ξ prefactor `½ s (s - 1) Γ_ℝ(s)`**, under exactly the hypotheses
of the factorisation `riemannXi_eq_prefactor_mul`. -/
theorem prefactor_ne_zero_of {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hΓ : Gammaℝ s ≠ 0) :
    (1 / 2 : ℂ) * (s * (s - 1)) * Gammaℝ s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))) hΓ

/-- The non-vanishing of the strip prefactor `½ s (s - 1) Γ_ℝ(s)`. -/
private theorem prefactor_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    (1 / 2 : ℂ) * (s * (s - 1)) * Gammaℝ s ≠ 0 :=
  prefactor_ne_zero_of (ne_zero_and_ne_one h0 h1).1 (ne_zero_and_ne_one h0 h1).2
    (Gammaℝ_ne_zero_of_re_pos h0)

/-- **Zeros of ξ on the critical strip are exactly the zeros of ζ.** -/
theorem riemannXi_eq_zero_iff {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannXi s = 0 ↔ riemannZeta s = 0 := by
  rw [riemannXi_eq_prefactor_mul_riemannZeta h0 h1, mul_eq_zero,
    or_iff_right (prefactor_ne_zero h0 h1)]

/-- **The order of ξ agrees with the order of ζ on the critical strip.** -/
theorem meromorphicOrderAt_riemannXi_eq_riemannZeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    meromorphicOrderAt riemannXi s = meromorphicOrderAt riemannZeta s := by
  have hU : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (Complex.isOpen_re_gt 0).inter (isOpen_lt continuous_re continuous_const)
  have heq : riemannXi =ᶠ[nhds s]
      (fun z : ℂ ↦ (1 / 2) * (z * (z - 1)) * Gammaℝ z) * riemannZeta := by
    filter_upwards [hU.mem_nhds ⟨h0, h1⟩] with z hz
    simpa only [Pi.mul_apply] using riemannXi_eq_prefactor_mul_riemannZeta hz.1 hz.2
  rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds)]
  exact meromorphicOrderAt_mul_of_ne_zero
    ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * (z * (z - 1))) s).mul
      (analyticAt_Gammaℝ h0)) (prefactor_ne_zero h0 h1)

end MercuriSource17

/- Source module Zeta.Gamma.LogGammaBranch. -/
section MercuriSource18

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# A holomorphic branch of `log Γ` on the right half-plane

A holomorphic branch of `log Γ` on `{z : ℂ | 0 < z.re}`, which mathlib does not provide.

## Main definitions

* `Complex.logGamma`: the holomorphic branch of `log Γ` on `{z : ℂ | 0 < z.re}`, normalised so
  that `logGamma 1 = 0`.

## Main results

* `Complex.hasDerivAt_logGamma`: `(log Γ)' = digamma` on the right half-plane;
* `Complex.cexp_logGamma`: `exp (log Γ w) = Γ w`;
* `Complex.logGamma_ofReal`: on the positive real axis it agrees with `Real.log (Real.Gamma x)`;
* `Complex.logGamma_add_one`: the functional equation `log Γ (z+1) = Log z + log Γ z`;
* `Complex.logGamma_eq_sub_sum_log_add`: the exact integer shift.
-/

open Filter Topology Set
open scoped ComplexConjugate Real Nat

namespace Complex

/-- An (arbitrary) holomorphic primitive of `Complex.digamma` on the right half-plane. -/
noncomputable def logGammaAux : ℂ → ℂ :=
  Classical.choose (Convex.exists_forall_hasDerivWithinAt (convex_halfSpace_re_gt 0)
    differentiableOn_digamma_re_pos)

private lemma logGammaAux_hasDerivWithinAt {w : ℂ} (hw : 0 < w.re) :
    HasDerivWithinAt logGammaAux (Complex.digamma w) {z : ℂ | 0 < z.re} w :=
  Classical.choose_spec (Convex.exists_forall_hasDerivWithinAt (convex_halfSpace_re_gt 0)
    differentiableOn_digamma_re_pos) w hw

/-- The holomorphic branch of `log Γ` on the right half-plane `{z : ℂ | 0 < z.re}`, normalised so
that `logGamma 1 = 0`. -/
noncomputable def logGamma (w : ℂ) : ℂ := logGammaAux w - logGammaAux 1

/-- The branch is normalised: `log Γ 1 = 0`. -/
@[simp]
theorem logGamma_one : logGamma 1 = 0 := sub_self _

/-- The defining property of the branch: its derivative is the digamma function. -/
theorem hasDerivAt_logGamma {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt logGamma (Complex.digamma w) w :=
  ((logGammaAux_hasDerivWithinAt hw).hasDerivAt ((isOpen_re_gt 0).mem_nhds hw)).sub_const
    (logGammaAux 1)

/-- `exp (log Γ w) = Γ w` on the right half-plane. -/
theorem cexp_logGamma {w : ℂ} (hw : 0 < w.re) :
    Complex.exp (logGamma w) = Complex.Gamma w := by
  have hf : DifferentiableOn ℂ (fun z ↦ Complex.exp (logGamma z)) {z : ℂ | 0 < z.re} :=
    fun z hz ↦ ((hasDerivAt_logGamma hz).cexp).differentiableAt.differentiableWithinAt
  have hfn : ∀ z ∈ {z : ℂ | 0 < z.re}, Complex.exp (logGamma z) ≠ 0 :=
    fun z _ ↦ Complex.exp_ne_zero _
  have hlog : EqOn (logDeriv (fun z ↦ Complex.exp (logGamma z)))
      (logDeriv Complex.Gamma) {z : ℂ | 0 < z.re} := by
    intro z hz
    have hd : deriv (fun z ↦ Complex.exp (logGamma z)) z
        = Complex.exp (logGamma z) * Complex.digamma z :=
      ((hasDerivAt_logGamma hz).cexp).deriv
    rw [logDeriv_apply, logDeriv_apply, hd, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one, Complex.digamma_def, logDeriv_apply]
  obtain ⟨c, -, hce⟩ := (logDeriv_eqOn_iff hf differentiableOn_Gamma_re_pos (isOpen_re_gt 0)
    isPreconnected_re_pos (fun _ hz ↦ Complex.Gamma_ne_zero_of_re_pos hz) hfn).mp hlog
  have hc1 : c = 1 := by
    simpa [logGamma_one, Complex.Gamma_one, Pi.smul_apply, smul_eq_mul]
      using (hce (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})).symm
  simpa [Pi.smul_apply, smul_eq_mul, hc1] using hce (show w ∈ {z : ℂ | 0 < z.re} from hw)

/-- The digamma function commutes with complex conjugation, on all of `ℂ`. -/
theorem digamma_conj (s : ℂ) :
    Complex.digamma (conj s) = conj (Complex.digamma s) := by
  have hΓeq : (conj ∘ Complex.Gamma ∘ conj) = Complex.Gamma := by
    funext z; simp [Function.comp, Complex.Gamma_conj]
  have hderiv : deriv Complex.Gamma (conj s) = conj (deriv Complex.Gamma s) := by
    simpa using congrArg conj (congrFun (by rw [← deriv_conj_conj, hΓeq] :
      conj ∘ deriv Complex.Gamma ∘ conj = deriv Complex.Gamma) s)
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hderiv, Complex.Gamma_conj, map_div₀]

/-- On the positive real axis the branch is real-valued. -/
theorem logGamma_im_ofReal {x : ℝ} (hx : 0 < x) :
    (logGamma (x : ℂ)).im = 0 := by
  have hψderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ (logGamma (u : ℂ)).im) 0 t := by
    intro t ht
    have htre : 0 < ((t : ℂ)).re := by simpa using ht
    have hc : HasDerivAt (fun u : ℝ ↦ logGamma (u : ℂ)) (Complex.digamma (t : ℂ)) t :=
      (hasDerivAt_logGamma htre).comp_ofReal
    have him : HasDerivAt (fun u : ℝ ↦ Complex.imCLM (logGamma (u : ℂ)))
        (Complex.imCLM (Complex.digamma (t : ℂ))) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
    have hreal : (Complex.digamma (t : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp <| by
        simpa [Complex.conj_ofReal] using (digamma_conj (t : ℂ)).symm
    simpa only [Complex.imCLM_apply, hreal] using him
  simpa [Complex.ofReal_one] using isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun u hu ↦ (hψderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hψderiv u hu).deriv) hx (mem_Ioi.mpr one_pos)

/-- The branch agrees with the real `log Γ` on the positive real axis. -/
theorem logGamma_ofReal {x : ℝ} (hx : 0 < x) :
    logGamma (x : ℂ) = (Real.log (Real.Gamma x) : ℂ) := by
  have hre : Complex.exp (logGamma (x : ℂ)) = (Real.Gamma x : ℂ) := by
    rw [cexp_logGamma (by simpa using hx), Complex.Gamma_ofReal]
  have hreal : logGamma (x : ℂ) = ((logGamma (x : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [logGamma_im_ofReal hx]
  rw [hreal, ← Complex.ofReal_exp] at hre
  have hlog : (logGamma (x : ℂ)).re = Real.log (Real.Gamma x) := by
    rw [← Complex.ofReal_injective hre, Real.log_exp]
  rw [hreal, hlog]

/-- Functional equation of the branch: `log Γ (z + 1) = Log z + log Γ z` for `Re z > 0`, where
`Log` is the principal complex logarithm. -/
theorem logGamma_add_one {z : ℂ} (hz : 0 < z.re) :
    logGamma (z + 1) = Complex.log z + logGamma z := by
  set S : Set ℂ := {w : ℂ | 0 < w.re} with hS
  set k : ℂ → ℂ := fun v ↦ logGamma (v + 1) - Complex.log v - logGamma v with hk
  have hopen : IsOpen S := isOpen_re_gt 0
  have hpre : IsPreconnected S := isPreconnected_re_pos
  -- the difference `k` has vanishing derivative on the right half-plane
  have hderiv : ∀ w ∈ S, HasDerivAt k 0 w := by
    intro w hw
    have hw' : (0 : ℝ) < w.re := hw
    have hw1 : 0 < (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw')
    have hd1 : HasDerivAt (fun v : ℂ ↦ logGamma (v + 1)) (Complex.digamma (w + 1)) w := by
      have := (hasDerivAt_logGamma hw1).comp w ((hasDerivAt_id w).add_const 1)
      simpa [Function.comp_def] using this
    have hd2 : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hslit
    have hd3 : HasDerivAt logGamma (Complex.digamma w) w := hasDerivAt_logGamma hw'
    have hval : Complex.digamma (w + 1) - w⁻¹ - Complex.digamma w = 0 := by
      rw [Complex.digamma_apply_add_one w (ne_neg_natCast_of_re_pos hw')]; ring
    have hkd := (hd1.sub hd2).sub hd3
    rwa [hval] at hkd
  have hfderiv : S.EqOn (fderiv ℂ k) 0 :=
    fun w hw ↦ by simpa using (hderiv w hw).hasFDerivAt.fderiv
  have hdiff : DifferentiableOn ℂ k S :=
    fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt
  have h1mem : (1 : ℂ) ∈ S := by rw [hS]; simp
  have hzmem : z ∈ S := hz
  have hconst := hopen.is_const_of_fderiv_eq_zero hpre hdiff hfderiv hzmem h1mem
  have hk1 : k 1 = 0 := by
    simp only [hk, Complex.log_one, logGamma_one, sub_zero]
    rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, logGamma_ofReal (by norm_num),
      Real.Gamma_two, Real.log_one, Complex.ofReal_zero]
  rw [hk1] at hconst
  simp only [hk] at hconst
  linear_combination hconst

/-- Exact integer shift of the branch. For `Re w > 0` and `N : ℕ`,
`log Γ w = log Γ (w + N) - ∑_{j=0}^{N-1} Log (w + j)`. -/
theorem logGamma_eq_sub_sum_log_add {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    logGamma w
      = logGamma (w + N) - ∑ j ∈ Finset.range N, Complex.log (w + j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hwn : 0 < (w + (n : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hstep : logGamma (w + ((n + 1 : ℕ) : ℂ))
        = Complex.log (w + n) + logGamma (w + n) := by
      rw [show w + ((n + 1 : ℕ) : ℂ) = (w + (n : ℂ)) + 1 by push_cast; ring,
        logGamma_add_one hwn]
    rw [Finset.sum_range_succ, hstep, ih]
    ring

end Complex

end MercuriSource18

/- Source module Zeta.Analysis.SpecialFunctions.Arctan. -/
section MercuriSource19

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Elementary two-sided bounds for the arctangent

A lower bound for `Real.arctan x` on `[0, ∞)`, complementing Mathlib's `Real.arctan_le_self`.

## Main results

* `Real.div_one_add_sq_le_arctan`: `x/(1+x²) ≤ arctan x` for `x ≥ 0`.
-/

open scoped Real

namespace Real

/-- `x/(1+x²) ≤ arctan x` on `[0, ∞)`, the lower companion of `Real.arctan_le_self`. -/
theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hsq : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := mul_self_sqrt hpos.le
  have hsin : sin (2 * arctan x) = 2 * (x / (1 + x ^ 2)) := by
    rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm, mul_one, hsq]
  have hle : sin (2 * arctan x) ≤ 2 * arctan x := sin_le (by positivity)
  rw [hsin] at hle
  linarith

end Real

end MercuriSource19

/- Source module Zeta.Summation.Basic. -/
section MercuriSource20

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Euler–Maclaurin summation formula

The Euler–Maclaurin summation formula for a function `f : ℝ → E` valued in a real Banach space
`E` (blueprint `euler_maclaurin.tex`). The Bernoulli kernel acts on the integrand as a *real*
scalar, so the real- and complex-valued formulas are one and the same theorem; the file
`Zeta/Summation/Complex.lean` carries only the `ℂ`-flavoured restatement.

## Main definitions

- `eulerMaclaurinRemainder`: the periodized-Bernoulli remainder `R_p(f; a, b)`.

## Main results

- `eulerMaclaurin_sum_eq`: the Euler–Maclaurin summation formula with that remainder.

The tower lemmas leading to `eulerMaclaurin_sum_eq` are `private`.
-/

open MeasureTheory

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


/-- Per-interval Euler–Maclaurin step: the trapezoidal rule with remainder on the unit
interval `[n, n+1]`, for real `n`:
`∫ₙⁿ⁺¹ f = (f n + f (n+1))/2 - ∫ₙⁿ⁺¹ B₁(x - n) · f'(x) dx`. -/
private theorem integral_interval_eq {f f' : ℝ → E} {n : ℝ}
    (hf : ∀ x ∈ Set.uIcc n (n + 1), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume n (n + 1)) :
    ∫ x in n..(n + 1), f x
      = (2⁻¹ : ℝ) • (f n + f (n + 1)) - ∫ x in n..(n + 1), bernoulliFun 1 (x - n) • f' x := by
  -- Integration by parts with `u = B₁(· - n)`, `u' = 1`, `v = f`, `v' = f'`.
  have hu : ∀ x ∈ Set.uIcc n (n + 1),
      HasDerivAt (fun y ↦ bernoulliFun 1 (y - n)) ((fun _ ↦ (1 : ℝ)) x) x := by
    intro x _
    have hcomp := (hasDerivAt_bernoulliFun 1 (x - n)).comp x ((hasDerivAt_id x).sub_const n)
    simp only [Nat.cast_one, Nat.sub_self, bernoulliFun_zero, mul_one] at hcomp
    exact hcomp
  have key := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hf intervalIntegrable_const hf'
  simp only [add_sub_cancel_left, sub_self, bernoulliFun_one, one_smul] at key
  simp only [bernoulliFun_one]
  rw [key]
  module

/-- Unit-interval Euler–Maclaurin step: the case `n = 0` of `integral_interval_eq`. -/
private theorem integral_unitInterval_eq {f f' : ℝ → E}
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume 0 1) :
    ∫ x in (0 : ℝ)..1, f x
      = (2⁻¹ : ℝ) • (f 0 + f 1) - ∫ x in (0 : ℝ)..1, bernoulliFun 1 x • f' x := by
  have h := integral_interval_eq (n := 0) (f := f) (f' := f')
    (by simpa using hf) (by simpa using hf')
  simpa only [zero_add, sub_zero] using h

/-- Order-raising recurrence for the Euler–Maclaurin tower: the order-`q` remainder integral
over `[n, n+1]` in terms of the order-`(q+1)` one, for `q ≠ 0`. -/
private theorem integral_bernoulliFun_smul_eq {g g' : ℝ → E} {n : ℝ} {q : ℕ} (hq : q ≠ 0)
    (hg : ∀ x ∈ Set.uIcc n (n + 1), HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume n (n + 1)) :
    ∫ x in n..(n + 1), bernoulliFun q (x - n) • g x
      = ((bernoulli (q + 1) : ℝ) / ((q : ℝ) + 1)) • (g (n + 1) - g n)
        - (1 / ((q : ℝ) + 1)) • ∫ x in n..(n + 1), bernoulliFun (q + 1) (x - n) • g' x := by
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  -- The antiderivative `u(x) = B_{q+1}(x - n)/(q+1)` has `u'(x) = B_q(x - n)`.
  have hu : ∀ x ∈ Set.uIcc n (n + 1),
      HasDerivAt (fun y ↦ bernoulliFun (q + 1) (y - n) / ((q : ℝ) + 1))
        (bernoulliFun q (x - n)) x := by
    intro x _
    have hcomp := ((hasDerivAt_bernoulliFun (q + 1) (x - n)).comp x
      ((hasDerivAt_id x).sub_const n)).div_const ((q : ℝ) + 1)
    have hval : ((q + 1 : ℕ) : ℝ) * bernoulliFun ((q + 1) - 1) (x - n) * 1 / ((q : ℝ) + 1)
        = bernoulliFun q (x - n) := by
      rw [show (q + 1) - 1 = q by lia, mul_one]; push_cast
      exact mul_div_cancel_left₀ _ hq1
    rwa [hval] at hcomp
  have hu' : IntervalIntegrable (fun x ↦ bernoulliFun q (x - n)) volume n (n + 1) :=
    (by fun_prop : Continuous fun x ↦ bernoulliFun q (x - n)).intervalIntegrable _ _
  have key := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hg hu' hg'
  simp only [add_sub_cancel_left, sub_self, bernoulliFun_eval_zero,
    bernoulliFun_endpoints_eq_of_ne_one (show q + 1 ≠ 1 by lia)] at key
  -- Factor the constant `1/(q+1)` out of the order-`(q+1)` integral.
  have hfac : (∫ x in n..(n + 1), (bernoulliFun (q + 1) (x - n) / ((q : ℝ) + 1)) • g' x)
      = ((q : ℝ) + 1)⁻¹ • ∫ x in n..(n + 1), bernoulliFun (q + 1) (x - n) • g' x := by
    simp_rw [div_eq_inv_mul, mul_smul, intervalIntegral.integral_smul]
  rw [hfac] at key
  rw [one_div, smul_sub, key]
  module

/-- Per-interval Euler–Maclaurin tower (raw form): for a family `F 0, …, F p` on `[n, n+1]`
with `F (q+1)` the derivative of `F q`,
`∫ₙⁿ⁺¹ F 0 = (F 0 n + F 0 (n+1))/2 + ∑_{q=1}^{p-1} (-1)^q B_{q+1}/(q+1)! · ΔF q`
`+ (-1)^p/p! · ∫ₙⁿ⁺¹ B_p(x-n)·F p`, with `ΔF q = F q (n+1) - F q n`.
This is the tower before the even/odd collapse of the Bernoulli sum. -/
private theorem integral_interval_eq_tower {n : ℝ} (F : ℕ → ℝ → E) {p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc n (n + 1), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume n (n + 1)) :
    ∫ x in n..(n + 1), F 0 x
      = (2⁻¹ : ℝ) • (F 0 n + F 0 (n + 1))
        + ∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (n + 1) - F q n)
        + ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∫ x in n..(n + 1), bernoulliFun p (x - n) • F p x := by
  revert hderiv hF_int
  induction p, hp using Nat.le_induction with
  | base =>
    intro hderiv hF_int
    have hbase := integral_interval_eq (f := F 0) (f' := F 1)
      (hderiv 0 one_pos) (hF_int 1 one_pos le_rfl)
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    rw [hbase]
    module
  | succ p hp ih =>
    intro hderiv hF_int
    have IH := ih (fun q hq ↦ hderiv q (Nat.lt_succ_of_lt hq))
      (fun q hq0 hqp ↦ hF_int q hq0 (hqp.trans (Nat.le_succ p)))
    have hrec := integral_bernoulliFun_smul_eq (g := F p) (g' := F (p + 1)) (n := n) (q := p)
      (Nat.one_le_iff_ne_zero.mp hp) (hderiv p (Nat.lt_succ_self p))
      (hF_int (p + 1) (Nat.succ_pos p) le_rfl)
    rw [Finset.sum_Ico_succ_top (by lia : 1 ≤ p), IH, hrec, pow_succ, Nat.factorial_succ]
    have hp0 : (p ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    match_scalars <;> field_simp

/-- Each unit subinterval `[a+k, a+k+1]` (`k < N`) sits inside `[a, a+N]`. -/
private theorem uIcc_add_natCast_subset_uIcc (a : ℝ) {N k : ℕ} (hk : k < N) :
    Set.uIcc (a + (k : ℝ)) (a + (k : ℝ) + 1) ⊆ Set.uIcc a (a + N) := by
  have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  apply Set.uIcc_subset_uIcc <;> rw [Set.mem_uIcc] <;> left <;> constructor <;> linarith

/-- Global Euler–Maclaurin tower (raw form): the per-interval tower summed over the `N` unit
intervals `[a+n, a+n+1]`, with the Bernoulli boundary sum telescoped:
`∫ₐ^{a+N} F 0 = ∑_{n<N} (F 0 (a+n) + F 0 (a+n+1))/2
  + ∑_{q=1}^{p-1} (-1)^q B_{q+1}/(q+1)! · (F q (a+N) - F q a)
  + (-1)^p/p! · ∑_{n<N} ∫_{a+n}^{a+n+1} B_p(x-(a+n))·F p`. -/
private theorem integral_eq_tower_sum {a : ℝ} (F : ℕ → ℝ → E) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc a (a + N), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume a (a + N)) :
    ∫ x in a..(a + N), F 0 x
      = (∑ n ∈ Finset.range N, (2⁻¹ : ℝ) • (F 0 (a + n) + F 0 (a + n + 1)))
        + (∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (a + N) - F q a))
        + ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
            ∫ x in (a + n)..(a + n + 1), bernoulliFun p (x - (a + n)) • F p x := by
  -- Each unit subinterval `[a+k, a+k+1]` sits inside `[a, a+N]`.
  have hsub : ∀ k, k < N → Set.uIcc (a + (k : ℝ)) (a + (k : ℝ) + 1) ⊆ Set.uIcc a (a + N) :=
    fun _ hk ↦ uIcc_add_natCast_subset_uIcc a hk
  -- `F 0` is continuous on `[a, a+N]`, so its unit-interval integrals concatenate.
  have hcont0 : ContinuousOn (F 0) (Set.uIcc a (a + N)) := fun x hx ↦
    (hderiv 0 hp x hx).continuousAt.continuousWithinAt
  have hconcat :
      (∑ k ∈ Finset.range N, ∫ x in (a + (k : ℝ))..(a + (k : ℝ) + 1), F 0 x)
        = ∫ x in a..(a + N), F 0 x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F 0)
      (a := fun k ↦ a + (k : ℝ)) (n := N)
      (fun k hk ↦ by
        have := (hcont0.mono (hsub k hk)).intervalIntegrable (μ := volume)
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using this)
    simpa [add_assoc] using h
  -- The per-interval tower applied on each `[a+k, a+k+1]`.
  have hstep : ∀ k ∈ Finset.range N,
      (∫ x in (a + (k : ℝ))..(a + (k : ℝ) + 1), F 0 x)
        = (2⁻¹ : ℝ) • (F 0 (a + (k : ℝ)) + F 0 (a + (k : ℝ) + 1))
          + (∑ q ∈ Finset.Ico 1 p,
              ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ))
                • (F q (a + (k : ℝ) + 1) - F q (a + (k : ℝ))))
          + ((-1 : ℝ) ^ p / (p ! : ℝ))
              • ∫ x in (a + (k : ℝ))..(a + (k : ℝ) + 1),
                  bernoulliFun p (x - (a + (k : ℝ))) • F p x := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact integral_interval_eq_tower (n := a + (k : ℝ)) F hp
      (fun q hq x hx ↦ hderiv q hq x (hsub k hk hx))
      (fun q hq0 hqp ↦ (hF_int q hq0 hqp).mono_set (hsub k hk))
  -- Telescope the Bernoulli boundary differences.
  have hbern :
      (∑ k ∈ Finset.range N, ∑ q ∈ Finset.Ico 1 p,
          ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ))
            • (F q (a + (k : ℝ) + 1) - F q (a + (k : ℝ))))
        = ∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (a + N) - F q a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ ↦ ?_)
    rw [← Finset.smul_sum]
    congr 1
    have h := Finset.sum_range_sub (fun k ↦ F q (a + (k : ℝ))) N
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  -- Assemble: concatenate, expand each interval, distribute, telescope, factor.
  rw [← hconcat, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hbern, ← Finset.smul_sum, ← Finset.smul_sum]

omit [CompleteSpace E] in
/-- Trapezoidal reindexing: the trapezoidal sum over the `N` unit intervals starting at `a`
equals the full sum of the `N + 1` sample values minus half the two endpoint values. -/
private theorem sum_trapezoid_eq (a : ℝ) (g : ℝ → E) (N : ℕ) :
    ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) • (g (a + (n : ℝ)) + g (a + (n : ℝ) + 1))
      = (∑ n ∈ Finset.range (N + 1), g (a + (n : ℝ))) - (2⁻¹ : ℝ) • (g a + g (a + (N : ℝ))) := by
  induction N with
  | zero => simp; module
  | succ M ih =>
    rw [Finset.sum_range_succ _ M, ih, Finset.sum_range_succ _ (M + 1)]
    push_cast
    simp only [← add_assoc]
    module

/-- Euler–Maclaurin summation formula (raw form): the value-sum counterpart of
`integral_eq_tower_sum`, for a family `F 0, …, F p` on `[a, a+N]`:
`∑_{n=0}^{N} F 0 (a+n) = ∫ₐ^{a+N} F 0 + (F 0 a + F 0 (a+N))/2
  - ∑_{q=1}^{p-1} (-1)^q B_{q+1}/(q+1)! · (F q (a+N) - F q a)
  - (-1)^p/p! · ∑_{n<N} ∫_{a+n}^{a+n+1} B_p(x-(a+n))·F p`. -/
private theorem sum_eq_tower_integral {a : ℝ} (F : ℕ → ℝ → E) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc a (a + N), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume a (a + N)) :
    ∑ n ∈ Finset.range (N + 1), F 0 (a + n)
      = (∫ x in a..(a + N), F 0 x) + (2⁻¹ : ℝ) • (F 0 a + F 0 (a + N))
        - (∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (a + N) - F q a))
        - ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
            ∫ x in (a + n)..(a + n + 1), bernoulliFun p (x - (a + n)) • F p x := by
  rw [integral_eq_tower_sum F hp hderiv hF_int, sum_trapezoid_eq a (F 0) N]
  abel

omit [CompleteSpace E] in
/-- Even/odd collapse of the Euler–Maclaurin Bernoulli sum: for any coefficient family
`c : ℕ → E`,
`∑_{q=1}^{p-1} (-1)^q B_{q+1}/(q+1)! · c q = -∑_{k=1}^{⌊p/2⌋} B_{2k}/(2k)! · c (2k-1)`. -/
private theorem sum_Ico_bernoulli_collapse (c : ℕ → E) (p : ℕ) :
    ∑ q ∈ Finset.Ico 1 p,
        ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • c q
      = -∑ k ∈ Finset.Ico 1 (p / 2 + 1),
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) • c (2 * k - 1) := by
  -- The terms with `q` even vanish, since then `q + 1` is odd and `≥ 3`.
  have hne : ∀ q ∈ Finset.Ico 1 p,
      ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • c q ≠ 0 → Odd q := by
    intro q hq hne0
    rw [Finset.mem_Ico] at hq
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    apply hne0
    simp [bernoulli_eq_zero_of_odd hodd.add_one (by lia)]
  rw [← Finset.sum_filter_of_ne hne, ← Finset.sum_neg_distrib]
  -- Reindex the surviving odd `q = 2k - 1` by `k = (q + 1) / 2`.
  refine Finset.sum_bij' (fun q _ ↦ (q + 1) / 2) (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_ ?_
  · rintro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq ⊢
    obtain ⟨⟨_, hqp⟩, m, rfl⟩ := hq
    lia
  · rintro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    exact ⟨⟨by lia, by lia⟩, k - 1, by lia⟩
  · rintro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq
    obtain ⟨_, m, rfl⟩ := hq
    change 2 * ((2 * m + 1 + 1) / 2) - 1 = 2 * m + 1
    lia
  · rintro k hk
    simp only [Finset.mem_Ico] at hk
    show (2 * k - 1 + 1) / 2 = k
    lia
  · rintro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq
    obtain ⟨_, m, rfl⟩ := hq
    -- `simp only [hi]` both beta-reduces `(fun k ↦ …) ((q + 1) / 2)` and rewrites the index.
    simp only [show (2 * m + 1 + 1) / 2 = m + 1 by lia]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by lia, show 2 * (m + 1) = 2 * m + 1 + 1 by lia,
      Odd.neg_one_pow ⟨m, rfl⟩]
    module

/-- Euler–Maclaurin summation formula (even-index form): the value-sum tower with the
Bernoulli boundary sum folded onto the even indices:
`∑_{n=0}^{N} F 0 (a+n) = ∫ₐ^{a+N} F 0 + (F 0 a + F 0 (a+N))/2
  + ∑_{k=1}^{⌊p/2⌋} B_{2k}/(2k)! · (F (2k-1) (a+N) - F (2k-1) a)
  - (-1)^p/p! · ∑_{n<N} ∫_{a+n}^{a+n+1} B_p(x-(a+n))·F p`.
The remainder integrals are still the per-interval ones. -/
private theorem sum_eq_tower_integral_even {a : ℝ} (F : ℕ → ℝ → E) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc a (a + N), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume a (a + N)) :
    ∑ n ∈ Finset.range (N + 1), F 0 (a + n)
      = (∫ x in a..(a + N), F 0 x) + (2⁻¹ : ℝ) • (F 0 a + F 0 (a + N))
        + (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
              • (F (2 * k - 1) (a + N) - F (2 * k - 1) a))
        - ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
            ∫ x in (a + n)..(a + n + 1), bernoulliFun p (x - (a + n)) • F p x := by
  have hcol := sum_Ico_bernoulli_collapse (fun q ↦ F q (a + N) - F q a) p
  -- Beta-reduce the `(fun q ↦ …) (2 * k - 1)` redexes left by instantiating `c`.
  beta_reduce at hcol
  rw [sum_eq_tower_integral F hp hderiv hF_int, hcol]
  abel

/-- Per-interval Euler–Maclaurin tower (even-index form): the classical
iterated-derivative form on a single unit interval `[n, n+1]`:
`∫ₙⁿ⁺¹ f = (f n + f (n+1))/2 - ∑_{k=1}^{⌊p/2⌋} B_{2k}/(2k)! · Δf⁽²ᵏ⁻¹⁾`
`+ (-1)^p/p! · ∫ₙⁿ⁺¹ B_p(x-n)·f⁽ᵖ⁾`, with `Δg = g (n+1) - g n`. -/
private theorem integral_unitInterval_eq_tower {n : ℝ} {f : ℝ → E} {p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc n (n + 1),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x)
    (hf_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (iteratedDeriv q f) volume n (n + 1)) :
    ∫ x in n..(n + 1), f x
      = (2⁻¹ : ℝ) • (f n + f (n + 1))
        - (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
              • (iteratedDeriv (2 * k - 1) f (n + 1) - iteratedDeriv (2 * k - 1) f n))
        + ((-1 : ℝ) ^ p / (p ! : ℝ))
            • ∫ x in n..(n + 1), bernoulliFun p (x - n) • iteratedDeriv p f x := by
  have hmain := integral_interval_eq_tower (n := n) (fun q ↦ iteratedDeriv q f) hp hderiv hf_int
  have hcol := sum_Ico_bernoulli_collapse
    (fun q ↦ iteratedDeriv q f (n + 1) - iteratedDeriv q f n) p
  beta_reduce at hcol
  simp only [iteratedDeriv_zero] at hmain ⊢
  rw [hmain, hcol]
  abel

omit [CompleteSpace E] in
/-- Concatenation of the per-interval remainder integrals: for an integer `a`,
`∑_{n<N} ∫_{a+n}^{a+n+1} B_p(x-(a+n))·G(x) dx = ∫_a^{a+N} B_p(Int.fract x)·G(x) dx`. -/
private theorem sum_integral_bernoulliFun_eq (a : ℤ) (p N : ℕ) (G : ℝ → E)
    (hG : IntervalIntegrable G volume (a : ℝ) ((a : ℝ) + N)) :
    ∑ n ∈ Finset.range N,
        ∫ x in ((a : ℝ) + n)..((a : ℝ) + n + 1), bernoulliFun p (x - ((a : ℝ) + n)) • G x
      = ∫ x in (a : ℝ)..((a : ℝ) + N), bernoulliFun p (Int.fract x) • G x := by
  -- On `(a+k, a+k+1]`, off the right endpoint, `Int.fract x = x - (a+k)`.
  have hker : ∀ k, k < N → ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.uIoc ((a : ℝ) + k) ((a : ℝ) + k + 1) →
        bernoulliFun p (x - ((a : ℝ) + k)) • G x = bernoulliFun p (Int.fract x) • G x := by
    intro k hk
    have hsing : {x : ℝ | x = (a : ℝ) + (k : ℝ) + 1}ᶜ ∈ (ae (volume : Measure ℝ)) := by
      rw [compl_mem_ae_iff, Set.ofPred_eq_eq_singleton]; exact Real.volume_singleton
    filter_upwards [hsing] with x hx hmem
    have hxne : x ≠ (a : ℝ) + (k : ℝ) + 1 := by simpa using hx
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hmem
    have hlt : x < (a : ℝ) + (k : ℝ) + 1 := lt_of_le_of_ne hmem.2 hxne
    have hfr : Int.fract x = x - ((a : ℝ) + (k : ℝ)) := by
      rw [← Int.fract_sub_intCast x (a + k), Int.fract_eq_self.mpr
        ⟨by push_cast; linarith [hmem.1], by push_cast; linarith⟩]
      push_cast; ring
    rw [hfr]
  -- Hence the periodized kernel is interval-integrable on each unit interval.
  have hint : ∀ k, k < N →
      IntervalIntegrable (fun x ↦ bernoulliFun p (Int.fract x) • G x) volume
        ((a : ℝ) + k) ((a : ℝ) + k + 1) := by
    intro k hk
    have hHk : IntervalIntegrable (fun x ↦ bernoulliFun p (x - ((a : ℝ) + k)) • G x) volume
        ((a : ℝ) + k) ((a : ℝ) + k + 1) :=
      (hG.mono_set (uIcc_add_natCast_subset_uIcc (a : ℝ) hk)).continuousOn_smul (by fun_prop)
    refine hHk.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hker k hk
  -- Replace each unit kernel, then concatenate via adjacent intervals.
  rw [Finset.sum_congr rfl (fun k hk ↦
    intervalIntegral.integral_congr_ae (hker k (Finset.mem_range.mp hk)))]
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x ↦ bernoulliFun p (Int.fract x) • G x) (a := fun k ↦ (a : ℝ) + (k : ℝ)) (n := N)
    (fun k hk ↦ by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hint k hk)
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h


/-- The Euler–Maclaurin remainder `R_p(f; a, b) = (-1)^(p+1)/p! · ∫_a^b B̃_p(x) · f⁽ᵖ⁾(x) dx`,
with `B̃_p` the periodized Bernoulli function `bernoulliFun p (Int.fract x)` and
`f⁽ᵖ⁾ = iteratedDeriv p f`. The kernel is a *real* scalar, so this one definition serves any
real Banach space `E`. -/
noncomputable def eulerMaclaurinRemainder (p : ℕ) (f : ℝ → E) (a b : ℝ) : E :=
  ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ))
    • ∫ x in a..b, bernoulliFun p (Int.fract x) • iteratedDeriv p f x

/-- Euler–Maclaurin summation formula with remainder: for an integer `a`, an order `p ≥ 1`
and `f : ℝ → E` whose iterated derivatives form a derivative chain on `[a, a+N]` and are
interval-integrable there,
`∑_{n=0}^{N} f(a+n) = ∫_a^{a+N} f + (f a + f (a+N))/2
  + ∑_{k=1}^{⌊p/2⌋} B_{2k}/(2k)! · (f⁽²ᵏ⁻¹⁾(a+N) - f⁽²ᵏ⁻¹⁾(a)) + R_p(f; a, a+N)`.
See `Complex.sum_eq` for the `ℂ`-flavoured restatement. -/
theorem eulerMaclaurin_sum_eq {f : ℝ → E} (a : ℤ) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + N),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x)
    (hf_int : ∀ q, 0 < q → q ≤ p →
      IntervalIntegrable (iteratedDeriv q f) volume (a : ℝ) ((a : ℝ) + N)) :
    ∑ n ∈ Finset.range (N + 1), f ((a : ℝ) + n)
      = (∫ x in (a : ℝ)..((a : ℝ) + N), f x) + (2⁻¹ : ℝ) • (f (a : ℝ) + f ((a : ℝ) + N))
        + (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
              • (iteratedDeriv (2 * k - 1) f ((a : ℝ) + N) - iteratedDeriv (2 * k - 1) f (a : ℝ)))
        + eulerMaclaurinRemainder p f (a : ℝ) ((a : ℝ) + N) := by
  have hmain := sum_eq_tower_integral_even (a := (a : ℝ))
    (fun q ↦ iteratedDeriv q f) hp hderiv hf_int
  have hrem : eulerMaclaurinRemainder p f (a : ℝ) ((a : ℝ) + N)
      = -(((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
          ∫ x in ((a : ℝ) + n)..((a : ℝ) + n + 1),
            bernoulliFun p (x - ((a : ℝ) + n)) • iteratedDeriv p f x) := by
    rw [eulerMaclaurinRemainder, ← sum_integral_bernoulliFun_eq a p N
      (iteratedDeriv p f) (hf_int p hp le_rfl), pow_succ, ← neg_smul]
    congr 1
    ring
  simp only [iteratedDeriv_zero] at hmain ⊢
  rw [hmain, hrem]
  abel

end MercuriSource20

/- Source module Zeta.Summation.Complex. -/
section MercuriSource21

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Complex-valued Euler–Maclaurin and the iterated derivatives of `x ↦ x⁻ˢ`

The `ℂ`-flavoured restatement of the Euler–Maclaurin formula of `Zeta/Summation/Basic.lean`,
together with the iterated derivatives of the zeta summand `f_s(x) = (x : ℂ)⁻ˢ`, which discharge
its derivative-chain hypothesis. Throughout, `(s)_j = (ascPochhammer ℂ j).eval s` is the rising
factorial.

## Main results

- `Complex.eulerMaclaurinRemainder_eq`: the generic Euler–Maclaurin remainder in
  `ℂ`-multiplicative form.
- `Complex.sum_eq`: the complex-valued Euler–Maclaurin summation formula.
- `Complex.iteratedDeriv_cpow_ofReal_neg`: the closed form of `(f_s)⁽ʲ⁾(x)` for `x > 0`.
- `Complex.hasDerivAt_iteratedDeriv_cpow_ofReal_neg`: its `HasDerivAt` chain form.
- `Complex.sum_cpow_eq`: the finite Euler–Maclaurin expansion of `∑ n⁻ˢ`.
-/

open MeasureTheory
open scoped Topology Nat

namespace Complex

/-- **The Euler–Maclaurin remainder, in `ℂ`-multiplicative form**:
`R_p(f; a, b) = (-1)^(p+1)/p! · ∫_a^b B̃_p(x) · f⁽ᵖ⁾(x) dx`. -/
theorem eulerMaclaurinRemainder_eq (p : ℕ) (f : ℝ → ℂ) (a b : ℝ) :
    eulerMaclaurinRemainder p f a b
      = (-1 : ℂ) ^ (p + 1) / (p ! : ℂ)
        * ∫ x in a..b, (bernoulliFun p (Int.fract x) : ℂ) * iteratedDeriv p f x := by
  rw [_root_.eulerMaclaurinRemainder]
  simp only [real_smul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one, ofReal_natCast]

/-- The periodized Bernoulli kernel `x ↦ B̃_p(x) = bernoulliFun p (Int.fract x)`, read as a
complex-valued function, is measurable. -/
theorem measurable_bernoulliFun_fract (p : ℕ) :
    Measurable (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ)) := by fun_prop

/-- **Uniform bound on the periodized Bernoulli kernel**: `B̃_p` is bounded by some `C ≥ 0`. -/
theorem exists_norm_bernoulliFun_fract_le (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖(bernoulliFun p (Int.fract x) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_bernoulliFun p).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [Complex.norm_real]
  exact (hC _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_left _ _)

/-- The complex power `x ↦ (x : ℂ) ^ w` is a.e.-strongly-measurable on `(c, ∞)` for any
`0 ≤ c`. -/
theorem aestronglyMeasurable_ofReal_cpow_Ioi {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ w) (volume.restrict (Set.Ioi c)) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const x w
    (Or.inr (lt_of_le_of_lt hc (Set.mem_Ioi.mp hx)).ne')).continuousWithinAt

/-- **Improper (`Ioi`) domination for periodized-Bernoulli-weighted integrands.** If a kernel
`K : ℝ → ℂ` is a.e.-strongly-measurable on `(c, ∞)` and dominated there by an integrable
majorant `h`, then `x ↦ B̃_p(x) · K(x)` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_bernoulliFun_fract_mul_of_norm_le (p : ℕ) {c : ℝ} {K : ℝ → ℂ}
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi c))
    (hK : AEStronglyMeasurable K (volume.restrict (Set.Ioi c)))
    (hbound : ∀ x ∈ Set.Ioi c, ‖K x‖ ≤ h x) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) * K x) (Set.Ioi c) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bernoulliFun_fract_le p
  refine Integrable.mono' (g := fun x ↦ C * h x) (hh.const_mul C)
    ((measurable_bernoulliFun_fract p).aestronglyMeasurable.mul hK) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul]
  exact mul_le_mul (hC x) (hbound x hx) (norm_nonneg _) hC0

/-- **Complex-valued Euler–Maclaurin summation formula**, the `ℂ`-flavoured restatement of
`eulerMaclaurin_sum_eq`:
`∑_{n=0}^{N} f(a+n) = ∫_a^{a+N} f + (f a + f (a+N))/2
  + ∑_{k=1}^{⌊p/2⌋} B_{2k}/(2k)! · (f⁽²ᵏ⁻¹⁾(a+N) - f⁽²ᵏ⁻¹⁾(a)) + R_p(f; a, a+N)`. -/
theorem sum_eq {f : ℝ → ℂ} (a : ℤ) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + N),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x)
    (hf_int : ∀ q, 0 < q → q ≤ p →
      IntervalIntegrable (iteratedDeriv q f) volume (a : ℝ) ((a : ℝ) + N)) :
    ∑ n ∈ Finset.range (N + 1), f ((a : ℝ) + n)
      = (∫ x in (a : ℝ)..((a : ℝ) + N), f x) + (f (a : ℝ) + f ((a : ℝ) + N)) / 2
        + (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
              * (iteratedDeriv (2 * k - 1) f ((a : ℝ) + N) - iteratedDeriv (2 * k - 1) f (a : ℝ)))
        + eulerMaclaurinRemainder p f (a : ℝ) ((a : ℝ) + N) := by
  rw [eulerMaclaurin_sum_eq a hp hderiv hf_int]
  simp only [real_smul, ofReal_div, ofReal_inv, ofReal_natCast, ofReal_ofNat]
  ring

/-- The closed form `(-1)ʲ · (s)_j · (x : ℂ)^(-s - j)` of the `j`-th derivative of `x ↦ x⁻ˢ` has
as its own derivative the `(j+1)`-st member of the same family. -/
private theorem hasDerivAt_cpow_closed_form (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (y : ℂ) ^ (-s - (j : ℂ)))
      ((-1 : ℂ) ^ (j + 1) * (ascPochhammer ℂ (j + 1)).eval s * (x : ℂ) ^ (-s - ((j : ℂ) + 1)))
      x := by
  by_cases he : -s - (j : ℂ) = 0
  · -- `s = -j`: the power is the constant `1` and the new rising factorial vanishes.
    have hsj : s + (j : ℂ) = 0 := by linear_combination -he
    have hp : (ascPochhammer ℂ (j + 1)).eval s = 0 := by
      rw [ascPochhammer_succ_eval, hsj, mul_zero]
    rw [he, hp]
    simp only [Complex.cpow_zero, mul_one, mul_zero, zero_mul]
    exact hasDerivAt_const x _
  · -- general case: differentiate the power via the cpow rule.
    have hpow := hasDerivAt_ofReal_cpow_const (r := -s - (j : ℂ)) hx.ne' he
    have key : (-1 : ℂ) ^ (j + 1) * (ascPochhammer ℂ (j + 1)).eval s
          * (x : ℂ) ^ (-s - ((j : ℂ) + 1))
        = ((-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s)
          * ((-s - (j : ℂ)) * (x : ℂ) ^ ((-s - (j : ℂ)) - 1)) := by
      rw [show -s - ((j : ℂ) + 1) = (-s - (j : ℂ)) - 1 from by ring, ascPochhammer_succ_eval]
      ring
    rw [key]
    exact hpow.const_mul _

/-- **Iterated derivatives of `x ↦ x⁻ˢ`.** For `x > 0`,
`(f_s)⁽ʲ⁾(x) = (-1)ʲ · (s)_j · (x : ℂ)^(-s - j)`. -/
theorem iteratedDeriv_cpow_ofReal_neg (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x
      = (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (x : ℂ) ^ (-s - (j : ℂ)) := by
  induction j generalizing x with
  | zero => simp [ascPochhammer_zero]
  | succ j ih =>
    have heq : iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s))
        =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (y : ℂ) ^ (-s - (j : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ih (Set.mem_Ioi.mp hy)
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_cpow_closed_form s j hx).deriv]
    push_cast
    ring

/-- **Derivative chain for `x ↦ x⁻ˢ`.** For `x > 0`, the `j`-th iterated derivative of
`f_s(x) = (x : ℂ)⁻ˢ` is differentiable with derivative the `(j+1)`-st iterated derivative
(the derivative-chain hypothesis of `Complex.sum_eq`). -/
theorem hasDerivAt_iteratedDeriv_cpow_ofReal_neg (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s)))
      (iteratedDeriv (j + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x) x := by
  have heq : iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s))
      =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (y : ℂ) ^ (-s - (j : ℂ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx)
      fun y hy ↦ iteratedDeriv_cpow_ofReal_neg s j (Set.mem_Ioi.mp hy)
  rw [iteratedDeriv_cpow_ofReal_neg s (j + 1) hx]
  have hd := (hasDerivAt_cpow_closed_form s j hx).congr_of_eventuallyEq heq
  rw [show -s - ((j + 1 : ℕ) : ℂ) = -s - ((j : ℂ) + 1) by push_cast; ring]
  exact hd

/-- **Finite Euler–Maclaurin expansion of `∑ n⁻ˢ`.** For `s ≠ 1` and integers `1 ≤ N ≤ R`, at
order `p = 2M+1` and with `f_s(x) = (x : ℂ)⁻ˢ`,
`∑_{n=N}^{R} n⁻ˢ = (R^{1-s} - N^{1-s})/(1-s) + (N⁻ˢ + R⁻ˢ)/2
  - ∑_{k=1}^{M} B_{2k}/(2k)! · (s)_{2k-1} · (R^{-s-(2k-1)} - N^{-s-(2k-1)}) + R_{2M+1}(f_s; N, R)`.
-/
theorem sum_cpow_eq (s : ℂ) (hs : s ≠ 1) (M N R : ℕ) (hN : 1 ≤ N) (hNR : N ≤ R) :
    ∑ n ∈ Finset.Icc N R, (n : ℂ) ^ (-s)
      = ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)
        + ((N : ℂ) ^ (-s) + (R : ℂ) ^ (-s)) / 2
        - (∑ k ∈ Finset.Icc 1 M,
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
              * (ascPochhammer ℂ (2 * k - 1)).eval s
              * ((R : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))
                  - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))))
        + eulerMaclaurinRemainder (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ) (R : ℝ) := by
  set f : ℝ → ℂ := fun y : ℝ ↦ (y : ℂ) ^ (-s) with hf
  have hNa : ((N : ℤ) : ℝ) = (N : ℝ) := Int.cast_natCast N
  have hRN : ((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ) = (R : ℝ) := by push_cast [Nat.cast_sub hNR]; ring
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hNR)
  have hpos : Set.uIcc ((N : ℤ) : ℝ) (((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ)) ⊆ Set.Ioi (0 : ℝ) := by
    rw [hRN, hNa, Set.uIcc_of_le (by exact_mod_cast hNR)]
    exact fun x hx ↦ lt_of_lt_of_le hN0 hx.1
  have key := sum_eq (f := f) (N : ℤ) (N := R - N) (p := 2 * M + 1) (by positivity)
    (fun q _ x hx ↦ hasDerivAt_iteratedDeriv_cpow_ofReal_neg s q (hpos hx))
    (fun q _ _ ↦ ContinuousOn.intervalIntegrable fun x hx ↦
      (hasDerivAt_iteratedDeriv_cpow_ofReal_neg s q (hpos hx)).continuousAt.continuousWithinAt)
  -- Normalize the integer/natural casts and the boundary index set in `key`.
  rw [hRN, hNa, show Finset.Ico 1 ((2 * M + 1) / 2 + 1) = Finset.Icc 1 M from by
    ext x; rw [Finset.mem_Ico, Finset.mem_Icc]; lia] at key
  -- Closed form for the iterated derivatives of `f` on `(0, ∞)`.
  have hDeriv_eq : ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv j f x
        = (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (x : ℂ) ^ (-s - (j : ℂ)) :=
    fun j _ hx ↦ iteratedDeriv_cpow_ofReal_neg s j hx
  -- Rewrite the left-hand `Icc` sum as the `range` sum of `key`.
  have hLHS : ∑ n ∈ Finset.Icc N R, (n : ℂ) ^ (-s)
      = ∑ n ∈ Finset.range (R - N + 1), f ((N : ℝ) + (n : ℝ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show R + 1 - N = R - N + 1 from by lia]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf]; push_cast; ring_nf
  -- The integral via `integral_cpow`.
  have hIeq : (∫ x in (N : ℝ)..(R : ℝ), f x)
      = ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    simp only [hf]
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs (neg_injective h), ?_⟩)]
    · rw [show -s + 1 = 1 - s from by ring]; push_cast; ring_nf
    · rw [Set.uIcc_of_le (by exact_mod_cast hNR : (N : ℝ) ≤ R), Set.mem_Icc]
      exact fun ⟨h1, _⟩ ↦ absurd h1 (not_le.mpr hN0)
  -- The endpoint correction (just a cast).
  have hEeq : (f (N : ℝ) + f (R : ℝ)) / 2 = ((N : ℂ) ^ (-s) + (R : ℂ) ^ (-s)) / 2 := by
    simp only [hf]; push_cast; ring_nf
  -- Each Bernoulli boundary term collapses to the closed form, with a sign flip.
  have hBeq : ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)
          * (iteratedDeriv (2 * k - 1) f (R : ℝ) - iteratedDeriv (2 * k - 1) f (N : ℝ))
      = -∑ k ∈ Finset.Icc 1 M,
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
            * (ascPochhammer ℂ (2 * k - 1)).eval s
            * ((R : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))
                - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hodd : (-1 : ℂ) ^ (2 * k - 1) = -1 :=
      Odd.neg_one_pow ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; lia⟩
    rw [hDeriv_eq _ _ hRpos, hDeriv_eq _ _ hN0, hodd]
    push_cast
    ring
  rw [hLHS, key, hIeq, hEeq, hBeq]
  ring

end Complex

end MercuriSource21

/- Source module Zeta.Gamma.Stirling. -/
section MercuriSource22

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Euler–Maclaurin / Stirling expansion of the complex digamma function

The project's complex Euler–Maclaurin summation formula `Complex.sum_eq` specialised to the
kernel `g_s(x) = (s + x)⁻¹`, giving the finite Euler–Maclaurin expansion of the digamma partial
sum and the improper remainder together with its explicit bound.

## Main results

- `Complex.Stirling.iteratedDeriv_inv_add_ofReal`: `g_s⁽ʲ⁾(x) = (-1)ʲ · j! · (s + x)^(-(j+1))`.
- `Complex.Stirling.intervalIntegrable_iteratedDeriv_inv_add_ofReal`: interval integrability of
  each iterated derivative on intervals in `[0, ∞)`.
- `Complex.Stirling.sum_inv_add_eq_digamma_sub`: the digamma telescope
  `∑_{n=0}^{N} (s + n)⁻¹ = ψ(s + N + 1) - ψ(s)`.
- `Complex.Stirling.sum_inv_add_eq`: the finite Euler–Maclaurin expansion of the digamma partial
  sum.
- `Complex.Stirling.integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add`: integrability of
  the improper Euler–Maclaurin remainder integrand on `(0, ∞)`.
- `Complex.Stirling.digammaRemainderIoi`: the improper (`(0, ∞)`) Euler–Maclaurin remainder of the
  digamma kernel.
- `Complex.Stirling.abs_bernoulliFun_le`: `|B_k(x)| ≤ 4 · k!/(2π)^k` on `[0, 1]`, for `k ≥ 1`.
- `Complex.Stirling.norm_digammaRemainderIoi_le'`: the explicit remainder bound
  `‖R_p(g_s; 0, ∞)‖ ≤ p!/(2π)^(p-1) · ‖s‖^(-p)`, uniformly for `Re s > 0`.
-/

open MeasureTheory
open scoped Topology Nat Real

namespace Complex.Stirling

/-- The set where the kernel `x ↦ (s + x)⁻¹` is defined is open. -/
private theorem isOpen_setOf_add_ofReal_ne_zero (s : ℂ) :
    IsOpen {y : ℝ | s + (y : ℂ) ≠ 0} :=
  isOpen_ne.preimage (continuous_const.add Complex.continuous_ofReal)

/-- For `Re s > 0` and `0 ≤ x`, the kernel denominator `s + x` is nonzero. -/
private theorem add_ofReal_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    s + (x : ℂ) ≠ 0 :=
  Complex.ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)

/-- The closed form `(-1)ʲ · j! · (s + x)^(-(j+1))` of the `j`-th derivative of the kernel
`x ↦ (s + x)⁻¹` differentiates to the `(j+1)`-st instance of the same family. The hypothesis is
`s + x ≠ 0`, since the power is an integer power. -/
private theorem hasDerivAt_inv_add_closed_form (s : ℂ) (j : ℕ) {x : ℝ} (hx : s + (x : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (y : ℂ)) ^ (-(j + 1 : ℤ)))
      ((-1 : ℂ) ^ (j + 1) * ((j + 1)! : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 + 1 : ℤ))) x := by
  have ha : HasDerivAt (fun w : ℂ ↦ s + w) 1 (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_add s
  have hres := (((hasDerivAt_zpow (-(j + 1 : ℤ)) (s + (x : ℂ)) (Or.inl hx)).comp (x : ℂ)
    ha).comp_ofReal).const_mul ((-1 : ℂ) ^ j * (j ! : ℂ))
  rw [show (-1 : ℂ) ^ (j + 1) * ((j + 1)! : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 + 1 : ℤ))
      = (-1 : ℂ) ^ j * (j ! : ℂ)
        * (((-(j + 1) : ℤ) : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 : ℤ) - 1) * 1) from by
    rw [show (-(j + 1 + 1 : ℤ)) = (-(j + 1 : ℤ) - 1) from by ring]
    push_cast [Nat.factorial_succ]
    ring]
  exact hres

/-- Iterated derivatives of the kernel `x ↦ (s + x)⁻¹`: for `s + x ≠ 0`,
`g_s⁽ʲ⁾(x) = (-1)ʲ · j! · (s + x)^(-(j+1))`. -/
theorem iteratedDeriv_inv_add_ofReal (s : ℂ) (j : ℕ) {x : ℝ} (hx : s + (x : ℂ) ≠ 0) :
    iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x
      = (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 : ℤ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have heq : iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹)
        =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (y : ℂ)) ^ (-(j + 1 : ℤ)) :=
      Filter.eventually_of_mem ((isOpen_setOf_add_ofReal_ne_zero s).mem_nhds hx)
        fun y hy ↦ ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_inv_add_closed_form s j hx).deriv]
    push_cast
    ring

/-- Derivative chain for the kernel `x ↦ (s + x)⁻¹`: for `s + x ≠ 0`, the `j`-th iterated
derivative of `g_s` is differentiable with derivative the `(j+1)`-st iterated derivative. -/
theorem hasDerivAt_iteratedDeriv_inv_add_ofReal (s : ℂ) (j : ℕ) {x : ℝ} (hx : s + (x : ℂ) ≠ 0) :
    HasDerivAt (iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹))
      (iteratedDeriv (j + 1) (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x) x := by
  have heq : iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹)
      =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (y : ℂ)) ^ (-(j + 1 : ℤ)) :=
    Filter.eventually_of_mem ((isOpen_setOf_add_ofReal_ne_zero s).mem_nhds hx)
      fun y hy ↦ iteratedDeriv_inv_add_ofReal s j hy
  rw [iteratedDeriv_inv_add_ofReal s (j + 1) hx]
  exact (hasDerivAt_inv_add_closed_form s j hx).congr_of_eventuallyEq heq

/-- Interval integrability of the kernel derivatives: for `Re s > 0`, every `j`, and all reals
`0 ≤ a`, `0 ≤ b`, the iterated derivative `g_s⁽ʲ⁾` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_iteratedDeriv_inv_add_ofReal (s : ℂ) (hs : 0 < s.re) (j : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ (hasDerivAt_iteratedDeriv_inv_add_ofReal s j
    (add_ofReal_ne_zero_of_re_pos hs ((le_min ha hb).trans hx.1))).continuousAt.continuousWithinAt

/-- Digamma telescope: for `Re s > 0` and `N : ℕ`,
`∑_{n=0}^{N} (s + n)⁻¹ = ψ(s + N + 1) - ψ(s)`, where `ψ = Complex.digamma`. -/
theorem sum_inv_add_eq_digamma_sub (s : ℂ) (hs : 0 < s.re) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (s + (n : ℂ))⁻¹
      = Complex.digamma (s + (N : ℂ) + 1) - Complex.digamma s := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero]
    rw [Complex.digamma_apply_add_one s (ne_neg_natCast_of_re_pos hs)]
    ring
  | succ N ih =>
    have hre : 0 < (s + (N : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show s + ((N : ℂ) + 1) + 1 = s + (N : ℂ) + 1 + 1 from by ring,
      show s + ((N : ℂ) + 1) = s + (N : ℂ) + 1 from by ring,
      Complex.digamma_apply_add_one (s + (N : ℂ) + 1) (ne_neg_natCast_of_re_pos hre)]
    ring

/-- Finite Euler–Maclaurin expansion of the digamma partial sum: for `Re s > 0` and `M N : ℕ`,
with the kernel `g_s(x) = (s + x)⁻¹` and order `p = 2M+1`,
`ψ(s + N + 1) - ψ(s) = [Log(s + N) - Log s] + (1/s + 1/(s + N))/2
  - ∑_{k=1}^{M} B_{2k}/(2k) · ((s + N)^{-2k} - s^{-2k}) + R_{2M+1}(g_s; 0, N)`,
where `R_{2M+1}` is the complex Euler–Maclaurin remainder `eulerMaclaurinRemainder`. -/
theorem sum_inv_add_eq (s : ℂ) (hs : 0 < s.re) (M N : ℕ) :
    Complex.digamma (s + (N : ℂ) + 1) - Complex.digamma s
      = (Complex.log (s + (N : ℂ)) - Complex.log s)
        + (s⁻¹ + (s + (N : ℂ))⁻¹) / 2
        - (∑ k ∈ Finset.Icc 1 M,
            (bernoulli (2 * k) : ℂ) / (2 * k)
              * ((s + (N : ℂ)) ^ (-(2 * k : ℤ)) - s ^ (-(2 * k : ℤ))))
        + eulerMaclaurinRemainder (2 * M + 1) (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) 0 (N : ℝ) := by
  set f : ℝ → ℂ := fun y : ℝ ↦ (s + (y : ℂ))⁻¹ with hf
  have hsub : Set.uIcc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + (N : ℝ)) ⊆ {y : ℝ | s + (y : ℂ) ≠ 0} := by
    rw [Int.cast_zero, zero_add, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    exact fun y hy ↦ add_ofReal_ne_zero_of_re_pos hs hy.1
  have hderiv : ∀ q, q < 2 * M + 1 → ∀ x ∈ {y : ℝ | s + (y : ℂ) ≠ 0},
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x :=
    fun q _ x hx ↦ hasDerivAt_iteratedDeriv_inv_add_ofReal s q hx
  have hint : ∀ q, 0 < q → q ≤ 2 * M + 1 →
      IntervalIntegrable (iteratedDeriv q f) volume ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + (N : ℝ)) := by
    intro q _ _
    rw [Int.cast_zero, zero_add]
    exact intervalIntegrable_iteratedDeriv_inv_add_ofReal s hs q le_rfl (by positivity)
  have key := Complex.sum_eq (f := f) (0 : ℤ) (N := N) (p := 2 * M + 1)
    (by positivity) (fun q hq x hx ↦ hderiv q hq x (hsub hx)) hint
  simp only [Int.cast_zero, zero_add] at key
  have hIco : Finset.Ico 1 ((2 * M + 1) / 2 + 1) = Finset.Icc 1 M := by
    ext x; rw [Finset.mem_Ico, Finset.mem_Icc]; lia
  rw [hIco] at key
  -- Identify the left-hand sum of `key` with the digamma telescope.
  have hLHS : ∑ n ∈ Finset.range (N + 1), (s + (n : ℂ))⁻¹
      = ∑ n ∈ Finset.range (N + 1), f ((n : ℝ)) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [hf]; push_cast; ring
  -- The integral term, by the fundamental theorem of calculus with antiderivative `Log (s + ·)`.
  have hIeq : (∫ x in (0 : ℝ)..(N : ℝ), f x) = Complex.log (s + (N : ℂ)) - Complex.log s := by
    rw [hf]
    have hderiv_log : ∀ x ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun y : ℝ ↦ Complex.log (s + (y : ℂ))) ((s + (x : ℂ))⁻¹) x := by
      intro x hx
      have hx0 : 0 ≤ x := (le_min le_rfl (Nat.cast_nonneg N)).trans hx.1
      have hmem : s + (x : ℂ) ∈ Complex.slitPlane :=
        Or.inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
      have haff : HasDerivAt (fun w : ℂ ↦ s + w) 1 (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).const_add s
      simpa using ((Complex.hasDerivAt_log hmem).comp (x : ℂ) haff).comp_ofReal
    have hintf : IntervalIntegrable f volume (0 : ℝ) (N : ℝ) := by
      simpa using intervalIntegrable_iteratedDeriv_inv_add_ofReal s hs 0 le_rfl
        (by positivity : (0 : ℝ) ≤ (N : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hintf]
    simp
  -- The endpoint correction.
  have hEeq : (f 0 + f (N : ℝ)) / 2 = (s⁻¹ + (s + (N : ℂ))⁻¹) / 2 := by
    simp [hf]
  -- Each Bernoulli boundary term collapses to the closed form, with a sign flip.
  have hBeq : (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (iteratedDeriv (2 * k - 1) f (N : ℝ) - iteratedDeriv (2 * k - 1) f 0))
      = -(∑ k ∈ Finset.Icc 1 M,
          (bernoulli (2 * k) : ℂ) / (2 * k)
            * ((s + (N : ℂ)) ^ (-(2 * k : ℤ)) - s ^ (-(2 * k : ℤ)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfac : ((2 * k)! : ℂ) = (2 * k : ℂ) * ((2 * k - 1)! : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by lia : 2 * k ≠ 0)).symm
    have h2k : (2 * k : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by lia))
    have hfne : ((2 * k - 1)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [hf,
      iteratedDeriv_inv_add_ofReal s (2 * k - 1) (add_ofReal_ne_zero_of_re_pos hs (by positivity)),
      iteratedDeriv_inv_add_ofReal s (2 * k - 1) (add_ofReal_ne_zero_of_re_pos hs le_rfl),
      show (-1 : ℂ) ^ (2 * k - 1) = -1 from by
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 from by lia, pow_succ, pow_mul]; simp,
      show (-(((2 * k - 1 : ℕ) : ℤ) + 1)) = -(2 * k : ℤ) from by lia]
    push_cast
    rw [hfac]
    simp only [add_zero]
    field_simp
    ring
  rw [← sum_inv_add_eq_digamma_sub s hs N, hLHS, key, hIeq, hEeq, hBeq]
  ring

/-- Antitonicity of the negative integer power `t ↦ t^(-(p+1))` on the positive reals: for
`0 < a ≤ b`, `b^(-(p+1)) ≤ a^(-(p+1))`. -/
private theorem zpow_neg_add_one_le_of_le {p : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(↑p + 1 : ℤ)) ≤ a ^ (-(↑p + 1 : ℤ)) := by
  rw [show (-(↑p + 1 : ℤ)) = -↑(p + 1) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast]
  simpa using one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)

/-- Integrability of the pure power kernel `‖s + x‖^(-(p+1))` on `(0, ∞)`, for `Re s > 0` and
`p ≥ 1`. -/
private theorem integrableOn_Ioi_norm_zpow_inv_add (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))) (Set.Ioi (0 : ℝ)) := by
  -- `Re s + x ≤ ‖s + x‖`, whence both `Re s ≤ ‖s + x‖` (used near `0`) and `x ≤ ‖s + x‖` (tail).
  have hsum : ∀ x : ℝ, s.re + x ≤ ‖s + (x : ℂ)‖ := fun x ↦ by
    simpa only [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (s + (x : ℂ))
  have hmeas : Measurable (fun x : ℝ ↦ ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · apply Integrable.mono' (g := fun _ : ℝ ↦ s.re ^ (-(↑p + 1 : ℤ)))
      continuous_const.integrableOn_Ioc hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact zpow_neg_add_one_le_of_le hs (by linarith [hsum x, hx.1.le])
  · have hg2int : IntegrableOn (fun x : ℝ ↦ x ^ (-(↑p + 1 : ℤ))) (Set.Ioi (1 : ℝ)) := by
      have hlt : (-(↑p + 1 : ℝ)) < -1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      apply (integrableOn_Ioi_rpow_of_lt hlt one_pos).congr_fun _ measurableSet_Ioi
      intro x _
      change x ^ (-(↑p + 1 : ℝ)) = x ^ (-(↑p + 1 : ℤ))
      rw [← Real.rpow_intCast x (-(↑p + 1 : ℤ))]; congr 1; push_cast; ring
    apply Integrable.mono' (g := fun x : ℝ ↦ x ^ (-(↑p + 1 : ℤ))) hg2int
      hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact zpow_neg_add_one_le_of_le hx0 (by linarith [hsum x, hs.le])

/-- The integral `∫₀^∞ ‖s + x‖^(-(p+1)) dx ≤ κ · ‖s‖^(-p)`, the sharp `‖s‖`-decay, for
`Re s > 0` and `p ≥ 1`, with `κ = ∫₀^∞ (1 + w²)⁻¹ dw`. -/
private theorem integral_Ioi_norm_zpow_inv_add_le (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    ∫ x in Set.Ioi (0 : ℝ), ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))
      ≤ (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2)⁻¹) * ‖s‖ ^ (-(p : ℤ)) := by
  set r := ‖s‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hs)
  set F : ℝ → ℝ := fun x ↦ ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))
  have hscale : ∫ x in Set.Ioi (0 : ℝ), F x = r * ∫ x in Set.Ioi (0 : ℝ), F (r * x) := by
    have := MeasureTheory.integral_comp_mul_left_Ioi F 0 hr0
    simp only [mul_zero, smul_eq_mul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
  have hdomint : IntegrableOn (fun x : ℝ ↦ r ^ (-(↑p + 1 : ℤ)) * (1 + x ^ 2)⁻¹)
      (Set.Ioi (0 : ℝ)) := (integrable_inv_one_add_sq.const_mul _).integrableOn
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), F (r * x) ≤ r ^ (-(↑p + 1 : ℤ)) * (1 + x ^ 2)⁻¹ := by
    intro x hx
    have hx0 : 0 < x := hx
    have hA0 : 0 < ‖s + ((r * x : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr (add_ofReal_ne_zero_of_re_pos hs (by positivity))
    have hkey : r ^ (p + 1) * (1 + x ^ 2) ≤ ‖s + ((r * x : ℝ) : ℂ)‖ ^ (p + 1) := by
      set A := ‖s + ((r * x : ℝ) : ℂ)‖ with hA
      have hrsq : r ^ 2 = s.re ^ 2 + s.im ^ 2 := by
        rw [hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hAsq : A ^ 2 = (s.re + r * x) ^ 2 + s.im ^ 2 := by
        rw [hA, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        ring
      have hsq : r ^ 2 * (1 + x ^ 2) ≤ A ^ 2 := by
        rw [hAsq, hrsq]
        nlinarith [mul_nonneg hs.le (mul_nonneg hr0.le hx0.le)]
      have hAr : r ≤ A :=
        le_of_sq_le_sq (le_trans (by nlinarith [sq_nonneg x, hr0.le]) hsq) hA0.le
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by lia⟩
      calc r ^ (m + 1 + 1) * (1 + x ^ 2)
          = r ^ m * (r ^ 2 * (1 + x ^ 2)) := by ring
        _ ≤ A ^ m * A ^ 2 := mul_le_mul (pow_le_pow_left₀ hr0.le hAr m) hsq (by positivity)
              (pow_nonneg hA0.le m)
        _ = A ^ (m + 1 + 1) := by ring
    change ‖s + ((r * x : ℝ) : ℂ)‖ ^ (-(↑p + 1 : ℤ)) ≤ _
    rw [show (-(↑p + 1 : ℤ)) = -↑(p + 1) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, ← mul_inv]
    simpa using one_div_le_one_div_of_le (by positivity) hkey
  have hFrint : IntegrableOn (fun x : ℝ ↦ F (r * x)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff F 0 hr0).mpr
      (by rw [mul_zero]; exact integrableOn_Ioi_norm_zpow_inv_add s hs p hp)
  rw [hscale]
  have hpow : r * r ^ (-(↑p + 1 : ℤ)) = r ^ (-(p : ℤ)) := by
    have h1 : (-(p : ℤ)) = 1 + (-(↑p + 1)) := by ring
    rw [h1, zpow_add₀ hr0.ne', zpow_one]
  calc r * ∫ x in Set.Ioi (0 : ℝ), F (r * x)
      ≤ r * ∫ x in Set.Ioi (0 : ℝ), r ^ (-(↑p + 1 : ℤ)) * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hFrint hdomint measurableSet_Ioi hpt) hr0.le
    _ = (r * r ^ (-(↑p + 1 : ℤ))) * ∫ x in Set.Ioi (0 : ℝ), (1 + x ^ 2)⁻¹ := by
        rw [integral_const_mul]; ring
    _ = (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2)⁻¹) * ‖s‖ ^ (-(p : ℤ)) := by rw [hpow, ← hr]; ring

/-- Absolute convergence of the digamma remainder integral: for `Re s > 0` and `p ≥ 1`, the
integrand `B̃_p(x) · g_s⁽ᵖ⁾(x)` of the order-`p` Euler–Maclaurin remainder is integrable on
`(0, ∞)`. -/
theorem integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add
    (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x) (Set.Ioi (0 : ℝ)) := by
  have hCF : IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) *
      ((-1 : ℂ) ^ p * (p ! : ℂ) * (s + (x : ℂ)) ^ (-(↑p + 1 : ℤ)))) (Set.Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_bernoulliFun_fract_mul_of_norm_le p
      (h := fun x : ℝ ↦ (p ! : ℝ) * ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ)))
      ((integrableOn_Ioi_norm_zpow_inv_add s hs p hp).const_mul _)
      (by fun_prop : Measurable (fun x : ℝ ↦
        (-1 : ℂ) ^ p * (p ! : ℂ) * (s + (x : ℂ)) ^ (-(↑p + 1 : ℤ)))).aestronglyMeasurable
      (fun x _ ↦ le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
  apply hCF.congr_fun _ measurableSet_Ioi
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  dsimp only
  rw [iteratedDeriv_inv_add_ofReal s p (add_ofReal_ne_zero_of_re_pos hs hx0.le)]

/-- The improper digamma Euler–Maclaurin remainder
`R_p(g_s; 0, ∞) = (-1)^(p+1)/p! · ∫_{(0,∞)} B̃_p(x) · g_s⁽ᵖ⁾(x) dx`, the improper (`(0, ∞)`)
analogue of `eulerMaclaurinRemainder` for the digamma kernel `g_s(x) = (s + x)⁻¹`. -/
noncomputable def digammaRemainderIoi (s : ℂ) (p : ℕ) : ℂ :=
  (-1 : ℂ) ^ (p + 1) / (p ! : ℂ)
    * ∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x

/-- Shared norm bound for the digamma remainder: for `Re s > 0`, `p ≥ 1`, and `CB` a bound on
the periodized Bernoulli kernel norm, `‖R_p(g_s; 0, ∞)‖ ≤ CB · (π/2) · ‖s‖^(-p)`. -/
private theorem norm_digammaRemainderIoi_le_of_bound {s : ℂ} (hs : 0 < s.re)
    {p : ℕ} (hp : 1 ≤ p) {CB : ℝ} (hCB : ∀ x : ℝ, ‖(bernoulliFun p (Int.fract x) : ℂ)‖ ≤ CB) :
    ‖digammaRemainderIoi s p‖ ≤ CB * (π / 2) * ‖s‖ ^ (-(p : ℤ)) := by
  have hpfac : (0 : ℝ) < (p ! : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hCB0 : 0 ≤ CB := (norm_nonneg _).trans (hCB 0)
  have hZ : (0 : ℝ) ≤ ‖s‖ ^ (-(p : ℤ)) := zpow_nonneg (norm_nonneg _) _
  have hJ : ‖∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖
      ≤ (CB * (p ! : ℝ)) * (π / 2 * ‖s‖ ^ (-(p : ℤ))) := by
    calc ‖∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
                iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖
        ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(bernoulliFun p (Int.fract x) : ℂ) *
                  iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), (CB * (p ! : ℝ)) * ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ)) := by
          apply setIntegral_mono_on
            (integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add s hs p hp).norm
            ((integrableOn_Ioi_norm_zpow_inv_add s hs p hp).const_mul _) measurableSet_Ioi
          intro x hx
          rw [iteratedDeriv_inv_add_ofReal s p (add_ofReal_ne_zero_of_re_pos hs (hx : 0 < x).le),
            norm_mul, norm_mul, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Complex.norm_natCast, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hCB x) (by positivity))
            (zpow_nonneg (norm_nonneg _) _)
      _ = (CB * (p ! : ℝ)) * ∫ x in Set.Ioi (0 : ℝ), ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ)) :=
          integral_const_mul ..
      _ ≤ (CB * (p ! : ℝ)) * (π / 2 * ‖s‖ ^ (-(p : ℤ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [integral_Ioi_inv_one_add_sq] using integral_Ioi_norm_zpow_inv_add_le s hs p hp
  rw [digammaRemainderIoi, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div]
  calc (p ! : ℝ)⁻¹ * ‖∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
              iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖
      ≤ (p ! : ℝ)⁻¹ * ((CB * (p ! : ℝ)) * (π / 2 * ‖s‖ ^ (-(p : ℤ)))) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = CB * (π / 2) * ‖s‖ ^ (-(p : ℤ)) := by field_simp

/-- Explicit sup bound for the Bernoulli polynomials: for `k ≥ 1` and `x ∈ [0, 1]`,
`|B_k(x)| ≤ 4 · k! / (2π)^k`. The explicit analogue of the existential bound
`exists_norm_bernoulliFun_fract_le`. -/
theorem abs_bernoulliFun_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliFun k x| ≤ 4 * (k ! : ℝ) / (2 * π) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · -- `k = 1`: `B₁(x) = x - 1/2` and `1/2 ≤ 2/π`.
    have hkey : (1 : ℝ) / 2 ≤ 4 * ((1 : ℕ)! : ℝ) / (2 * π) ^ (1 : ℕ) := by
      rw [pow_one, Nat.factorial_one, Nat.cast_one, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d2]
    rw [bernoulliFun_one, abs_le]
    constructor <;> [linarith [hx.1]; linarith [hx.2]]
  replace hk : 2 ≤ k := hk
  have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  -- The dominating two-sided series `∑_{n ∈ ℤ} 1/n² = π²/3`.
  have hg : HasSum (fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 3) := by
    have h := HasSum.of_nat_of_neg (f := fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2)
      (by simpa using hasSum_zeta_two) (by simpa using hasSum_zeta_two)
    simpa [show π ^ 2 / 6 + π ^ 2 / 6 = π ^ 2 / 3 by ring] using h
  -- Pointwise domination of the Fourier summand by `1/n²`.
  have hbnd : ∀ n : ℤ, ‖(1 : ℂ) / (n : ℂ) ^ k * fourier n (x : AddCircle (1 : ℝ))‖
      ≤ (1 : ℝ) / (n : ℝ) ^ 2 := fun n ↦ by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_intCast]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [zero_pow (show k ≠ 0 by lia)]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      exact one_div_le_one_div_of_le (by positivity)
        (by rw [← sq_abs]; exact pow_le_pow_right₀ h1 hk)
  -- Take norms in the Fourier expansion: `(2π)^k/k! · |B_k(x)| ≤ ∑_{n ∈ ℤ} 1/n² = π²/3 ≤ 4`.
  have hle := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk hx).norm_le_of_bounded hg hbnd
  have hnorm : ‖-(2 * (π : ℂ) * Complex.I) ^ k / (k ! : ℂ) * (bernoulliFun k x : ℂ)‖
      = (2 * π) ^ k / (k ! : ℝ) * |bernoulliFun k x| := by
    rw [norm_mul, norm_div, norm_neg, norm_pow,
      show ‖2 * (π : ℂ) * Complex.I‖ = 2 * π from by simp [abs_of_pos Real.pi_pos],
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hπ12 : π ^ 2 / 3 ≤ 4 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hfac] at hle
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 * π) ^ k)]
  linarith [mul_le_mul_of_nonneg_right hπ12 hfac.le]

/-- Explicit digamma remainder bound: for `Re s > 0` and `p ≥ 1`,
`‖R_p(g_s; 0, ∞)‖ ≤ p! / (2π)^(p-1) · ‖s‖^(-p)`; the Euler–Maclaurin error bound for the complex
Gamma function in logarithmic-derivative form. -/
theorem norm_digammaRemainderIoi_le' (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    ‖digammaRemainderIoi s p‖ ≤ (p ! : ℝ) / (2 * π) ^ (p - 1) * ‖s‖ ^ (-(p : ℤ)) := by
  have hπ : 0 < π := Real.pi_pos
  refine (norm_digammaRemainderIoi_le_of_bound (CB := 4 * (p ! : ℝ) / (2 * π) ^ p) hs
    hp (fun x ↦ ?_)).trans (le_of_eq ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_bernoulliFun_le hp ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  · have hpw : (2 * π) ^ p = (2 * π) ^ (p - 1) * (2 * π) := by
      conv_lhs => rw [show p = (p - 1) + 1 from by lia]
      rw [pow_succ]
    have hpwpos : (0 : ℝ) < (2 * π) ^ (p - 1) := by positivity
    rw [hpw]; field_simp; ring

end Complex.Stirling

end MercuriSource22

/- Source module Zeta.Gamma.DigammaStirling. -/
section MercuriSource23

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Gauss's digamma limit and the vanishing Stirling constant

The Euler–Maclaurin/Stirling expansion of the digamma function, whose additive Stirling constant
vanishes. Establishing that uses the product structure of `Γ` through Euler/Gauss's limit
`GammaSeq s n → Γ s`.

## Main results

- `Complex.Stirling.tendstoLocallyUniformlyOn_gammaSeq`: on the open right half-plane
  `s ↦ Complex.GammaSeq s n` converges to `Γ` locally uniformly.
- `Complex.Stirling.tendsto_log_sub_sum_inv_add`: Gauss's digamma product limit
  `ψ(s) = lim_n (Log n - ∑_{j=0}^{n} (s + j)⁻¹)` for `Re s > 0`.
- `Complex.Stirling.tendsto_digamma_sub_log_atTop`: the leading constant vanishes,
  `ψ(s + N + 1) - Log(s + N) → 0` as `N → ∞`, for `Re s > 0`.
- `Complex.Stirling.digamma_eq_log_sub`: for `Re s > 0`,
  `ψ(s) = Log s - 1/(2s) - ∑_{k=1}^{M} B_{2k}/(2k) · s^{-2k} - R_{2M+1}(g_s; 0, ∞)`.
- `Complex.Stirling.norm_digamma_sub_log_le'`: the first-order consequence
  `‖ψ(s) - Log s + 1/(2s)‖ ≤ (1/12 + 3/(2π²a)) · ‖s‖^{-2}` for `Re s ≥ a > 0`.
-/

open MeasureTheory Filter Topology
open scoped Nat Real

namespace Complex.Stirling

/-- On the right half-plane, each shifted denominator `w + j` is nonzero. -/
private theorem add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (j : ℕ) :
    w + (j : ℂ) ≠ 0 := by
  intro h
  have hre : 0 < (w + (j : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [h] at hre; simp at hre

/-- `(s + N)⁻¹ → 0` as `N → ∞`. -/
theorem tendsto_inv_add_natCast_atTop {s : ℂ} :
    Tendsto (fun N : ℕ ↦ (s + (N : ℂ))⁻¹) atTop (𝓝 0) := by
  have hnorm_top : Tendsto (fun N : ℕ ↦ ‖s + (N : ℂ)‖) atTop atTop := by
    have hev : ∀ N : ℕ, s.re + (N : ℝ) ≤ ‖s + (N : ℂ)‖ := fun N ↦ by
      calc s.re + (N : ℝ) = (s + (N : ℂ)).re := by simp
        _ ≤ ‖s + (N : ℂ)‖ := Complex.re_le_norm _
    exact tendsto_atTop_mono hev
      (tendsto_atTop_add_const_left atTop s.re tendsto_natCast_atTop_atTop)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_inv, Pi.inv_def] using hnorm_top.inv_tendsto_atTop

/-- Term II of the vanishing Stirling constant: for `Re s > 0`, `Log N - Log(s + N) → 0` as
`N → ∞`. -/
private theorem tendsto_log_natCast_sub_log_add_atTop {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.log (N : ℂ) - Complex.log (s + (N : ℂ))) atTop (𝓝 0) := by
  have hsdiv : Tendsto (fun N : ℕ ↦ s / (N : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_const_div_atTop_nhds_zero_nat ‖s‖).congr fun N ↦ ?_
    rw [norm_div, Complex.norm_natCast]
  have h1 : Tendsto (fun N : ℕ ↦ 1 + s / (N : ℂ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hsdiv
  have hcont : ContinuousAt Complex.log 1 :=
    continuousAt_clog (Or.inl (by rw [Complex.one_re]; norm_num))
  have hlog : Tendsto (fun N : ℕ ↦ Complex.log (1 + s / (N : ℂ))) atTop (𝓝 0) := by
    have := (hcont.tendsto.comp h1)
    simpa [Function.comp_def, Complex.log_one] using this
  have hfact : ∀ᶠ N : ℕ in atTop,
      Complex.log (N : ℂ) - Complex.log (s + (N : ℂ)) = -Complex.log (1 + s / (N : ℂ)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsNne : s + (N : ℂ) ≠ 0 := add_natCast_ne_zero_of_re_pos hs N
    have hxne : 1 + s / (N : ℂ) ≠ 0 := by
      rw [show 1 + s / (N : ℂ) = (s + (N : ℂ)) / (N : ℂ) by field_simp; ring]
      exact div_ne_zero hsNne hNc
    have hsN : s + (N : ℂ) = ((N : ℝ) : ℂ) * (1 + s / (N : ℂ)) := by
      rw [Complex.ofReal_natCast]; field_simp; ring
    rw [hsN, Complex.log_ofReal_mul hr hxne, ← Complex.natCast_log]
    ring
  refine Tendsto.congr' (hfact.mono fun N h ↦ h.symm) ?_
  simpa using hlog.neg

/-- The interval-restricted Euler kernel `𝟙_{(0,n]}(x) · (1 - x/n)ⁿ` is nonnegative. -/
private theorem indicator_kernel_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x := by
  rw [Set.indicator_apply]
  split
  · rename_i hmem
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hmem.1 hmem.2
    have hx1 : x / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hmem.2
    exact pow_nonneg (by linarith) n
  · exact le_refl 0

/-- The interval-restricted Euler kernel `𝟙_{(0,n]}(x) · (1 - x/n)ⁿ` is bounded above by
`e^{-x}`. -/
private theorem indicator_kernel_le_exp (n : ℕ) (x : ℝ) :
    (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x ≤ Real.exp (-x) := by
  rw [Set.indicator_apply]
  split
  · rename_i hmem; exact Real.one_sub_div_pow_le_exp_neg hmem.2
  · exact (Real.exp_pos _).le

/-- The `s`-free domination `|𝟙_{(0,n]}(x)·(1 - x/n)ⁿ - e^{-x}| ≤ e^{-x}`. -/
private theorem abs_indicator_sub_exp_le (n : ℕ) (x : ℝ) :
    |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
      ≤ Real.exp (-x) := by
  rw [abs_le]
  refine ⟨by linarith [indicator_kernel_nonneg n x], ?_⟩
  linarith [indicator_kernel_le_exp n x, Real.exp_pos (-x)]

/-- The `s`-free dominating integrand `e^{-x}(x^{a-1} + x^{b-1})` is integrable on `(0, ∞)` for
`a, b > 0`. -/
private theorem integrableOn_exp_mul_two_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1))) (Set.Ioi 0) :=
  ((Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)).congr_fun
    (fun x _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- For `x > 0` and `a ≤ c ≤ b`, the weight `x^{c-1}` is dominated by `x^{a-1} + x^{b-1}`. -/
private theorem rpow_sub_one_le_add {a b c x : ℝ} (hx : 0 < x) (hac : a ≤ c) (hcb : c ≤ b) :
    x ^ (c - 1) ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rcases le_total 1 x with hx1 | hx1
  · have h := Real.rpow_le_rpow_of_exponent_le hx1 (show c - 1 ≤ b - 1 by linarith)
    have := Real.rpow_nonneg hx.le (a - 1); linarith
  · have h := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show a - 1 ≤ c - 1 by linarith)
    have := Real.rpow_nonneg hx.le (b - 1); linarith

/-- The error integrand `|𝟙_{(0,n]}(x)·(1 - x/n)ⁿ - e^{-x}| · (x^{a-1} + x^{b-1})` is
a.e.-strongly measurable. -/
private theorem aestronglyMeasurable_abs_indicator_sub_exp_mul (a b : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun x : ℝ ↦
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
        * (x ^ (a - 1) + x ^ (b - 1))) (volume.restrict (Set.Ioi 0)) := by
  have hW : ContinuousOn (fun x : ℝ ↦ x ^ (a - 1) + x ^ (b - 1)) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).add
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))
  have hker : Measurable fun x : ℝ ↦
      (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x :=
    Measurable.indicator
      ((continuous_const.sub (continuous_id.div_const _)).pow n).measurable measurableSet_Ioc
  have hexp : Measurable fun x : ℝ ↦ Real.exp (-x) :=
    (Real.continuous_exp.comp continuous_neg).measurable
  have habs : Measurable fun x : ℝ ↦
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)| := by
    simp only [abs_eq_max_neg]
    exact (hker.sub hexp).max (hker.sub hexp).neg
  exact (habs.aestronglyMeasurable).mul (hW.aestronglyMeasurable measurableSet_Ioi)

/-- The error integrand `|𝟙_{(0,n]}(x)·(1 - x/n)ⁿ - e^{-x}| · (x^{a-1} + x^{b-1})` is integrable on
`(0, ∞)`. -/
private theorem integrableOn_abs_indicator_sub_exp_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
        * (x ^ (a - 1) + x ^ (b - 1))) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_two_rpow ha hb).mono'
    (aestronglyMeasurable_abs_indicator_sub_exp_mul a b n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_indicator_sub_exp_le n x) (by positivity)

/-- Dominated convergence for the `s`-free error: as `n → ∞` the total error weight
`∫₀^∞ |𝟙_{(0,n]}(x)·(1 - x/n)ⁿ - e^{-x}| (x^{a-1} + x^{b-1}) dx → 0`. -/
private theorem tendsto_integral_abs_indicator_sub_exp_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ),
        |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
          * (x ^ (a - 1) + x ^ (b - 1))) atTop (𝓝 0) := by
  set F : ℕ → ℝ → ℝ := fun n x ↦
    |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
      * (x ^ (a - 1) + x ^ (b - 1)) with hFdef
  have h_bound : ∀ n, ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      ‖F n x‖ ≤ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1)) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [hFdef, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (abs_indicator_sub_exp_le n x) (by positivity)
  have h_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun n ↦ F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hconv : Tendsto (fun n : ℕ ↦
        (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) atTop
        (𝓝 (Real.exp (-x))) := by
      have key : Tendsto (fun n : ℕ ↦ (1 - x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-x))) := by
        refine (Real.tendsto_one_add_div_pow_exp (-x)).congr fun n ↦ ?_
        rw [neg_div, ← sub_eq_add_neg]
      refine key.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
      have hmem : x ∈ Set.Ioc 0 (n : ℝ) := ⟨hx0, by rw [← Nat.ceil_le]; exact hn⟩
      exact (Set.indicator_of_mem hmem (fun y ↦ (1 - y / (n : ℝ)) ^ n)).symm
    have hz : Tendsto (fun n : ℕ ↦
        |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|)
        atTop (𝓝 0) := by simpa using (hconv.sub_const (Real.exp (-x))).abs
    rw [hFdef]; simpa using hz.mul_const (x ^ (a - 1) + x ^ (b - 1))
  have hmain := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ))
    (fun x ↦ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1)))
    (fun n ↦ aestronglyMeasurable_abs_indicator_sub_exp_mul a b n)
    (integrableOn_exp_mul_two_rpow ha hb) h_bound h_lim
  simpa [hFdef] using hmain

/-- `GammaSeq` as an improper integral: for `0 < Re s` and `n ≠ 0`,
`GammaSeq s n = ∫_{(0,∞)} 𝟙_{(0,n]}(x)·(1 - x/n)ⁿ · x^{s-1}`. -/
private theorem GammaSeq_eq_setIntegral_indicator {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ),
      ↑((Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) * (x : ℂ) ^ (s - 1) := by
  have hpoint : ∀ x : ℝ,
      ↑((Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) * (x : ℂ) ^ (s - 1)
        = (Set.Ioc 0 (n : ℝ)).indicator
            (fun y ↦ (((1 - y / n) ^ n : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc 0 (n : ℝ)
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_mul]
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ)),
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hpoint x,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]

/-- The `GammaSeq` integrand `𝟙_{(0,n]}(x)·(1 - x/n)ⁿ · x^{s-1}` is integrable on `(0, ∞)` for
`0 < Re s`. -/
private theorem integrableOn_Ioi_indicator_kernel_mul_cpow {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦
        ↑((Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) * (x : ℂ) ^ (s - 1))
      (Set.Ioi (0 : ℝ)) := by
  refine (Real.GammaIntegral_convergent hs).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp
      (Measurable.indicator (by fun_prop) measurableSet_Ioc)).aestronglyMeasurable).mul
      (aestronglyMeasurable_ofReal_cpow_Ioi le_rfl (s - 1))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (indicator_kernel_nonneg n x)]
    exact mul_le_mul_of_nonneg_right (indicator_kernel_le_exp n x) (Real.rpow_nonneg hx0.le _)

/-- The `s`-free uniform bound: for `a ≤ Re s ≤ b` and `n ≥ 1`, `‖Γ(s) - GammaSeq(s, n)‖` is
bounded by the `s`-free total error weight. -/
private theorem norm_Gamma_sub_GammaSeq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.Gamma s - Complex.GammaSeq s n‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
            * (x ^ (a - 1) + x ^ (b - 1)) := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  set g : ℝ → ℝ := fun x ↦ (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x with hg
  have hΓint : IntegrableOn (fun x : ℝ ↦ (↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1))) (Set.Ioi 0) :=
    Complex.GammaIntegral_convergent hs
  have hΓ : Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), ↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hGSint : IntegrableOn (fun x : ℝ ↦ ↑(g x) * (x : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
    simpa only [hg] using integrableOn_Ioi_indicator_kernel_mul_cpow hs n
  have hGS : Complex.GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ), ↑(g x) * (x : ℂ) ^ (s - 1) := by
    simpa only [hg] using GammaSeq_eq_setIntegral_indicator hs (by lia : n ≠ 0)
  rw [hΓ, hGS, ← integral_sub hΓint hGSint]
  calc ‖∫ x in Set.Ioi (0 : ℝ),
          (↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) - ↑(g x) * (x : ℂ) ^ (s - 1))‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          ‖↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) - ↑(g x) * (x : ℂ) ^ (s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), |g x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)) := by
        refine setIntegral_mono_on (hΓint.sub hGSint).norm
          (integrableOn_abs_indicator_sub_exp_mul ha (lt_of_lt_of_le ha hab) n)
          measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : (0 : ℝ) < x := hx
        rw [show (↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) - ↑(g x) * (x : ℂ) ^ (s - 1))
              = (↑(Real.exp (-x) - g x) : ℂ) * (x : ℂ) ^ (s - 1) by push_cast; ring,
          norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (rpow_sub_one_le_add hx0 hsa hsb) (abs_nonneg _)

/-- Locally uniform Euler/Gauss limit: on the open right half-plane `{Re s > 0}` the sequence
`s ↦ Complex.GammaSeq s n` converges to `Γ` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_gammaSeq :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) ↦ Complex.GammaSeq s n) Complex.Gamma
      atTop {s : ℂ | 0 < s.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_re_gt 0)]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨xa, hxaK, hxa⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨xb, hxbK, hxb⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  have ha : 0 < xa.re := hKsub hxaK
  have hab : xa.re ≤ xb.re := isMinOn_iff.mp hxa xb hxbK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, (∫ x in Set.Ioi (0 : ℝ),
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
        * (x ^ (xa.re - 1) + x ^ (xb.re - 1))) < ε :=
    (tendsto_integral_abs_indicator_sub_exp_mul ha
      (lt_of_lt_of_le ha hab)).eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  intro s hsK
  rw [Complex.dist_eq]
  calc ‖Complex.Gamma s - Complex.GammaSeq s n‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
            * (x ^ (xa.re - 1) + x ^ (xb.re - 1)) :=
        norm_Gamma_sub_GammaSeq_le ha hab (isMinOn_iff.mp hxa s hsK) (isMaxOn_iff.mp hxb s hsK) hn1
    _ < ε := hn

/-- Gauss's digamma product limit: for `Re s > 0`,
`ψ(s) = lim_n (Log n - ∑_{j=0}^{n} (s + j)⁻¹)`. -/
theorem tendsto_log_sub_sum_inv_add {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹)
      atTop (𝓝 (Complex.digamma s)) := by
  have hΩ : s ∈ {z : ℂ | 0 < z.re} := hs
  -- Each `GammaSeq · n` (for `n ≥ 1`) is holomorphic on the right half-plane.
  have hdiff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w ↦ Complex.GammaSeq w n)
      {z : ℂ | 0 < z.re} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr (by lia)⟩
    have hnum : DifferentiableOn ℂ (fun w : ℂ ↦ (n : ℂ) ^ w * (n ! : ℂ)) {z : ℂ | 0 < z.re} :=
      ((differentiable_const_cpow_of_neZero (n : ℂ)).mul_const _).differentiableOn
    have hprod : DifferentiableOn ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))
        {z : ℂ | 0 < z.re} :=
      DifferentiableOn.fun_finsetProd fun j _ ↦ (differentiable_id.add_const _).differentiableOn
    have hden : ∀ w ∈ {z : ℂ | 0 < z.re},
        (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 := fun w hw ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ add_natCast_ne_zero_of_re_pos hw j
    simp only [Complex.GammaSeq]
    exact hnum.div hprod hden
  have hgne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hkey := Complex.logDeriv_tendsto (isOpen_re_gt 0) hΩ
    tendstoLocallyUniformlyOn_gammaSeq hdiff hgne
  rw [Complex.digamma_def]
  refine hkey.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr (by lia)⟩
  have hcpow_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (NeZero.ne _))
  have hfac_ne : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hAne : (n : ℂ) ^ s * (n ! : ℂ) ≠ 0 := mul_ne_zero hcpow_ne hfac_ne
  have hBne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ add_natCast_ne_zero_of_re_pos hs j
  have hdA : DifferentiableAt ℂ (fun w : ℂ ↦ (n : ℂ) ^ w * (n ! : ℂ)) s :=
    ((differentiable_const_cpow_of_neZero (n : ℂ)).mul_const _).differentiableAt
  have hdB : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) s :=
    DifferentiableAt.fun_finsetProd fun j _ ↦ (differentiable_id.add_const _).differentiableAt
  -- Logarithmic derivative of `n ^ w`: the constant `Log n`.
  have hlogcpow : logDeriv (fun w : ℂ ↦ (n : ℂ) ^ w) s = Complex.log (n : ℂ) := by
    rw [logDeriv_apply, Complex.deriv_const_cpow differentiableAt_fun_id (n : ℂ)]
    simp only [deriv_id'']
    rw [mul_one, mul_div_assoc, div_self hcpow_ne, mul_one]
  -- Logarithmic derivative of the product: `∑ (s + j)⁻¹`.
  have hlogprod : logDeriv (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) s
      = ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
    rw [show (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))
        = ∏ j ∈ Finset.range (n + 1), (fun w : ℂ ↦ w + (j : ℂ)) from by
          funext w; rw [Finset.prod_apply],
      logDeriv_prod (fun j _ ↦ add_natCast_ne_zero_of_re_pos hs j)
      (fun j _ ↦ (differentiable_id.add_const _).differentiableAt)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hderiv1 : deriv (fun w : ℂ ↦ w + (j : ℂ)) s = 1 := by simp
    rw [logDeriv_apply, hderiv1, one_div]
  rw [show (fun w ↦ Complex.GammaSeq w n)
      = (fun w : ℂ ↦ (n : ℂ) ^ w * (n ! : ℂ)) /
          fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)) from by
        funext w; rw [Pi.div_apply, Complex.GammaSeq],
    logDeriv_div s hAne hBne hdA hdB, logDeriv_mul_const s (n ! : ℂ) hfac_ne, hlogcpow, hlogprod]

/-- The additive Stirling constant vanishes: for `Re s > 0`,
`ψ(s + N + 1) - Log(s + N) → 0` as `N → ∞`. -/
theorem tendsto_digamma_sub_log_atTop {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.digamma (s + (N : ℂ) + 1) - Complex.log (s + (N : ℂ)))
      atTop (𝓝 0) := by
  -- Term I: `ψ(s+N+1) - Log N = ψ(s) - (Log N - ∑_{j=0}^N (s+j)⁻¹) → ψ(s) - ψ(s) = 0`.
  have hI : Tendsto (fun N : ℕ ↦ Complex.digamma (s + (N : ℂ) + 1) - Complex.log (N : ℂ))
      atTop (𝓝 0) := by
    have hrw : ∀ N : ℕ, Complex.digamma (s + (N : ℂ) + 1) - Complex.log (N : ℂ)
        = Complex.digamma s
          - (Complex.log (N : ℂ) - ∑ j ∈ Finset.range (N + 1), (s + (j : ℂ))⁻¹) := by
      intro N
      rw [sum_inv_add_eq_digamma_sub s hs N]; ring
    have hlim := tendsto_const_nhds (x := Complex.digamma s) |>.sub (tendsto_log_sub_sum_inv_add hs)
    rw [sub_self] at hlim
    exact hlim.congr fun N ↦ (hrw N).symm
  -- Term II: `Log N - Log(s+N) = -Log(1 + s/N) → 0`.
  have hII : Tendsto (fun N : ℕ ↦ Complex.log (N : ℂ) - Complex.log (s + (N : ℂ)))
      atTop (𝓝 0) := tendsto_log_natCast_sub_log_add_atTop hs
  -- Combine.
  have := hI.add hII
  rw [add_zero] at this
  exact this.congr fun N ↦ by ring

/-- Euler–Maclaurin/Stirling expansion of the digamma function: for every `s` with `Re s > 0`
and every `M : ℕ`,
`ψ(s) = Log s - 1/(2s) - ∑_{k=1}^{M} B_{2k}/(2k) · s^{-2k} - R_{2M+1}(g_s; 0, ∞)`,
with `R_{2M+1}(g_s; 0, ∞) = digammaRemainderIoi s (2M+1)` bounded by
`norm_digammaRemainderIoi_le'`. -/
theorem digamma_eq_log_sub (s : ℂ) (hs : 0 < s.re) (M : ℕ) :
    Complex.digamma s = Complex.log s - (2 * s)⁻¹
      - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      - digammaRemainderIoi s (2 * M + 1) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  -- The vanishing pieces as `N → ∞`.
  have hL1 : Tendsto (fun N : ℕ ↦ Complex.digamma (s + (N : ℂ) + 1) - Complex.log (s + (N : ℂ)))
      atTop (𝓝 0) := tendsto_digamma_sub_log_atTop hs
  have hL2 : Tendsto (fun N : ℕ ↦ (s + (N : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_add_natCast_atTop
  have hL3 : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun N : ℕ ↦ (s + (N : ℂ)) ^ (-(2 * k : ℤ))) atTop (𝓝 0) := by
    intro k hk
    have h2k : (2 * k) ≠ 0 := by lia
    have hrw : ∀ N : ℕ, (s + (N : ℂ)) ^ (-(2 * k : ℤ)) = ((s + (N : ℂ))⁻¹) ^ (2 * k) := by
      intro N
      rw [show (-(2 * k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        inv_pow]
    have hpow := hL2.pow (2 * k)
    rw [zero_pow h2k] at hpow
    exact hpow.congr fun N ↦ (hrw N).symm
  have hL4 : Tendsto
      (fun N : ℕ ↦ eulerMaclaurinRemainder (2 * M + 1)
        (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) 0 (N : ℝ))
      atTop (𝓝 (digammaRemainderIoi s (2 * M + 1))) := by
    simp only [Complex.eulerMaclaurinRemainder_eq, digammaRemainderIoi]
    exact (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add s hs (2 * M + 1) (by lia))
      tendsto_natCast_atTop_atTop).const_mul _
  have hSplus : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 M,
      (bernoulli (2 * k) : ℂ) / (2 * k) * (s + (N : ℂ)) ^ (-(2 * k : ℤ))) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.Icc 1 M) (fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simpa only [mul_zero] using (hL3 k hk1).const_mul ((bernoulli (2 * k) : ℂ) / (2 * k)))
    simpa using h
  -- The rearranged Euler–Maclaurin identity, equal to `ψ(s)` for every `N`.
  set seq : ℕ → ℂ := fun N ↦
    (Complex.digamma (s + (N : ℂ) + 1) - Complex.log (s + (N : ℂ)))
      + Complex.log s
      - (s⁻¹ + (s + (N : ℂ))⁻¹) / 2
      + (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * (s + (N : ℂ)) ^ (-(2 * k : ℤ)))
      - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      - eulerMaclaurinRemainder (2 * M + 1)
          (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) 0 (N : ℝ) with hseq
  have hconst : ∀ N : ℕ, Complex.digamma s = seq N := by
    intro N
    have h := sum_inv_add_eq s hs M N
    have hsplit : (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k)
          * ((s + (N : ℂ)) ^ (-(2 * k : ℤ)) - s ^ (-(2 * k : ℤ))))
        = (∑ k ∈ Finset.Icc 1 M,
            (bernoulli (2 * k) : ℂ) / (2 * k) * (s + (N : ℂ)) ^ (-(2 * k : ℤ)))
          - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit] at h
    simp only [hseq]
    linear_combination -h
  have htend : Tendsto seq atTop (𝓝 (Complex.log s - (2 * s)⁻¹
      - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      - digammaRemainderIoi s (2 * M + 1))) := by
    -- The combinator naturally lands on the limit with `0`s and `s⁻¹/2`; reconcile to `(2 * s)⁻¹`.
    have hcomb : Tendsto seq atTop (𝓝 (0 + Complex.log s - (s⁻¹ + 0) / 2 + 0
        - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
        - digammaRemainderIoi s (2 * M + 1))) := by
      rw [hseq]
      exact ((((hL1.add tendsto_const_nhds).sub
        ((tendsto_const_nhds.add hL2).div_const 2)).add hSplus).sub tendsto_const_nhds).sub hL4
    have hval : (0 + Complex.log s - (s⁻¹ + 0) / 2 + 0
          - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
          - digammaRemainderIoi s (2 * M + 1))
        = (Complex.log s - (2 * s)⁻¹
          - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
          - digammaRemainderIoi s (2 * M + 1)) := by
      field_simp
      ring
    rwa [hval] at hcomb
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hconst) htend

/-- Explicit first-order digamma bound: for `a > 0` and `Re s ≥ a`,
`‖ψ(s) - Log s + (2s)⁻¹‖ ≤ (1/12 + 3/(2π²a)) · ‖s‖^(-2)`. -/
theorem norm_digamma_sub_log_le' {a : ℝ} (ha : 0 < a) (s : ℂ) (has : a ≤ s.re) :
    ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖
      ≤ (1 / 12 + 3 / (2 * π ^ 2 * a)) * ‖s‖ ^ (-(2 : ℤ)) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hs : 0 < s.re := lt_of_lt_of_le ha has
  have hnpos : 0 < ‖s‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hs)
  have han : a ≤ ‖s‖ := le_trans has (Complex.re_le_norm s)
  have hsum : (∑ k ∈ Finset.Icc 1 1, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      = (bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ)) := by
    rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
  have hexp := digamma_eq_log_sub s hs 1
  rw [hsum, show (2 * 1 + 1) = 3 from rfl] at hexp
  have hE : Complex.digamma s - Complex.log s + (2 * s)⁻¹
      = -((bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ))) - digammaRemainderIoi s 3 := by
    rw [hexp]; ring
  have hb2 : ‖(bernoulli 2 : ℂ) / 2‖ = 1 / 12 := by
    rw [bernoulli_two, norm_div, Complex.norm_ratCast]; norm_num
  have hR3 := norm_digammaRemainderIoi_le' s hs 3 (by norm_num)
  rw [show (3 ! : ℝ) = 6 from by norm_num [Nat.factorial], show (3 - 1) = 2 from rfl] at hR3
  have hsnorm3 : ‖s‖ ^ (-(3 : ℤ)) ≤ a⁻¹ * ‖s‖ ^ (-(2 : ℤ)) := by
    rw [show (-(3 : ℤ)) = -(2 : ℤ) + -(1 : ℤ) from by ring, zpow_add₀ hnpos.ne', zpow_neg_one,
      mul_comm (a⁻¹) (‖s‖ ^ (-(2 : ℤ)))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha han) (zpow_nonneg (norm_nonneg _) _)
  calc ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖
      = ‖-((bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ))) - digammaRemainderIoi s 3‖ := by rw [hE]
    _ ≤ ‖-((bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ)))‖ + ‖digammaRemainderIoi s 3‖ :=
        norm_sub_le _ _
    _ = 1 / 12 * ‖s‖ ^ (-(2 : ℤ)) + ‖digammaRemainderIoi s 3‖ := by
        rw [norm_neg, norm_mul, norm_zpow, hb2]
    _ ≤ 1 / 12 * ‖s‖ ^ (-(2 : ℤ)) + 6 / (2 * π) ^ 2 * ‖s‖ ^ (-(3 : ℤ)) := by linarith [hR3]
    _ ≤ 1 / 12 * ‖s‖ ^ (-(2 : ℤ)) + 6 / (2 * π) ^ 2 * (a⁻¹ * ‖s‖ ^ (-(2 : ℤ))) := by
        linarith [mul_le_mul_of_nonneg_left hsnorm3 (by positivity : (0 : ℝ) ≤ 6 / (2 * π) ^ 2)]
    _ = (1 / 12 + 3 / (2 * π ^ 2 * a)) * ‖s‖ ^ (-(2 : ℤ)) := by
        have hane : a ≠ 0 := ha.ne'
        have hπne : π ≠ 0 := hπ.ne'
        field_simp
        ring

end Complex.Stirling

end MercuriSource23

/- Source module Zeta.Gamma.Growth. -/
section MercuriSource24

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Growth of `|Γ|` on vertical lines

The two-sided vertical-strip growth bound for the complex Gamma function (`sec:gs_growth`):
for fixed `0 < a ≤ b` there are `0 < c₁ ≤ c₂` with
`c₁·|t|^{σ-1/2}·e^{-(π/2)|t|} ≤ ‖Γ(σ + it)‖ ≤ c₂·|t|^{σ-1/2}·e^{-(π/2)|t|}` for `σ ∈ [a, b]`,
`|t| ≥ 1`, together with the branch-free derivative identity and closed-form integrals it rests on.

## Main results

* `Complex.hasDerivAt_log_norm`, `Complex.hasDerivAt_log_norm_Gamma_comp`,
  `Complex.hasDerivAt_log_norm_Gamma_vertical` (`lem:gs_deriv_logabs`):
  `d/dt log‖Γ(σ + it)‖ = -Im ψ(σ + it)`.
* `Complex.integral_im_log_add_ofReal_mul_I` (`lem:gs_arg_integral`):
  `∫₀ᵗ Im Log(σ + iτ) dτ = t·arctan(t/σ) - (σ/2)·log(1 + t²/σ²)`.
* `Complex.continuousAt_digamma`: continuity of `ψ` on `{Re > 0}`.
* `Complex.log_norm_Gamma_remainder_le`: the uniform remainder bound with explicit constants.
* `Complex.norm_Gamma_vertical_le` (`thm:gs_Gamma_growth`): the growth bound.
-/

open MeasureTheory
open scoped Topology

namespace Complex
open Complex.Stirling

/-- Derivative of `u ↦ arctan (u / σ)`. -/
private theorem hasDerivAt_arctan_div (σ u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.arctan (u / σ)) (1 / (1 + (u / σ) ^ 2) * (1 / σ)) u := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / σ) (1 / σ) u := (hasDerivAt_id u).div_const σ
  simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (u / σ)).comp u hd1

/-- Derivative of `u ↦ log (σ² + u²)` for `σ > 0`. -/
private theorem hasDerivAt_log_sq_add {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (σ ^ 2 + u ^ 2)) ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u)) u := by
  have hpos : (0 : ℝ) < σ ^ 2 + u ^ 2 := by positivity
  have hin : HasDerivAt (fun u : ℝ ↦ σ ^ 2 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (σ ^ 2)
  simpa only [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp u hin

/-- The logarithmic identity `log(1 + t²/σ²) = log(σ² + t²) - log(σ²)` for `σ > 0`. -/
private theorem log_one_add_sq_div {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.log (1 + t ^ 2 / σ ^ 2) = Real.log (σ ^ 2 + t ^ 2) - Real.log (σ ^ 2) := by
  have hσne : σ ≠ 0 := hσ.ne'
  rw [show (1 + t ^ 2 / σ ^ 2) = (σ ^ 2 + t ^ 2) / σ ^ 2 by field_simp,
    Real.log_div (by positivity) (by positivity)]

/-- Branch-free derivative of `log‖G‖`: for a complex-valued path `G : ℝ → ℂ` differentiable
at `x` with `G x ≠ 0`, the real function `t ↦ log‖G t‖` is differentiable at `x` with derivative
`Re(G'(x) / G x)`. -/
theorem hasDerivAt_log_norm {G : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hG : HasDerivAt G g' x) (hne : G x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log ‖G t‖) (g' / G x).re x := by
  have hpos : (0 : ℝ) < ‖G x‖ ^ 2 := by positivity
  have hnsq := HasDerivAt.norm_sq hG
  have hlog0 := (Real.hasDerivAt_log hpos.ne').comp x hnsq
  have hfun : (fun t ↦ Real.log ‖G t‖) = fun t ↦ (2 : ℝ)⁻¹ * Real.log (‖G t‖ ^ 2) := by
    funext t; rw [Real.log_pow]; push_cast; ring
  rw [hfun]
  have hval : (g' / G x).re
      = (2 : ℝ)⁻¹ * ((‖G x‖ ^ 2)⁻¹ * (2 * inner ℝ (G x) g')) := by
    rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hval]
  exact hlog0.const_mul (2 : ℝ)⁻¹

/-- Chain rule for `log‖Γ ∘ φ‖`: for a complex path `φ : ℝ → ℂ` differentiable at `x` whose
value `φ x` lies in the right half-plane, `d/dx log‖Γ(φ x)‖ = Re (φ'(x) · ψ(φ x))` with
`ψ = Complex.digamma`. -/
theorem hasDerivAt_log_norm_Gamma_comp {φ : ℝ → ℂ} {φ' : ℂ} {x : ℝ}
    (hφ : HasDerivAt φ φ' x) (hre : 0 < (φ x).re) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖Complex.Gamma (φ u)‖)
      (φ' * Complex.digamma (φ x)).re x := by
  have hG : HasDerivAt (fun u : ℝ ↦ Complex.Gamma (φ u)) (deriv Complex.Gamma (φ x) * φ') x := by
    simpa only [Function.comp_def] using
      (differentiableAt_Gamma_of_re_pos hre).hasDerivAt.comp x hφ
  convert hasDerivAt_log_norm hG (Complex.Gamma_ne_zero_of_re_pos hre) using 2
  rw [Complex.digamma_def, logDeriv_apply]
  field_simp

/-- Vertical derivative of `log|Γ|` (`lem:gs_deriv_logabs`): for `σ > 0` and `t ∈ ℝ`,
`d/dt log‖Γ(σ + i t)‖ = -Im ψ(σ + i t)`, with `ψ = Complex.digamma`. -/
theorem hasDerivAt_log_norm_Gamma_vertical {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)
      (-(Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I)).im) t := by
  have hpath : HasDerivAt (fun τ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (σ : ℂ)
  simpa [Complex.I_mul_re] using hasDerivAt_log_norm_Gamma_comp hpath (by simp [hσ])

/-- The integrated argument (`lem:gs_arg_integral`): for `σ > 0` and any `t`,
`∫₀ᵗ Im Log(σ + i τ) dτ = t·arctan(t/σ) - (σ/2)·log(1 + t²/σ²)`. -/
theorem integral_im_log_add_ofReal_mul_I {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im)
      = t * Real.arctan (t / σ) - σ / 2 * Real.log (1 + t ^ 2 / σ ^ 2) := by
  have hσne : σ ≠ 0 := hσ.ne'
  -- The integrand is `arg(σ + iτ) = arctan(τ/σ)`.
  have harg : ∀ τ : ℝ, (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im = Real.arctan (τ / σ) := by
    intro τ
    have hre : ((σ : ℂ) + (τ : ℂ) * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + (τ : ℂ) * Complex.I).im = τ := by simp
    rw [Complex.log_im, Complex.arg_eq_arctan (by rw [hre]; exact hσ), hre, him]
  -- An explicit antiderivative of `u ↦ arctan(u/σ)`.
  have hF : ∀ u : ℝ, HasDerivAt
      (fun u ↦ u * Real.arctan (u / σ) - σ / 2 * Real.log (σ ^ 2 + u ^ 2))
      (Real.arctan (u / σ)) u := by
    intro u
    have hp1 : HasDerivAt (fun u ↦ u * Real.arctan (u / σ))
        (1 * Real.arctan (u / σ) + u * (1 / (1 + (u / σ) ^ 2) * (1 / σ))) u :=
      (hasDerivAt_id u).mul (hasDerivAt_arctan_div σ u)
    have hp2 : HasDerivAt (fun u ↦ σ / 2 * Real.log (σ ^ 2 + u ^ 2))
        (σ / 2 * ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u))) u := (hasDerivAt_log_sq_add hσ u).const_mul (σ / 2)
    have hval : 1 * Real.arctan (u / σ) + u * (1 / (1 + (u / σ) ^ 2) * (1 / σ))
          - σ / 2 * ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u)) = Real.arctan (u / σ) := by
      have hne1 : (1 + (u / σ) ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    exact hval ▸ hp1.sub hp2
  have hcont : IntervalIntegrable (fun τ ↦ Real.arctan (τ / σ)) volume 0 t :=
    (Real.continuous_arctan.comp (continuous_id.div_const σ)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_congr (g := fun τ ↦ Real.arctan (τ / σ)) (fun τ _ ↦ harg τ),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u) hcont]
  rw [log_one_add_sq_div hσ]
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-- Continuity of the digamma function on the right half-plane: for `Re z > 0`, `ψ = digamma`
is continuous at `z`. -/
theorem continuousAt_digamma {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.digamma z :=
  (differentiableAt_digamma hz).continuousAt

/-- The integrand `τ ↦ Im ψ(σ + i τ)` is continuous for `σ > 0`. -/
private theorem continuous_im_digamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (Complex.continuous_im.continuousAt.comp
      (continuousAt_digamma (z := (σ : ℂ) + (τ : ℂ) * Complex.I) (by simpa using hσ))).comp
        (f := fun τ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) (by fun_prop)

/-- The imaginary part of `(2(σ + i τ))⁻¹`, in closed form. -/
private theorem inv_two_z_im {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im = -τ / (2 * (σ ^ 2 + τ ^ 2)) := by
  simp [Complex.inv_im, Complex.normSq_apply]; field_simp [hσ.ne']

/-- The vertical integral of `Im (2(σ + iτ))⁻¹` in closed form: `-(1/4) log(1 + t²/σ²)`. -/
private theorem integral_inv_two_z_im {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im)
      = -(1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2) := by
  rw [intervalIntegral.integral_congr (g := fun τ ↦ -τ / (2 * (σ ^ 2 + τ ^ 2)))
    (fun τ _ ↦ inv_two_z_im hσ τ)]
  have hH : ∀ u : ℝ, HasDerivAt (fun u ↦ -(1 / 4) * Real.log (σ ^ 2 + u ^ 2))
      (-u / (2 * (σ ^ 2 + u ^ 2))) u := by
    intro u
    have hval : -(1 / 4) * ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u)) = -u / (2 * (σ ^ 2 + u ^ 2)) := by
      have : (σ ^ 2 + u ^ 2) ≠ 0 := by positivity
      field_simp; ring
    exact hval ▸ (hasDerivAt_log_sq_add hσ u).const_mul (-(1 / 4))
  have hcont : IntervalIntegrable (fun τ ↦ -τ / (2 * (σ ^ 2 + τ ^ 2))) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH u) hcont]
  rw [log_one_add_sq_div hσ]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

/-- The vertical integral of `(σ² + τ²)⁻¹` in closed form: `arctan(t/σ)/σ`. -/
private theorem integral_inv_sq_add {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (σ ^ 2 + τ ^ 2)⁻¹) = Real.arctan (t / σ) / σ := by
  have hF : ∀ u : ℝ, HasDerivAt (fun u ↦ Real.arctan (u / σ) / σ) ((σ ^ 2 + u ^ 2)⁻¹) u := by
    intro u
    have hval : 1 / (1 + (u / σ) ^ 2) * (1 / σ) / σ = (σ ^ 2 + u ^ 2)⁻¹ := by
      have hσne : σ ≠ 0 := hσ.ne'
      have : (1 + (u / σ) ^ 2) ≠ 0 := by positivity
      field_simp
    exact hval ▸ (hasDerivAt_arctan_div σ u).div_const σ
  have hcont : IntervalIntegrable (fun τ ↦ (σ ^ 2 + τ ^ 2)⁻¹) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u) hcont]
  simp only [zero_div, Real.arctan_zero, sub_zero]

/-- `Im E(σ + iτ)`, the imaginary part of the digamma Stirling error
`E(s) = ψ(s) - Log s + (2s)⁻¹` (`cor:gs_digamma_first_order`), restricted to the vertical line
`s = σ + iτ`. -/
private noncomputable def imDigammaError (σ τ : ℝ) : ℝ :=
  (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I) - Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)
    + (2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im

/-- The integrand `τ ↦ Im Log(σ + i τ)` is continuous for `σ > 0`. -/
private theorem continuous_im_log_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    Complex.continuous_im.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun τ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) τ).clog
        (Or.inl (by simpa using hσ)))

/-- The integrand `τ ↦ Im (2(σ + i τ))⁻¹` is continuous for `σ > 0`. -/
private theorem continuous_im_inv_two_z {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    Complex.continuous_im.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun τ : ℝ ↦ 2 * ((σ : ℂ) + (τ : ℂ) * Complex.I)) τ).inv₀
        (mul_ne_zero two_ne_zero (Complex.ne_zero_of_re_pos (by simpa using hσ))))

/-- The integrand `τ ↦ Im E(σ + i τ)` is continuous for `σ > 0`. -/
private theorem continuous_imDigammaError {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ imDigammaError σ τ) := by
  unfold imDigammaError; simp only [Complex.add_im, Complex.sub_im]
  exact ((continuous_im_digamma_vertical hσ).sub (continuous_im_log_vertical hσ)).add
    (continuous_im_inv_two_z hσ)

/-- Exact vertical integral identity for `log|Γ|`: for `σ > 0`,
`log‖Γ(σ + it)‖ = log‖Γ(σ)‖ - t·arctan(t/σ) + (σ/2 - 1/4)·log(1 + t²/σ²) - ∫₀ᵗ Im E(σ + iτ) dτ`. -/
private theorem log_norm_Gamma_vertical_eq {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = Real.log ‖Complex.Gamma (σ : ℂ)‖ - t * Real.arctan (t / σ)
        + (σ / 2 - 1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2)
        - ∫ τ in (0 : ℝ)..t, imDigammaError σ τ := by
  have ii_ψ : IntervalIntegrable
      (fun τ : ℝ ↦ (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) volume 0 t :=
    (continuous_im_digamma_vertical hσ).intervalIntegrable 0 t
  have ii_log : IntervalIntegrable
      (fun τ : ℝ ↦ (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) volume 0 t :=
    (continuous_im_log_vertical hσ).intervalIntegrable 0 t
  have ii_inv : IntervalIntegrable
      (fun τ : ℝ ↦ ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im) volume 0 t :=
    (continuous_im_inv_two_z hσ).intervalIntegrable 0 t
  -- FTC on `lem:gs_deriv_logabs`: `-∫₀ᵗ Im ψ = log‖Γ(σ + it)‖ - log‖Γ(σ)‖`
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ Real.log ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)
    (fun x _ ↦ hasDerivAt_log_norm_Gamma_vertical hσ x) ii_ψ.neg
  rw [intervalIntegral.integral_neg, Complex.ofReal_zero, zero_mul, add_zero] at hftc
  -- `∫ Im E = ∫ Im ψ - ∫ Im Log + ∫ Im (2z)⁻¹`, the last two in closed form
  have hE : (∫ τ in (0 : ℝ)..t, imDigammaError σ τ)
      = ((∫ τ in (0 : ℝ)..t, (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I)).im)
          - ∫ τ in (0 : ℝ)..t, (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im)
        + ∫ τ in (0 : ℝ)..t, ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im := by
    rw [← intervalIntegral.integral_sub ii_ψ ii_log,
      ← intervalIntegral.integral_add (ii_ψ.sub ii_log) ii_inv]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      simp only [imDigammaError, Complex.add_im, Complex.sub_im]
  rw [integral_im_log_add_ofReal_mul_I hσ, integral_inv_two_z_im hσ] at hE
  linarith [hftc, hE]

/-- `σ ↦ log‖Γ(σ)‖` is bounded on the compact interval `[a, b]` (with `a > 0`). -/
private theorem log_norm_Gamma_bounded {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, ∀ σ ∈ Set.Icc a b, |Real.log ‖Complex.Gamma (σ : ℂ)‖| ≤ M := by
  have hcontOn : ContinuousOn (fun σ : ℝ ↦ Real.log ‖Complex.Gamma (σ : ℂ)‖) (Set.Icc a b) := by
    intro σ hσ
    have hsre : (0 : ℝ) < ((σ : ℂ)).re := by simpa using lt_of_lt_of_le ha hσ.1
    have hΓc : ContinuousAt (fun σ : ℝ ↦ Complex.Gamma (σ : ℂ)) σ :=
      (differentiableAt_Gamma_of_re_pos hsre).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    exact ((hΓc.norm).log
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hsre))).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontOn
  exact ⟨M, fun σ hσ ↦ by simpa [Real.norm_eq_abs] using hM σ hσ⟩

/-- The cancellation `t(π/2 - arctan(t/σ))` lies in `[0, b]` for `0 < σ ≤ b`, `t ≥ 1`. -/
private theorem pi_div_two_sub_arctan_bound {b σ t : ℝ} (hσ : 0 < σ) (hσb : σ ≤ b) (ht : 1 ≤ t) :
    0 ≤ Real.pi / 2 * t - t * Real.arctan (t / σ) ∧
    Real.pi / 2 * t - t * Real.arctan (t / σ) ≤ b := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have harc_lt : Real.arctan (t / σ) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  refine ⟨by nlinarith [harc_lt, htpos], ?_⟩
  have hxpos : 0 < t / σ := by positivity
  have hinv : Real.arctan (σ / t) = Real.pi / 2 - Real.arctan (t / σ) := by
    have := Real.arctan_inv_of_pos hxpos
    rwa [inv_div] at this
  have hB : Real.pi / 2 * t - t * Real.arctan (t / σ) = t * Real.arctan (σ / t) := by
    rw [hinv]; ring
  rw [hB]
  have h1 : Real.arctan (σ / t) ≤ σ / t := Real.arctan_le_self (by positivity)
  have h2 : t * Real.arctan (σ / t) ≤ t * (σ / t) := mul_le_mul_of_nonneg_left h1 htpos.le
  have h3 : t * (σ / t) = σ := by field_simp
  linarith [h2, h3, hσb]

/-- The combined logarithmic term `(σ/2 - 1/4)·log(1 + t²/σ²) - (σ - 1/2)·log t` is bounded
uniformly for `σ ∈ [a, b]`, `t ≥ 1`. -/
private theorem abs_log_growth_term_le {a b σ t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσa : a ≤ σ) (hσb : σ ≤ b) (ht : 1 ≤ t) :
    |(σ / 2 - 1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2) - (σ - 1 / 2) * Real.log t|
      ≤ (b / 2 + 1 / 4) * (|Real.log (1 / b ^ 2)| + |Real.log (1 + 1 / a ^ 2)|) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hb : 0 < b := lt_of_lt_of_le ha hab
  -- `1 + t²/σ² = t²·y` with `y = 1/t² + 1/σ²`, so the `log t` terms cancel exactly.
  set y := 1 / t ^ 2 + 1 / σ ^ 2 with hy
  have hLid : Real.log (1 + t ^ 2 / σ ^ 2) - 2 * Real.log t = Real.log y := by
    rw [show (1 + t ^ 2 / σ ^ 2) = t ^ 2 * y by rw [hy]; field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  rw [show (σ / 2 - 1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2) - (σ - 1 / 2) * Real.log t
      = (σ / 2 - 1 / 4) * Real.log y by
    rw [show (σ - 1 / 2) = 2 * (σ / 2 - 1 / 4) by ring, ← hLid]; ring, abs_mul]
  -- Both factors are bounded: the coefficient by `b/2 + 1/4`, and `y ∈ [1/b², 1 + 1/a²]`.
  have hyU : y ≤ 1 + 1 / a ^ 2 := by
    have h1t : 1 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [ht]
    have : 1 / σ ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [hσa])
    rw [hy]; linarith
  have hyL : 1 / b ^ 2 ≤ y := by
    have : 1 / b ^ 2 ≤ 1 / σ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [hσb])
    have : (0 : ℝ) < 1 / t ^ 2 := by positivity
    rw [hy]; linarith
  have hlogbound : |Real.log y| ≤ |Real.log (1 / b ^ 2)| + |Real.log (1 + 1 / a ^ 2)| := by
    have hup := Real.log_le_log (show (0 : ℝ) < y by rw [hy]; positivity) hyU
    have hlo := Real.log_le_log (show (0 : ℝ) < 1 / b ^ 2 by positivity) hyL
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (1 / b ^ 2)), abs_nonneg (Real.log (1 + 1 / a ^ 2))]
    · linarith [le_abs_self (Real.log (1 + 1 / a ^ 2)), abs_nonneg (Real.log (1 / b ^ 2))]
  exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith) hlogbound (abs_nonneg _)
    (by linarith)

/-- Bound on the error integral: for `σ ≥ a > 0` and `t ≥ 0`, given the first-order digamma
bound `‖E(s)‖ ≤ C₀‖s‖⁻²`, one has `|∫₀ᵗ Im E(σ + iτ) dτ| ≤ C₀·π/(2a)`, uniformly in `t`. -/
private theorem abs_integral_imDigammaError_le {a : ℝ} (ha : 0 < a) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hbound : ∀ s : ℂ, a ≤ s.re →
      ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ C₀ * ‖s‖ ^ (-(2 : ℤ)))
    {σ : ℝ} (hσa : a ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    |∫ τ in (0 : ℝ)..t, imDigammaError σ τ| ≤ C₀ * Real.pi / (2 * a) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  -- pointwise: `|Im E| ≤ ‖E‖ ≤ C₀‖σ + iτ‖⁻² = C₀ (σ² + τ²)⁻¹`
  have hpt : ∀ τ : ℝ, |imDigammaError σ τ| ≤ C₀ * (σ ^ 2 + τ ^ 2)⁻¹ := fun τ ↦ by
    have hsq : ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ (2 : ℕ) = σ ^ 2 + τ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    have h2 := hbound ((σ : ℂ) + (τ : ℂ) * Complex.I) (by simpa using hσa)
    rw [show ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ (-(2 : ℤ)) = (σ ^ 2 + τ ^ 2)⁻¹ by
      rw [zpow_neg, ← hsq]; norm_cast] at h2
    exact le_trans (Complex.abs_im_le_norm _) h2
  have iiE : IntervalIntegrable (fun τ ↦ |imDigammaError σ τ|) volume 0 t :=
    ((continuous_imDigammaError hσ).abs).intervalIntegrable 0 t
  have iiB : IntervalIntegrable (fun τ ↦ C₀ * (σ ^ 2 + τ ^ 2)⁻¹) volume 0 t :=
    (Continuous.mul continuous_const
      (Continuous.inv₀ (by fun_prop) (fun x ↦ by positivity))).intervalIntegrable 0 t
  have harc : Real.arctan (t / σ) ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two _)
  calc |∫ τ in (0 : ℝ)..t, imDigammaError σ τ|
      ≤ ∫ τ in (0 : ℝ)..t, |imDigammaError σ τ| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ τ in (0 : ℝ)..t, C₀ * (σ ^ 2 + τ ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on ht iiE iiB (fun x _ ↦ hpt x)
    _ = C₀ * (Real.arctan (t / σ) / σ) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sq_add hσ]
    _ ≤ C₀ * (Real.pi / 2 / a) := mul_le_mul_of_nonneg_left (by gcongr) hC₀.le
    _ = C₀ * Real.pi / (2 * a) := by rw [div_div]; ring

/-- Explicit uniform two-sided bound on the remainder `log‖Γ(σ + it)‖ - ((σ - 1/2)·log t -
(π/2)·t)`, in terms of given constants `M` (a bound on `|log‖Γ(σ)‖|` over `[a, b]`) and `C₀` (the
digamma-remainder constant). -/
theorem log_norm_Gamma_remainder_le {a b M C₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : ∀ σ ∈ Set.Icc a b, |Real.log ‖Complex.Gamma (σ : ℂ)‖| ≤ M) (hC₀ : 0 < C₀)
    (hCb : ∀ s : ℂ, a ≤ s.re →
      ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ C₀ * ‖s‖ ^ (-(2 : ℤ)))
    {σ : ℝ} (hσa : a ≤ σ) (hσb : σ ≤ b) {t : ℝ} (ht : 1 ≤ t) :
    |Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      - ((σ - 1 / 2) * Real.log t - Real.pi / 2 * t)|
      ≤ M + b + (b / 2 + 1 / 4) * (|Real.log (1 / b ^ 2)| + |Real.log (1 + 1 / a ^ 2)|)
        + C₀ * Real.pi / (2 * a) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one ht
  rw [log_norm_Gamma_vertical_eq hσ]
  have hA := abs_le.mp (hM σ ⟨hσa, hσb⟩)
  obtain ⟨hB0, hBb⟩ := pi_div_two_sub_arctan_bound hσ hσb ht
  have hC := abs_le.mp (abs_log_growth_term_le ha hab hσa hσb ht)
  have hD := abs_le.mp (abs_integral_imDigammaError_le ha C₀ hC₀ hCb hσa ht0)
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> linarith [hA.1, hA.2, hB0, hBb, hC.1, hC.2, hD.1, hD.2]

/-- Uniform two-sided bound on the remainder `log‖Γ(σ + it)‖ - ((σ - 1/2)·log t - (π/2)·t)`
for `σ ∈ [a, b]`, `t ≥ 1`. -/
private theorem log_norm_Gamma_remainder_bounded {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ, 1 ≤ t →
      |Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        - ((σ - 1 / 2) * Real.log t - Real.pi / 2 * t)| ≤ K := by
  obtain ⟨M, hM⟩ := log_norm_Gamma_bounded (a := a) (b := b) ha
  have hC₀ : (0 : ℝ) < 1 / 12 + 3 / (2 * Real.pi ^ 2 * a) := by positivity
  have hCb := fun s has ↦ Complex.Stirling.norm_digamma_sub_log_le' ha s has
  exact ⟨_, fun σ hσa hσb t ht ↦ log_norm_Gamma_remainder_le ha hab hM hC₀ hCb hσa hσb ht⟩

/-- The `τ ≥ 1` half of `norm_Gamma_vertical_le`, with `c₁ = e^{-K}`, `c₂ = e^{K}` for `K` the
additive constant of the uniform log-remainder bound. -/
private theorem norm_Gamma_vertical_le_of_one_le {a b K : ℝ} (ha : 0 < a)
    (hK : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ, 1 ≤ t →
      |Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        - ((σ - 1 / 2) * Real.log t - Real.pi / 2 * t)| ≤ K)
    {σ : ℝ} (hσa : a ≤ σ) (hσb : σ ≤ b) {τ : ℝ} (hτ : 1 ≤ τ) :
    Real.exp (-K) * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ)
        ≤ ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ Real.exp K * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ
  have hsre : (0 : ℝ) < ((σ : ℂ) + (τ : ℂ) * Complex.I).re := by simp [hσ]
  have hG : 0 < ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hsre)
  set G := ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  set P := τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) with hPdef
  have hP : 0 < P := by rw [hPdef]; positivity
  have hlogP : Real.log P = (σ - 1 / 2) * Real.log τ - Real.pi / 2 * τ := by
    rw [hPdef, Real.log_mul (by positivity) (by positivity), Real.log_rpow hτ0, Real.log_exp]
    ring
  have hbnd := hK σ hσa hσb τ hτ
  rw [← hlogP, ← Real.log_div hG.ne' hP.ne'] at hbnd
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbnd
  -- `|log (G/P)| ≤ K`, so `e^{-K} ≤ G/P ≤ e^K`; clear the denominator `P > 0`.
  have heq : Real.exp (Real.log (G / P)) = G / P := Real.exp_log (div_pos hG hP)
  rw [show Real.exp (-K) * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) = Real.exp (-K) * P by
      rw [hPdef]; ring,
    show Real.exp K * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) = Real.exp K * P by
      rw [hPdef]; ring]
  exact ⟨(le_div_iff₀ hP).mp (heq ▸ Real.exp_le_exp.mpr hlo),
    (div_le_iff₀ hP).mp (heq ▸ Real.exp_le_exp.mpr hhi)⟩

/-- Vertical-strip growth bound for `Γ` (`thm:gs_Gamma_growth`). Fix `0 < a ≤ b`. There are
constants `0 < c₁ ≤ c₂`, depending only on `a, b`, such that for all `σ ∈ [a, b]` and all `t` with
`|t| ≥ 1`,
`c₁·|t|^{σ-1/2}·e^{-(π/2)|t|} ≤ ‖Γ(σ + it)‖ ≤ c₂·|t|^{σ-1/2}·e^{-(π/2)|t|}`. -/
theorem norm_Gamma_vertical_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ, 1 ≤ |t| →
      c₁ * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)
        ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ c₂ * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨K, hK⟩ := log_norm_Gamma_remainder_bounded ha hab
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK a le_rfl hab 1 le_rfl)
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), fun σ hσa hσb t ht ↦ ?_⟩
  -- Conjugate symmetry `Γ(z̄) = Γ(z)‾` replaces `t` by `|t|`, reducing to the `t ≥ 1` case.
  have hnorm : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = ‖Complex.Gamma ((σ : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I)‖ := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [show ((σ : ℂ) + (t : ℂ) * Complex.I)
      = starRingEnd ℂ ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by simp,
      Complex.Gamma_conj, Complex.norm_conj]
  rw [hnorm]
  exact norm_Gamma_vertical_le_of_one_le ha hK hσa hσb ht

end Complex

end MercuriSource24

/- Source module Zeta.Gamma.LogGammaStirling. -/
section MercuriSource25

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Euler–Maclaurin (Stirling) expansion of `log Γ`

The Stirling approximant `S_M` of `log Γ`, the improper `log Γ` remainder `ρ_M` and its explicit
arbitrary-order bound, together with the real-axis Stirling anchor.

The real-axis material lives in the sibling namespace `Real.Stirling`: it concerns
`Real.log (Real.Gamma ·)`.

## Main definitions

- `Complex.Stirling.logGammaStirling`: the Stirling approximant
  `S_M(w) = (w - ½) Log w - w + ½ log(2π) + ∑_{k=1}^M B_{2k}/(2k(2k-1)) w^{1-2k}`.
- `Complex.Stirling.logGammaRemainderIoi`: the improper `log Γ` remainder
  `ρ_M(w) = ∫_0^∞ R^ψ_{2M+1}(w+τ) dτ`.
- `Real.Stirling.stirlingRef`: the real Stirling reference `(x-½) log x - x + ½ log(2π)`.

## Main results

- `Complex.Stirling.hasDerivAt_logGammaStirling`:
  `S_M' = Log w - 1/(2w) - ∑ B_{2k}/(2k) w^{-2k}`.
- `Complex.Stirling.norm_logGammaRemainderIoi_le`:
  `‖ρ_M(w)‖ ≤ (2M+1)!/(2M(2π)^{2M}) · (Re w)^{-2M}`.
- `Complex.Stirling.norm_logGammaRemainderIoi_le'`: the `‖w‖`-form variant
  `‖ρ_M(w)‖ ≤ (2M+1)! 2^{2M+1}/(2M(2π)^{2M}) · ‖w‖^{-2M}`, which decays along a vertical line.
- `Complex.Stirling.logGammaStirling_two`: the order-`2` approximant with its Bernoulli
  coefficients evaluated.
- `Real.Stirling.tendsto_log_Gamma_sub_stirlingRef_atTop`: the real-axis Stirling anchor
  `log Γ(x) - r(x) → 0` as `x → +∞`, for `r = stirlingRef`.
-/

open MeasureTheory Filter
open scoped Topology Nat Real

namespace Complex.Stirling

/-- The Stirling approximant of `log Γ`,
`S_M(w) = (w - ½) Log w - w + ½ log(2π) + ∑_{k=1}^M B_{2k}/(2k(2k-1)) w^{1-2k}`, where `Log` is the
principal complex logarithm. -/
noncomputable def logGammaStirling (M : ℕ) (w : ℂ) : ℂ :=
  (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * (Real.log (2 * π) : ℂ)
    + ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ))

/-- `S_M` is a primitive of the digamma partial sum: for `Re w > 0`,
`S_M'(w) = Log w - 1/(2w) - ∑_{k=1}^M B_{2k}/(2k) w^{-2k}`. -/
theorem hasDerivAt_logGammaStirling {M : ℕ} {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (logGammaStirling M)
      (Complex.log w - (2 * w)⁻¹
        - ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * w ^ (-(2 * k : ℤ))) w := by
  have hw0 : w ≠ 0 := Complex.ne_zero_of_re_pos hw
  have hwslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
  -- derivative of the smooth part `(w - ½) Log w - w + C`
  have hlog : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hwslit
  have hid : HasDerivAt (fun z : ℂ ↦ z - 1 / 2) 1 w := (hasDerivAt_id w).sub_const _
  have hT1 : HasDerivAt (fun z : ℂ ↦ (z - 1 / 2) * Complex.log z)
      (1 * Complex.log w + (w - 1 / 2) * w⁻¹) w := hid.mul hlog
  -- derivative of the Bernoulli sum
  have hsum : HasDerivAt
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * z ^ (1 - 2 * (k : ℤ)))
      (∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))
          * ((1 - 2 * (k : ℤ) : ℤ) * w ^ ((1 - 2 * (k : ℤ)) - 1))) w := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_zpow (1 - 2 * (k : ℤ)) w (Or.inl hw0)).const_mul
      ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)))
  have hderiv := ((hT1.sub (hasDerivAt_id w)).add_const
      ((1 / 2 : ℂ) * (Real.log (2 * π) : ℂ))).add hsum
  refine hderiv.congr_deriv ?_
  -- reconcile the computed derivative with the truncated digamma series
  have hscal : 1 * Complex.log w + (w - 1 / 2) * w⁻¹ - 1 = Complex.log w - (2 * w)⁻¹ := by
    field_simp
    ring
  have hsumeq : (∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))
          * ((1 - 2 * (k : ℤ) : ℤ) * w ^ ((1 - 2 * (k : ℤ)) - 1)))
      = -∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * w ^ (-(2 * k : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hk2 : 2 * (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 * k ≠ 1 by lia))
    rw [show (1 - 2 * (k : ℤ)) - 1 = -(2 * k : ℤ) by ring]
    push_cast
    field_simp
    ring
  rw [hscal, hsumeq]
  ring

/-- The improper `log Γ` remainder `ρ_M(w) = ∫_0^∞ R^ψ_{2M+1}(w+τ) dτ`, the ray-integral of the
digamma remainder `digammaRemainderIoi`. -/
noncomputable def logGammaRemainderIoi (M : ℕ) (w : ℂ) : ℂ :=
  ∫ τ in Set.Ioi (0 : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1)

/-- `x ^ (-(n : ℝ)) = x ^ (-(n : ℤ))`. -/
private theorem rpow_neg_natCast_eq_zpow (x : ℝ) (n : ℕ) :
    x ^ (-(n : ℝ)) = x ^ (-(n : ℤ)) := by
  rw [show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]

/-- The shifted improper power integral `∫_0^∞ (τ + σ)^a dτ = -σ^{a+1}/(a+1)` for `a < -1`,
`σ > 0`. -/
private theorem integral_Ioi_add_rpow_of_lt {a σ : ℝ} (ha : a < -1) (hσ : 0 < σ) :
    ∫ τ in Set.Ioi (0 : ℝ), (τ + σ) ^ a = -σ ^ (a + 1) / (a + 1) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + σ) ^ (a + 1) / (a + 1)) ((x + σ) ^ a) x := by
    intro x hx
    have hxσ : (0 : ℝ) < x + σ := by linarith [Set.mem_Ici.mp hx]
    have ha1 : a + 1 ≠ 0 := by linarith
    have h := (((hasDerivAt_id x).add_const σ).rpow_const (p := a + 1)
      (Or.inl hxσ.ne')).div_const (a + 1)
    have hval : (1 : ℝ) * (a + 1) * (id x + σ) ^ (a + 1 - 1) / (a + 1) = (x + σ) ^ a := by
      rw [id_eq, show a + 1 - 1 = a by ring]
      field_simp
    rwa [hval] at h
  have hint : IntegrableOn (fun τ : ℝ ↦ (τ + σ) ^ a) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by linarith)
  have ht : Tendsto (fun t : ℝ ↦ (t + σ) ^ (a + 1) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ σ tendsto_id) |>.div_const _
  convert integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht using 1
  simp [neg_div]

/-- The right-hand side of `norm_logGammaRemainderIoi_le`:
`(2M+1)!/(2M(2π)^{2M}) · (Re w)^{-2M}`. -/
noncomputable abbrev logGammaRemainderBound (M : ℕ) (w : ℂ) : ℝ :=
  ((2 * M + 1)! : ℝ) / (2 * M * (2 * π) ^ (2 * M)) * w.re ^ (-(2 * M : ℤ))

/-- The right-hand side of `norm_logGammaRemainderIoi_le'`:
`(2M+1)! · 2^{2M+1}/(2M(2π)^{2M}) · ‖w‖^{-2M}`. -/
noncomputable abbrev logGammaRemainderNormBound (M : ℕ) (w : ℂ) : ℝ :=
  ((2 * M + 1)! : ℝ) * 2 ^ (2 * M + 1) / (2 * M * (2 * π) ^ (2 * M)) * ‖w‖ ^ (-(2 * M : ℤ))

/-- The `log Γ` remainder bound against an arbitrary majorant of the ray `τ ↦ w + τ`. The
shared core of `norm_logGammaRemainderIoi_le` (`κ = 1`, `σ = Re w`) and
`norm_logGammaRemainderIoi_le'` (`κ = 2`, `σ = ‖w‖`). -/
private theorem norm_logGammaRemainderIoi_le_of_div_le {M : ℕ} (hM : 1 ≤ M) {w : ℂ}
    (hw : 0 < w.re) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hle : ∀ τ ∈ Set.Ioi (0 : ℝ), (τ + σ) / κ ≤ ‖w + (τ : ℂ)‖) :
    ‖logGammaRemainderIoi M w‖
      ≤ ((2 * M + 1)! : ℝ) * κ ^ (2 * M + 1) / (2 * M * (2 * π) ^ (2 * M))
          * σ ^ (-(2 * M : ℤ)) := by
  set p : ℕ := 2 * M + 1 with hp
  have hp2 : 2 ≤ p := by lia
  have hp1 : p - 1 = 2 * M := by lia
  set C : ℝ := (p ! : ℝ) / (2 * π) ^ (p - 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hpR : (-(p : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  -- the integrable majorant `g τ = C κ^p (τ + σ)^{-p}`
  set g : ℝ → ℝ := fun τ ↦ C * κ ^ p * (τ + σ) ^ (-(p : ℝ)) with hgdef
  have hgint : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt hpR (by linarith)).const_mul (C * κ ^ p)
  -- pointwise domination of the integrand's norm by `g`
  have hbound : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ‖digammaRemainderIoi (w + (τ : ℂ)) p‖ ≤ g τ := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have hre : 0 < (w + (τ : ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    have hnpos : 0 < (τ + σ) / κ := by positivity
    have h1 := norm_digammaRemainderIoi_le' (w + (τ : ℂ)) hre p (by lia)
    rw [← hCdef] at h1
    have hmono : ‖w + (τ : ℂ)‖ ^ (-(p : ℝ)) ≤ ((τ + σ) / κ) ^ (-(p : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hnpos (hle τ hτ) (neg_nonpos.mpr (by positivity))
    have hdiv : ((τ + σ) / κ) ^ (-(p : ℝ)) = κ ^ p * (τ + σ) ^ (-(p : ℝ)) := by
      rw [Real.div_rpow (by positivity) hκ.le, Real.rpow_neg hκ.le, Real.rpow_natCast,
        div_eq_mul_inv, inv_inv, mul_comm]
    calc ‖digammaRemainderIoi (w + (τ : ℂ)) p‖
        ≤ C * ‖w + (τ : ℂ)‖ ^ (-(p : ℤ)) := h1
      _ = C * ‖w + (τ : ℂ)‖ ^ (-(p : ℝ)) := by rw [← rpow_neg_natCast_eq_zpow]
      _ ≤ C * (κ ^ p * (τ + σ) ^ (-(p : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdiv ▸ hmono) hC0
      _ = g τ := by simp only [hgdef]; ring
  -- assemble via the norm-integral bound, then evaluate the majorant integral
  calc ‖logGammaRemainderIoi M w‖
      ≤ ∫ τ in Set.Ioi (0 : ℝ), g τ := by
        rw [logGammaRemainderIoi, ← hp]
        refine norm_integral_le_of_norm_le hgint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hbound τ hτ
    _ = C * κ ^ p * (σ ^ (-(2 * M : ℤ)) / (2 * (M : ℝ))) := by
        rw [hgdef, integral_const_mul, integral_Ioi_add_rpow_of_lt hpR hσ,
          show (-(p : ℝ)) + 1 = -(2 * (M : ℝ)) by rw [hp]; push_cast; ring,
          show σ ^ (-(2 * (M : ℝ))) = σ ^ (-(2 * M : ℤ)) by
            rw [show (-(2 * (M : ℝ))) = ((-(2 * M : ℤ) : ℤ) : ℝ) by push_cast; ring,
              Real.rpow_intCast],
          neg_div_neg_eq]
    _ = _ := by rw [hCdef, hp1, hp]; ring

/-- Explicit arbitrary-order `log Γ` remainder bound: for every `M ≥ 1` and every `w` with
`Re w > 0`, `‖ρ_M(w)‖ ≤ (2M+1)!/(2M(2π)^{2M}) · (Re w)^{-2M}`. -/
theorem norm_logGammaRemainderIoi_le {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    ‖logGammaRemainderIoi M w‖ ≤ logGammaRemainderBound M w := by
  refine (norm_logGammaRemainderIoi_le_of_div_le hM hw hw zero_lt_one fun τ hτ ↦ ?_).trans_eq ?_
  · rw [div_one]
    have hτ0 : (0 : ℝ) < τ := hτ
    have := Complex.re_le_norm (w + (τ : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  · simp [logGammaRemainderBound]

/-- The `log Γ` remainder bound in `‖w‖` form, which decays along a vertical line. Its extra
factor `2^{2M+1}` cannot be dropped: at `w = i s` already
`∫_0^∞ ‖w + τ‖^{-5} dτ = (2/3) s^{-4} > (1/4) s^{-4}`. -/
theorem norm_logGammaRemainderIoi_le' {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    ‖logGammaRemainderIoi M w‖ ≤ logGammaRemainderNormBound M w := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hw)
  refine norm_logGammaRemainderIoi_le_of_div_le hM hw hw0 two_pos fun τ hτ ↦ ?_
  have hτ0 : (0 : ℝ) < τ := hτ
  -- `‖w‖ ≤ ‖w + τ‖`, since translating right increases the real part in absolute value
  have h1 : ‖w‖ ≤ ‖w + (τ : ℂ)‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖w + (τ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  -- `τ ≤ Re w + τ ≤ ‖w + τ‖`
  have h2 : τ ≤ ‖w + (τ : ℂ)‖ := by
    have := Complex.re_le_norm (w + (τ : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  linarith

/-- The order-`2` Stirling approximant, with its Bernoulli coefficients `B₂ = 1/6` and
`B₄ = -1/30` evaluated. -/
theorem logGammaStirling_two (w : ℂ) :
    logGammaStirling 2 w
      = (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * (Real.log (2 * π) : ℂ)
        + 1 / 12 * w⁻¹ - 1 / 360 * (w ^ 3)⁻¹ := by
  have hb2 : ((bernoulli 2 : ℚ) : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb4 : ((bernoulli 4 : ℚ) : ℂ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]; norm_num
  rw [logGammaStirling, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  rw [show ((1 : ℤ) - 2 * ((1 : ℕ) : ℤ)) = -1 by norm_num,
    show ((1 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = -(3 : ℕ) by norm_num,
    zpow_neg_one, zpow_neg, zpow_natCast, hb2, hb4]
  push_cast
  ring

end Complex.Stirling

/-! ### The real-axis Stirling anchor -/

namespace Real.Stirling

/-- The real Stirling reference `r(x) = (x - ½) log x - x + ½ log(2π)`, the order-`0` Stirling
approximant of `log Γ` on the positive real axis: the `Real.log`-valued counterpart of
`Complex.Stirling.logGammaStirling 0`, used by the real arguments below. -/
noncomputable def stirlingRef (x : ℝ) : ℝ :=
  (x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * π)

/-- `r'(x) = log x - 1/(2x)` on `(0, ∞)`. -/
private theorem hasDerivAt_stirlingRef {x : ℝ} (hx : 0 < x) :
    HasDerivAt stirlingRef (Real.log x - 1 / (2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) * Real.log y)
      (1 * Real.log x + (x - 1 / 2) * x⁻¹) x :=
    ((hasDerivAt_id' (x := x)).sub_const (1 / 2)).mul (Real.hasDerivAt_log hx.ne')
  have h2 : HasDerivAt stirlingRef ((1 * Real.log x + (x - 1 / 2) * x⁻¹) - 1) x :=
    (h1.sub (hasDerivAt_id' (x := x))).add_const (1 / 2 * Real.log (2 * π))
  rwa [show (1 * Real.log x + (x - 1 / 2) * x⁻¹) - 1 = Real.log x - 1 / (2 * x) by
    field_simp; ring] at h2

/-- The majorant `δ(n) = log(n+1) - log(n-1) + 1/(2n)` controlling the fractional-part error
`|φ(x) - φ(⌊x⌋)|` of the anchor, where `φ = log Γ - r`. -/
private noncomputable def stirlingAnchorBound (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1) + 1 / (2 * (n : ℝ))

/-- `δ(n) → 0` as `n → ∞`. -/
private theorem tendsto_stirlingAnchorBound :
    Tendsto (fun n : ℕ ↦ stirlingAnchorBound n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1))
      atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun n : ℕ ↦ 1 + 2 / ((n : ℝ) - 1)) atTop (𝓝 1) := by
        simpa using h2.const_add 1
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hle : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : ((n : ℝ) - 1) ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; linarith
      field_simp
      ring
    have hc := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hratio
    rw [Real.log_one] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hle : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) - 1) ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
    rw [Function.comp_apply, Real.log_div h1 h2]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop' (by norm_num) tendsto_natCast_atTop_atTop)
  simpa [stirlingAnchorBound] using hlog.add hinv

/-- Integer Stirling anchor: for natural `n`, `log Γ(n) - r(n) → 0`. -/
private theorem tendsto_log_Gamma_sub_stirlingRef_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Real.Gamma (n : ℝ)) - stirlingRef (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n) - Real.log π / 2)
      atTop (𝓝 0) := by
    have hcont : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n))
        atTop (𝓝 (Real.log π / 2)) := by
      have h := (Real.continuousAt_log (x := √π) (by positivity)).tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
      rwa [Function.comp_def, Real.log_sqrt Real.pi_pos.le] at h
    simpa using hcont.sub_const (Real.log π / 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hΓpos : 0 < Real.Gamma (n : ℝ) :=
    Real.Gamma_pos_of_pos (by exact_mod_cast (show 0 < n by lia))
  have hfact : (n : ℝ) * Real.Gamma (n : ℝ) = (n ! : ℝ) := by
    rw [← Real.Gamma_add_one hn0]; exact_mod_cast Real.Gamma_nat_eq_factorial n
  have e1 : Real.log (Real.Gamma (n : ℝ)) = Real.log (n ! : ℝ) - Real.log (n : ℝ) := by
    have h := congrArg Real.log hfact
    rw [Real.log_mul hn0 hΓpos.ne'] at h
    linarith
  rw [Stirling.log_stirlingSeq_formula, e1, stirlingRef,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0,
    Real.log_div hn0 (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring

/-- Fractional-part control: for `x ≥ 2` with `n := ⌊x⌋`, the anchor `φ = log Γ - r` satisfies
`|φ(x)| ≤ |φ(n)| + δ(n)`. -/
private theorem abs_log_Gamma_sub_stirlingRef_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (Real.Gamma x) - stirlingRef x|
      ≤ |Real.log (Real.Gamma (⌊x⌋₊ : ℝ)) - stirlingRef (⌊x⌋₊ : ℝ)| + stirlingAnchorBound ⌊x⌋₊ := by
  set n := ⌊x⌋₊
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast hx : ((2 : ℕ) : ℝ) ≤ x)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hax : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxa1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogmono : Real.log ((n : ℝ) - 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hnm1pos (by linarith)
  have hbnd_nonneg : 0 ≤ stirlingAnchorBound n := by
    have : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
    simp only [stirlingAnchorBound]; linarith
  -- Gamma functional-equation differences at `n` and `n - 1`
  have hf1 : Real.log (Real.Gamma ((n : ℝ) + 1))
      = Real.log (n : ℝ) + Real.log (Real.Gamma (n : ℝ)) := by
    rw [Real.Gamma_add_one hnpos.ne', Real.log_mul hnpos.ne' (Real.Gamma_pos_of_pos hnpos).ne']
  have hnum : Real.log (Real.Gamma (n : ℝ)) - Real.log (Real.Gamma ((n : ℝ) - 1))
      = Real.log ((n : ℝ) - 1) := by
    have h := Real.Gamma_add_one (s := (n : ℝ) - 1) hnm1pos.ne'
    rw [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at h
    rw [h, Real.log_mul hnm1pos.ne' (Real.Gamma_pos_of_pos hnm1pos).ne']; ring
  -- reduce to controlling `φ(x) - φ(n)`
  rw [← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rcases hax.lt_or_eq with hlt | heq
  · -- main case `n < x`
    have hd0 : (0 : ℝ) < x - (n : ℝ) := by linarith
    -- upper: `log Γ(x) - log Γ(n) ≤ (x - n) log n`
    have hup := Real.convexOn_log_Gamma.secant_mono_aux2 hnpos
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)) hlt hxa1
    simp only [Function.comp_apply] at hup
    rw [hf1, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one, add_sub_cancel_right] at hup
    have hup' := (div_le_iff₀ hd0).mp hup
    -- lower: `(x - n) log (n - 1) ≤ log Γ(x) - log Γ(n)`
    have hlo := Real.convexOn_log_Gamma.slope_mono_adjacent hnm1pos
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x)) (by linarith) hlt
    simp only [Function.comp_apply] at hlo
    rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one, hnum] at hlo
    have hlo' := (le_div_iff₀ hd0).mp hlo
    -- MVT for the smooth reference on `[n, x]`
    have hcont : ContinuousOn stirlingRef (Set.Icc (n : ℝ) x) := fun t ht ↦
      (hasDerivAt_stirlingRef (by have := ht.1; linarith)).continuousAt.continuousWithinAt
    obtain ⟨ξ, ⟨hξlo, hξhi⟩, hξeq⟩ := exists_hasDerivAt_eq_slope stirlingRef
      (fun t ↦ Real.log t - 1 / (2 * t)) hlt hcont
      (fun t ht ↦ hasDerivAt_stirlingRef (by have := ht.1; linarith))
    have hξpos : 0 < ξ := by linarith
    have hQ : stirlingRef x - stirlingRef (n : ℝ)
        = (Real.log ξ - 1 / (2 * ξ)) * (x - (n : ℝ)) := by
      rw [hξeq, div_mul_cancel₀ _ hd0.ne']
    -- bounds on the mean-value derivative
    have hlogξlo : Real.log (n : ℝ) ≤ Real.log ξ := Real.log_le_log hnpos hξlo.le
    have hlogξhi : Real.log ξ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hξpos (by linarith)
    have hinvξ : 1 / (2 * ξ) ≤ 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hinvξ0 : (0 : ℝ) ≤ 1 / (2 * ξ) := by positivity
    have hQlo : (Real.log (n : ℝ) - 1 / (2 * (n : ℝ))) * (x - (n : ℝ))
        ≤ stirlingRef x - stirlingRef (n : ℝ) := by
      rw [hQ]; exact mul_le_mul_of_nonneg_right (by linarith) hd0.le
    have hQhi : stirlingRef x - stirlingRef (n : ℝ)
        ≤ Real.log ((n : ℝ) + 1) * (x - (n : ℝ)) := by
      rw [hQ]; exact mul_le_mul_of_nonneg_right (by linarith) hd0.le
    -- assemble the two-sided bound on `φ(x) - φ(n)`
    rw [abs_le, stirlingAnchorBound]
    refine ⟨?_, ?_⟩
    · nlinarith [hlo', hQhi, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (x - (n : ℝ)))
        (by linarith : (0 : ℝ) ≤ Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1))]
    · nlinarith [hup', hQlo, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (x - (n : ℝ)))
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))]
  · rw [heq]; simpa using hbnd_nonneg

/-- Real-axis Stirling anchor: as `x → +∞`, `log Γ(x) - r(x) → 0`, where `r = stirlingRef`.
This is what pins the additive constant `½ log(2π)` of the Stirling expansion of `log Γ`. -/
theorem tendsto_log_Gamma_sub_stirlingRef_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x) - stirlingRef x) atTop (𝓝 0) := by
  set M : ℕ → ℝ := fun n ↦
    |Real.log (Real.Gamma (n : ℝ)) - stirlingRef (n : ℝ)| + stirlingAnchorBound n with hM
  have hMlim : Tendsto M atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ |Real.log (Real.Gamma (n : ℝ)) - stirlingRef (n : ℝ)|)
        atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using tendsto_log_Gamma_sub_stirlingRef_nat.norm
    simpa [hM] using h1.add tendsto_stirlingAnchorBound
  have hbnd : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.Gamma x) - stirlingRef x‖ ≤ M ⌊x⌋₊ := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs, hM]
    exact abs_log_Gamma_sub_stirlingRef_le hx
  exact squeeze_zero_norm' hbnd (hMlim.comp tendsto_nat_floor_atTop)

end Real.Stirling

end MercuriSource25

/- Source module Zeta.Gamma.LogGammaEM. -/
section MercuriSource26

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Euler–Maclaurin/Stirling expansion of `log Γ`

The identity `Log Γ(w) = S_M(w) + ρ_M(w)` on the right half-plane, where `S_M = logGammaStirling`
is the Stirling approximant and `ρ_M = logGammaRemainderIoi` the improper `log Γ` remainder.

## Main results

- `Complex.Stirling.logGamma_eq_stirling_add_remainder`: `Log Γ(w) = S_M(w) + ρ_M(w)` for `M ≥ 1`,
  `Re w > 0`.
-/

open MeasureTheory Filter
open scoped Topology Nat Real

namespace Complex.Stirling

/-- The digamma remainder written as the difference between the truncated Stirling series of `ψ`
and `ψ` itself, on the right half-plane. -/
private theorem digammaRemainderIoi_eq {M : ℕ} {z : ℂ} (hz : 0 < z.re) :
    digammaRemainderIoi z (2 * M + 1)
      = (Complex.log z - (2 * z)⁻¹
          - ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * z ^ (-(2 * k : ℤ)))
        - Complex.digamma z := by
  rw [digamma_eq_log_sub z hz M]; ring

/-- On `{Re > 0}`, `g := logGamma - S_M` has derivative
`-R^ψ_{2M+1}`. -/
private theorem hasDerivAt_logGamma_sub_logGammaStirling {M : ℕ} {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun s ↦ logGamma s - logGammaStirling M s)
      (-(digammaRemainderIoi z (2 * M + 1))) z := by
  have h := (hasDerivAt_logGamma hz).sub (hasDerivAt_logGammaStirling (M := M) hz)
  rwa [show -(digammaRemainderIoi z (2 * M + 1))
      = Complex.digamma z - (Complex.log z - (2 * z)⁻¹
        - ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * z ^ (-(2 * k : ℤ)))
      by rw [digamma_eq_log_sub z hz M]; ring]

/-- Chain rule for `g` along a real-parametrised affine complex path. If `ψ` is complex
differentiable at `↑t` with `Re (ψ ↑t) > 0`, then `t ↦ g (ψ ↑t)` has derivative `-R^ψ(ψ ↑t) · c`,
where `g := logGamma - S_M`. -/
private theorem hasDerivAt_logGamma_sub_logGammaStirling_comp {M : ℕ} {ψ : ℂ → ℂ}
    {c : ℂ} {t : ℝ} (hψ : HasDerivAt ψ c (t : ℂ)) (ht : 0 < (ψ (t : ℂ)).re) :
    HasDerivAt (fun s : ℝ ↦ logGamma (ψ (s : ℂ)) - logGammaStirling M (ψ (s : ℂ)))
      (-(digammaRemainderIoi (ψ (t : ℂ)) (2 * M + 1)) * c) t := by
  simpa [Function.comp_def] using
    ((hasDerivAt_logGamma_sub_logGammaStirling (M := M) ht).comp (t : ℂ) hψ).comp_ofReal

/-- Continuity of `τ ↦ R^ψ(f τ)` at any point where `Re (f τ) > 0`. -/
private theorem continuousAt_digammaRemainderIoi_comp {M : ℕ} {f : ℝ → ℂ} {t : ℝ}
    (hf : ContinuousAt f t) (ht : 0 < (f t).re) :
    ContinuousAt (fun s : ℝ ↦ digammaRemainderIoi (f s) (2 * M + 1)) t := by
  have hmem : {s : ℝ | 0 < (f s).re} ∈ nhds t :=
    hf.preimage_mem_nhds ((isOpen_re_gt 0).mem_nhds ht)
  have hslit : f t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ht)
  have hne : f t ≠ 0 := Complex.ne_zero_of_re_pos ht
  have c1 : ContinuousAt (fun s ↦ Complex.log (f s)) t := (continuousAt_clog hslit).comp hf
  have c2 : ContinuousAt (fun s ↦ (2 * f s)⁻¹) t :=
    (continuousAt_const.mul hf).inv₀ (by simp [hne])
  have c3 : ContinuousAt
      (fun s ↦ ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * (f s) ^ (-(2 * k : ℤ)))
      t :=
    tendsto_finsetSum _ fun k _ ↦ (hf.zpow₀ (-(2 * (k : ℤ))) (Or.inl hne)).const_mul _
  have c4 : ContinuousAt (fun s ↦ Complex.digamma (f s)) t := (continuousAt_digamma ht).comp hf
  refine (((c1.sub c2).sub c3).sub c4).congr ?_
  filter_upwards [hmem] with s hs using (digammaRemainderIoi_eq hs).symm

/-- The pointwise remainder bound in terms of the real part:
`‖R^ψ(s)‖ ≤ C · (Re s)^{-(2M+1)}` for `Re s > 0`. -/
private theorem norm_digammaRemainderIoi_le_re {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 0 < s.re) :
    ‖digammaRemainderIoi s (2 * M + 1)‖
      ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) * s.re ^ (-(2 * M + 1 : ℝ)) := by
  have h1 := norm_digammaRemainderIoi_le' s hs (2 * M + 1) (by lia)
  have hge : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hzr : ‖s‖ ^ (-(2 * M + 1 : ℤ)) = ‖s‖ ^ (-(2 * M + 1 : ℝ)) := by
    rw [show (-(2 * M + 1 : ℝ)) = ((-(2 * M + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  have hmono : ‖s‖ ^ (-(2 * M + 1 : ℝ)) ≤ s.re ^ (-(2 * M + 1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hs hge (neg_nonpos.mpr (by positivity))
  have hCpos : (0 : ℝ) ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) := by positivity
  calc ‖digammaRemainderIoi s (2 * M + 1)‖
      ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ ((2 * M + 1) - 1) * ‖s‖ ^ (-(2 * M + 1 : ℤ)) := h1
    _ = ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) * ‖s‖ ^ (-(2 * M + 1 : ℝ)) := by
        rw [hzr, show (2 * M + 1) - 1 = 2 * M by lia]
    _ ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) * s.re ^ (-(2 * M + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono hCpos

/-- `τ ↦ R^ψ(w+τ)` is integrable on `(0, ∞)`. -/
private theorem integrableOn_digammaRemainderIoi_shift {M : ℕ} (hM : 1 ≤ M) {w : ℂ}
    (hw : 0 < w.re) :
    IntegrableOn (fun τ : ℝ ↦ digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1)) (Set.Ioi 0) := by
  set C : ℝ := ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M)
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hre : ∀ {τ : ℝ}, 0 < τ → 0 < (w + (τ : ℂ)).re := fun {τ} hτ ↦ by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hmaj : IntegrableOn (fun τ : ℝ ↦ C * (τ + w.re) ^ (-(2 * M + 1 : ℝ))) (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (show (-(2 * M + 1 : ℝ)) < -1 by linarith)
      (show -w.re < 0 by linarith)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
      (volume.restrict (Set.Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro τ hτ
    exact (continuousAt_digammaRemainderIoi_comp
      (Complex.continuous_ofReal.const_add w).continuousAt (hre hτ)).continuousWithinAt
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hb := norm_digammaRemainderIoi_le_re hM (hre hτ)
  rwa [show (w + (τ : ℂ)).re = τ + w.re by
    simp only [Complex.add_re, Complex.ofReal_re]; ring] at hb

/-- The fundamental theorem of calculus along a horizontal segment: for `n : ℕ`,
`g(w) - g(w+n) = ∫_0^n R^ψ(w+τ) dτ`, where `g = logGamma - S_M`. -/
private theorem logGamma_sub_logGammaStirling_shift_eq_integral {M : ℕ} (hM : 1 ≤ M)
    {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    (logGamma w - logGammaStirling M w)
        - (logGamma (w + n) - logGammaStirling M (w + n))
      = ∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1) := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (n : ℝ),
      HasDerivAt (fun t : ℝ ↦ logGamma (w + (t : ℂ)) - logGammaStirling M (w + (t : ℂ)))
        (-(digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))) τ := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ))] at hτ; exact hτ.1
    have hre : 0 < (w + (τ : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
    simpa using
      hasDerivAt_logGamma_sub_logGammaStirling_comp ((hasDerivAt_id (τ : ℂ)).const_add w) hre
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ -(digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))) volume 0 (n : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact ((integrableOn_digammaRemainderIoi_shift hM hw).mono_set Set.Ioc_subset_Ioi_self).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hFTC
  simp only [Complex.ofReal_natCast, Complex.ofReal_zero, add_zero] at hFTC
  linear_combination hFTC

/-- The Bernoulli tail of the Stirling series vanishes at `+∞`. -/
private theorem tendsto_bernoulli_tail {M : ℕ} :
    Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)) * x ^ (1 - 2 * (k : ℤ))) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ k ∈ Finset.Icc 1 M, (0 : ℝ) by simp]
  apply tendsto_finsetSum
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hlt : (1 - 2 * (k : ℤ)) < 0 := by lia
  simpa using (tendsto_zpow_atTop_zero hlt).const_mul
    ((bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)))

/-- The Stirling approximant at a positive real argument is a real number. -/
private theorem logGammaStirling_ofReal {M : ℕ} {x : ℝ} (hx : 0 < x) :
    logGammaStirling M (x : ℂ)
      = ((x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * π)
          + ∑ k ∈ Finset.Icc 1 M,
              (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)) * x ^ (1 - 2 * (k : ℤ)) : ℂ) := by
  rw [logGammaStirling]
  push_cast [Complex.ofReal_log hx.le, Complex.ofReal_zpow]
  ring

/-- `g(x) → 0` as real `x → +∞`. -/
private theorem tendsto_g_ofReal_atTop {M : ℕ} :
    Tendsto (fun x : ℝ ↦ logGamma (x : ℂ) - logGammaStirling M (x : ℂ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x)
      - ((x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * π))
      - ∑ k ∈ Finset.Icc 1 M,
          (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)) * x ^ (1 - 2 * (k : ℤ)))
      atTop (𝓝 0) := by
    simpa [Real.Stirling.stirlingRef] using
      Real.Stirling.tendsto_log_Gamma_sub_stirlingRef_atTop.sub tendsto_bernoulli_tail
  refine (hreal.ofReal).congr' ?_ |>.mono_right (by simp)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [logGamma_ofReal hx, logGammaStirling_ofReal hx]
  push_cast
  ring

/-- `g(w+n) → 0` as `n → ∞`, where `g = logGamma - S_M`, by a vertical segment from the real
axis. -/
private theorem tendsto_g_shift_atTop {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun n : ℕ ↦ logGamma (w + n) - logGammaStirling M (w + n)) atTop (𝓝 0) := by
  set C : ℝ := ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M)
  have hbn : Tendsto (fun n : ℕ ↦ C * (w.re + (n : ℝ)) ^ (-(2 * M + 1 : ℤ)) * |w.im|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (w.re + (n : ℝ)) ^ (-(2 * M + 1 : ℤ))) atTop (𝓝 0) :=
      (tendsto_zpow_atTop_zero (show (-(2 * M + 1 : ℤ)) < 0 by lia)).comp
        (tendsto_atTop_add_const_left atTop w.re tendsto_natCast_atTop_atTop)
    simpa using (h1.const_mul C).mul_const |w.im|
  have hreal : Tendsto (fun n : ℕ ↦
      logGamma ((w.re + (n : ℝ) : ℝ) : ℂ) - logGammaStirling M ((w.re + (n : ℝ) : ℝ) : ℂ))
      atTop (𝓝 0) :=
    tendsto_g_ofReal_atTop.comp
      (tendsto_atTop_add_const_left atTop w.re tendsto_natCast_atTop_atTop)
  have htrans : Tendsto (fun n : ℕ ↦
      (logGamma (w + n) - logGammaStirling M (w + n))
        - (logGamma ((w.re + (n : ℝ) : ℝ) : ℂ)
          - logGammaStirling M ((w.re + (n : ℝ) : ℝ) : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hbn
    intro n
    set b : ℝ := w.re + (n : ℝ) with hb
    have hbpos : 0 < b := by rw [hb]; positivity
    have hre_eq : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * Complex.I).re = b := fun y ↦ by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have hre : ∀ y : ℝ, 0 < ((b : ℂ) + (y : ℂ) * Complex.I).re := fun y ↦ by
      rw [hre_eq y]; exact hbpos
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) w.im,
        HasDerivAt (fun t : ℝ ↦ logGamma ((b : ℂ) + (t : ℂ) * Complex.I)
            - logGammaStirling M ((b : ℂ) + (t : ℂ) * Complex.I))
          (-(digammaRemainderIoi ((b : ℂ) + (y : ℂ) * Complex.I) (2 * M + 1)) * Complex.I) y := by
      intro y _
      have haff : HasDerivAt (fun z : ℂ ↦ (b : ℂ) + z * Complex.I) Complex.I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (b : ℂ)
      simpa using hasDerivAt_logGamma_sub_logGammaStirling_comp haff (hre y)
    have hcont : Continuous (fun y : ℝ ↦
        -(digammaRemainderIoi ((b : ℂ) + (y : ℂ) * Complex.I) (2 * M + 1)) * Complex.I) := by
      rw [continuous_iff_continuousAt]
      intro y
      exact ((continuousAt_digammaRemainderIoi_comp
        ((Complex.continuous_ofReal.mul continuous_const).const_add (b : ℂ)).continuousAt
        (hre y)).neg).mul continuousAt_const
    have hFTC :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    have hend1 : (b : ℂ) + (w.im : ℂ) * Complex.I = w + n := by
      rw [hb]; push_cast; linear_combination Complex.re_add_im w
    have hend0 : (b : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((w.re + (n : ℝ) : ℝ) : ℂ) := by
      rw [hb]; push_cast; ring
    rw [hend1, hend0] at hFTC
    rw [← hFTC, show |w.im| = |w.im - 0| by rw [sub_zero]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg]
    have hbnd := norm_digammaRemainderIoi_le_re hM (hre y)
    have hbz : b ^ (-(2 * M + 1 : ℝ)) = b ^ (-(2 * M + 1 : ℤ)) := by
      rw [show (-(2 * M + 1 : ℝ)) = ((-(2 * M + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast]
    rw [hre_eq y, hbz] at hbnd
    exact hbnd
  simpa using htrans.add hreal

/-- Euler–Maclaurin/Stirling expansion of `log Γ`: for every `M ≥ 1` and every `w` with
`Re w > 0`, `Log Γ(w) = S_M(w) + ρ_M(w)`. -/
theorem logGamma_eq_stirling_add_remainder {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    logGamma w = logGammaStirling M w + logGammaRemainderIoi M w := by
  have hconst : ∀ n : ℕ,
      logGamma w - logGammaStirling M w
        = (∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
          + (logGamma (w + n) - logGammaStirling M (w + n)) := by
    intro n
    have h := logGamma_sub_logGammaStirling_shift_eq_integral hM hw n
    linear_combination h
  have htend1 : Tendsto
      (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
      atTop (𝓝 (logGammaRemainderIoi M w)) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_digammaRemainderIoi_shift hM hw) tendsto_natCast_atTop_atTop
    rwa [logGammaRemainderIoi]
  have htend : Tendsto
      (fun n : ℕ ↦ (∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
          + (logGamma (w + n) - logGammaStirling M (w + n)))
      atTop (𝓝 (logGammaRemainderIoi M w + 0)) := htend1.add (tendsto_g_shift_atTop hM hw)
  have hlim : Tendsto (fun _ : ℕ ↦ logGamma w - logGammaStirling M w) atTop
      (𝓝 (logGammaRemainderIoi M w + 0)) := htend.congr fun n ↦ (hconst n).symm
  have hEq : logGamma w - logGammaStirling M w = logGammaRemainderIoi M w + 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  rw [add_zero] at hEq
  linear_combination hEq

end Complex.Stirling

end MercuriSource26

/- Source module Zeta.EulerMaclaurin.Basic. -/
section MercuriSource27

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/


/-!
# Euler–Maclaurin expansion of the Riemann zeta function (region `Re s > 1`)

The Euler–Maclaurin expansion of `riemannZeta s` in the region of absolute convergence
`Re s > 1`, with the improper (`(N, ∞)`) remainder integral of the zeta summand
`f_s(x) = (x : ℂ)⁻ˢ`.

## Main definitions

- `Complex.eulerMaclaurinRemainderIoi`: the improper Euler–Maclaurin remainder.

## Main results

- `Complex.integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_cpow`: absolute convergence of the
  zeta remainder integral for `Re s + p > 1`.
- `riemannZeta_eq_of_one_lt_re`: the Euler–Maclaurin expansion of `riemannZeta s` for `Re s > 1`.
-/

open MeasureTheory Filter Topology
open scoped Nat

namespace Complex

/-- For `c.re < 0`, the natural-indexed powers `(R : ℂ)^c` tend to `0` as `R → ∞`. -/
theorem tendsto_natCast_cpow_nhds_zero {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun R : ℕ ↦ (R : ℂ) ^ c) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ((tendsto_rpow_neg_atTop (y := -c.re) (by linarith)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Function.comp_apply, neg_neg]
  exact (Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hR) c).symm

/-- For `1 ≤ N` and `w.re < -1`, the
function `x ↦ B̃_p(x) · (x:ℂ)^w` is integrable on `(N, ∞)`. -/
theorem integrableOn_Ioi_bernoulliFun_fract_mul_cpow (p N : ℕ) (hN : 1 ≤ N) {w : ℂ}
    (hw : w.re < -1) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) * (x : ℂ) ^ w)
      (Set.Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  exact Complex.integrableOn_Ioi_bernoulliFun_fract_mul_of_norm_le p (h := fun x : ℝ ↦ x ^ w.re)
    (integrableOn_Ioi_rpow_of_lt hw hN0)
    (Complex.aestronglyMeasurable_ofReal_cpow_Ioi (Nat.cast_nonneg N) w) fun x hx ↦
      le_of_eq (Complex.norm_cpow_eq_rpow_re_of_pos
        (lt_of_lt_of_le hN0 (Set.mem_Ioi.mp hx).le) w)

/-- The improper Euler–Maclaurin remainder
`(-1)^(p+1)/p! · ∫_{(a,∞)} B̃_p(x) · f⁽ᵖ⁾(x) dx`, the `R → ∞` limit of the compact-interval
remainder `eulerMaclaurinRemainder p f a R` where the integral over `Set.Ioi a` converges. -/
noncomputable def eulerMaclaurinRemainderIoi (p : ℕ) (f : ℝ → ℂ) (a : ℝ) : ℂ :=
  (-1 : ℂ) ^ (p + 1) / (p ! : ℂ)
    * ∫ x in Set.Ioi a, (bernoulliFun p (Int.fract x) : ℂ) * iteratedDeriv p f x

/-- Absolute convergence of the zeta remainder integral: for `1 ≤ N` and `Re s + p > 1`,
the integrand `B̃_p(x) · f_s⁽ᵖ⁾(x)` of the order-`p` Euler–Maclaurin remainder is integrable on
`(N, ∞)`. -/
theorem integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_cpow
    (s : ℂ) (p N : ℕ) (hN : 1 ≤ N) (hsp : 1 < s.re + p) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x) (Set.Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : (-s - (p : ℂ)).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith
  -- The closed form `f_s⁽ᵖ⁾(x) = (-1)^p (s)_p x^{-s-p}` reduces this to the
  -- kernel-times-power case.
  have h : IntegrableOn (fun x : ℝ ↦ (-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval s *
      ((bernoulliFun p (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - (p : ℂ)))) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_bernoulliFun_fract_mul_cpow p N hN hw).const_mul _
  refine h.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [Complex.iteratedDeriv_cpow_ofReal_neg s p (lt_of_lt_of_le hN0 (Set.mem_Ioi.mp hx).le)]
  ring

end Complex

/-- Euler–Maclaurin expansion of `riemannZeta s` for `Re s > 1`: for `1 ≤ N` and order
`p = 2M+1`,
`ζ(s) = ∑_{n=1}^{N-1} n⁻ˢ + N^{1-s}/(s-1) + N⁻ˢ/2
          + ∑_{k=1}^{M} B_{2k}/(2k)! · (s)_{2k-1} · N^{-s-(2k-1)} + R_M(s, N)`,
with the improper remainder `R_M(s,N) = Complex.eulerMaclaurinRemainderIoi (2M+1) f_s N`. -/
theorem riemannZeta_eq_of_one_lt_re (s : ℂ) (hs : 1 < s.re) (M N : ℕ) (hN : 1 ≤ N) :
    riemannZeta s
      = (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
        + (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) / 2
        + (∑ k ∈ Finset.Icc 1 M,
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
              * (ascPochhammer ℂ (2 * k - 1)).eval s
              * (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)))
        + Complex.eulerMaclaurinRemainderIoi (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ) := by
  have hsne1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hsum : Summable (fun n : ℕ ↦ (n : ℂ) ^ (-s)) := by
    simpa only [one_div, ← Complex.cpow_neg] using
      (Complex.summable_one_div_nat_cpow (p := s)).mpr hs
  -- `∑' n, n⁻ˢ = ζ(s)`.
  have hzeta : ∑' (n : ℕ), (n : ℂ) ^ (-s) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum.tsum_eq_zero_add,
      Nat.cast_zero, Complex.zero_cpow hs0, zero_add]
    exact tsum_congr fun n ↦ by rw [one_div, ← Complex.cpow_neg]; push_cast; ring_nf
  -- Limit of the left-hand partial sums.
  have hLHS : Tendsto (fun R : ℕ ↦ ∑ n ∈ Finset.Icc N R, (n : ℂ) ^ (-s)) atTop
      (𝓝 ((∑' (n : ℕ), (n : ℂ) ^ (-s)) - ∑ n ∈ Finset.range N, (n : ℂ) ^ (-s))) := by
    have htsum : Tendsto (fun R : ℕ ↦ ∑ i ∈ Finset.range (R + 1), (i : ℂ) ^ (-s)) atTop
        (𝓝 (∑' (n : ℕ), (n : ℂ) ^ (-s))) :=
      hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    apply (htsum.sub_const _).congr'
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [show Finset.Icc N R = Finset.Ico N (R + 1) from by
          ext x; rw [Finset.mem_Icc, Finset.mem_Ico]; lia,
      Finset.sum_Ico_eq_sub _ (by lia : N ≤ R + 1)]
  -- Limit of the remainder integral.
  have hsp : 1 < s.re + ((2 * M + 1 : ℕ) : ℝ) := by
    push_cast; have : (0 : ℝ) ≤ M := Nat.cast_nonneg M; linarith
  have hint : IntegrableOn (fun x : ℝ ↦ (bernoulliFun (2 * M + 1) (Int.fract x) : ℂ) *
      iteratedDeriv (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x) (Set.Ioi (N : ℝ)) :=
    Complex.integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_cpow s (2 * M + 1) N hN hsp
  have hrem : Tendsto (fun R : ℕ ↦ eulerMaclaurinRemainder (2 * M + 1)
        (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ) (R : ℝ)) atTop
      (𝓝 (Complex.eulerMaclaurinRemainderIoi (2 * M + 1)
        (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ))) := by
    simp only [Complex.eulerMaclaurinRemainder_eq, Complex.eulerMaclaurinRemainderIoi]
    exact (intervalIntegral_tendsto_integral_Ioi _ hint tendsto_natCast_atTop_atTop).const_mul _
  -- Limits of the vanishing `R`-power terms.
  have h1s : (1 - s).re < 0 := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hns : (-s).re < 0 := by rw [Complex.neg_re]; linarith
  have hT1 : Tendsto (fun R : ℕ ↦ ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)) atTop
      (𝓝 (((0 : ℂ) - (N : ℂ) ^ (1 - s)) / (1 - s))) :=
    ((Complex.tendsto_natCast_cpow_nhds_zero h1s).sub_const _).div_const _
  have hT2 : Tendsto (fun R : ℕ ↦ ((N : ℂ) ^ (-s) + (R : ℂ) ^ (-s)) / 2) atTop
      (𝓝 (((N : ℂ) ^ (-s) + 0) / 2)) :=
    (Tendsto.const_add _ (Complex.tendsto_natCast_cpow_nhds_zero hns)).div_const _
  have hT3 : Tendsto (fun R : ℕ ↦ ∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ) * (ascPochhammer ℂ (2 * k - 1)).eval s
          * ((R : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)) - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)))) atTop
      (𝓝 (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ) * (ascPochhammer ℂ (2 * k - 1)).eval s
          * ((0 : ℂ) - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))))) := by
    apply tendsto_finsetSum
    intro k _
    have hek : (-s - ((2 * k - 1 : ℕ) : ℂ)).re < 0 := by
      rw [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
      have := Nat.cast_nonneg (α := ℝ) (2 * k - 1); linarith
    exact Tendsto.const_mul _ ((Complex.tendsto_natCast_cpow_nhds_zero hek).sub_const _)
  -- Assemble the limit of the right-hand side and identify it with that of the left side.
  have hRHS := (((hT1.add hT2).sub hT3).add hrem)
  have heq : (fun R : ℕ ↦ ∑ n ∈ Finset.Icc N R, (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun R : ℕ ↦ ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)
          + ((N : ℂ) ^ (-s) + (R : ℂ) ^ (-s)) / 2
          - (∑ k ∈ Finset.Icc 1 M,
              ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
                * (ascPochhammer ℂ (2 * k - 1)).eval s
                * ((R : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)) - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))))
          + eulerMaclaurinRemainder (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s))
              (N : ℝ) (R : ℝ)) := by
    filter_upwards [eventually_ge_atTop N] with R hR
    exact Complex.sum_cpow_eq s hsne1 M N R hN hR
  have hkey := tendsto_nhds_unique (hLHS.congr' heq) hRHS
  -- Solve for `ζ(s)` and simplify the limit.
  rw [hzeta] at hkey
  have hconv : ∑ n ∈ Finset.range N, (n : ℂ) ^ (-s) = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hN]
    simp [Complex.zero_cpow hs0]
  have hbern : (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ) * (ascPochhammer ℂ (2 * k - 1)).eval s
          * ((0 : ℂ) - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))))
      = -∑ k ∈ Finset.Icc 1 M,
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ) * (ascPochhammer ℂ (2 * k - 1)).eval s
            * (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hs1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsne1)
  have hs1' : s - (1 : ℂ) ≠ 0 := sub_ne_zero.mpr hsne1
  rw [hconv, hbern, sub_eq_iff_eq_add] at hkey
  rw [hkey]
  field_simp
  ring

end MercuriSource27

/- Source module Zeta.EulerMaclaurin.Continuation. -/
section MercuriSource28

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Analytic continuation of the Euler–Maclaurin expansion of `ζ`

The Euler–Maclaurin expansion of `ζ` on the punctured strip `Re s > -(2M+1)`, `s ≠ 1`, carrying
the analytically continued remainder (one order-raising integration by parts past the region
`Re s > 1` of `riemannZeta_eq_of_one_lt_re`).

## Main definitions

- `zetaEMExpansion`: the analytic Euler–Maclaurin right-hand side `E_M(s,N)`, split by
  `zetaEMExpansion_eq_approximant_add_remainder` into the computed `zetaApproximant` and the
  error term `zetaRemainder`.

## Main results

- `Complex.differentiableOn_eulerMaclaurinRemainderIoi_cpow`: the order-`p` improper remainder
  `s ↦ Complex.eulerMaclaurinRemainderIoi p f_s N` is holomorphic on `{Re s > 1 - p}`.
- `analyticOnNhd_zetaEMExpansion`: `E_M(·,N)` is analytic on `{Re s > -(2M+1)} \ {1}`.
- `riemannZeta_eq`, `riemannZeta_eq_approximant_add_remainder`: the continued expansion.
- `riemannZeta_eq_order_one`: the first-order case
  `ζ(s) = 1/(s-1) + 1/2 + Complex.eulerMaclaurinRemainderIoi 1 f_s 1` on `Re s > 0`, `s ≠ 1`.
- `riemannZeta_ofReal_re_neg_of_mem_Ioo`: `Re ζ(x) < 0` for real `x ∈ (0, 1)`.
-/

open MeasureTheory Filter Topology
open scoped Nat

namespace Complex

/-- Closed form of the improper `ζ`-summand remainder. With `f_s y = (y : ℂ)^(-s)`,
`Complex.eulerMaclaurinRemainderIoi p f_s N = -(s)_p/p! · ∫_N^∞ B̃_p(x) · x^{-s-p} dx`. -/
theorem eulerMaclaurinRemainderIoi_cpow_eq (s : ℂ) (p N : ℕ) :
    Complex.eulerMaclaurinRemainderIoi p (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ)
      = -(ascPochhammer ℂ p).eval s / (p ! : ℂ)
          * ∫ x in Set.Ioi (N : ℝ),
              (bernoulliFun p (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - (p : ℂ)) := by
  rw [Complex.eulerMaclaurinRemainderIoi]
  have step1 : (∫ x in Set.Ioi (N : ℝ),
        (bernoulliFun p (Int.fract x) : ℂ) * iteratedDeriv p (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x)
      = ∫ x in Set.Ioi (N : ℝ), ((-1 : ℂ) ^ p * (ascPochhammer ℂ p).eval s)
          * ((bernoulliFun p (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - (p : ℂ))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (Nat.cast_nonneg N) (Set.mem_Ioi.mp hx)
    dsimp only
    rw [Complex.iteratedDeriv_cpow_ofReal_neg s p hx0]
    ring
  rw [step1, integral_const_mul]
  have h2 : (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ p = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨p, by ring⟩
  have hpne : (p ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  field_simp
  linear_combination ((ascPochhammer ℂ p).eval s *
    ∫ x in Set.Ioi (N : ℝ), (bernoulliFun p (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - (p : ℂ))) * h2

/-- Holomorphy of the order-`p` improper remainder integral. For `1 ≤ N`, the map
`s ↦ Complex.eulerMaclaurinRemainderIoi p f_s N` (with `f_s y = (y:ℂ)^(-s)`) is holomorphic on
the open half-plane `{Re s > 1 - p}`. -/
theorem differentiableOn_eulerMaclaurinRemainderIoi_cpow (p N : ℕ) (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ Complex.eulerMaclaurinRemainderIoi p (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ))
      {s : ℂ | (1 : ℝ) - p < s.re} := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- The periodized Bernoulli kernel is measurable, and each complex power `x ↦ (x:ℂ)^w` is
  -- a.e.-strongly-measurable on `(N, ∞)`; both facts are reused several times below.
  have hker := Complex.measurable_bernoulliFun_fract p
  have hcpowmeas := Complex.aestronglyMeasurable_ofReal_cpow_Ioi (Nat.cast_nonneg N)
  -- Rewrite `eulerMaclaurinRemainderIoi p f_s N = -(s)_p/p! · G s`: the prefactor is entire, and
  -- `G` is holomorphic on the half-plane by differentiation under the integral sign.
  simp only [eulerMaclaurinRemainderIoi_cpow_eq]
  refine (((ascPochhammer ℂ p).differentiable.neg.div_const (p ! : ℂ)).differentiableOn).mul
    fun s₀ hs₀ ↦ ?_
  rw [Set.mem_ofPred_eq] at hs₀
  -- Choose `σ₁` with `1 - p < σ₁ < Re s₀`, and `ε` so that `σ₁ + p - ε > 1`.
  obtain ⟨σ₁, hσlo, hσhi⟩ : ∃ σ₁ : ℝ, (1 : ℝ) - p < σ₁ ∧ σ₁ < s₀.re :=
    ⟨((1 - p) + s₀.re) / 2, by linarith, by linarith⟩
  set ε : ℝ := (σ₁ + p - 1) / 2 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hexp : (1 : ℝ) < σ₁ + p - ε := by rw [hεdef]; linarith
  -- A bound `C ≥ 0` on the periodized Bernoulli kernel.
  obtain ⟨C, hC0, hC⟩ := Complex.exists_norm_bernoulliFun_fract_le p
  -- Differentiate under the integral sign on the neighbourhood `{Re s > σ₁}` of `s₀`.
  have happ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (N : ℝ)))
    (F := fun s x ↦ (bernoulliFun p (Int.fract x) : ℂ) * (x : ℂ) ^ (-s - (p : ℂ)))
    (F' := fun s x ↦ (bernoulliFun p (Int.fract x) : ℂ)
      * ((x : ℂ) ^ (-s - (p : ℂ)) * Complex.log x * (-1)))
    (x₀ := s₀) (bound := fun x ↦ C / ε * x ^ (-(σ₁ + p - ε)))
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hσhi)
    -- (1) measurability of `F s` near `s₀`
    (Filter.Eventually.of_forall fun s ↦ hker.aestronglyMeasurable.mul (hcpowmeas _))
    -- (2) integrability of `F s₀`
    (integrableOn_Ioi_bernoulliFun_fract_mul_cpow p N hN
      (by rw [Complex.sub_re, Complex.neg_re, Complex.natCast_re]; linarith))
    -- (3) measurability of `F' s₀`
    (hker.aestronglyMeasurable.mul
      (((hcpowmeas _).mul
        (Complex.measurable_log.comp Complex.measurable_ofReal).aestronglyMeasurable).mul
          aestronglyMeasurable_const))
    -- (4) the uniform bound on `F'`
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx1 : (1 : ℝ) ≤ x :=
        le_of_lt (lt_of_le_of_lt (by exact_mod_cast hN) (Set.mem_Ioi.mp hx))
      have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
      have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
      rw [show ‖(bernoulliFun p (Int.fract x) : ℂ)
                * ((x : ℂ) ^ (-s - (p : ℂ)) * Complex.log x * (-1))‖
              = ‖(bernoulliFun p (Int.fract x) : ℂ)‖ * x ^ (-s.re - p) * Real.log x from by
            rw [← Complex.ofReal_log hx0.le]
            simp only [norm_mul, norm_neg, norm_one, mul_one,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
              Complex.sub_re, Complex.neg_re, Complex.natCast_re, abs_of_nonneg hlog]
            ring,
        show C / ε * x ^ (-(σ₁ + p - ε)) = C * x ^ (-σ₁ - p) * (x ^ ε / ε) from by
          rw [show -(σ₁ + p - ε) = -σ₁ - p + ε from by ring, Real.rpow_add hx0]; ring]
      exact mul_le_mul (mul_le_mul (hC x) (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
          (Real.rpow_nonneg hx0.le _) hC0) (Real.log_le_rpow_div hx0.le hεpos) hlog
        (mul_nonneg hC0 (Real.rpow_nonneg hx0.le _)))
    -- (5) integrability of the bound
    ((integrableOn_Ioi_rpow_of_lt (a := -(σ₁ + p - ε)) (by linarith) hN0).const_mul (C / ε))
    -- (6) the `s`-derivative
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      have hbase : (x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (lt_of_lt_of_le hN0 (Set.mem_Ioi.mp hx).le).ne'
      exact HasDerivAt.const_mul _
        ((Complex.hasStrictDerivAt_const_cpow (Or.inl hbase)).hasDerivAt.comp s
          (by simpa using (hasDerivAt_id s).neg.sub_const (p : ℂ))))
  exact happ.2.differentiableAt.differentiableWithinAt

/-- Finite order-raising step for the `ζ`-summand remainder. For `1 ≤ N ≤ R`, the
order-`(2M+1)` remainder over `[N, R]` equals the order-`(2M+2)` one plus the Bernoulli
boundary term of index `2M+2`. -/
private theorem eulerMaclaurinRemainder_cpow_succ (s : ℂ) (M N R : ℕ) (hN : 1 ≤ N) (hNR : N ≤ R) :
    eulerMaclaurinRemainder (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ) (R : ℝ)
      = ((bernoulli (2 * M + 2) : ℝ) / ((2 * M + 2)! : ℝ) : ℂ)
          * (iteratedDeriv (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (R : ℝ)
              - iteratedDeriv (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ))
        + eulerMaclaurinRemainder (2 * M + 2) (fun y : ℝ ↦ (y : ℂ) ^ (-s))
            (N : ℝ) (R : ℝ) := by
  set f : ℝ → ℂ := fun y : ℝ ↦ (y : ℂ) ^ (-s) with hf
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNa : ((N : ℤ) : ℝ) = (N : ℝ) := by push_cast; ring
  have hRN : ((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ) = (R : ℝ) := by push_cast [Nat.cast_sub hNR]; ring
  have hderiv : ∀ q, q < 2 * M + 2 → ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x :=
    fun q _ x hx ↦ Complex.hasDerivAt_iteratedDeriv_cpow_ofReal_neg s q hx
  have hpos : Set.uIcc ((N : ℤ) : ℝ) (((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ)) ⊆ Set.Ioi (0 : ℝ) := by
    rw [hRN, hNa, Set.uIcc_of_le (by exact_mod_cast hNR)]
    exact fun x hx ↦ lt_of_lt_of_le hN0 hx.1
  have hint : ∀ q, 0 < q → q ≤ 2 * M + 2 →
      IntervalIntegrable (iteratedDeriv q f) volume ((N : ℤ) : ℝ)
        (((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ)) :=
    fun q _ _ ↦ ContinuousOn.intervalIntegrable fun x hx ↦
      (Complex.hasDerivAt_iteratedDeriv_cpow_ofReal_neg s q
        (hpos hx)).continuousAt.continuousWithinAt
  have h1 := Complex.sum_eq (f := f) (N : ℤ) (N := R - N) (p := 2 * M + 1) (by lia)
    (fun q _ x hx ↦ hderiv q (by lia) x (hpos hx)) (fun q hq0 hq ↦ hint q hq0 (by lia))
  have h2 := Complex.sum_eq (f := f) (N : ℤ) (N := R - N) (p := 2 * M + 2) (by lia)
    (fun q hq x hx ↦ hderiv q hq x (hpos hx)) hint
  rw [hRN, hNa, show (2 * M + 1) / 2 + 1 = M + 1 from by lia] at h1
  rw [hRN, hNa, show (2 * M + 2) / 2 + 1 = M + 1 + 1 from by lia,
    Finset.sum_Ico_succ_top (show (1 : ℕ) ≤ M + 1 by lia)] at h2
  simp only [show 2 * (M + 1) = 2 * M + 2 from by ring,
    show 2 * M + 2 - 1 = 2 * M + 1 from by lia] at h2
  linear_combination h2 - h1

/-- Order-raising on the improper `ζ`-remainder, `2M+1 → 2M+2`. For `1 ≤ N` and `Re s > -2M`
(where the order-`(2M+1)` integral still converges),
`R^∞_{2M+1}(f_s; N) = B_{2M+2}/(2M+2)! · (s)_{2M+1} · N^{-s-(2M+1)} + R^∞_{2M+2}(f_s; N)`,
the first summand being the first omitted even Bernoulli term `t_{M+1}(s, N)`. -/
theorem eulerMaclaurinRemainderIoi_succ_eq (s : ℂ) (M N : ℕ) (hN : 1 ≤ N)
    (hs : -(2 * M : ℝ) < s.re) :
    Complex.eulerMaclaurinRemainderIoi (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ)
      = ((bernoulli (2 * M + 2) : ℝ) / ((2 * M + 2)! : ℝ) : ℂ)
          * (ascPochhammer ℂ (2 * M + 1)).eval s
          * (N : ℂ) ^ (-s - ((2 * M + 1 : ℕ) : ℂ))
        + Complex.eulerMaclaurinRemainderIoi (2 * M + 2) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ) := by
  set f : ℝ → ℂ := fun y : ℝ ↦ (y : ℂ) ^ (-s) with hf
  set c : ℂ := -s - ((2 * M + 1 : ℕ) : ℂ) with hc
  set B : ℂ := ((bernoulli (2 * M + 2) : ℝ) / ((2 * M + 2)! : ℝ) : ℂ)
  set P : ℂ := (ascPochhammer ℂ (2 * M + 1)).eval s with hP
  have hcre : c.re < 0 := by
    rw [hc, Complex.sub_re, Complex.neg_re, Complex.natCast_re]; push_cast; linarith
  -- Both finite remainders converge to their improper counterparts.
  have hrem : ∀ q : ℕ, 1 < s.re + (q : ℝ) →
      Tendsto (fun R : ℕ ↦ eulerMaclaurinRemainder q f (N : ℝ) (R : ℝ)) atTop
        (𝓝 (Complex.eulerMaclaurinRemainderIoi q f (N : ℝ))) := fun q hq ↦ by
    simp only [Complex.eulerMaclaurinRemainder_eq, Complex.eulerMaclaurinRemainderIoi]
    exact (intervalIntegral_tendsto_integral_Ioi _
      (integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_cpow s q N hN hq)
      tendsto_natCast_atTop_atTop).const_mul _
  -- The order-`(2M+1)` derivative in closed form; its value at `R` tends to `0`.
  have hcf : ∀ R : ℕ, 1 ≤ R → iteratedDeriv (2 * M + 1) f (R : ℝ) = -P * (R : ℂ) ^ c := by
    intro R hR
    rw [hf, Complex.iteratedDeriv_cpow_ofReal_neg s (2 * M + 1)
        (by exact_mod_cast hR : (0 : ℝ) < R),
      Odd.neg_one_pow ⟨M, by ring⟩, hc, hP]
    push_cast; ring
  have hbdy : Tendsto (fun R : ℕ ↦ B * (iteratedDeriv (2 * M + 1) f (R : ℝ)
        - iteratedDeriv (2 * M + 1) f (N : ℝ))) atTop (𝓝 (B * P * (N : ℂ) ^ c)) := by
    have hbase := (((tendsto_natCast_cpow_nhds_zero hcre).const_mul (-P)).sub_const
      (-P * (N : ℂ) ^ c)).const_mul B
    rw [show B * (-P * 0 - -P * (N : ℂ) ^ c) = B * P * (N : ℂ) ^ c from by ring] at hbase
    refine Tendsto.congr' ?_ hbase
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [hcf R (le_trans hN hR), hcf N hN]
  refine tendsto_nhds_unique (Tendsto.congr' ?_ (hrem (2 * M + 1) (by push_cast; linarith)))
    (hbdy.add (hrem (2 * M + 2) (by push_cast; linarith)))
  filter_upwards [eventually_ge_atTop N] with R hR
  exact eulerMaclaurinRemainder_cpow_succ s M N R hN hR

/-- The order-`1` Euler–Maclaurin remainder of `ζ` at a positive real point has norm at most
`1/2`. -/
theorem norm_eulerMaclaurinRemainderIoi_one_ofReal_le {x : ℝ} (hx0 : 0 < x) :
    ‖Complex.eulerMaclaurinRemainderIoi 1 (fun y : ℝ ↦ (y : ℂ) ^ (-(x : ℂ))) 1‖ ≤ 1 / 2 := by
  have h := eulerMaclaurinRemainderIoi_cpow_eq (x : ℂ) 1 1
  simp only [Nat.cast_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, div_one] at h
  have hb := norm_integral_le_of_norm_le
    (f := fun y : ℝ ↦ (bernoulliFun 1 (Int.fract y) : ℂ) * (y : ℂ) ^ (-(x : ℂ) - 1))
    (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    ((integrableOn_Ioi_rpow_of_lt (show -x - 1 < -1 by linarith) one_pos).const_mul (1 / 2)) ?_
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -x - 1 + 1 = -x from by ring, neg_div_neg_eq] at hb
    rw [h, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    refine (mul_le_mul_of_nonneg_left hb hx0.le).trans_eq ?_
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : (0 : ℝ) < y := one_pos.trans hy
    have hre : (-(x : ℂ) - 1).re = -x - 1 := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hy0,
      hre, bernoulliFun_one]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [Int.fract_nonneg y], ?_⟩)
      (Real.rpow_nonneg hy0.le _)
    linarith [Int.fract_lt_one y]

end Complex

/-- The analytic Euler–Maclaurin right-hand side for `ζ`,
`E_M(s,N) = ∑_{n=1}^{N-1} n⁻ˢ + N^{1-s}/(s-1) + N⁻ˢ/2
              + ∑_{k=1}^{M} B_{2k}/(2k)! · (s)_{2k-1} · N^{-s-(2k-1)}
              + B_{2M+2}/(2M+2)! · (s)_{2M+1} · N^{-s-(2M+1)}
              + Complex.eulerMaclaurinRemainderIoi (2M+2) f_s N`,
whose last two summands form the analytically continued remainder
`R_M(s,N) = t_{M+1}(s,N) + R^∞_{2M+2}(f_s; N)`. -/
noncomputable def zetaEMExpansion (s : ℂ) (M N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
    + (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) / 2
    + (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (ascPochhammer ℂ (2 * k - 1)).eval s
          * (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)))
    + ((bernoulli (2 * M + 2) : ℝ) / ((2 * M + 2)! : ℝ) : ℂ)
        * (ascPochhammer ℂ (2 * M + 1)).eval s
        * (N : ℂ) ^ (-s - ((2 * M + 1 : ℕ) : ℂ))
    + Complex.eulerMaclaurinRemainderIoi (2 * M + 2) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ)

/-- The Euler–Maclaurin approximant for `ζ`, the computed main term of the order-`M`,
cutoff-`N` expansion:
`A_M(s,N) = ∑_{n=1}^{N-1} n⁻ˢ + N^{1-s}/(s-1) + N⁻ˢ/2
              + ∑_{k=1}^{M} B_{2k}/(2k)! · (s)_{2k-1} · N^{-s-(2k-1)}`. -/
noncomputable abbrev zetaApproximant (s : ℂ) (M N : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s))
    + (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) / 2
    + (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (ascPochhammer ℂ (2 * k - 1)).eval s
          * (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ)))

/-- The Euler–Maclaurin remainder for `ζ`, the error term of the order-`M`, cutoff-`N`
expansion: `R_M(s,N) = t_{M+1}(s,N) + R^∞_{2M+2}(f_s; N)`, with `t_{M+1}` the leading uncomputed
Bernoulli term. It is bounded by `norm_zetaRemainder_le`. -/
noncomputable abbrev zetaRemainder (s : ℂ) (M N : ℕ) : ℂ :=
  ((bernoulli (2 * M + 2) : ℝ) / ((2 * M + 2)! : ℝ) : ℂ)
      * (ascPochhammer ℂ (2 * M + 1)).eval s
      * (N : ℂ) ^ (-s - ((2 * M + 1 : ℕ) : ℂ))
    + Complex.eulerMaclaurinRemainderIoi (2 * M + 2) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ)

/-- The Euler–Maclaurin right-hand side `zetaEMExpansion` splits as its approximant plus its
remainder. -/
theorem zetaEMExpansion_eq_approximant_add_remainder (s : ℂ) (M N : ℕ) :
    zetaEMExpansion s M N = zetaApproximant s M N + zetaRemainder s M N := by
  rw [zetaEMExpansion, zetaApproximant, zetaRemainder]; ring

/-- Analyticity of the continued Euler–Maclaurin right-hand side. For `1 ≤ N`, the map
`s ↦ zetaEMExpansion s M N` is analytic on the punctured strip `{Re s > -(2M+1)} \ {1}`. -/
theorem analyticOnNhd_zetaEMExpansion (M N : ℕ) (hN : 1 ≤ N) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ zetaEMExpansion s M N)
      ({s : ℂ | (-(2 * M + 1 : ℝ)) < s.re} \ {1}) := by
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hN
  refine DifferentiableOn.analyticOnNhd ?_
    ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton)
  simp only [zetaEMExpansion]
  refine DifferentiableOn.add (DifferentiableOn.add (DifferentiableOn.add
    (DifferentiableOn.add (DifferentiableOn.add ?_ ?_) ?_) ?_) ?_) ?_
  · -- `∑_{n=1}^{N-1} n^{-s}`
    refine Differentiable.differentiableOn (Differentiable.fun_sum fun n hn ↦ ?_)
    have : (n : ℂ) ≠ 0 := by
      rw [Finset.mem_Ico] at hn; exact_mod_cast Nat.one_le_iff_ne_zero.mp hn.1
    exact differentiable_id.neg.const_cpow (Or.inl this)
  · -- `N^{1-s}/(s-1)`
    apply DifferentiableOn.div
    · exact (((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow
        (Or.inl hNne)).differentiableOn
    · exact (differentiable_id.sub_const 1).differentiableOn
    · intro s hs; exact sub_ne_zero.mpr hs.2
  · -- `N^{-s}/2`
    exact ((differentiable_id.neg.const_cpow (Or.inl hNne)).div_const 2).differentiableOn
  · -- `∑_{k=1}^{M} B_{2k}/(2k)! · (s)_{2k-1} · N^{-s-(2k-1)}`
    refine Differentiable.differentiableOn (Differentiable.fun_sum fun k _ ↦ ?_)
    exact ((differentiable_const _).mul (ascPochhammer ℂ (2 * k - 1)).differentiable).mul
      ((differentiable_id.neg.sub_const _).const_cpow (Or.inl hNne))
  · -- `t_{M+1}` term
    refine Differentiable.differentiableOn ?_
    exact ((differentiable_const _).mul (ascPochhammer ℂ (2 * M + 1)).differentiable).mul
      ((differentiable_id.neg.sub_const _).const_cpow (Or.inl hNne))
  · -- the order-`(2M+2)` remainder
    refine (Complex.differentiableOn_eulerMaclaurinRemainderIoi_cpow (2 * M + 2) N hN).mono
      fun s hs ↦ ?_
    have hs1 : (-(2 * M + 1 : ℝ)) < s.re := hs.1
    rw [Set.mem_ofPred_eq]
    push_cast
    linarith

/-- Euler–Maclaurin expansion of `ζ` on the punctured strip `Re s > -(2M+1)`. For `1 ≤ N`,
`Re s > -(2M+1)` and `s ≠ 1`, `ζ(s) = zetaEMExpansion s M N`, i.e.
`ζ(s) = ∑_{n=1}^{N-1} n⁻ˢ + N^{1-s}/(s-1) + N⁻ˢ/2
          + ∑_{k=1}^{M} B_{2k}/(2k)! · (s)_{2k-1} · N^{-s-(2k-1)} + R_M(s, N)`. -/
theorem riemannZeta_eq (s : ℂ) (M N : ℕ) (hN : 1 ≤ N) (hs : -(2 * M + 1 : ℝ) < s.re)
    (hs1 : s ≠ 1) :
    riemannZeta s = zetaEMExpansion s M N := by
  set H : Set ℂ := {z : ℂ | (-(2 * M + 1 : ℝ)) < z.re} with hHdef
  set U : Set ℂ := H \ {1} with hUdef
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hζ : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hUopen
  have hE : AnalyticOnNhd ℂ (fun z ↦ zetaEMExpansion z M N) U :=
    analyticOnNhd_zetaEMExpansion M N hN
  -- Preconnectedness of the punctured half-plane, via four convex half-space pieces glued at
  -- `I`, `-I` and `2 + I`.
  have hP : (0 : ℝ) ≤ 2 * (M : ℝ) := by positivity
  have hcH : Convex ℝ H := convex_halfSpace_re_gt _
  have hmH : ∀ z : ℂ, 0 ≤ z.re → z ∈ H := fun z hz ↦ by
    simp only [hHdef, Set.mem_ofPred_eq]; linarith [hP]
  have hA : IsPreconnected ({z : ℂ | 0 < z.im} ∩ H) :=
    ((convex_halfSpace_im_gt 0).inter hcH).isPreconnected
  have hB : IsPreconnected ({z : ℂ | z.im < 0} ∩ H) :=
    ((convex_halfSpace_im_lt 0).inter hcH).isPreconnected
  have hC : IsPreconnected ({z : ℂ | z.re < 1} ∩ H) :=
    ((convex_halfSpace_re_lt 1).inter hcH).isPreconnected
  have hD : IsPreconnected ({z : ℂ | 1 < z.re} ∩ H) :=
    ((convex_halfSpace_re_gt 1).inter hcH).isPreconnected
  have hUconn : IsPreconnected U := by
    have hUV : U = (({z : ℂ | 0 < z.im} ∩ H) ∪ ({z : ℂ | z.re < 1} ∩ H)
          ∪ ({z : ℂ | z.im < 0} ∩ H)) ∪ ({z : ℂ | 1 < z.re} ∩ H) := by
      ext z
      simp only [hUdef, hHdef, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hre, hne⟩
        rcases lt_trichotomy z.im 0 with him | him | him
        · exact .inl (.inr ⟨him, hre⟩)
        · rcases lt_trichotomy z.re 1 with hlt | heq | hgt
          · exact .inl (.inl (.inr ⟨hlt, hre⟩))
          · exact absurd (Complex.ext (heq.trans Complex.one_re.symm)
              (him.trans Complex.one_im.symm)) hne
          · exact .inr ⟨hgt, hre⟩
        · exact .inl (.inl (.inl ⟨him, hre⟩))
      · rintro (((⟨h, hre⟩ | ⟨h, hre⟩) | ⟨h, hre⟩) | ⟨h, hre⟩) <;>
          exact ⟨hre, by rintro rfl; simp only [Complex.one_im, Complex.one_re] at h; linarith⟩
    -- glue the four convex pieces at `I`, `-I` and `2 + I`
    have mem : ∀ z : ℂ, ∀ S : Set ℂ, z ∈ S → 0 ≤ z.re → z ∈ S ∩ H := fun _ _ h hz ↦ ⟨h, hmH _ hz⟩
    rw [hUV]
    exact ((hA.union Complex.I (mem _ _ (by simp) (by simp)) (mem _ _ (by simp) (by simp))
        hC).union (-Complex.I) (Set.mem_union_right _ (mem _ _ (by simp) (by simp)))
        (mem _ _ (by simp) (by simp)) hB).union
      (2 + Complex.I) (Set.mem_union_left _ (Set.mem_union_left _ (mem _ _ (by simp) (by simp))))
      (mem _ _ (by simp) (by simp)) hD
  have hagree : riemannZeta =ᶠ[𝓝 (2 : ℂ)] (fun z ↦ zetaEMExpansion z M N) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    have hz1 : 1 < z.re := hz
    rw [riemannZeta_eq_of_one_lt_re z hz1 M N hN]
    simp only [zetaEMExpansion]
    rw [Complex.eulerMaclaurinRemainderIoi_succ_eq z M N hN (by linarith : -(2 * M : ℝ) < z.re)]
    ring
  exact hζ.eqOn_of_preconnected_of_eventuallyEq hE hUconn ⟨hmH _ (by simp), by simp⟩ hagree
    ⟨hs, hs1⟩

/-- The Euler–Maclaurin expansion of `ζ` as approximant plus remainder. For `1 ≤ N`,
`Re s > -(2M+1)` and `s ≠ 1`, `riemannZeta s = zetaApproximant s M N + zetaRemainder s M N`. -/
theorem riemannZeta_eq_approximant_add_remainder (s : ℂ) (M N : ℕ) (hN : 1 ≤ N)
    (hs : -(2 * M + 1 : ℝ) < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = zetaApproximant s M N + zetaRemainder s M N := by
  rw [riemannZeta_eq s M N hN hs hs1, zetaEMExpansion_eq_approximant_add_remainder]

/-- The first-order Euler–Maclaurin representation of `ζ`. For `0 < Re s` and `s ≠ 1`,
`ζ(s) = 1/(s-1) + 1/2 + R₁(s)`, with the order-`1` improper remainder
`R₁(s) = Complex.eulerMaclaurinRemainderIoi 1 (y ↦ y^{-s}) 1`. -/
theorem riemannZeta_eq_order_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2
      + Complex.eulerMaclaurinRemainderIoi 1 (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (1 : ℝ) := by
  have h2 := Complex.eulerMaclaurinRemainderIoi_succ_eq s 0 1 le_rfl (by push_cast; linarith)
  simp only [mul_zero, zero_add, Nat.cast_one, Complex.one_cpow] at h2
  rw [riemannZeta_eq s 0 1 le_rfl (by push_cast; linarith) hs1, zetaEMExpansion]
  simp only [mul_zero, zero_add, Nat.cast_one, Complex.one_cpow, Finset.Ico_self,
    Finset.sum_empty, show Finset.Icc 1 0 = (∅ : Finset ℕ) from Finset.Icc_eq_empty (by lia)]
  linear_combination -h2

/-- `Re ζ(x) < 0` for real `x ∈ (0, 1)`. -/
theorem riemannZeta_ofReal_re_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (riemannZeta (x : ℂ)).re < 0 := by
  obtain ⟨hx0, hx1⟩ := hx
  have hs1 : (x : ℂ) ≠ 1 := by rw [Ne, Complex.ofReal_eq_one]; linarith
  rw [riemannZeta_eq_order_one (by simpa using hx0) hs1, Complex.add_re, Complex.add_re,
    show (1 / ((x : ℂ) - 1)).re = 1 / (x - 1) from by
      rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) from by push_cast; ring, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.ofReal_re],
    show ((1 : ℂ) / 2).re = 1 / 2 from by norm_num]
  have hRre := (Complex.re_le_norm _).trans
    (Complex.norm_eulerMaclaurinRemainderIoi_one_ofReal_le hx0)
  have hlt : 1 / (x - 1) < -1 := by
    rw [div_lt_iff_of_neg (show x - 1 < 0 by linarith)]; linarith
  linarith

end MercuriSource28

/- Source module Zeta.Zeros.HardyZ. -/
section MercuriSource29

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Hardy's `Z` function and its Euler–Maclaurin error bound

Hardy's `Z(t) = Re(e^{iθ(t)} ζ(½+it))`, with `θ = riemannSiegelTheta`, is the real-valued
quantity whose sign changes locate the zeros of `ζ` on the critical line. This file records `Z`,
its Riemann–Siegel/Euler–Maclaurin approximant, and the resulting error bound, in which every
term is a function of `M`, `N`, `t` alone.

## Main definitions

- `Zeta.hardyZ`: Hardy's `Z(t) = Re(e^{iθ(t)} ζ(½+it))`.
- `riemannSiegelThetaApproximant`, `riemannSiegelThetaStirlingErrorBound`,
  `riemannSiegelThetaStirlingErrorBound'`: the shifted order-`M`, cutoff-`N` Stirling approximant
  of `θ` and its error bounds, in `Re w` and in `‖w‖` form.
- `thetaShift`: the height-independent Stirling shift `2M` used for `θ`, decoupled from the zeta
  cutoff `N`.
- `hardyZApproximantEM`, `hardyZRemainderEM`, `hardyZErrorBoundEM`: the approximant
  `Z̃_{M,N}(t) = Re(e^{i θ̃_{M,thetaShift M}(t)} ζ̃_{M,N}(t))`, its error `Z(t) − Z̃_{M,N}(t)`, and
  the bound on that error.

## Main results

- `riemannSiegelTheta_eq_im_logGamma`: the bridge `θ(T) = Im (log Γ (¼+iT/2)) − (T/2) log π`.
- `Complex.Gammaℝ_half_add_mul_I_eq_exp`, `Complex.chi_half_add_mul_I`: Deligne's archimedean
  factor on the critical line as an exponential, and the resulting `χ(½+it) = e^{-2iθ(t)}`.
- `continuousOn_hardyZ`, `hardyZ_eq_zero_iff_riemannZeta`: continuity of `Z` on `[0, ∞)`, and
  `Z(t) = 0 ↔ ζ(½+it) = 0`.
- `abs_riemannSiegelTheta_sub_stirling_le`, `abs_riemannSiegelTheta_sub_stirling_shift_le`,
  `abs_riemannSiegelTheta_sub_stirling_le'`, `abs_riemannSiegelTheta_sub_stirling_shift_le'`: the
  unshifted and shifted theta error bounds, each in `Re w` and in `‖w‖` form.
- `abs_riemannSiegelTheta_sub_approximant_two_le`: the order-`2` member of that family in closed
  form, `|θ(t) − θ̃_{2,0}(t)| ≤ 12 t^{-4}`.
- `norm_expImul_sub_expImul_le_abs`, `norm_expImul_sub_expImul_le`,
  `norm_expImul_sub_expImul_le'`: the unit-phase and phase-perturbation inequalities.
- `abs_hardyZ_sub_re_le`, `abs_hardyZ_sub_re_le'`: the `Z`-function error bound against arbitrary
  approximations of `θ(t)` and `ζ(½+it)`.
- `abs_hardyZRemainderEM_le`: `|Z(t) − Z̃_{M,N}(t)| ≤ hardyZErrorBoundEM M N t`.
-/

open Complex
open scoped Nat


/-- Hardy's `Z` function `Z(t) = Re(e^{iθ(t)} ζ(½+it))`, with `θ = riemannSiegelTheta`. -/
noncomputable def Zeta.hardyZ (t : ℝ) : ℝ :=
  (Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) * riemannZeta (1 / 2 + Complex.I * t)).re

/-- Continuity of the `log Γ` branch along the half-argument curve `u ↦ ¼ + i u/2`. -/
theorem continuous_logGamma_curve :
    Continuous fun u : ℝ ↦ logGamma (1 / 4 + Complex.I * ((u : ℂ) / 2)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hre : (0 : ℝ) < (1 / 4 + Complex.I * ((u : ℂ) / 2)).re := by simp
  exact ContinuousAt.comp (f := fun u : ℝ => (1 / 4 : ℂ) + Complex.I * ((u : ℂ) / 2))
    (hasDerivAt_logGamma hre).continuousAt (by fun_prop)

/-- Theta via the holomorphic `log Γ` branch: for `T ≥ 0`,
`θ(T) = Im (log Γ (¼ + i T/2)) − (T/2) log π`, with `Complex.logGamma` the holomorphic branch on
the right half-plane normalised real on the positive axis. -/
theorem riemannSiegelTheta_eq_im_logGamma {T : ℝ} (hT : 0 ≤ T) :
    riemannSiegelTheta T
      = (logGamma (1 / 4 + Complex.I * (T / 2))).im - T / 2 * Real.log Real.pi := by
  have hre : ∀ u : ℝ, (0 : ℝ) < (1 / 4 + Complex.I * ((u : ℂ) / 2)).re := fun u => by simp
  have hcontlog : IsContLog 0 T (fun u => Complex.Gamma (1 / 4 + Complex.I * (u / 2)))
      (fun u ↦ logGamma (1 / 4 + Complex.I * (u / 2))) :=
    ⟨continuous_logGamma_curve.continuousOn, fun u _ ↦ cexp_logGamma (hre u)⟩
  rw [riemannSiegelTheta, argVariation_eq_of_isContLog hT hcontlog]
  have hg0 : (logGamma (1 / 4 + Complex.I * (((0 : ℝ) : ℂ) / 2))).im = 0 := by
    rw [show (1 : ℂ) / 4 + Complex.I * (((0 : ℝ) : ℂ) / 2) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
    exact logGamma_im_ofReal (by norm_num)
  simp only [hg0, sub_zero]

namespace Complex

/-- Deligne's real archimedean factor on the critical line, as an exponential:
`Γ_ℝ(½+it) = exp (log Γ(¼+it/2) − (¼+it/2) log π)`, the logarithm of `Γ` being the holomorphic
branch `Complex.logGamma`. -/
theorem Gammaℝ_half_add_mul_I_eq_exp (t : ℝ) :
    Gammaℝ (1 / 2 + I * t)
      = exp (logGamma (1 / 4 + I * ((t : ℂ) / 2))
          - (1 / 4 + I * ((t : ℂ) / 2)) * (Real.log Real.pi : ℂ)) := by
  have hwre : (0 : ℝ) < (1 / 4 + I * ((t : ℂ) / 2)).re := by simp
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsw2 : (1 / 2 + I * (t : ℂ)) / 2 = 1 / 4 + I * ((t : ℂ) / 2) := by ring
  have hΓw : Gamma ((1 / 2 + I * (t : ℂ)) / 2) = exp (logGamma (1 / 4 + I * ((t : ℂ) / 2))) := by
    rw [hsw2]
    exact (cexp_logGamma hwre).symm
  have hcpow : (Real.pi : ℂ) ^ (-(1 / 2 + I * (t : ℂ)) / 2)
      = exp (-(1 / 4 + I * ((t : ℂ) / 2)) * (Real.log Real.pi : ℂ)) := by
    rw [cpow_def_of_ne_zero hpi]
    congr 1
    rw [show log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) from (ofReal_log Real.pi_pos.le).symm,
      show (-(1 / 2 + I * (t : ℂ)) / 2 : ℂ) = -((1 / 2 + I * (t : ℂ)) / 2) from by ring, hsw2]
    ring
  rw [Gammaℝ_def, hcpow, hΓw, ← exp_add]
  congr 1
  ring

/-- The functional-equation factor on the critical line (`riemann_siegel_zero.tex`,
`lem:rsz_chi_theta`): `χ(½+it) = e^{-2iθ(t)}` for `t ≥ 0`. -/
theorem chi_half_add_mul_I {t : ℝ} (ht : 0 ≤ t) :
    chi (1 / 2 + I * t) = exp (-(2 * (riemannSiegelTheta t : ℂ)) * I) := by
  have hone_sub : (1 : ℂ) - (1 / 2 + I * (t : ℂ)) = starRingEnd ℂ (1 / 2 + I * (t : ℂ)) := by
    simp only [map_add, map_mul, conj_I, conj_ofReal, map_div₀, map_one, map_ofNat]
    ring
  have hLim : (logGamma (1 / 4 + I * ((t : ℂ) / 2))
      - (1 / 4 + I * ((t : ℂ) / 2)) * (Real.log Real.pi : ℂ)).im = riemannSiegelTheta t := by
    have himeq : ((1 / 4 + I * ((t : ℂ) / 2)) * (Real.log Real.pi : ℂ)).im
        = t / 2 * Real.log Real.pi := by
      rw [mul_im]; simp
    rw [sub_im, himeq]
    exact (riemannSiegelTheta_eq_im_logGamma ht).symm
  have hconjsub : ∀ z : ℂ, starRingEnd ℂ z - z = -(2 * (z.im : ℂ)) * I := fun z ↦ by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [chi, hone_sub, Gammaℝ_conj, Gammaℝ_half_add_mul_I_eq_exp t, ← exp_conj, ← exp_sub,
    hconjsub, hLim]

end Complex

/-- Continuity of Hardy's `Z` on `[0, ∞)`. -/
theorem continuousOn_hardyZ : ContinuousOn Zeta.hardyZ (Set.Ici (0 : ℝ)) := by
  -- `θ` is continuous on `Ici 0` via the `log Γ` bridge.
  have hlog : Continuous fun t : ℝ =>
      (logGamma (1 / 4 + Complex.I * ((t : ℂ) / 2))).im - t / 2 * Real.log Real.pi :=
    (Complex.continuous_im.comp continuous_logGamma_curve).sub (by fun_prop)
  have hθ : ContinuousOn riemannSiegelTheta (Set.Ici 0) :=
    hlog.continuousOn.congr fun t ht => riemannSiegelTheta_eq_im_logGamma ht
  -- `ζ(½ + i·)` is continuous everywhere (the argument is never `1`).
  have hne : ∀ t : ℝ, (1 / 2 + Complex.I * (t : ℂ)) ≠ 1 := fun t h => by
    simpa using congrArg Complex.re h
  have hζ : Continuous fun t : ℝ => riemannZeta (1 / 2 + Complex.I * (t : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f := fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ))
        (differentiableAt_riemannZeta (hne t)).continuousAt (by fun_prop)
  -- Assemble `Z(t) = Re(e^{iθ(t)} · ζ(½ + it))`.
  have hmul : ContinuousOn
      (fun t : ℝ => Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ))
        * riemannZeta (1 / 2 + Complex.I * (t : ℂ))) (Set.Ici 0) :=
    (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hθ).const_mul Complex.I)).mul hζ.continuousOn
  exact Complex.continuous_re.comp_continuousOn hmul

/-- Zeros of Hardy's `Z` are the critical-line zeros of `ζ`: for `t ≥ 0`,
`Z(t) = 0 ↔ ζ(½+it) = 0`. -/
theorem hardyZ_eq_zero_iff_riemannZeta {t : ℝ} (ht : 0 ≤ t) :
    Zeta.hardyZ t = 0 ↔ riemannZeta (1 / 2 + Complex.I * t) = 0 := by
  set s : ℂ := 1 / 2 + Complex.I * (t : ℂ) with hs
  have hsre : s.re = 1 / 2 := by rw [hs]; simp
  have hs0 : s ≠ 0 := fun h => by rw [h] at hsre; norm_num at hsre
  have hs1 : s ≠ 1 := fun h => by rw [h] at hsre; norm_num at hsre
  have hconjs : starRingEnd ℂ s = 1 - s := by
    rw [hs]; simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_div₀, map_one, map_ofNat]; ring
  -- the half-argument point `w = s/2 = 1/4 + i t/2`
  set w : ℂ := 1 / 4 + Complex.I * ((t : ℂ) / 2) with hw
  have hwim : w.im = t / 2 := by rw [hw]; simp
  -- `Γ_ℝ(s) = exp L` with `L = logΓ(w) - w·log π`.
  set L : ℂ := logGamma w - w * (Real.log Real.pi : ℂ) with hL
  have hGammaℝ : Gammaℝ s = Complex.exp L := Complex.Gammaℝ_half_add_mul_I_eq_exp t
  have hLim : L.im = riemannSiegelTheta t := by
    have himeq : (w * (Real.log Real.pi : ℂ)).im = t / 2 * Real.log Real.pi := by
      rw [Complex.mul_im, hwim]; simp
    rw [hL, Complex.sub_im, himeq, hw]
    exact (riemannSiegelTheta_eq_im_logGamma ht).symm
  -- `exp L = exp(L.re) · e^{iθ}`.
  have hexpLre_ne : (Real.exp L.re : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hsplit : Gammaℝ s
      = (Real.exp L.re : ℂ) * Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) := by
    rw [hGammaℝ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im L]
    rw [hLim]; ring
  have hexpiθ : Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ))
      = Gammaℝ s / (Real.exp L.re : ℂ) := by
    rw [eq_div_iff hexpLre_ne, mul_comm]; exact hsplit.symm
  -- `Q = ½ s (s-1)` and `ξ(s)` are real (via conjugation).
  have hQconj : starRingEnd ℂ ((1 / 2 : ℂ) * (s * (s - 1))) = (1 / 2 : ℂ) * (s * (s - 1)) := by
    simp only [map_mul, map_sub, map_one, map_div₀, map_ofNat, hconjs]; ring
  have hξconj : starRingEnd ℂ (riemannXi s) = riemannXi s := by
    rw [← riemannXi_conj, hconjs, riemannXi_one_sub]
  -- `ξ(s) = Q · Γ_ℝ(s) · ζ(s)`, hence `Γ_ℝ(s)·ζ(s) = ξ(s)/Q` is real.
  have hΓℝ_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have hQ_ne : (1 / 2 : ℂ) * (s * (s - 1)) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
  have hξ : riemannXi s = 1 / 2 * (s * (s - 1)) * Gammaℝ s * riemannZeta s :=
    riemannXi_eq_prefactor_mul hs0 hs1 hΓℝ_ne
  have hR : Gammaℝ s * riemannZeta s = riemannXi s / ((1 / 2 : ℂ) * (s * (s - 1))) := by
    rw [eq_div_iff hQ_ne, hξ]; ring
  have hξ_re : riemannXi s = ((riemannXi s).re : ℂ) := (Complex.conj_eq_iff_re.mp hξconj).symm
  have hQ_re : (1 / 2 : ℂ) * (s * (s - 1)) = (((1 / 2 : ℂ) * (s * (s - 1))).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp hQconj).symm
  have hR_eq : Gammaℝ s * riemannZeta s
      = (((riemannXi s).re / ((1 / 2 : ℂ) * (s * (s - 1))).re : ℝ) : ℂ) := by
    rw [hR]; conv_lhs => rw [hξ_re, hQ_re]
    rw [← Complex.ofReal_div]
  -- `Z(t)` is the real number `ξ.re / Q.re / exp(L.re)`.
  have hZC : ((Zeta.hardyZ t : ℝ) : ℂ) = Gammaℝ s * riemannZeta s / (Real.exp L.re : ℂ) := by
    have hval : Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) * riemannZeta s
        = Gammaℝ s * riemannZeta s / (Real.exp L.re : ℂ) := by rw [hexpiθ]; ring
    rw [Zeta.hardyZ, show (1 / 2 + Complex.I * (t : ℂ)) = s from hs.symm, hval, hR_eq,
      ← Complex.ofReal_div, Complex.ofReal_re]
  -- Assemble the iff.
  rw [← Complex.ofReal_eq_zero, hZC, div_eq_zero_iff, mul_eq_zero]
  simp only [hΓℝ_ne, hexpLre_ne, or_false, false_or]

/-- Unit-phase difference bound: for real phases `α, β`, `‖e^{iα} - e^{iβ}‖ ≤ |α - β|`. -/
theorem norm_expImul_sub_expImul_le_abs (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have hunit : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))
      = Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hfac, norm_mul, hunit, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := α - β)
  rwa [Real.norm_eq_abs] at this

/-- Phase perturbation: for real phases `α, β` and complex `z, w`,
`‖e^{iα}z - e^{iβ}w‖ ≤ |α-β|‖z‖ + ‖z-w‖`. -/
theorem norm_expImul_sub_expImul_le (α β : ℝ) (z w : ℂ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) * z - Complex.exp (Complex.I * (β : ℂ)) * w‖
      ≤ |α - β| * ‖z‖ + ‖z - w‖ := by
  set a : ℂ := Complex.exp (Complex.I * (α : ℂ)) with ha
  set b : ℂ := Complex.exp (Complex.I * (β : ℂ)) with hb
  have hunit : ‖b‖ = 1 := by rw [hb, mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
  have hphase : ‖a - b‖ ≤ |α - β| := norm_expImul_sub_expImul_le_abs α β
  -- split and apply the triangle inequality
  have hsplit : a * z - b * w = (a - b) * z + b * (z - w) := by ring
  calc ‖a * z - b * w‖
      = ‖(a - b) * z + b * (z - w)‖ := by rw [hsplit]
    _ ≤ ‖(a - b) * z‖ + ‖b * (z - w)‖ := norm_add_le _ _
    _ = ‖a - b‖ * ‖z‖ + ‖z - w‖ := by rw [norm_mul, norm_mul, hunit, one_mul]
    _ ≤ |α - β| * ‖z‖ + ‖z - w‖ := by gcongr

/-- Phase perturbation, approximant form: for real phases `α, β` and complex `z, w`,
`‖e^{iα}z - e^{iβ}w‖ ≤ |α-β|‖w‖ + ‖z-w‖`. The leading factor is the norm of `w`, in applications
the known approximant. -/
theorem norm_expImul_sub_expImul_le' (α β : ℝ) (z w : ℂ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) * z - Complex.exp (Complex.I * (β : ℂ)) * w‖
      ≤ |α - β| * ‖w‖ + ‖z - w‖ := by
  have h := norm_expImul_sub_expImul_le β α w z
  rwa [norm_sub_rev (Complex.exp (Complex.I * (β : ℂ)) * w), abs_sub_comm β α,
    norm_sub_rev w z] at h

/-- The `Z`-function error bound: for any approximations `θ̃ ∈ ℝ`, `ζ̃ ∈ ℂ` of `θ(t)` and
`ζ(½+it)`,

`|Z(t) - Re(e^{iθ̃} ζ̃)| ≤ |θ(t) - θ̃| · ‖ζ(½+it)‖ + ‖ζ(½+it) - ζ̃‖`. -/
theorem abs_hardyZ_sub_re_le (t : ℝ) (θ' : ℝ) (ζ' : ℂ) :
    |Zeta.hardyZ t - (Complex.exp (Complex.I * (θ' : ℂ)) * ζ').re|
      ≤ |riemannSiegelTheta t - θ'| * ‖riemannZeta (1 / 2 + Complex.I * t)‖
        + ‖riemannZeta (1 / 2 + Complex.I * t) - ζ'‖ := by
  set ζv : ℂ := riemannZeta (1 / 2 + Complex.I * t) with hζv
  have hre : Zeta.hardyZ t - (Complex.exp (Complex.I * (θ' : ℂ)) * ζ').re
      = (Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) * ζv
          - Complex.exp (Complex.I * (θ' : ℂ)) * ζ').re := by
    rw [Zeta.hardyZ, hζv, Complex.sub_re]
  rw [hre]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  exact norm_expImul_sub_expImul_le (riemannSiegelTheta t) θ' ζv ζ'

/-- The `Z`-function error bound, approximant form: for any approximations `θ̃ ∈ ℝ`,
`ζ̃ ∈ ℂ` of `θ(t)` and `ζ(½+it)`,

`|Z(t) - Re(e^{iθ̃} ζ̃)| ≤ |θ(t) - θ̃| · ‖ζ̃‖ + ‖ζ(½+it) - ζ̃‖`.

The leading term uses the *computed* modulus `‖ζ̃‖`. -/
theorem abs_hardyZ_sub_re_le' (t : ℝ) (θ' : ℝ) (ζ' : ℂ) :
    |Zeta.hardyZ t - (Complex.exp (Complex.I * (θ' : ℂ)) * ζ').re|
      ≤ |riemannSiegelTheta t - θ'| * ‖ζ'‖
        + ‖riemannZeta (1 / 2 + Complex.I * t) - ζ'‖ := by
  set ζv : ℂ := riemannZeta (1 / 2 + Complex.I * t) with hζv
  have hre : Zeta.hardyZ t - (Complex.exp (Complex.I * (θ' : ℂ)) * ζ').re
      = (Complex.exp (Complex.I * (riemannSiegelTheta t : ℂ)) * ζv
          - Complex.exp (Complex.I * (θ' : ℂ)) * ζ').re := by
    rw [Zeta.hardyZ, hζv, Complex.sub_re]
  rw [hre]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  exact norm_expImul_sub_expImul_le' (riemannSiegelTheta t) θ' ζv ζ'

open Complex.Stirling

/-- The Riemann–Siegel theta Stirling error bound
`(2M+1)!/(2M(2π)^{2M}) · (¼+N)^{-2M}`, the right-hand side of
`abs_riemannSiegelTheta_sub_stirling_shift_le`. -/
noncomputable abbrev riemannSiegelThetaStirlingErrorBound (M N : ℕ) : ℝ :=
  ((2 * M + 1)! : ℝ) / (2 * M * (2 * Real.pi) ^ (2 * M)) * (1 / 4 + N : ℝ) ^ (-(2 * M : ℤ))

/-- The Riemann–Siegel theta Stirling error bound in `‖w‖` form
`(2M+1)! 2^{2M+1}/(2M(2π)^{2M}) · ((¼+N)² + t²/4)^{-M}`, the right-hand side of
`abs_riemannSiegelTheta_sub_stirling_shift_le'`. The base is `‖¼ + N + it/2‖²`, so the bound
decays in the height `t`. -/
noncomputable abbrev riemannSiegelThetaStirlingErrorBound' (M N : ℕ) (t : ℝ) : ℝ :=
  ((2 * M + 1)! : ℝ) * 2 ^ (2 * M + 1) / (2 * M * (2 * Real.pi) ^ (2 * M))
    * ((1 / 4 + N) ^ 2 + (t / 2) ^ 2 : ℝ) ^ (-(M : ℤ))

/-- The shifted Riemann–Siegel theta approximant: with `w_t = ¼ + i t/2`, the order-`M`,
cutoff-`N` Stirling approximant of `riemannSiegelTheta`:
`θ̃_{M,N}(t) = Im (S_M(w_t + N) − ∑_{j<N} Log (w_t + j)) − (t/2) log π`. -/
noncomputable abbrev riemannSiegelThetaApproximant (M N : ℕ) (t : ℝ) : ℝ :=
  ((logGammaStirling M (1 / 4 + Complex.I * (t / 2) + N)
        - ∑ j ∈ Finset.range N, Complex.log (1 / 4 + Complex.I * (t / 2) + j)).im
      - t / 2 * Real.log Real.pi : ℝ)

/-- The real part of the shifted Stirling argument `¼ + iT/2 + N`. -/
private theorem re_thetaArg_add_natCast (T : ℝ) (N : ℕ) :
    (1 / 4 + Complex.I * (T / 2) + (N : ℂ)).re = 1 / 4 + N := by
  simp

/-- The shifted Stirling argument `¼ + iT/2 + N` has positive real part. -/
private theorem re_thetaArg_add_natCast_pos (T : ℝ) (N : ℕ) :
    0 < (1 / 4 + Complex.I * (T / 2) + (N : ℂ)).re := by
  rw [re_thetaArg_add_natCast]; positivity

/-- The theta error is the imaginary part of the shifted `log Γ` Stirling remainder. -/
private theorem riemannSiegelTheta_sub_approximant_eq {M N : ℕ} (hM : 1 ≤ M) {T : ℝ}
    (hT : 0 ≤ T) :
    riemannSiegelTheta T - riemannSiegelThetaApproximant M N T
      = (logGammaRemainderIoi M (1 / 4 + Complex.I * (T / 2) + N)).im := by
  have hreT : (0 : ℝ) < (1 / 4 + Complex.I * (T / 2)).re := by simp
  rw [riemannSiegelTheta_eq_im_logGamma hT, logGamma_eq_sub_sum_log_add hreT N,
    logGamma_eq_stirling_add_remainder hM (re_thetaArg_add_natCast_pos T N)]
  simp only [riemannSiegelThetaApproximant, Complex.add_im, Complex.sub_im]
  ring

/-- Theta error, shifted: for `M ≥ 1`, `N : ℕ` and `T ≥ 0`,
`|θ(T) − θ̃_{M,N}(T)| ≤ (2M+1)!/(2M(2π)^{2M}) · (¼+N)^{-2M}`. The integer shift `N` makes the
Stirling argument's real part `¼ + N` as large as desired. -/
theorem abs_riemannSiegelTheta_sub_stirling_shift_le {M N : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    |riemannSiegelTheta T - riemannSiegelThetaApproximant M N T|
      ≤ riemannSiegelThetaStirlingErrorBound M N := by
  rw [riemannSiegelTheta_sub_approximant_eq hM hT]
  refine (Complex.abs_im_le_norm _).trans
    ((norm_logGammaRemainderIoi_le hM (re_thetaArg_add_natCast_pos T N)).trans_eq ?_)
  simp only [logGammaRemainderBound, riemannSiegelThetaStirlingErrorBound]
  rw [re_thetaArg_add_natCast]

/-- Theta error, shifted, in `‖w‖` form: for `M ≥ 1`, `N : ℕ` and `T ≥ 0`,
`|θ(T) − θ̃_{M,N}(T)| ≤ (2M+1)! 2^{2M+1}/(2M(2π)^{2M}) · ((¼+N)² + T²/4)^{-M}`, a bound that
decays in `T`. -/
theorem abs_riemannSiegelTheta_sub_stirling_shift_le' {M N : ℕ} (hM : 1 ≤ M) {T : ℝ}
    (hT : 0 ≤ T) :
    |riemannSiegelTheta T - riemannSiegelThetaApproximant M N T|
      ≤ riemannSiegelThetaStirlingErrorBound' M N T := by
  rw [riemannSiegelTheta_sub_approximant_eq hM hT]
  refine (Complex.abs_im_le_norm _).trans
    ((norm_logGammaRemainderIoi_le' hM (re_thetaArg_add_natCast_pos T N)).trans_eq ?_)
  have hsq : ‖(1 / 4 + Complex.I * (T / 2) + (N : ℂ))‖ ^ 2 = (1 / 4 + N) ^ 2 + (T / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, re_thetaArg_add_natCast]
    simp [sq]
  simp only [logGammaRemainderNormBound, riemannSiegelThetaStirlingErrorBound']
  rw [show (-(2 * M : ℤ)) = 2 * (-(M : ℤ)) by ring, zpow_mul, zpow_ofNat, hsq]

/-- Theta error, unshifted: for `M ≥ 1` and `T ≥ 0`, the order-`M` Stirling estimate
`θ̃_M(T) = Im S_M(¼ + iT/2) − (T/2) log π` satisfies
`|θ(T) − θ̃_M(T)| ≤ (2M+1)!/(2M(2π)^{2M}) · (¼)^{-2M}`. -/
theorem abs_riemannSiegelTheta_sub_stirling_le {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    |riemannSiegelTheta T
        - ((logGammaStirling M (1 / 4 + Complex.I * (T / 2))).im - T / 2 * Real.log Real.pi)|
      ≤ riemannSiegelThetaStirlingErrorBound M 0 := by
  simpa [riemannSiegelThetaApproximant] using
    abs_riemannSiegelTheta_sub_stirling_shift_le (N := 0) hM hT

/-- Theta error, unshifted, in `‖w_T‖` form: for `M ≥ 1` and `T ≥ 0`, the order-`M` Stirling
estimate `θ̃_M(T) = Im S_M(¼ + iT/2) − (T/2) log π` satisfies
`|θ(T) − θ̃_M(T)| ≤ (2M+1)! 2^{2M+1}/(2M(2π)^{2M}) · ‖¼ + iT/2‖^{-2M}`, a bound that decays in
`T`. -/
theorem abs_riemannSiegelTheta_sub_stirling_le' {M : ℕ} (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    |riemannSiegelTheta T
        - ((logGammaStirling M (1 / 4 + Complex.I * (T / 2))).im - T / 2 * Real.log Real.pi)|
      ≤ logGammaRemainderNormBound M (1 / 4 + Complex.I * (T / 2)) := by
  have hre : (0 : ℝ) < (1 / 4 + Complex.I * ((T : ℂ) / 2)).re := by simp
  have hdiff : riemannSiegelTheta T
      - ((logGammaStirling M (1 / 4 + Complex.I * (T / 2))).im - T / 2 * Real.log Real.pi)
      = (logGammaRemainderIoi M (1 / 4 + Complex.I * (T / 2))).im := by
    rw [riemannSiegelTheta_eq_im_logGamma hT, logGamma_eq_stirling_add_remainder hM hre]
    simp only [Complex.add_im]
    ring
  rw [hdiff]
  exact (Complex.abs_im_le_norm _).trans (norm_logGammaRemainderIoi_le' hM hre)

/-- Theta error at order `2`, in closed form: `|θ(t) − θ̃_{2,0}(t)| ≤ 12 t^{-4}`. -/
theorem abs_riemannSiegelTheta_sub_approximant_two_le {t : ℝ} (ht : 0 < t) :
    |riemannSiegelTheta t - riemannSiegelThetaApproximant 2 0 t| ≤ 12 / t ^ 4 := by
  have him : (1 / 4 + Complex.I * ((t : ℂ) / 2)).im = t / 2 := by simp
  have hw : t / 2 ≤ ‖(1 / 4 + Complex.I * ((t : ℂ) / 2))‖ := by
    have h := Complex.abs_im_le_norm (1 / 4 + Complex.I * ((t : ℂ) / 2))
    rwa [him, abs_of_nonneg (by linarith)] at h
  have hpi : (1296 : ℝ) ≤ (2 * Real.pi) ^ 4 := by
    have h6 : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (1296 : ℝ) = 6 ^ 4 := by norm_num
      _ ≤ (2 * Real.pi) ^ 4 := pow_le_pow_left₀ (by norm_num) h6 4
  have hz : ‖(1 / 4 + Complex.I * ((t : ℂ) / 2))‖ ^ (-(2 * ((2 : ℕ) : ℤ))) ≤ 16 / t ^ 4 := by
    rw [show (-(2 * ((2 : ℕ) : ℤ))) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    calc (‖(1 / 4 + Complex.I * ((t : ℂ) / 2))‖ ^ 4)⁻¹ ≤ ((t / 2) ^ 4)⁻¹ :=
          inv_anti₀ (pow_pos (by linarith) 4) (pow_le_pow_left₀ (by linarith) hw 4)
      _ = 16 / t ^ 4 := by field_simp; ring
  have hexpand : logGammaRemainderNormBound 2 (1 / 4 + Complex.I * ((t : ℂ) / 2))
      = 960 / (2 * Real.pi) ^ 4
        * ‖(1 / 4 + Complex.I * ((t : ℂ) / 2))‖ ^ (-(2 * ((2 : ℕ) : ℤ))) := by
    rw [logGammaRemainderNormBound]
    congr 1
    norm_num [Nat.factorial]
    ring
  have happrox : riemannSiegelThetaApproximant 2 0 t
      = (logGammaStirling 2 (1 / 4 + Complex.I * ((t : ℂ) / 2))).im
        - t / 2 * Real.log Real.pi := by
    simp [riemannSiegelThetaApproximant]
  rw [happrox]
  refine (abs_riemannSiegelTheta_sub_stirling_le' (M := 2) (by norm_num) ht.le).trans ?_
  rw [hexpand]
  calc 960 / (2 * Real.pi) ^ 4 * ‖(1 / 4 + Complex.I * ((t : ℂ) / 2))‖ ^ (-(2 * ((2 : ℕ) : ℤ)))
      ≤ 960 / (2 * Real.pi) ^ 4 * (16 / t ^ 4) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ 960 / 1296 * (16 / t ^ 4) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi) (by positivity)
    -- the sharp constant here is `320/27 = 11.85…`; `12` is a deliberate rounding
    _ ≤ 12 / t ^ 4 := by
        rw [show (960 : ℝ) / 1296 * (16 / t ^ 4) = 320 / 27 / t ^ 4 from by ring]
        gcongr
        norm_num

/-- The theta Stirling shift: the number of `log Γ` recurrence steps applied before the order-`M`
expansion, moving the Stirling argument's real part from `¼` to `¼ + 2M`. The Stirling remainder
then scales like `(¼ + 2M)^{-2M}`, independent of the height and of the zeta cutoff `N`. -/
def thetaShift (M : ℕ) : ℕ := 2 * M

/-- The Riemann–Siegel/Euler–Maclaurin approximant for Hardy's `Z`,
`Z̃_{M,N}(t) = Re(e^{i θ̃_{M,thetaShift M}(t)} · ζ̃_{M,N}(t))`, built from the theta approximant
`riemannSiegelThetaApproximant M (thetaShift M) t` and the zeta approximant
`zetaApproximant (½ + it) M N`. The theta shift is independent of the zeta cutoff `N`, since the
theta error depends only on `M` and the shift. -/
noncomputable abbrev hardyZApproximantEM (M N : ℕ) (t : ℝ) : ℝ :=
  (Complex.exp (Complex.I * ((riemannSiegelThetaApproximant M (thetaShift M) t : ℝ) : ℂ))
      * zetaApproximant (1 / 2 + Complex.I * t) M N).re

/-- The error term of the approximant for Hardy's `Z`, `Z(t) − Z̃_{M,N}(t)`. It is bounded by
`abs_hardyZRemainderEM_le`. -/
noncomputable abbrev hardyZRemainderEM (M N : ℕ) (t : ℝ) : ℝ :=
  Zeta.hardyZ t - hardyZApproximantEM M N t

/-- Hardy's `Z` splits as its approximant plus its remainder. -/
theorem hardyZ_eq_approximantEM_add_remainderEM (M N : ℕ) (t : ℝ) :
    Zeta.hardyZ t = hardyZApproximantEM M N t + hardyZRemainderEM M N t := by
  rw [hardyZRemainderEM]; ring

/-- The parameterised Hardy `Z` error bound
`θ̃err_{M,N} · ‖ζ̃_{M,N}(t)‖ + ‖R^ζ_{M,N}(t)‖`, a function of `M`, `N`, `t` alone. -/
noncomputable abbrev hardyZErrorBoundEM (M N : ℕ) (t : ℝ) : ℝ :=
  riemannSiegelThetaStirlingErrorBound M (thetaShift M)
      * ‖zetaApproximant (1 / 2 + Complex.I * t) M N‖
    + ‖zetaRemainder (1 / 2 + Complex.I * t) M N‖

/-- The fully parameterised Hardy `Z` error bound: for `M ≥ 1`, `N ≥ 1` and `t ≥ 0`,
`|Z(t) − Z̃_{M,N}(t)| ≤ hardyZErrorBoundEM M N t`. Bounding its trailing `‖R^ζ‖` by
`norm_zetaRemainder_le` makes the whole error explicit. -/
theorem abs_hardyZRemainderEM_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    |hardyZRemainderEM M N t| ≤ hardyZErrorBoundEM M N t := by
  have hs1 : (1 / 2 + Complex.I * (t : ℂ)) ≠ 1 := fun h ↦ by
    simpa using congrArg Complex.re h
  have hsre : -(2 * M + 1 : ℝ) < (1 / 2 + Complex.I * (t : ℂ)).re := by
    rw [show (1 / 2 + Complex.I * (t : ℂ)).re = 1 / 2 by simp]
    have : (0 : ℝ) ≤ 2 * M + 1 := by positivity
    linarith
  have hzeta := riemannZeta_eq_approximant_add_remainder
    (1 / 2 + Complex.I * t) M N hN hsre hs1
  have hζdiff : riemannZeta (1 / 2 + Complex.I * t)
        - zetaApproximant (1 / 2 + Complex.I * t) M N
      = zetaRemainder (1 / 2 + Complex.I * t) M N := by
    rw [hzeta]; ring
  refine (abs_hardyZ_sub_re_le' t
      (riemannSiegelThetaApproximant M (thetaShift M) t)
      (zetaApproximant (1 / 2 + Complex.I * t) M N)).trans ?_
  rw [hardyZErrorBoundEM, hζdiff]
  gcongr
  exact abs_riemannSiegelTheta_sub_stirling_shift_le hM ht

end MercuriSource29

/- Source module Zeta.RiemannSiegel.Defs. -/
section MercuriSource30

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel approximant: definitions

The objects a Riemann–Siegel *certificate* is stated in terms of, kept apart from the proofs
(`Zeta.RiemannSiegel.ZeroOrder`, `Correction`, `Linear`, `FirstOrder`) so that a certificate file
stays clear of `PrimeNumberTheoremAnd`'s rectangle-residue apparatus. The bound
`abs_hardyZRemainderRS_le` is attached where the certificates are consumed.

## Main definitions

- `Zeta.RiemannSiegel.mainSumOfPhase`: `2 ∑_{n ≤ ν} n^{-1/2} cos(θ − t log n)`.
- `Zeta.RiemannSiegel.correction`, `Zeta.RiemannSiegel.correctionLinear`: `Ψ(p)` and `C₁(p)`.
- `hardyZApproximantRS`, `hardyZErrorBoundRS` (and the linear-free `…RS₀` variants): the
  approximant a certificate evaluates and the closed-form bound its margins are checked against.
-/

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

/-- The Riemann–Siegel main sum at a prescribed phase `θ`,
`S(θ, t, ν) = 2 ∑_{n = 1}^{ν} n^{-1/2} cos (θ − t log n)`. -/
noncomputable def mainSumOfPhase (θ t : ℝ) (ν : ℕ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 ν, Real.cos (θ - t * Real.log n) / Real.sqrt n

/-- The Riemann–Siegel correction function `Ψ(p) = 2 Re(e^{−iπ/8} M(p))`
(`riemann_siegel_first.tex`, `def:rsf_correction`). -/
noncomputable def correction (p : ℝ) : ℝ :=
  2 * (exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2)).re

/-- The first classical Riemann–Siegel coefficient `C₁(p) = −Ψ'''(p)/(96π²)`
(`riemann_siegel_first.tex`, `def:rsf_c1`), in its moment form. -/
noncomputable def correctionLinear (p : ℝ) : ℝ :=
  2 * (exp (-((π / 8 : ℝ) * I)) *
    (-(1 / 2) * modelMoment 1 (p : ℂ) (1 / 2) - 2 * π * I / 3 * modelMoment 3 (p : ℂ) (1 / 2))).re

end Zeta.RiemannSiegel

open Zeta.RiemannSiegel

/-- The first-order Riemann–Siegel approximant for Hardy's `Z`: the main sum at the order-`2`
Stirling phase and cutoff `ν = ⌊√T⌋`, corrected by `(-1)^ν T^{-1/4}(Ψ(p) + C₁(p)/√T)` at the
fractional part `p = √T - ν`. Unlike `hardyZApproximantEM`, it takes no parameters. -/
noncomputable abbrev hardyZApproximantRS (t : ℝ) : ℝ :=
  mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ⌊Real.sqrt (t / (2 * π))⌋₊
    - (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
        * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
          + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              / Real.sqrt (t / (2 * π)))

/-- The error term of the first-order Riemann–Siegel approximant, `Z(t) − Z̃^{RS}(t)`. It is
bounded by `abs_hardyZRemainderRS_le`. -/
noncomputable abbrev hardyZRemainderRS (t : ℝ) : ℝ := Zeta.hardyZ t - hardyZApproximantRS t

/-- **The first-order Riemann–Siegel error bound**, `25/4 · T^{-5/4} + T^{-15/4}/32` with
`T = t/2π`. -/
noncomputable abbrev hardyZErrorBoundRS (t : ℝ) : ℝ :=
  25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) + 1 / 32 * (t / (2 * π)) ^ (-(15 / 4) : ℝ)

/-- The linear-free first-order Riemann–Siegel approximant: `hardyZApproximantRS` with
correction term `Ψ(p)` alone. Its error bound is `hardyZErrorBoundRS₀`. -/
noncomputable abbrev hardyZApproximantRS₀ (t : ℝ) : ℝ :=
  mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ⌊Real.sqrt (t / (2 * π))⌋₊
    - (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
        * correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)

/-- The error term of the linear-free approximant, `Z(t) − Z̃₀^{RS}(t)`. -/
noncomputable abbrev hardyZRemainderRS₀ (t : ℝ) : ℝ := Zeta.hardyZ t - hardyZApproximantRS₀ t

/-- The error bound for the linear-free approximant: `hardyZErrorBoundRS` plus the discarded
linear term's uniform size `(13/10)·T^{-3/4}`. -/
noncomputable abbrev hardyZErrorBoundRS₀ (t : ℝ) : ℝ :=
  hardyZErrorBoundRS t + 13 / 10 * (t / (2 * π)) ^ (-(3 / 4) : ℝ)

end MercuriSource30

/- Source module Zeta23.FromPNTPlus.Rectangle. -/
section MercuriSource31

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Rectangle.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
@[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

lemma symm_re : Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]

end Rectangle

/-- A `RectangleBorder` has corners `z` and `w`. -/
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

def Square (p : ℂ) (c : ℝ) : Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)

lemma Square_apply (p : ℂ) (cpos : c > 0) :
    Square p c = Icc (-c + p.re) (c + p.re) ×ℂ Icc (-c + p.im) (c + p.im) := by
  rw [Square, Rectangle, uIcc_of_le (by simp; linarith), uIcc_of_le (by simp; linarith)]
  simp

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

/-- The axis-parallel complex rectangle with opposite corners `z` and `w` is complex product of
  two intervals, which is also the convex hull of the four corners. Golfed from mathlib4\#9598. -/
lemma segment_reProdIm_segment_eq_convexHull (z w : ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto

/-- If the four corners of a rectangle are contained in a convex set `U`, then the whole
  rectangle is. Golfed from mathlib4\#9598. -/
lemma rectangle_in_convex {U : Set ℂ} (U_convex : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hzw : (z.re + w.im * I) ∈ U) (hwz : (w.re + z.im * I) ∈ U) :
    Rectangle z w ⊆ U := by
  rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

lemma square_neg (p : ℂ) (c : ℝ) : Square p (-c) = Square p c := by
  simpa [Square] using! Rectangle.symm

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma left_mem_rect (z w : ℂ) : z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩

lemma right_mem_rect (z w : ℂ) : w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩

lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

set_option linter.style.multiGoal false in
lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (x₀_le_x₁ : x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith

lemma RectSubRect' {z₀ z₁ z₂ z₃ : ℂ} (x₀_le_x₁ : z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

/-- Note: try using `by simp` for `h`. -/
lemma rectangle_disjoint_singleton {z w p : ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by
    obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ := hz
    exact RectSubRect' hx0 hx1 hx2 hy0 hy1 hy2, rectangle_disjoint_singleton hp⟩

lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by
    obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ := hz
    exact RectSubRect' hx0 hx1 hx2 hy0 hy1 hy2),
    rectangleBorder_disjoint_singleton hp⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangle_left_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_left_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

theorem Complex.nhds_hasBasis_square (p : ℂ) : (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _

lemma square_mem_nhds (p : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos

lemma square_subset_square {p : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith

lemma SmallSquareInRectangle {z w p : ℂ} (pInRectInterior : Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε

end MercuriSource31

/- Source module Zeta23.FromPNTPlus.ResidueCalcOnRectangles. -/
section MercuriSource32

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _

lemma VIntegral_symm :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, integral_symm y₁ y₂, smul_neg, neg_neg]

/-- A `RectangleIntegral` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`. -/
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

/-- A `RectangleIntegral'` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`, divided by `2 * π * I`. -/
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

/- An UpperUIntegral is the integral of a function over a |\_| shape. -/
noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))

/- A LowerUIntegral is the integral of a function over a |-| shape. -/
noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))

noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]

lemma DiffVertRect_eq_UpperLowerUs {σ σ' T : ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel

/-- A function is `HolomorphicOn` a set if it is complex
  differentiable on that set. -/
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

theorem rectangleIntegral_symm (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]

theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

/-- Given `x₀ a x₁ : ℝ`, and `y₀ y₁ : ℝ` and a function
`f : ℂ → ℂ` so that both `(t : ℝ) ↦ f(t + y₀ * I)` and
`(t : ℝ) ↦ f(t + y₁ * I)` are integrable over both
`t ∈ Icc x₀ a` and `t ∈ Icc a x₁`, we have that
`RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I)` is the sum of
`RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I)` and
`RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I)`. -/
lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁ : ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₀ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₀ * I) := by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₁ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₁ * I) := by
    simpa [add_comm] using h₂
  rw [← h₁', ← h₂']
  have hcomm₁ :
      ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₀ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₁ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁, hcomm₂]
  abel

lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁ : ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)

lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁ : ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module

lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

set_option linter.style.multiGoal false in
lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p : ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈

/-- Given `f` holomorphic on a rectangle `z` and `w` except at
a point `p`, the integral of `f` over the rectangle with
corners `z` and `w` is the same as the integral of `f` over a
small square centered at `p`. -/
lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p : ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo

lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w = RectangleIntegral' f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral', h]

theorem ResidueTheoremAtOrigin_aux1c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux1c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (-1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = arctan (x₂ / y) - arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

set_option backward.isDefEq.respectTransparency false in
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (arctan (x₂ / y) - arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (arctan (y₂ / -x) - arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)

theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

/-! ## Residue calculus: residues, simple poles, and the rectangle residue theorem

The simple-pole `residue`, `sumResiduesIn`, the `HasSimplePolesOn` scaffold, and the rectangle
residue theorem `RectangleIntegral'_eq_sumResiduesIn`. Extracted from `CH2.lean` as general,
reusable contour-integration lemmas (see issue #1537). -/

/-- Every pole of `f` in `s` is at most simple: the meromorphic order is `≥ -1` everywhere on `s`
(no poles of order `≤ -2`).

**Temporary scaffold.** The placeholder `residue` below (and Mathlib's current residue-theorem API)
is only correct for simple poles, so this hypothesis is added to Lemma 5.1 / Proposition 5.2 and
their sub-lemmas to make them provable with the present API. It holds in the intended applications
(e.g. `ζ'/ζ`, whose poles are all simple) and is to be removed once Mathlib gains general
higher-order residue support. -/
def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z

lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)

/-- **Placeholder definition — valid only for simple poles.** The residue of `f` at `z₀`, defined
as the simple-pole limit `lim_{z → z₀} (z - z₀) · f z` (matching the convention of
`Phi_circ.residue` / `Phi_star.residue`). At a point of analyticity this is `0` and at a simple
pole it is the usual residue, but at a higher-order or essential singularity the limit diverges
and this returns a junk value.

A general complex residue (and the residue theorem) is planned for Mathlib but not yet available,
so results stated in terms of this `residue` are likely **not provable in full generality** with
the current API. This is a deliberate stopgap, to be replaced with the robust notion once the
Mathlib residue-theorem API lands. -/
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)

/-- The sum of residues of `f` over a region `S`, as a `tsum` over `S`. Points of analyticity
contribute `0`, so this is effectively the sum over the poles of `f` in `S`; when finitely many
poles lie in `S` the `tsum` equals the finite sum of their residues, regardless of `|S|`. (With
infinitely many poles, summability must be assumed for the value to be meaningful.) -/
noncomputable def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ :=
  ∑' z : S, residue f z

lemma residue_eq_of_tendsto {f : ℂ → ℂ} {p c : ℂ}
    (h : Filter.Tendsto (fun z ↦ (z - p) * f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p = c := by
  unfold residue
  exact h.limUnder_eq

lemma residue_analyticAt_eq_zero {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    residue f p = 0 := by
  apply residue_eq_of_tendsto
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - p) (nhdsWithin p {p}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf' : Filter.Tendsto f (nhdsWithin p {p}ᶜ) (nhds (f p)) :=
    hf.continuousAt.continuousWithinAt.tendsto
  simpa using hsub.mul hf'

lemma simplePole_sub_residue_isBigO_one {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hord : meromorphicOrderAt f p = (-1 : ℤ)) :
    (f - (fun z ↦ residue f p / (z - p))) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres : residue f p = g p :=
    residue_eq_of_tendsto (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p) * f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
        simp [hz, sub_ne_zero.mpr hz_ne]).symm)
  have hdslope : (fun z ↦ (z - p)⁻¹ * (g z - g p)) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g p) p :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig : dslope g p =O[nhds p] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne : dslope g p =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) :=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
  simp [hz, hres, div_eq_mul_inv, sub_eq_add_neg]; ring

-- If two functions `f g : ℂ → ℂ` agree on a `codiscreteWithin R` full set, and `φ : ℝ → ℂ` is
-- an analytic non-constant path mapping `[a,b]` into `R`, then `∫ f(φ x) dx = ∫ g(φ x) dx`.
-- (a.e. agreement along the preimage suffices for interval integrals)
private lemma intervalIntegral_congr_ae_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    {a b : ℝ} {p : ℝ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst p (nhds x))
    (hp_maps : Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b, f (p x) = ∫ x in a..b, g (p x) := by
  refine intervalIntegral.integral_congr_ae_restrict (μ := volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (p x) = g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hp_maps hx) heq))

-- Under `HasSimplePolesOn f U`, every point with strictly negative meromorphic order has order
-- exactly -1: the simple-pole hypothesis gives `(-1 : ℤ) ≤ order`, negativity gives `order < 0`,
-- so the only integer fitting both is -1.
private lemma meromorphicOrderAt_eq_neg_one_of_simplePole
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg : n < 0 := by exact_mod_cast hpneg
  have hn1 : n = -1 := by omega
  simp [hn1]

-- At a simple pole `p` of `f` inside `U`, the residue of the meromorphic normal form
-- `toMeromorphicNFOn f U` equals the residue of `f`. The two functions agree on a punctured
-- neighborhood of `p` (by definition of the normal form), so their `(z - p) * ·` limits coincide.
private lemma residue_toMeromorphicNFOn_eq_residue
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_mero : MeromorphicOn f U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p = residue f p := by
  have hmero : MeromorphicAt f p := hf_mero p hpU
  have h_exists : ∃ c, Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds c) := by
    have hmul_mero : MeromorphicAt (fun z : ℂ ↦ (z - p) * f z) p :=
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z - p) * f z) p := by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p) * f) p
      rw [meromorphicOrderAt_mul (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        meromorphicOrderAt_eq_neg_one_of_simplePole hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto : Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)) := by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p) * toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p) * f z) := by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact residue_eq_of_tendsto
    (h_tendsto.congr' h_eq.symm)

-- Non-constancy of horizontal paths `x ↦ x + h * I`.
private lemma horizontalPath_not_eventuallyConst (h : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)

-- Non-constancy of vertical paths `y ↦ r + y * I`.
lemma verticalPath_not_eventuallyConst (r : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)

-- Helper for horizontal integral congruence on codiscrete set
private lemma HIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {a b c : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps

-- Helper for vertical integral congruence on codiscrete set
private lemma VIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {c a b : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps

-- At the boundary, `f` and its normal-form representative differ only at a discrete set
-- of poles, so their boundary integrals coincide.
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]

private lemma principalPart_meromorphicOn {R : Set ℂ} {polesFin : Finset ℂ} {c : ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin, c p / (s - p)) R := by
  intro x _
  refine MeromorphicAt.fun_sum (G := fun p s ↦ c p / (s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))

private lemma sub_principalPart_analyticAt_of_not_mem_poles
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {x : ℂ}
    (h_nf : MeromorphicNFAt f x)
    (hxnp : x ∉ polesFin)
    (hxneg : 0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
  have h_f_analytic : AnalyticAt ℂ f x :=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic : AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp : x ≠ p := by
      intro heq
      subst heq
      exact hxnp hp
    have : AnalyticAt ℂ (fun z : ℂ ↦ residue f p / (z - p)) x := by
      fun_prop (disch := exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic

private lemma meromorphicOrderAt_sub_principalPart_nonneg
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {p : ℂ}
    (hpFin : p ∈ polesFin)
    (h_mero : MeromorphicAt f p)
    (h_ord : meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) p := by
  have hcore : (f - fun z ↦ residue f p / (z - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    exact simplePole_sub_residue_isBigO_one h_mero h_ord
  let rest : ℂ → ℂ := fun z ↦ ∑ q ∈ polesFin.erase p, residue f q / (z - q)
  have hrest_cont : ContinuousAt rest p := by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont : ContinuousAt (fun z : ℂ ↦ residue f q / (z - q)) p := by
      fun_prop (disch := exact hpq)
    exact h_cont
  have hrest : rest =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have hbig : rest =O[nhds p] (1 : ℂ → ℂ) :=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have htmp : (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) :=
      hcore.sub hrest
    have hdecomp : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =
        (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) := by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s := polesFin) (f := fun q ↦ residue f q / (z - q)) hpFin]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    simpa [hdecomp, rest] using htmp
  by_contra hneg
  have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le

private lemma holoPart_holomorphicOn {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w))
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    HolomorphicOn (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) (Rectangle z w) := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart := toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero : MeromorphicOn fNF R := by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
  have h_principalPart_mero : MeromorphicOn principalPart R := principalPart_meromorphicOn
  have h_raw_mero : MeromorphicOn (fNF - principalPart) R := h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg : 0 ≤ meromorphicOrderAt (fNF - principalPart) x := by
    by_cases hxp : x ∈ poles
    · have hpFin : x ∈ polesFin := by simpa [polesFin, poles] using hxp
      have hord : meromorphicOrderAt f x = (-1 : ℤ) :=
        meromorphicOrderAt_eq_neg_one_of_simplePole hxp.1 f_simple_poles hxp.2
      have hordNF : meromorphicOrderAt fNF x = (-1 : ℤ) := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hxp.1)]
        exact hord
      exact meromorphicOrderAt_sub_principalPart_nonneg hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp : x ∉ polesFin := by
        intro h
        exact hxp (by simpa [polesFin, poles] using h)
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF x := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx, hxneg⟩
      have h_fNF_nf : MeromorphicNFAt fNF x := by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hx)
      exact (sub_principalPart_analyticAt_of_not_mem_poles h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf : MeromorphicNFAt holoPart x := by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f := fNF - principalPart) (U := R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x := by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f := fNF - principalPart) (U := R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt

-- Since no poles lie on the boundary of the rectangle, the principal part is continuous
-- on the boundary and therefore integrable.
private lemma principalPart_borderIntegrable {f : ℂ → ℂ} {z w : ℂ}
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin, poles] using hp : p ∈ poles).2) (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ residue fNF p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

private lemma rectangle_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩

private lemma sum_div_rectangleBorderIntegrable {z w : ℂ} {S : Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

-- The integral of a sum of simple pole terms `c p / (s - p)` along the boundary of the rectangle
-- equals the sum of the coefficients `c p` for all points `p` in the interior.
private lemma rectangleIntegral'_sum_div_sub {z w : ℂ} (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S → RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectangleBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rectangle_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w =
          ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border :
          RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w :=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
            (fun s ↦ c a / (s - a)) +
              (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      have h_add_primed :
          RectangleIntegral' ((fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p))) z w =
            RectangleIntegral' (fun s ↦ c a / (s - a)) z w +
              RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
        unfold RectangleIntegral'
        rw [RectangleBorderIntegrable.add hterm_border (h_partial_border S' hSsub), smul_add]
      rw [hfun, h_add_primed, h_term_integral haFin, ih hSsub, Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)

-- Splits the integral of `fNF` into the integral of its holomorphic part and its principal part.
private lemma toMeromorphicNFOn_add_integral {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w =
      RectangleIntegral' (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) z w +
      RectangleIntegral' (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border : RectangleBorderIntegrable holoPart z w :=
    (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart + principalPart) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ R := rectangleBorder_subset_rectangle z w hs
    have hsnp : s ∉ poles := fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic : AnalyticAt ℂ (fNF - principalPart) s := by
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF s := by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR, hsneg⟩
      exact sub_principalPart_analyticAt_of_not_mem_poles
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hsR)
        (fun h => hsnp (by simpa [polesFin, poles] using h))
        h_fNF_nonneg
    have hs_eq : holoPart s = (fNF - principalPart) s := by
      rw [show holoPart = toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero : MeromorphicOn fNF R := by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
      have hf_sub_mero : MeromorphicOn (fNF - principalPart) R :=
        h_fNF_mero.sub principalPart_meromorphicOn
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f := fNF - principalPart) (U := R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s = (fNF - principalPart) s + principalPart s := by simp
      _ = holoPart s + principalPart s := by rw [← hs_eq]
  rw [RectangleIntegral'_congr h_fNF_eq, RectangleIntegral',
    RectangleBorderIntegrable.add h_holoPart_border
      (principalPart_borderIntegrable f_no_poles_boundary f_poles_finite), smul_add]

/-- The Residue Theorem on a rectangle for functions with simple poles. -/
lemma RectangleIntegral'_eq_sumResiduesIn {f : ℂ → ℂ} {z w : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' f z w = sumResiduesIn f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}) := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr : sumResiduesIn f poles = sumResiduesIn fNF poles := by
    rw [sumResiduesIn, sumResiduesIn]
    apply tsum_congr
    intro p
    exact (residue_toMeromorphicNFOn_eq_residue p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral : RectangleIntegral' principalPart z w = sumResiduesIn fNF poles := by
    have h_sum : RectangleIntegral' principalPart z w = ∑ p ∈ polesFin, residue fNF p := by
      apply rectangleIntegral'_sum_div_sub zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin, poles, R] at hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles : poles = ↑polesFin := by
      dsimp [poles, polesFin, R]
      exact f_poles_finite.coe_toFinset.symm
    rw [sumResiduesIn, h_eq_poles,
      tsum_fintype (f := fun p : (polesFin : Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    RectangleIntegral' f z w = RectangleIntegral' fNF z w := rectangleIntegral'_toMeromorphicNFOn_eq f_mero
    _ = RectangleIntegral' holoPart z w + RectangleIntegral' principalPart z w :=
      toMeromorphicNFOn_add_integral f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _ = 0 + sumResiduesIn fNF poles := by
      rw [h_principalPart_integral]
      rw [RectangleIntegral',
        (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _ = sumResiduesIn fNF poles := by simp
    _ = sumResiduesIn f poles := h_residue_congr.symm

lemma residue_eq_zero_of_not_pole_of_meromorphicAt {F : ℂ → ℂ} {s : ℂ}
    (hs_mero : MeromorphicAt F s) (hs_not_pole : 0 ≤ meromorphicOrderAt F s) :
    residue F s = 0 := by
  apply residue_eq_of_tendsto
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs_mero hs_not_pole
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - s) (nhdsWithin s {s}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc

lemma sumResiduesIn_inter_eq_of_set_eq {F : ℂ → ℂ} {Rn S2 P : Set ℂ}
    (h_set_eq : Rn ∩ P = S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2, s ∉ P → residue F s = 0) :
    sumResiduesIn F (Rn ∩ P) = sumResiduesIn F S2 := by
  rw [sumResiduesIn, sumResiduesIn, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2 : s ∈ S2
  · by_cases hs_pole : s ∈ P
    · have hs_rect_pole : s ∈ Rn ∩ P := h_set_eq.symm ▸ ⟨hs_S2, hs_pole⟩
      simp [hs_S2, hs_rect_pole]
    · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_pole hs.2
      have hres0 : residue F s = 0 := h_residue_zero s hs_S2 hs_pole
      simp [hs_S2, hs_not_rect_pole, hres0]
  · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2, hs_not_rect_pole]

end MercuriSource32

/- Source module Zeta23.FromPNTPlus.ResidueLimit. -/
section MercuriSource33

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaBounds.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes), redirected intra-project
imports to Zeta23.FromPNTPlus.*, and added a (name := ...) tag to the local notation.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/



open Complex Topology Filter Interval Set Asymptotics

theorem ResidueOfTendsTo {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by
  -- Step 1.  `(s-p) f s` is bounded on some punctured nbhd `V`.
  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs
  -- From now on work inside `W = V₀ ∩ U`,   still a nbhd of `p`.
  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  -- Step 2.  Extend the product across `p`; obtain holomorphic `g`.
  obtain ⟨g, hg_holo, hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖
  -- Step 4.  Relate `f` to `q` and pass the bound.
  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩

end MercuriSource33

/- Source module Zeta.RiemannSiegel.Shift. -/
section MercuriSource34

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel contour shift

Moving the slanted contour `Zeta.RiemannSiegel.line` from one half-integer crossing point to a
larger one sweeps across the integers in between, and each of them contributes its residue: the
difference of the two contour integrals is the partial sum `∑ n^{-s}` (`riemann_siegel.tex`,
`sec:rs_shift`).

The argument is carried out in the rotated coordinate `z = e^{iπ/4} x`, in which the slanted lines
become the *vertical* lines `Re z = a/√2` and the contour becomes an axis-parallel rectangle, to
which `PrimeNumberTheoremAnd`'s rectangle residue calculus applies. It suffices to cross one
integer at a time, and three inputs then feed the single-pole rectangle theorem
`ResidueTheoremOnRectangleWithSimplePole'`:

* the integrand is holomorphic on the closed rectangle minus the pole: the branch
  `Zeta.RiemannSiegel.slantCpow` because the rectangle lies in the rotated right half-plane, and
  the kernel `Zeta.RiemannSiegel.kernel` because the only integer in a slanted strip of width one
  is the one being crossed;
* the pole is simple, with residue `n^{-s}/(2πi)`;
* the horizontal sides vanish as the truncation height `H` grows: there the Gaussian factor
  `e^{iπx²}` contributes `e^{-π(H² − ξ²)}`, while the power and the reciprocal of the kernel's
  denominator grow at most exponentially in `H`.

The vertical sides are affine reparametrisations of truncations of the contour integral, so they
converge to `I(s, a)` and `I(s, b)` by `Zeta.RiemannSiegel.integrable_contourIntegrand` and
dominated convergence.

The rectangle apparatus is developed for an arbitrary integrand
(`Zeta.RiemannSiegel.slantIntegral_sub_slantIntegral_of_pole`, and the three lemmas feeding it),
because the first-order chapter deforms the contour of the *model* integrand
`Zeta.RiemannSiegel.modelFun` across the same kind of strip; the Riemann–Siegel results below are
its corollaries. Two of those lemmas, `Zeta.RiemannSiegel.tendsto_HIntegral_of_norm_le` and
`Zeta.RiemannSiegel.tendsto_RectangleIntegral_of_tendsto`, are general facts about
`PrimeNumberTheoremAnd`'s `HIntegral` and `RectangleIntegral`.

## Main results

* `Zeta.RiemannSiegel.rotatedFun`: the rotation `f ↦ e^{-iπ/4} f(e^{-iπ/4} ·)`, together with its
  evaluation, modulus, holomorphy and residues;
* `Zeta.RiemannSiegel.rotatedIntegrand`: the integrand in the rotated coordinate;
* `Zeta.RiemannSiegel.tendsto_sub_mul_rotatedIntegrand`: its simple poles and their residues;
* `Zeta.RiemannSiegel.norm_integrand_le`: a Gaussian bound for the integrand off the real axis;
* `Zeta.RiemannSiegel.tendsto_HIntegral_rotatedIntegrand`,
  `Zeta.RiemannSiegel.tendsto_VIntegral_rotatedIntegrand`: the four sides of the rectangle in the
  limit `H → ∞`;
* `Zeta.RiemannSiegel.tendsto_RectangleIntegral_rotatedIntegrand`: the four together, converging to
  the difference of the two contour integrals;
* `Zeta.RiemannSiegel.slantIntegral_sub_slantIntegral_of_pole`: the one-step shift for an arbitrary
  integrand;
* `Zeta.RiemannSiegel.contourIntegral_sub_contourIntegral_eq_sum_cpow_neg`: the contour-shift
  identity `I(s, k + ½) − I(s, j + ½) = ∑_{j < n ≤ k} n^{-s}`;
* `Zeta.RiemannSiegel.sum_cpow_neg_eq_contourIntegral_sub_contourIntegral`: its corollary
  `∑_{n = 1}^{k} n^{-s} = I(s, k + ½) − I(s, ½)`.
-/

open Asymptotics Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

/-- The rotation by `-π/4` has modulus one. -/
theorem norm_exp_neg_pi_div_four_mul_I : ‖exp (-((π / 4 : ℝ) * I))‖ = 1 := by
  rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### The rotation `z ↦ e^{-iπ/4} z` on integrands -/

/-- The rotation of an integrand, `F(z) = e^{-iπ/4} f(e^{-iπ/4} z)`: the change of variable
that straightens the slanted contour `Zeta.RiemannSiegel.line` into a vertical line. -/
noncomputable def rotatedFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I)) * f (exp (-((π / 4 : ℝ) * I)) * z)

/-- A rotated integrand, evaluated at a rotated point. -/
theorem rotatedFun_exp_mul (f : ℂ → ℂ) (x : ℂ) :
    rotatedFun f (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x := by
  rw [rotatedFun, ← mul_assoc, exp_neg_pi_div_four_mul_I_mul_exp, one_mul]

/-- The modulus of a rotated integrand is that of the integrand at the rotated point. -/
theorem norm_rotatedFun (f : ℂ → ℂ) (z : ℂ) :
    ‖rotatedFun f z‖ = ‖f (exp (-((π / 4 : ℝ) * I)) * z)‖ := by
  rw [rotatedFun, norm_mul, norm_exp_neg_pi_div_four_mul_I, one_mul]

/-- A rotated integrand is holomorphic wherever the integrand is. -/
theorem differentiableAt_rotatedFun {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (exp (-((π / 4 : ℝ) * I)) * z)) :
    DifferentiableAt ℂ (rotatedFun f) z :=
  (hf.comp z (by fun_prop)).const_mul _

/-- The inverse rotation carries a punctured neighbourhood of a rotated point to a punctured
neighbourhood of the point. -/
theorem tendsto_nhdsWithin_exp_neg_pi_div_four_mul_I (w : ℂ) :
    Tendsto (fun z : ℂ ↦ exp (-((π / 4 : ℝ) * I)) * z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * w)) (𝓝[≠] w) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := ((by fun_prop : Continuous fun z : ℂ ↦ exp (-((π / 4 : ℝ) * I)) * z)).tendsto
      (exp ((π / 4 : ℝ) * I) * w)
    rw [← mul_assoc, exp_neg_pi_div_four_mul_I_mul_exp, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    exact fun hcon ↦
      hz (by rw [← hcon, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul])

/-- A rotated integrand inherits the simple poles of the integrand, at the rotated points and
with the same residues. -/
theorem tendsto_sub_mul_rotatedFun {f : ℂ → ℂ} {n : ℤ} {R : ℂ}
    (h : Tendsto (fun x ↦ (x - n) * f x) (𝓝[≠] (n : ℂ)) (𝓝 R)) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedFun f z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * (n : ℂ))) (𝓝 R) := by
  refine Tendsto.congr (fun z ↦ ?_)
    (h.comp (tendsto_nhdsWithin_exp_neg_pi_div_four_mul_I (n : ℂ)))
  simp only [Function.comp_apply, rotatedFun]
  linear_combination (f (exp (-((π / 4 : ℝ) * I)) * z) * (n : ℂ)) *
    exp_neg_pi_div_four_mul_I_mul_exp

/-! ### The Riemann–Siegel integrand in rotated coordinates -/

/-- The Riemann–Siegel integrand in rotated coordinates, `F(z) = e^{-iπ/4} f(e^{-iπ/4} z)` for
`f(x) = x^{-s} G(x)`. -/
noncomputable def rotatedIntegrand (s : ℂ) : ℂ → ℂ := rotatedFun (integrand s)

/-- The rotated integrand, evaluated at a rotated point. -/
theorem rotatedIntegrand_exp_mul (s x : ℂ) :
    rotatedIntegrand s (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * integrand s x :=
  rotatedFun_exp_mul _ _

/-- The Riemann–Siegel integrand is holomorphic off the integers, wherever the slanted branch
of the power is. -/
theorem differentiableAt_integrand (s : ℂ) {x : ℂ} (hx : exp ((π / 4 : ℝ) * I) * x ∈ slitPlane)
    (hn : ∀ n : ℤ, x ≠ n) : DifferentiableAt ℂ (integrand s) x :=
  (differentiableAt_slantCpow (-s) hx).mul (differentiableAt_kernel hn)

/-- The rotated integrand is holomorphic off the rotated integers, on the right half-plane. -/
theorem differentiableAt_rotatedIntegrand (s : ℂ) {z : ℂ} (hz : 0 < z.re)
    (hn : ∀ n : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * n) :
    DifferentiableAt ℂ (rotatedIntegrand s) z := by
  have hzz : exp ((π / 4 : ℝ) * I) * (exp (-((π / 4 : ℝ) * I)) * z) = z := by
    rw [← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]
  exact differentiableAt_rotatedFun (differentiableAt_integrand s
    (mem_slitPlane_iff.2 (Or.inl (by rwa [hzz]))) fun n hcon ↦ hn n (by rw [← hzz, hcon]))

/-- Every positive integer is a simple pole of the Riemann–Siegel integrand, with residue
`n^{-s}/(2πi)`. -/
theorem tendsto_sub_mul_integrand (s : ℂ) {n : ℤ} (hn : 0 < n) :
    Tendsto (fun x ↦ (x - n) * integrand s x) (𝓝[≠] (n : ℂ))
      (𝓝 ((n : ℂ) ^ (-s) / (2 * π * I))) := by
  have hcast : ((n : ℤ) : ℂ) = (((n : ℝ)) : ℂ) := (Complex.ofReal_intCast n).symm
  have hrpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hre : exp ((π / 4 : ℝ) * I) * ((n : ℤ) : ℂ) ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [hcast, re_exp_pi_div_four_mul_I_mul_ofReal]
    positivity
  rw [show ((n : ℂ) ^ (-s) : ℂ) = slantCpow ((n : ℤ) : ℂ) (-s) from by
    rw [hcast]; exact (slantCpow_ofReal hrpos (-s)).symm, div_eq_mul_one_div]
  refine Tendsto.congr (fun x ↦ ?_)
    ((((differentiableAt_slantCpow (-s) hre).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds).mul (tendsto_sub_mul_kernel n))
  rw [integrand]; ring

/-- Every rotated positive integer is a simple pole of the rotated integrand, with residue
`n^{-s}/(2πi)`. -/
theorem tendsto_sub_mul_rotatedIntegrand (s : ℂ) {n : ℤ} (hn : 0 < n) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedIntegrand s z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * n)) (𝓝 ((n : ℂ) ^ (-s) / (2 * π * I))) :=
  tendsto_sub_mul_rotatedFun (tendsto_sub_mul_integrand s hn)

/-! ### The Gaussian bound on the horizontal sides -/

/-- A Gaussian bound for the Riemann–Siegel integrand away from the real axis. -/
theorem norm_integrand_le (s : ℂ) {x : ℂ} (hx : 0 < (exp ((π / 4 : ℝ) * I) * x).re)
    (h1 : 1 ≤ ‖x‖) (h2 : Real.sqrt 2 / 2 ≤ |x.im|) :
    ‖integrand s x‖ ≤ Real.exp (‖x‖ * |s.re| + 3 * π * |s.im| / 4 - 2 * π * x.re * x.im) := by
  have hxpos : (0 : ℝ) < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.1 hxpos
  -- the denominator is at least `1` in modulus, since `sinh` grows off the real axis
  have hsin : (1 : ℝ) ≤ ‖sin ((π : ℂ) * x)‖ := Complex.one_le_norm_sin_pi_mul h2
  -- the modulus of the integrand, factor by factor
  have hnorm : ‖integrand s x‖
      = Real.exp (Real.log ‖x‖ * (-s).re + slantArg x * s.im) *
        (Real.exp (-(2 * π * x.re * x.im)) / (2 * ‖sin (π * x)‖)) := by
    rw [integrand, norm_mul, norm_slantCpow hx0, kernel_eq_div_two_mul_I_mul_sin, norm_div,
      Complex.norm_exp_pi_mul_I_mul_sq,
      show ‖(2 : ℂ) * I * sin ((π : ℂ) * x)‖ = 2 * ‖sin ((π : ℂ) * x)‖ by simp,
      Real.rpow_def_of_pos hxpos, Complex.neg_im, mul_neg,
      Real.exp_neg (slantArg x * s.im), div_inv_eq_mul,
      ← Real.exp_add (Real.log ‖x‖ * (-s).re) (slantArg x * s.im)]
  -- the logarithmic factor
  have hlog : Real.log ‖x‖ * (-s).re ≤ ‖x‖ * |s.re| := by
    have hre : (-s).re ≤ |s.re| := by simpa using neg_le_abs s.re
    nlinarith [Real.log_nonneg h1, Real.log_le_self hxpos.le, abs_nonneg s.re]
  -- the argument factor
  have harg : slantArg x * s.im ≤ 3 * π * |s.im| / 4 := by
    have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
    have hb : |slantArg x| ≤ 3 * π / 4 := by
      rw [slantArg, abs_le]; constructor <;> linarith
    nlinarith [le_abs_self (slantArg x * s.im), abs_mul (slantArg x) s.im, abs_nonneg s.im,
      abs_nonneg (slantArg x), mul_le_mul_of_nonneg_right hb (abs_nonneg s.im)]
  rw [hnorm]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (by linarith))
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- A point whose imaginary part is `c` times a quantity of modulus at least one lies at distance
at least `c` from the real axis. -/
theorem le_abs_im_of_im_eq_mul {z : ℂ} {c d : ℝ} (hc : 0 ≤ c) (hz : z.im = c * d)
    (hd : 1 ≤ |d|) : c ≤ |z.im| := by
  rw [hz, abs_mul, abs_of_nonneg hc]
  exact le_mul_of_one_le_right hc hd

/-- A Gaussian bound for the rotated integrand on a horizontal segment far from the real
axis. -/
private theorem norm_rotatedIntegrand_le (s : ℂ) {ξ y : ℝ} (hξ : 0 < ξ) (h1 : 1 ≤ |y|)
    (h2 : 1 ≤ |y - ξ|) :
    ‖rotatedIntegrand s ((ξ : ℂ) + (y : ℂ) * I)‖
      ≤ Real.exp ((ξ + |y|) * |s.re| + 3 * π * |s.im| / 4 + π * ξ ^ 2 - π * |y| ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set x : ℂ := exp (-((π / 4 : ℝ) * I)) * ((ξ : ℂ) + (y : ℂ) * I) with hxdef
  have hxre : x.re = Real.sqrt 2 / 2 * (ξ + y) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_re]; simp
  have hxim : x.im = Real.sqrt 2 / 2 * (y - ξ) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_im]; simp
  have hrot : exp ((π / 4 : ℝ) * I) * x = (ξ : ℂ) + (y : ℂ) * I := by
    rw [hxdef, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]
  have hnx : ‖x‖ = ‖(ξ : ℂ) + (y : ℂ) * I‖ := by
    rw [hxdef, norm_mul, norm_exp_neg_pi_div_four_mul_I, one_mul]
  have hnx1 : 1 ≤ ‖x‖ := by
    refine h1.trans (hnx ▸ ?_)
    simpa using Complex.abs_im_le_norm ((ξ : ℂ) + (y : ℂ) * I)
  have hnx2 : ‖x‖ ≤ ξ + |y| := by
    rw [hnx]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [abs_of_pos hξ]
  have hxim2 := le_abs_im_of_im_eq_mul (by positivity) hxim h2
  have hbound := norm_integrand_le s (by rw [hrot]; simpa using hξ) hnx1 hxim2
  refine le_trans ?_ (hbound.trans (Real.exp_le_exp.2 ?_))
  · rw [rotatedIntegrand, norm_rotatedFun, ← hxdef]
  · have hprod : 2 * π * x.re * x.im = π * |y| ^ 2 - π * ξ ^ 2 := by
      rw [hxre, hxim, sq_abs]
      linear_combination (π * (y ^ 2 - ξ ^ 2) / 2) * hs2
    rw [hprod]
    nlinarith [abs_nonneg s.re]

/-- A horizontal side of the truncated rectangle vanishes as the truncation recedes, for any
integrand whose modulus is bounded by a Gaussian in the height. -/
theorem tendsto_HIntegral_of_norm_le {F : ℂ → ℂ} {β α c C₀ C₁ T : ℝ} (hβα : β ≤ α) (hc : 0 < c)
    (hb : ∀ ξ y : ℝ, β ≤ ξ → ξ ≤ α → T ≤ |y| →
      ‖F ((ξ : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (C₀ + C₁ * |y| - c * y ^ 2))
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral F β α (y H)) atTop (𝓝 0) := by
  -- the bound along a single horizontal side
  have hbound : ∀ H : ℝ, T ≤ |y H| →
      ‖HIntegral F β α (y H)‖ ≤ Real.exp (C₀ + C₁ * |y H| - c * |y H| ^ 2) * |α - β| := by
    intro H hH
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    rw [Set.uIoc_of_le hβα, Set.mem_Ioc] at hξ
    rw [sq_abs]
    exact hb ξ (y H) hξ.1.le hξ.2 hH
  -- the bound tends to zero
  have hφ0 : Tendsto (fun u : ℝ ↦ Real.exp (C₀ + C₁ * u - c * u ^ 2) * |α - β|) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ C₁ - c * u) atTop atBot := by
      have h1 : Tendsto (fun u : ℝ ↦ c * u) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_id
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop C₁ (tendsto_neg_atTop_atBot.comp h1)
    have hquad : Tendsto (fun u : ℝ ↦ C₀ + C₁ * u - c * u ^ 2) atTop atBot := by
      refine Tendsto.congr (fun u ↦ ?_)
        (tendsto_atBot_add_const_left atTop C₀ (tendsto_id.atTop_mul_atBot₀ hlin))
      simp only [id_eq]; ring
    simpa using (Real.tendsto_exp_comp_nhds_zero.2 hquad).mul_const |α - β|
  refine squeeze_zero_norm' ?_ (hφ0.comp hy)
  filter_upwards [hy.eventually_ge_atTop T] with H hH using hbound H hH

/-- The horizontal sides of the truncated rectangle vanish as the truncation recedes. -/
theorem tendsto_HIntegral_rotatedIntegrand (s : ℂ) {β α : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral (rotatedIntegrand s) β α (y H)) atTop (𝓝 0) := by
  refine tendsto_HIntegral_of_norm_le (C₀ := α * |s.re| + 3 * π * |s.im| / 4 + π * α ^ 2)
    (C₁ := |s.re|) (T := α + 1) hβα Real.pi_pos (fun ξ u hξ1 hξ2 hu ↦ ?_) hy
  have hξ0 : 0 < ξ := hβ.trans_le hξ1
  have h1 : 1 ≤ |u| := by linarith
  have h2 : 1 ≤ |u - ξ| := by
    linarith [abs_sub_abs_le_abs_sub u ξ, abs_of_nonneg hξ0.le]
  refine (norm_rotatedIntegrand_le s hξ0 h1 h2).trans (Real.exp_le_exp.2 ?_)
  have hsq : ξ ^ 2 ≤ α ^ 2 := by nlinarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hξ2 (abs_nonneg s.re),
    mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

/-! ### The vertical sides -/

/-- `x / √2 = (√2/2) x`. -/
private theorem div_sqrt_two (x : ℝ) : x / Real.sqrt 2 = Real.sqrt 2 / 2 * x := by
  rw [div_eq_iff (Real.sqrt_pos.2 two_pos).ne']
  linear_combination (-(x / 2)) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- A truncated vertical side of the rotated rectangle is a truncation of the slant integral,
for any integrand that the rotation carries onto `f`. -/
theorem VIntegral_eq_intervalIntegral_line {F f : ℂ → ℂ}
    (hF : ∀ x : ℂ, F (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x) (a H : ℝ) :
    VIntegral F (a / Real.sqrt 2) (-H) H
      = (1 + I) * ∫ w in (-(H / Real.sqrt 2) - a / 2)..(H / Real.sqrt 2 - a / 2), f (line a w) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hsq
  have hend1 : Real.sqrt 2 * (-(H / Real.sqrt 2) - a / 2) + a / Real.sqrt 2 = -H := by
    rw [div_sqrt_two H, div_sqrt_two a]; linear_combination (-(H / 2)) * hsq
  have hend2 : Real.sqrt 2 * (H / Real.sqrt 2 - a / 2) + a / Real.sqrt 2 = H := by
    rw [div_sqrt_two H, div_sqrt_two a]; linear_combination (H / 2) * hsq
  have hpt : ∀ w : ℝ,
      F (((a / Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 * w + a / Real.sqrt 2 : ℝ) : ℂ) * I)
        = exp (-((π / 4 : ℝ) * I)) * f (line a w) := by
    intro w
    rw [show ((a / Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 * w + a / Real.sqrt 2 : ℝ) : ℂ) * I
        = exp ((π / 4 : ℝ) * I) * line a w from by
      rw [exp_pi_div_four_mul_I_mul_line, div_sqrt_two a]; push_cast; ring, hF]
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (a := -(H / Real.sqrt 2) - a / 2) (b := H / Real.sqrt 2 - a / 2)
    (fun y : ℝ ↦ F ((a / Real.sqrt 2 : ℝ) + (y : ℝ) * I))
    (Real.sqrt 2) (a / Real.sqrt 2)
  rw [hend1, hend2] at hsub
  rw [VIntegral, ← hsub]
  simp only [hpt, intervalIntegral.integral_const_mul, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [exp_neg_pi_div_four_mul_I]
  push_cast
  linear_combination ((I + 1) / 2) * hsqC - (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 / 2) * Complex.I_sq

/-- A truncated vertical side of the rotated rectangle is a truncation of the contour
integral. -/
theorem VIntegral_rotatedIntegrand (s : ℂ) (a H : ℝ) :
    VIntegral (rotatedIntegrand s) (a / Real.sqrt 2) (-H) H
      = (1 + I) * ∫ w in (-(H / Real.sqrt 2) - a / 2)..(H / Real.sqrt 2 - a / 2),
          contourIntegrand s a w :=
  VIntegral_eq_intervalIntegral_line (rotatedIntegrand_exp_mul s) a H

/-- The truncated vertical side converges to the slant integral. -/
theorem tendsto_VIntegral_nhds_slantIntegral {F f : ℂ → ℂ}
    (hF : ∀ x : ℂ, F (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x) {a : ℝ}
    (hint : Integrable fun w : ℝ ↦ f (line a w)) :
    Tendsto (fun H : ℝ ↦ VIntegral F (a / Real.sqrt 2) (-H) H) atTop (𝓝 (slantIntegral f a)) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hdiv : Tendsto (fun H : ℝ ↦ H / Real.sqrt 2) atTop atTop :=
    tendsto_id.atTop_div_const hs2
  simp only [VIntegral_eq_intervalIntegral_line hF, slantIntegral]
  refine Filter.Tendsto.const_mul _
    (MeasureTheory.intervalIntegral_tendsto_integral hint ?_ ?_)
  · simpa [sub_eq_add_neg] using
      tendsto_atBot_add_const_right atTop (-(a / 2)) (tendsto_neg_atTop_atBot.comp hdiv)
  · simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(a / 2)) hdiv

/-- The truncated vertical side converges to the Riemann–Siegel contour integral. -/
theorem tendsto_VIntegral_rotatedIntegrand (s : ℂ) {a : ℝ}
    (hint : Integrable (contourIntegrand s a)) :
    Tendsto (fun H : ℝ ↦ VIntegral (rotatedIntegrand s) (a / Real.sqrt 2) (-H) H) atTop
      (𝓝 (contourIntegral s a)) :=
  tendsto_VIntegral_nhds_slantIntegral (rotatedIntegrand_exp_mul s) hint

/-- The truncated rectangle converges to the difference of its two vertical sides. -/
theorem tendsto_RectangleIntegral_of_tendsto {F : ℂ → ℂ} {β α : ℝ} {A B : ℂ}
    (h1 : Tendsto (fun H : ℝ ↦ HIntegral F β α (-H)) atTop (𝓝 0))
    (h2 : Tendsto (fun H : ℝ ↦ HIntegral F β α H) atTop (𝓝 0))
    (h3 : Tendsto (fun H : ℝ ↦ VIntegral F α (-H) H) atTop (𝓝 A))
    (h4 : Tendsto (fun H : ℝ ↦ VIntegral F β (-H) H) atTop (𝓝 B)) :
    Tendsto (fun H : ℝ ↦ RectangleIntegral F ((β : ℂ) - (H : ℂ) * I) ((α : ℂ) + (H : ℂ) * I))
      atTop (𝓝 (A - B)) := by
  have h5 := ((h1.sub h2).add h3).sub h4
  simp only [sub_zero, zero_add] at h5
  refine Tendsto.congr (fun H ↦ ?_) h5
  simp [RectangleIntegral]

/-- The truncated rectangle converges to the difference of the two contour integrals. -/
theorem tendsto_RectangleIntegral_rotatedIntegrand (s : ℂ) {a b : ℝ} (hb0 : 0 < b / Real.sqrt 2)
    (hba : b / Real.sqrt 2 ≤ a / Real.sqrt 2) (hia : Integrable (contourIntegrand s a))
    (hib : Integrable (contourIntegrand s b)) :
    Tendsto (fun H : ℝ ↦ RectangleIntegral (rotatedIntegrand s)
      (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I) (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I))
      atTop (𝓝 (contourIntegral s a - contourIntegral s b)) :=
  tendsto_RectangleIntegral_of_tendsto
    (tendsto_HIntegral_rotatedIntegrand s hb0 hba (y := fun H : ℝ ↦ -H)
      (by simpa using tendsto_abs_atTop_atTop))
    (tendsto_HIntegral_rotatedIntegrand s hb0 hba (y := fun H : ℝ ↦ H) tendsto_abs_atTop_atTop)
    (tendsto_VIntegral_rotatedIntegrand s hia) (tendsto_VIntegral_rotatedIntegrand s hib)

/-! ### The contour-shift identity -/

/-- The one-step contour shift, for any integrand holomorphic off the integers whose horizontal
sides vanish: moving the contour from `L(n − ½)` out to `L(n + ½)` crosses the single integer `n`,
and the difference of the two slant integrals is `2πi` times the residue there. -/
theorem slantIntegral_sub_slantIntegral_of_pole {f F : ℂ → ℂ} {n : ℤ} {R : ℂ} (hn : 0 < n)
    (hF : ∀ x : ℂ, F (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x)
    (hdiff : ∀ z : ℂ, 0 < z.re → (∀ k : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * k) →
      DifferentiableAt ℂ F z)
    (hpole : Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * F z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * (n : ℂ))) (𝓝 R))
    (hH1 : Tendsto (fun H : ℝ ↦ HIntegral F (((n : ℝ) - 1 / 2) / Real.sqrt 2)
      (((n : ℝ) + 1 / 2) / Real.sqrt 2) (-H)) atTop (𝓝 0))
    (hH2 : Tendsto (fun H : ℝ ↦ HIntegral F (((n : ℝ) - 1 / 2) / Real.sqrt 2)
      (((n : ℝ) + 1 / 2) / Real.sqrt 2) H) atTop (𝓝 0))
    (hia : Integrable fun w : ℝ ↦ f (line ((n : ℝ) + 1 / 2) w))
    (hib : Integrable fun w : ℝ ↦ f (line ((n : ℝ) - 1 / 2) w)) :
    slantIntegral f ((n : ℝ) + 1 / 2) - slantIntegral f ((n : ℝ) - 1 / 2) = 2 * π * I * R := by
  have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n : ℤ) : ℂ) = (((n : ℝ)) : ℂ) := (Complex.ofReal_intCast n).symm
  set b : ℝ := (n : ℝ) - 1 / 2 with hbdef
  set a : ℝ := (n : ℝ) + 1 / 2 with hadef
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hβ0 : 0 < b / Real.sqrt 2 := div_pos hb0 hs2
  have hβα : b / Real.sqrt 2 < a / Real.sqrt 2 := by
    rw [div_lt_div_iff_of_pos_right hs2, hbdef, hadef]; linarith
  set p : ℂ := exp ((π / 4 : ℝ) * I) * (n : ℂ) with hpdef
  have hpre : p.re = (n : ℝ) / Real.sqrt 2 := by
    rw [hpdef, hcast, re_exp_pi_div_four_mul_I_mul_ofReal]
  have hpim : p.im = (n : ℝ) / Real.sqrt 2 := by
    rw [hpdef, hcast, exp_pi_div_four_mul_I, div_sqrt_two]
    simp [Complex.mul_im]
  -- the only rotated integer whose abscissa lies in `[b/√2, a/√2]` is `p`
  have hstrip : ∀ k : ℤ, b / Real.sqrt 2 ≤ (exp ((π / 4 : ℝ) * I) * (k : ℂ)).re →
      (exp ((π / 4 : ℝ) * I) * (k : ℂ)).re ≤ a / Real.sqrt 2 → k = n := by
    intro k h1 h2
    rw [← Complex.ofReal_intCast k,
      re_exp_pi_div_four_mul_I_mul_ofReal, div_le_div_iff_of_pos_right hs2] at h1 h2
    rw [hbdef] at h1
    rw [hadef] at h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hk : ((k : ℝ)) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
      linarith
    · have hk : ((n : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
      linarith
  -- the rectangle integral is the residue, for every large enough truncation height
  have key : ∀ᶠ H : ℝ in atTop,
      RectangleIntegral F (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I)
          (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I) = 2 * π * I * R := by
    filter_upwards [eventually_gt_atTop ((n : ℝ) / Real.sqrt 2)] with H hH
    set z : ℂ := ((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I with hzdef
    set w : ℂ := ((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I with hwdef
    have hzre : z.re = b / Real.sqrt 2 := by rw [hzdef]; simp
    have hzim : z.im = -H := by rw [hzdef]; simp
    have hwre : w.re = a / Real.sqrt 2 := by rw [hwdef]; simp
    have hwim : w.im = H := by rw [hwdef]; simp
    have hH0 : 0 < H := lt_trans (by positivity) hH
    have hzw1 : z.re ≤ w.re := by rw [hzre, hwre]; exact hβα.le
    have hzw2 : z.im ≤ w.im := by rw [hzim, hwim]; linarith
    have hnhds : Rectangle z w ∈ 𝓝 p := by
      have hHn : (0 : ℝ) < (n : ℝ) / Real.sqrt 2 := by positivity
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
        Set.uIoo_of_le hβα.le, Set.uIoo_of_le (by linarith : (-H : ℝ) ≤ H),
        Set.mem_Ioo, Set.mem_Ioo, hpre, hpim]
      refine ⟨⟨?_, ?_⟩, by linarith, hH⟩
      · rw [div_lt_div_iff_of_pos_right hs2, hbdef]; linarith
      · rw [div_lt_div_iff_of_pos_right hs2, hadef]; linarith
    have hrect : HolomorphicOn F (Rectangle z w \ {p}) := by
      intro ζ hζ
      obtain ⟨hr1, hr2, -, -⟩ := (mem_Rect hzw1 hzw2 ζ).1 hζ.1
      rw [hzre] at hr1
      rw [hwre] at hr2
      refine (hdiff ζ (lt_of_lt_of_le hβ0 hr1) ?_).differentiableWithinAt
      intro k hk
      refine hζ.2 (Set.mem_singleton_iff.2 ?_)
      rw [hk, hstrip k (by rw [← hk]; exact hr1) (by rw [← hk]; exact hr2), ← hpdef]
    -- the simple pole at `p`
    have hballholo : HolomorphicOn F (Metric.ball p (1 / 2) \ {p}) := by
      intro ζ hζ
      have hd : ‖ζ - p‖ < 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.1 hζ.1
      refine (hdiff ζ ?_ ?_).differentiableWithinAt
      · have h2 : p.re - ζ.re ≤ ‖ζ - p‖ := by
          linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (ζ - p)), Complex.sub_re ζ p]
        have h4 : (1 : ℝ) / Real.sqrt 2 ≤ (n : ℝ) / Real.sqrt 2 := by gcongr
        have h5 : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ hs2]; linarith
        rw [hpre] at h2
        linarith
      · intro k hk
        have hne : k ≠ n := fun h ↦ hζ.2 (Set.mem_singleton_iff.2 (by rw [hk, h, hpdef]))
        have h1 : (1 : ℝ) ≤ ‖(k : ℂ) - (n : ℂ)‖ := by
          rw [← Int.cast_sub k n, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        have h2 : ‖ζ - p‖ = ‖(k : ℂ) - (n : ℂ)‖ := by
          rw [hk, hpdef, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        linarith
    obtain ⟨V, hV, hbdd⟩ :=
      ResidueOfTendsTo (Metric.ball_mem_nhds p (by norm_num)) hballholo hpole
    obtain ⟨C, hC⟩ := hbdd
    have hnear : (F - fun t ↦ R / (t - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
      refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with ζ h1 h2
      simpa [div_eq_mul_inv] using hC ⟨ζ, ⟨h1, h2⟩, rfl⟩
    have hres := ResidueTheoremOnRectangleWithSimplePole' hzw1 hzw2 hnhds hrect hnear
    rw [RectangleIntegral', smul_eq_mul] at hres
    field_simp at hres
    linear_combination hres
  -- the truncated rectangle converges to the difference of the two slant integrals
  have hlim := tendsto_RectangleIntegral_of_tendsto hH1 hH2
    (tendsto_VIntegral_nhds_slantIntegral hF hia) (tendsto_VIntegral_nhds_slantIntegral hF hib)
  have hconst : Tendsto (fun H : ℝ ↦ RectangleIntegral F
      (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I) (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I))
      atTop (𝓝 (2 * π * I * R)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [key] with H hH using hH.symm
  exact (tendsto_nhds_unique hconst hlim).symm

/-- The one-step contour shift: crossing the integer `n` picks up its residue `n^{-s}`. -/
theorem contourIntegral_sub_contourIntegral_eq_cpow_neg (s : ℂ) {n : ℤ} (hn : 0 < n) :
    contourIntegral s ((n : ℝ) + 1 / 2) - contourIntegral s ((n : ℝ) - 1 / 2)
      = (n : ℂ) ^ (-s) := by
  have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb0 : 0 < (n : ℝ) - 1 / 2 := by linarith
  have ha0 : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hβ0 : 0 < ((n : ℝ) - 1 / 2) / Real.sqrt 2 := div_pos hb0 hs2
  have hβα : ((n : ℝ) - 1 / 2) / Real.sqrt 2 ≤ ((n : ℝ) + 1 / 2) / Real.sqrt 2 := by
    rw [div_le_div_iff_of_pos_right hs2]; linarith
  have hbhalf : (n : ℝ) - 1 / 2 = ((n - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
  have hahalf : (n : ℝ) + 1 / 2 = ((n : ℤ) : ℝ) + 1 / 2 := rfl
  have hkey := slantIntegral_sub_slantIntegral_of_pole (f := integrand s) hn
    (rotatedIntegrand_exp_mul s) (fun z hz hk ↦ differentiableAt_rotatedIntegrand s hz hk)
    (tendsto_sub_mul_rotatedIntegrand s hn)
    (tendsto_HIntegral_rotatedIntegrand s hβ0 hβα (y := fun H : ℝ ↦ -H)
      (by simpa using tendsto_abs_atTop_atTop))
    (tendsto_HIntegral_rotatedIntegrand s hβ0 hβα (y := fun H : ℝ ↦ H) tendsto_abs_atTop_atTop)
    (integrable_contourIntegrand s ha0 (by positivity) (norm_sin_pi_mul_line_ge hahalf))
    (integrable_contourIntegrand s hb0 (by positivity) (norm_sin_pi_mul_line_ge hbhalf))
  rw [contourIntegral_eq_slantIntegral, contourIntegral_eq_slantIntegral, hkey]
  field_simp

/-- The Riemann–Siegel contour-shift identity (`riemann_siegel.tex`, `thm:rs_shift`): moving
the slanted contour from `j + ½` out to `k + ½` sweeps across the integers `j < n ≤ k`, and the
difference of the two contour integrals is the corresponding partial sum. -/
theorem contourIntegral_sub_contourIntegral_eq_sum_cpow_neg (s : ℂ) {j k : ℕ} (hjk : j ≤ k) :
    contourIntegral s ((k : ℝ) + 1 / 2) - contourIntegral s ((j : ℝ) + 1 / 2)
      = ∑ i ∈ Finset.Ioc j k, (i : ℂ) ^ (-s) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep :=
      contourIntegral_sub_contourIntegral_eq_cpow_neg s (n := (k : ℤ) + 1) (by positivity)
    push_cast at hstep
    rw [show ((k : ℝ) + 1 - 1 / 2) = (k : ℝ) + 1 / 2 from by ring] at hstep
    rw [Finset.sum_Ioc_succ_top hk, ← ih]
    push_cast
    linear_combination hstep

/-- Partial sums from the contour (`riemann_siegel.tex`, `cor:rs_partial_sum`): the integral
over the far contour is the partial sum `∑_{n ≤ k} n^{-s}` plus the `k`-independent quantity
`I(s, ½)`. -/
theorem sum_cpow_neg_eq_contourIntegral_sub_contourIntegral (s : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (i : ℂ) ^ (-s)
      = contourIntegral s ((k : ℝ) + 1 / 2) - contourIntegral s (1 / 2) := by
  have h := contourIntegral_sub_contourIntegral_eq_sum_cpow_neg s (Nat.zero_le k)
  rw [Nat.cast_zero, zero_add] at h
  rw [show Finset.Icc 1 k = Finset.Ioc 0 k from Finset.Icc_succ_left_eq_Ioc _ _]
  exact h.symm

end Zeta.RiemannSiegel

end MercuriSource34

/- Source module Zeta.RiemannSiegel.ModelShift. -/
section MercuriSource35

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The unit shift for the Riemann–Siegel model integral

The second of the two functional equations that pin the model integral `M(p)` of
`Zeta.RiemannSiegel.modelIntegral` algebraically is the **unit shift**

`M(p) + M(p + 1) = e^{2πip²}`

(`riemann_siegel_first.tex`, `lem:rsf_unit_shift`). It is the only contour deformation of the
first-order chapter: moving the contour from `L(1/2)` out to `L(3/2)` crosses the single pole
`v = 1` of the kernel denominator, and the translation `v ↦ v + 1` carries the far contour back onto
the near one at the cost of a sign and a unit shift in `p`
(`Zeta.RiemannSiegel.modelFun_add_one`).

The rectangle apparatus is the general
`Zeta.RiemannSiegel.slantIntegral_sub_slantIntegral_of_pole` of `Shift.lean`, whose hypotheses are
supplied by the Gaussian bound on the horizontal sides and by the residue at the pole. Both are
easier than their order-zero analogues, because the model integrand carries no branch of a power:
it is holomorphic off `ℤ` outright, and its modulus is a bare Gaussian.

## Main results

* `Zeta.RiemannSiegel.rotatedModelFun`: the model integrand in the rotated coordinate of
  `Shift.lean`;
* `Zeta.RiemannSiegel.tendsto_sub_mul_rotatedModelFun`: its simple poles and their residues;
* `Zeta.RiemannSiegel.tendsto_HIntegral_rotatedModelFun`: the horizontal sides vanish;
* `Zeta.RiemannSiegel.modelIntegral_add_modelIntegral_add_one`: the unit shift.
-/

open Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

/-- The **model integrand in rotated coordinates**, `F(z) = e^{-iπ/4} m_p(e^{-iπ/4} z)`. -/
noncomputable def rotatedModelFun (p : ℂ) : ℂ → ℂ := rotatedFun (modelFun p)

/-- The rotated model integrand, evaluated at a rotated point. -/
theorem rotatedModelFun_exp_mul (p x : ℂ) :
    rotatedModelFun p (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * modelFun p x :=
  rotatedFun_exp_mul _ _

/-- The model integrand is holomorphic off the integers. -/
theorem differentiableAt_modelFun (p : ℂ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    DifferentiableAt ℂ (modelFun p) x := by
  rw [funext (modelFun_eq_mul_kernel p)]
  exact (by fun_prop : DifferentiableAt ℂ
    (fun x : ℂ ↦ exp (2 * π * I * (x - p) ^ 2 - π * I * x ^ 2)) x).mul (differentiableAt_kernel hx)

/-- The rotated model integrand is holomorphic off the rotated integers. -/
theorem differentiableAt_rotatedModelFun (p : ℂ) {z : ℂ}
    (hz : ∀ k : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * k) : DifferentiableAt ℂ (rotatedModelFun p) z :=
  differentiableAt_rotatedFun (differentiableAt_modelFun p fun k hcon ↦ hz k (by
    rw [← hcon, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]))

/-- Every integer is a simple pole of the model integrand, with residue
`e^{2πi(n − p)² − iπn²}/(2πi)`. -/
theorem tendsto_sub_mul_modelFun (p : ℂ) (n : ℤ) :
    Tendsto (fun x ↦ (x - n) * modelFun p x) (𝓝[≠] (n : ℂ))
      (𝓝 (exp (2 * π * I * ((n : ℂ) - p) ^ 2 - π * I * (n : ℂ) ^ 2) / (2 * π * I))) := by
  have hcont : Tendsto (fun x : ℂ ↦ exp (2 * π * I * (x - p) ^ 2 - π * I * x ^ 2))
      (𝓝[≠] (n : ℂ)) (𝓝 (exp (2 * π * I * ((n : ℂ) - p) ^ 2 - π * I * (n : ℂ) ^ 2))) :=
    ((by fun_prop : Continuous fun x : ℂ ↦
      exp (2 * π * I * (x - p) ^ 2 - π * I * x ^ 2)).tendsto _).mono_left nhdsWithin_le_nhds
  rw [div_eq_mul_one_div]
  refine Tendsto.congr (fun x ↦ ?_) (hcont.mul (tendsto_sub_mul_kernel n))
  rw [modelFun_eq_mul_kernel]
  ring

/-- Every rotated integer is a simple pole of the rotated model integrand. -/
theorem tendsto_sub_mul_rotatedModelFun (p : ℂ) (n : ℤ) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedModelFun p z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * (n : ℂ)))
      (𝓝 (exp (2 * π * I * ((n : ℂ) - p) ^ 2 - π * I * (n : ℂ) ^ 2) / (2 * π * I))) :=
  tendsto_sub_mul_rotatedFun (tendsto_sub_mul_modelFun p n)

/-- A Gaussian bound for the rotated model integrand on a horizontal segment far from the
diagonal. -/
private theorem norm_rotatedModelFun_le (p : ℂ) {ξ y : ℝ} (h : 1 ≤ |y - ξ|) :
    ‖rotatedModelFun p ((ξ : ℂ) + (y : ℂ) * I)‖
      ≤ Real.exp (2 * π * ξ ^ 2 - 2 * π * y ^ 2
        + 2 * Real.sqrt 2 * π * (|ξ| + |y|) * (|p.re| + |p.im|) + 4 * π * |p.re| * |p.im|) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set x : ℂ := exp (-((π / 4 : ℝ) * I)) * ((ξ : ℂ) + (y : ℂ) * I) with hxdef
  have hxre : x.re = Real.sqrt 2 / 2 * (ξ + y) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_re]; simp
  have hxim : x.im = Real.sqrt 2 / 2 * (y - ξ) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_im]; simp
  have hxim2 := le_abs_im_of_im_eq_mul (by positivity) hxim h
  have hnorm : ‖rotatedModelFun p ((ξ : ℂ) + (y : ℂ) * I)‖ = ‖modelFun p x‖ := by
    rw [rotatedModelFun, norm_rotatedFun, ← hxdef]
  -- the Gaussian numerator, the denominator being at least `2` in modulus
  have hbound : ‖modelFun p x‖ ≤ Real.exp (-(4 * π * (x.re - p.re) * (x.im - p.im))) := by
    refine (norm_modelFun_le p one_pos (Complex.one_le_norm_sin_pi_mul hxim2)).trans ?_
    rw [Complex.norm_exp_two_pi_mul_I_mul_sq, Complex.sub_re, Complex.sub_im]
    exact div_le_self (Real.exp_pos _).le (by norm_num)
  -- the exponent, in which the cross terms are the only inexact step
  have hid : -(4 * π * (Real.sqrt 2 / 2 * (ξ + y) - p.re) * (Real.sqrt 2 / 2 * (y - ξ) - p.im))
      = 2 * π * ξ ^ 2 - 2 * π * y ^ 2
        + 2 * Real.sqrt 2 * π * ((ξ + y) * p.im + (y - ξ) * p.re) - 4 * π * (p.re * p.im) := by
    linear_combination (-(π * (y ^ 2 - ξ ^ 2))) * hs2
  have hA : (ξ + y) * p.im + (y - ξ) * p.re ≤ (|ξ| + |y|) * (|p.re| + |p.im|) := by
    have h1 : (ξ + y) * p.im ≤ (|ξ| + |y|) * |p.im| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_add_le ξ y)
    have h2 : (y - ξ) * p.re ≤ (|ξ| + |y|) * |p.re| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; gcongr; simpa [sub_eq_add_neg, add_comm] using abs_add_le y (-ξ))
    nlinarith [abs_nonneg p.re, abs_nonneg p.im, abs_nonneg ξ, abs_nonneg y]
  have hB : -(p.re * p.im) ≤ |p.re| * |p.im| := by
    rw [← abs_mul]
    exact neg_le_abs _
  rw [hnorm]
  refine hbound.trans (Real.exp_le_exp.2 ?_)
  rw [hxre, hxim, hid]
  nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * π),
    mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * π)]

/-- The horizontal sides of the truncated rectangle vanish for the rotated model integrand. -/
theorem tendsto_HIntegral_rotatedModelFun (p : ℂ) {β α : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral (rotatedModelFun p) β α (y H)) atTop (𝓝 0) := by
  have hK : (0 : ℝ) ≤ |p.re| + |p.im| := by positivity
  refine tendsto_HIntegral_of_norm_le
    (C₀ := 2 * π * α ^ 2 + 2 * Real.sqrt 2 * π * (α * (|p.re| + |p.im|)) + 4 * π * |p.re| * |p.im|)
    (C₁ := 2 * Real.sqrt 2 * π * (|p.re| + |p.im|)) (c := 2 * π) (T := α + 1) hβα (by positivity)
    (fun ξ u hξ1 hξ2 hu ↦ ?_) hy
  have hξ0 : 0 ≤ ξ := hβ.trans hξ1
  have h1 : 1 ≤ |u - ξ| := by
    linarith [abs_sub_abs_le_abs_sub u ξ, abs_of_nonneg hξ0]
  refine (norm_rotatedModelFun_le p h1).trans (Real.exp_le_exp.2 ?_)
  have hsq : ξ ^ 2 ≤ α ^ 2 := by nlinarith
  have hstep : 2 * Real.sqrt 2 * π * (ξ * (|p.re| + |p.im|))
      ≤ 2 * Real.sqrt 2 * π * (α * (|p.re| + |p.im|)) := by
    have h := mul_le_mul_of_nonneg_right hξ2 hK
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [abs_of_nonneg hξ0]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * π)]

/-- The unit shift for the model integral (`riemann_siegel_first.tex`, `lem:rsf_unit_shift`):
`M(p) + M(p + 1) = e^{2πip²}`. -/
theorem modelIntegral_add_modelIntegral_add_one (p : ℂ) :
    modelIntegral p (1 / 2) + modelIntegral (p + 1) (1 / 2) = exp (2 * π * I * p ^ 2) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hpi' : exp (-((π : ℂ) * I)) = -1 := by rw [exp_neg, exp_pi_mul_I]; norm_num
  -- moving the contour from `L(1/2)` to `L(3/2)` crosses the single pole `v = 1`
  have hcross : ∀ q : ℂ, modelIntegral q (3 / 2) - modelIntegral q (1 / 2)
      = -exp (2 * π * I * (1 - q) ^ 2) := by
    intro q
    have hβ : (0 : ℝ) ≤ (((1 : ℤ) : ℝ) - 1 / 2) / Real.sqrt 2 := by push_cast; positivity
    have hβα : (((1 : ℤ) : ℝ) - 1 / 2) / Real.sqrt 2 ≤ (((1 : ℤ) : ℝ) + 1 / 2) / Real.sqrt 2 := by
      rw [div_le_div_iff_of_pos_right hs2]; push_cast; linarith
    have hkey := slantIntegral_sub_slantIntegral_of_pole (f := modelFun q)
      (F := rotatedModelFun q) (n := 1) one_pos (rotatedModelFun_exp_mul q)
      (fun z _ hz ↦ differentiableAt_rotatedModelFun q hz)
      (tendsto_sub_mul_rotatedModelFun q 1)
      (tendsto_HIntegral_rotatedModelFun q hβ hβα (by simpa using tendsto_abs_atTop_atTop))
      (tendsto_HIntegral_rotatedModelFun q hβ hβα tendsto_abs_atTop_atTop)
      (integrable_modelIntegrand q (a := ((1 : ℤ) : ℝ) + 1 / 2) (n := 1) rfl)
      (integrable_modelIntegrand q (a := ((1 : ℤ) : ℝ) - 1 / 2) (n := 0) (by push_cast; ring))
    push_cast at hkey
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hkey
    rw [modelIntegral_eq_slantIntegral, modelIntegral_eq_slantIntegral, hkey,
      show 2 * (π : ℂ) * I * (1 - q) ^ 2 - π * I * 1 ^ 2
        = 2 * π * I * (1 - q) ^ 2 + -(π * I) by ring, exp_add, hpi']
    field_simp
  -- translating the contour by one reverses the sign and shifts `p`
  have htrans : ∀ q : ℂ, modelIntegral q (3 / 2) = -modelIntegral (q - 1) (1 / 2) := by
    intro q
    have hpt : ∀ w : ℝ, modelIntegrand q (3 / 2) w = -modelIntegrand (q - 1) (1 / 2) w := by
      intro w
      rw [modelIntegrand, modelIntegrand, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, line_add_one,
        modelFun_add_one]
    rw [modelIntegral, modelIntegral]
    simp only [hpt]
    rw [integral_neg]
    ring
  have h := hcross (p + 1)
  rw [htrans (p + 1), show p + 1 - 1 = p by ring] at h
  rw [show (2 : ℂ) * π * I * p ^ 2 = 2 * π * I * (1 - (p + 1)) ^ 2 by ring]
  linear_combination -h

end Zeta.RiemannSiegel

end MercuriSource35

/- Source module Zeta.RiemannSiegel.Correction. -/
section MercuriSource36

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel correction function

The half shift `Zeta.RiemannSiegel.modelIntegral_add_half` and the unit shift
`Zeta.RiemannSiegel.modelIntegral_add_modelIntegral_add_one` are incompatible in a useful way:
iterating the half shift twice computes `M(p + 1)` from `M(p)` with coefficient `e^{4πip}`, whereas
the unit shift computes it with coefficient `−1`. At each fixed `p` these are two linear equations
in the two unknowns `M(p)` and `M(p + 1)`, so eliminating `M(p + 1)` determines `M(p)`
algebraically (`riemann_siegel_first.tex`, `thm:rsf_model_closed` and `rem:rsf_why_algebraic`).

The resulting closed form is stated in product form: the coefficient `1 + e^{4πip}` vanishes
exactly where `cos (2πp)` does, and there the right-hand side vanishes with it. For the same reason
the correction function `Ψ` of `def:rsf_correction`, which carries the whole of the first-order
correction to Hardy's function, is defined through `M`; it equals the classical quotient
`cos (2π(p² − p − 1/16)) / cos (2πp)` wherever `cos (2πp) ≠ 0`.

## Main results

* `Zeta.RiemannSiegel.two_mul_cos_mul_modelIntegral`:
  `2 cos(2πp) M(p) = e^{2πi(p² − p)} + √2 e^{5iπ/8} sin(πp)`;
* `Zeta.RiemannSiegel.correction`: the correction function `Ψ(p) = 2 Re(e^{−iπ/8} M(p))`;
* `Zeta.RiemannSiegel.cos_mul_correction`: `cos(2πp) Ψ(p) = cos(2π(p² − p − 1/16))`;
* `Zeta.RiemannSiegel.abs_correction_le`: `|Ψ(p)| ≤ e^{π/4}` on `[0, 1]`;
* `Zeta.RiemannSiegel.iteratedDeriv_three_correction`: `Ψ''' = 2 Re(e^{−iπ/8} M''')`;
* `Zeta.RiemannSiegel.neg_iteratedDeriv_three_correction_div_eq`: the linear Riemann–Siegel
  coefficient `C₁(p) = −Ψ'''(p)/(96π²)` as a combination of the moments `N₁` and `N₃`.
-/

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

/-- The closed form of the model integral (`riemann_siegel_first.tex`,
`thm:rsf_model_closed`): `2 cos(2πp) M(p) = e^{2πi(p² − p)} + √2 e^{5iπ/8} sin(πp)`. It is stated in
product form because the factor `1 + e^{4πip}` eliminated in its proof vanishes exactly where
`cos (2πp)` does. -/
theorem two_mul_cos_mul_modelIntegral (p : ℂ) :
    2 * cos (2 * π * p) * modelIntegral p (1 / 2)
      = exp (2 * π * I * (p ^ 2 - p))
        + (Real.sqrt 2 : ℂ) * exp ((5 * π / 8 : ℝ) * I) * sin (π * p) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsinv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (ofReal_ne_zero.2 (by positivity)) two_ne_zero]
    linear_combination -hs
  -- the two functional equations, the half shift being applied at `p` and at `p + 1/2`
  have h1 := modelIntegral_add_half p
  have h2 := modelIntegral_add_half (p + 1 / 2)
  have h3 := modelIntegral_add_modelIntegral_add_one p
  rw [show p + 1 / 2 + 1 / 2 = p + 1 by ring] at h2
  have h2p : exp (2 * (π : ℂ) * I * p) = exp ((π : ℂ) * I * p) ^ 2 := by
    rw [sq, ← exp_add]; congr 1; ring
  have e1 : exp (2 * (π : ℂ) * I * (p + 1 / 2)) = -exp ((π : ℂ) * I * p) ^ 2 := by
    rw [show 2 * (π : ℂ) * I * (p + 1 / 2) = 2 * π * I * p + π * I by ring, exp_add, exp_pi_mul_I,
      h2p]; ring
  have e2 : exp ((π : ℂ) * I * (p + 1 / 2)) = I * exp ((π : ℂ) * I * p) := by
    rw [show (π : ℂ) * I * (p + 1 / 2) = π * I * p + (π : ℂ) / 2 * I by ring, exp_add,
      exp_pi_div_two_mul_I]; ring
  rw [e1, e2] at h2
  rw [h2p] at h1
  set E : ℂ := exp ((π : ℂ) * I * p) with hEdef
  have hE0 : E ≠ 0 := exp_ne_zero _
  -- Eliminating `M(p + 1/2)` and `M(p + 1)` leaves a single linear equation in `M(p)`. The two
  -- trailing terms of this and of the final combination are there because `ring` treats `I` and
  -- `(√2)⁻¹` as atoms: `I² = -1` and `1/√2 = √2/2` have to be supplied explicitly.
  have hkey : (1 + E ^ 4) * modelIntegral p (1 / 2)
      = exp (2 * (π : ℂ) * I * p ^ 2)
        + E ^ 3 * exp ((π / 8 : ℝ) * I) * (((Real.sqrt 2 : ℝ) : ℂ) / 2)
        - exp ((π / 8 : ℝ) * I) * E * (((Real.sqrt 2 : ℝ) : ℂ) / 2) := by
    linear_combination h3 - h2 + (I * E ^ 2) * h1
      + (E ^ 3 * exp ((π / 8 : ℝ) * I) - exp ((π / 8 : ℝ) * I) * E) * hsinv
      + (E ^ 4 * modelIntegral p (1 / 2) + (exp ((π / 8 : ℝ) * I) * E
        - E ^ 3 * exp ((π / 8 : ℝ) * I)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * Complex.I_sq
  -- the trigonometric factors, cleared of inverses by the factor `E²`
  have hDE : exp (-(2 * (π : ℂ) * I * p)) * E ^ 2 = 1 := by
    rw [← h2p, ← exp_add, neg_add_cancel, exp_zero]
  have hFE : exp (-((π : ℂ) * I * p)) * E = 1 := by
    rw [hEdef, ← exp_add, neg_add_cancel, exp_zero]
  have hcosE : 2 * cos (2 * (π : ℂ) * p) * E ^ 2 = E ^ 4 + 1 := by
    rw [Complex.two_cos, show 2 * (π : ℂ) * p * I = 2 * π * I * p by ring,
      show -(2 * (π : ℂ) * p) * I = -(2 * π * I * p) by ring, h2p]
    linear_combination hDE
  have hsinE : 2 * sin ((π : ℂ) * p) * E ^ 2 = (E - E ^ 3) * I := by
    have h := Complex.two_sin ((π : ℂ) * p)
    rw [show (π : ℂ) * p * I = π * I * p by ring,
      show -((π : ℂ) * p) * I = -((π : ℂ) * I * p) by ring, ← hEdef] at h
    rw [show 2 * sin ((π : ℂ) * p) * E ^ 2 = (2 * sin ((π : ℂ) * p)) * E ^ 2 by ring, h]
    linear_combination (E * I) * hFE
  have hQE : exp (2 * (π : ℂ) * I * (p ^ 2 - p)) * E ^ 2 = exp (2 * (π : ℂ) * I * p ^ 2) := by
    rw [← h2p, ← exp_add]; congr 1; ring
  have h5 : exp ((5 * π / 8 : ℝ) * I) = I * exp ((π / 8 : ℝ) * I) := by
    rw [show ((5 * π / 8 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I + ((π / 8 : ℝ) : ℂ) * I by
      push_cast; ring, exp_add, exp_pi_div_two_mul_I]
  refine mul_right_cancel₀ (pow_ne_zero 2 hE0) ?_
  linear_combination (modelIntegral p (1 / 2)) * hcosE + hkey - hQE
    - (((Real.sqrt 2 : ℝ) : ℂ) * I * exp ((π / 8 : ℝ) * I) / 2) * hsinE
    - (((Real.sqrt 2 : ℝ) : ℂ) * sin ((π : ℂ) * p) * E ^ 2) * h5
    - (((Real.sqrt 2 : ℝ) : ℂ) * exp ((π / 8 : ℝ) * I) * (E - E ^ 3) / 2) * Complex.I_sq

/-- The closed form of the correction function (`riemann_siegel_first.tex`,
`cor:rsf_correction_closed`): `cos(2πp) Ψ(p) = cos(2π(p² − p − 1/16))`, so that
`Ψ(p) = cos(2π(p² − p − 1/16))/cos(2πp)` wherever the quotient is defined. -/
theorem cos_mul_correction (p : ℝ) :
    Real.cos (2 * π * p) * correction p = Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) := by
  have hG : exp (-((π / 8 : ℝ) * I)) * ((Real.sqrt 2 : ℂ) * exp ((5 * π / 8 : ℝ) * I))
      = (Real.sqrt 2 : ℂ) * I := by
    rw [show exp (-(((π / 8 : ℝ) : ℂ) * I)) * ((Real.sqrt 2 : ℂ) * exp (((5 * π / 8 : ℝ) : ℂ) * I))
        = (Real.sqrt 2 : ℂ) *
          (exp (-(((π / 8 : ℝ) : ℂ) * I)) * exp (((5 * π / 8 : ℝ) : ℂ) * I)) by ring,
      ← exp_add, show -(((π / 8 : ℝ) : ℂ) * I) + ((5 * π / 8 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by
        push_cast; ring, exp_pi_div_two_mul_I]
  have hQ : exp (-((π / 8 : ℝ) * I)) * exp (2 * (π : ℂ) * I * ((p : ℂ) ^ 2 - (p : ℂ)))
      = exp (((2 * π * (p ^ 2 - p - 1 / 16) : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  -- multiply the closed form by `e^{-iπ/8}`, in which the sine term becomes purely imaginary
  have key : 2 * ((Real.cos (2 * π * p) : ℝ) : ℂ) *
      (exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2))
      = exp (((2 * π * (p ^ 2 - p - 1 / 16) : ℝ) : ℂ) * I)
        + (Real.sqrt 2 : ℂ) * I * ((Real.sin (π * p) : ℝ) : ℂ) := by
    have h := two_mul_cos_mul_modelIntegral (p : ℂ)
    rw [show (2 : ℂ) * π * (p : ℂ) = ((2 * π * p : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      show ((π : ℂ)) * (p : ℂ) = ((π * p : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin] at h
    linear_combination exp (-((π / 8 : ℝ) * I)) * h + hQ +
      ((Real.sin (π * p) : ℝ) : ℂ) * hG
  -- the real part of the left side is `cos(2πp) Ψ(p)`, that of the sine term is zero
  have hL : (2 * ((Real.cos (2 * π * p) : ℝ) : ℂ) *
      (exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2))).re
      = Real.cos (2 * π * p) * correction p := by
    rw [show (2 : ℂ) * ((Real.cos (2 * π * p) : ℝ) : ℂ)
        = ((2 * Real.cos (2 * π * p) : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
      correction]
    ring
  have hR : (exp (((2 * π * (p ^ 2 - p - 1 / 16) : ℝ) : ℂ) * I)
      + (Real.sqrt 2 : ℂ) * I * ((Real.sin (π * p) : ℝ) : ℂ)).re
      = Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) := by
    rw [Complex.add_re, Complex.exp_ofReal_mul_I_re,
      show (Real.sqrt 2 : ℂ) * I * ((Real.sin (π * p) : ℝ) : ℂ)
        = ((Real.sqrt 2 * Real.sin (π * p) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [← hL, ← hR, key]

/-- The classical quotient form of `Ψ` is defined at every rational height: for rational
`q > 0` the Riemann–Siegel fractional part `p = √(q/2π) − ⌊√(q/2π)⌋₊` never lands on `1/4` or
`3/4`, so `cos(2πp) ≠ 0` and `cos_mul_correction` may be divided through. Indeed `cos(2πp) = 0`
forces `p = (2k+1)/4`, hence `√(q/2π) = M/4` is rational and `π = 8q/M²`, contradicting
`irrational_pi`. -/
theorem cos_two_pi_fract_sqrt_ne_zero (q : ℚ) (hq : 0 < q) :
    Real.cos (2 * Real.pi *
        (Real.sqrt ((q : ℝ) / (2 * Real.pi)) - ⌊Real.sqrt ((q : ℝ) / (2 * Real.pi))⌋₊)) ≠ 0 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set s : ℝ := Real.sqrt ((q : ℝ) / (2 * Real.pi)) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s ^ 2 = (q : ℝ) / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  intro hcos
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hfrac : 4 * (s - (⌊s⌋₊ : ℝ)) = 2 * (k : ℝ) + 1 := by
    refine mul_left_cancel₀ hpi0 ?_
    ring_nf
    ring_nf at hk
    linarith
  set M : ℤ := 4 * (⌊s⌋₊ : ℤ) + 2 * k + 1 with hMdef
  have hsM : s = (M : ℝ) / 4 := by
    have : (M : ℝ) = 4 * (⌊s⌋₊ : ℝ) + 2 * (k : ℝ) + 1 := by push_cast [hMdef]; ring
    rw [this]; linarith
  have hM0 : (M : ℝ) ≠ 0 := by
    intro h; rw [h] at hsM; simp at hsM; linarith
  have hpiRat : ((8 * q / (M : ℚ) ^ 2 : ℚ) : ℝ) = Real.pi := by
    have hMQ : ((M : ℚ) : ℝ) ^ 2 ≠ 0 := by push_cast; exact pow_ne_zero 2 hM0
    have h1 : (M : ℝ) ^ 2 / 16 = (q : ℝ) / (2 * Real.pi) := by rw [← hsq, hsM]; ring
    have h2 : 2 * Real.pi * ((M : ℝ) ^ 2 / 16) = (q : ℝ) := by rw [h1]; field_simp
    push_cast
    field_simp
    linarith [h2]
  exact irrational_pi ⟨8 * q / (M : ℚ) ^ 2, hpiRat⟩

/-- The correction function is bounded by `e^{π/4}` on the unit interval. -/
theorem abs_correction_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |correction p| ≤ Real.exp (π / 4) := by
  have hunit : ‖exp (-((π / 8 : ℝ) * I))‖ = 1 := by simp [Complex.norm_exp]
  have hre : |(exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2)).re|
      ≤ Real.exp (π * (1 / 2 - p) ^ 2) / 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hunit, one_mul]
    exact norm_modelIntegral_le p
  calc |correction p|
      = 2 * |(exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2)).re| := by
        rw [correction, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ Real.exp (π * (1 / 2 - p) ^ 2) := by linarith
    _ ≤ Real.exp (π / 4) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, mul_nonneg h0 (sub_nonneg.2 h1)])

/-- The third derivative of the correction function in terms of the model integral
(`riemann_siegel_first.tex`, `lem:rsf_moment_deriv`): `Ψ''' = 2 Re(e^{−iπ/8} M''')`. -/
theorem iteratedDeriv_three_correction (p : ℝ) :
    iteratedDeriv 3 correction p
      = 2 * (exp (-((π / 8 : ℝ) * I)) *
          iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)).re := by
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by simp
  have hM : Differentiable ℂ fun q : ℂ ↦ modelIntegral q (1 / 2) := by
    simpa only [modelMoment_zero] using
      differentiable_modelMoment 0 (by norm_num : (1 : ℝ) / 2 = (0 : ℤ) + 1 / 2)
  have hcorr : correction = fun x : ℝ ↦
      (2 * exp (-((π / 8 : ℝ) * I)) * modelIntegral (x : ℂ) (1 / 2)).re := by
    funext x
    rw [correction, mul_assoc, h2]
  rw [hcorr, (hM.const_mul (2 * exp (-((π / 8 : ℝ) * I)))).iteratedDeriv_re_of_complex 3 p,
    iteratedDeriv_const_mul_field, mul_assoc, h2]

/-- The linear Riemann–Siegel coefficient as a moment combination
(`riemann_siegel_first.tex`, `lem:rsf_c1`):
`C₁(p) = −Ψ'''(p)/(96π²) = 2 Re(e^{−iπ/8}(−N₁/2 − (2πi/3) N₃))`. -/
theorem neg_iteratedDeriv_three_correction_div_eq (p : ℝ) :
    -iteratedDeriv 3 correction p / (96 * π ^ 2)
      = 2 * (exp (-((π / 8 : ℝ) * I)) *
          (-(1 / 2) * modelMoment 1 (p : ℂ) (1 / 2)
            - 2 * π * I / 3 * modelMoment 3 (p : ℂ) (1 / 2))).re := by
  have hc : (96 : ℂ) * (π : ℂ) ^ 2 = ((96 * π ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [neg_half_modelMoment_one_sub_eq (p : ℂ) (by norm_num : (1 : ℝ) / 2 = (0 : ℤ) + 1 / 2),
    iteratedDeriv_three_correction p, hc,
    show exp (-((π / 8 : ℝ) * I)) *
        (-iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) /
          ((96 * π ^ 2 : ℝ) : ℂ))
      = -(exp (-((π / 8 : ℝ) * I)) *
          iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)) /
            ((96 * π ^ 2 : ℝ) : ℂ) by ring, Complex.div_ofReal_re, Complex.neg_re]
  ring

private noncomputable def modelCorrection (q : ℂ) : ℂ :=
  2 * exp (-((π / 8 : ℝ) * I)) * modelIntegral q (1 / 2)

private theorem differentiable_modelCorrection : Differentiable ℂ modelCorrection := by
  have hM : Differentiable ℂ fun q : ℂ ↦ modelIntegral q (1 / 2) := by
    simpa only [modelMoment_zero] using
      differentiable_modelMoment 0 (by norm_num : (1 : ℝ) / 2 = (0 : ℤ) + 1 / 2)
  exact hM.const_mul _

private theorem correction_eq_re : correction = fun x : ℝ ↦ (modelCorrection (x : ℂ)).re := by
  funext x
  have h2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by simp
  rw [correction, modelCorrection, mul_assoc, h2]

private theorem differentiable_iteratedDeriv_modelCorrection (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k modelCorrection) := by
  induction k with
  | zero => simpa using differentiable_modelCorrection
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Every iterated derivative of `Ψ` is differentiable: it is the real part along `ℝ` of the
corresponding derivative of an entire function. -/
theorem differentiable_iteratedDeriv_correction (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k correction) := by
  have hre : iteratedDeriv k (fun x : ℝ ↦ (modelCorrection (x : ℂ)).re)
      = fun x : ℝ ↦ (iteratedDeriv k modelCorrection (x : ℂ)).re :=
    funext fun x ↦ differentiable_modelCorrection.iteratedDeriv_re_of_complex k x
  rw [correction_eq_re, hre]
  exact fun x ↦
    ((differentiable_iteratedDeriv_modelCorrection k _).hasDerivAt.real_of_complex).differentiableAt

/-- `Ψ` is differentiable. -/
theorem differentiable_correction : Differentiable ℝ correction := by
  simpa using differentiable_iteratedDeriv_correction 0

private theorem hasDerivAt_iteratedDeriv_correction (k : ℕ) (p : ℝ) :
    HasDerivAt (iteratedDeriv k correction) (iteratedDeriv (k + 1) correction p) p := by
  rw [iteratedDeriv_succ]
  exact (differentiable_iteratedDeriv_correction k p).hasDerivAt

private theorem hasDerivAt_correction (p : ℝ) :
    HasDerivAt correction (iteratedDeriv 1 correction p) p := by
  simpa only [iteratedDeriv_zero] using hasDerivAt_iteratedDeriv_correction 0 p

private theorem hasDerivAt_deriv_correction (p : ℝ) :
    HasDerivAt (iteratedDeriv 1 correction) (iteratedDeriv 2 correction p) p :=
  hasDerivAt_iteratedDeriv_correction 1 p

/-- The angle `φ = 2π(p² − p − 1/16)` and its derivative, as a `HasDerivAt`. -/
private theorem hasDerivAt_phase (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 2 * π * (x ^ 2 - x - 1 / 16)) (2 * π * (2 * p - 1)) p := by
  have : HasDerivAt (fun x : ℝ ↦ x ^ 2 - x - 1 / 16) (2 * p - 1) p := by
    simpa using ((hasDerivAt_pow 2 p).sub (hasDerivAt_id p)).sub_const (1 / 16)
  simpa using this.const_mul (2 * π)

private theorem hasDerivAt_cos_two_pi (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (2 * π * x)) (-Real.sin (2 * π * p) * (2 * π)) p := by
  simpa using (((hasDerivAt_id p).const_mul (2 * π)).cos)

private theorem hasDerivAt_sin_two_pi (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (2 * π * x)) (Real.cos (2 * π * p) * (2 * π)) p := by
  simpa using (((hasDerivAt_id p).const_mul (2 * π)).sin)

/-! ### The product-form identities

`C·Ψ⁽ᵏ⁾ = …`, obtained by differentiating `cos_mul_correction` repeatedly. Each is a product-rule
step and holds for every `p`; the divided forms follow by `eq_div_iff` where `C ≠ 0`. -/

/-- `C·Ψ' = R₁ − C'·Ψ`. -/
theorem cos_mul_iteratedDeriv_one (p : ℝ) :
    Real.cos (2 * π * p) * iteratedDeriv 1 correction p
      = -Real.sin (2 * π * (p ^ 2 - p - 1 / 16)) * (2 * π * (2 * p - 1))
        - -Real.sin (2 * π * p) * (2 * π) * correction p := by
  have hprod : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * π * x) * correction x)
      (-Real.sin (2 * π * p) * (2 * π) * correction p
        + Real.cos (2 * π * p) * iteratedDeriv 1 correction p) p :=
    (hasDerivAt_cos_two_pi p).mul (hasDerivAt_correction p)
  have hfun : (fun x : ℝ ↦ Real.cos (2 * π * x) * correction x)
      = fun x : ℝ ↦ Real.cos (2 * π * (x ^ 2 - x - 1 / 16)) := funext cos_mul_correction
  rw [hfun] at hprod
  have hu := hprod.unique (hasDerivAt_phase p).cos
  linarith [hu]

/-- `C·Ψ'' = R₂ − 2C'·Ψ' − C''·Ψ`. -/
theorem cos_mul_iteratedDeriv_two (p : ℝ) :
    Real.cos (2 * π * p) * iteratedDeriv 2 correction p
      = (-Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) * ((2 * π * (2 * p - 1)) * (2 * π * (2 * p - 1)))
          - Real.sin (2 * π * (p ^ 2 - p - 1 / 16)) * (4 * π))
        - 2 * (-Real.sin (2 * π * p) * (2 * π)) * iteratedDeriv 1 correction p
        - -Real.cos (2 * π * p) * ((2 * π) * (2 * π)) * correction p := by
  have hL : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * π * x) * iteratedDeriv 1 correction x)
      (-Real.sin (2 * π * p) * (2 * π) * iteratedDeriv 1 correction p
        + Real.cos (2 * π * p) * iteratedDeriv 2 correction p) p :=
    (hasDerivAt_cos_two_pi p).mul (hasDerivAt_deriv_correction p)
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π * (2 * x - 1)) (2 * π * 2) p := by
    simpa using (((hasDerivAt_id p).const_mul 2).sub_const 1).const_mul (2 * π)
  have hA := (((hasDerivAt_phase p).sin).neg).mul hlin
  have hB := ((hasDerivAt_sin_two_pi p).neg.mul_const (2 * π)).mul (hasDerivAt_correction p)
  have hfun : (fun x : ℝ ↦ Real.cos (2 * π * x) * iteratedDeriv 1 correction x)
      = fun x : ℝ ↦ -Real.sin (2 * π * (x ^ 2 - x - 1 / 16)) * (2 * π * (2 * x - 1))
          - -Real.sin (2 * π * x) * (2 * π) * correction x :=
    funext cos_mul_iteratedDeriv_one
  rw [hfun] at hL
  have hu := hL.unique (hA.sub hB)
  simp only [Pi.neg_apply] at hu
  linear_combination hu

/-- `C · Ψ⁗₃ = R₃ − 3C'·Ψ'' − 3C''·Ψ' − C'''·Ψ`, the third-derivative product form. -/
theorem cos_mul_iteratedDeriv_three (p : ℝ) :
    Real.cos (2 * π * p) * iteratedDeriv 3 correction p
      = (-(-Real.sin (2 * π * (p ^ 2 - p - 1 / 16)) * (2 * π * (2 * p - 1)))
            * ((2 * π * (2 * p - 1)) * (2 * π * (2 * p - 1)))
          + -Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) * (2 * (2 * π * (2 * p - 1)) * (2 * π * 2))
          - Real.cos (2 * π * (p ^ 2 - p - 1 / 16)) * (2 * π * (2 * p - 1)) * (4 * π))
        - 2 * (-(Real.cos (2 * π * p) * (2 * π)) * (2 * π)) * iteratedDeriv 1 correction p
        - 3 * (-Real.sin (2 * π * p) * (2 * π)) * iteratedDeriv 2 correction p
        - (-(-Real.sin (2 * π * p) * (2 * π)) * ((2 * π) * (2 * π)) * correction p
            + -Real.cos (2 * π * p) * ((2 * π) * (2 * π)) * iteratedDeriv 1 correction p) := by
  have hphi := hasDerivAt_phase p
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * π * (2 * x - 1)) (2 * π * 2) p := by
    simpa using (((hasDerivAt_id p).const_mul 2).sub_const 1).const_mul (2 * π)
  have hsq : HasDerivAt (fun x : ℝ ↦ (2 * π * (2 * x - 1)) * (2 * π * (2 * x - 1)))
      (2 * π * 2 * (2 * π * (2 * p - 1)) + 2 * π * (2 * p - 1) * (2 * π * 2)) p :=
    hlin.mul hlin
  have hA := ((hphi.cos).neg).mul hsq
  have hB := (hphi.sin).mul_const (4 * π)
  have hD := (((hasDerivAt_sin_two_pi p).neg.mul_const (2 * π)).const_mul 2).mul
    (hasDerivAt_deriv_correction p)
  have hE := (((hasDerivAt_cos_two_pi p).neg).mul_const (((2 * π) * (2 * π)))).mul
    (hasDerivAt_correction p)
  have hL : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * π * x) * iteratedDeriv 2 correction x)
      (-Real.sin (2 * π * p) * (2 * π) * iteratedDeriv 2 correction p
        + Real.cos (2 * π * p) * iteratedDeriv 3 correction p) p :=
    (hasDerivAt_cos_two_pi p).mul (hasDerivAt_iteratedDeriv_correction 2 p)
  have hfun : (fun x : ℝ ↦ Real.cos (2 * π * x) * iteratedDeriv 2 correction x)
      = fun x : ℝ ↦
          (-Real.cos (2 * π * (x ^ 2 - x - 1 / 16))
                * ((2 * π * (2 * x - 1)) * (2 * π * (2 * x - 1)))
              - Real.sin (2 * π * (x ^ 2 - x - 1 / 16)) * (4 * π))
            - 2 * (-Real.sin (2 * π * x) * (2 * π)) * iteratedDeriv 1 correction x
            - -Real.cos (2 * π * x) * ((2 * π) * (2 * π)) * correction x :=
    funext cos_mul_iteratedDeriv_two
  rw [hfun] at hL
  have hu := hL.unique (((hA.sub hB).sub hD).sub hE)
  simp only [Pi.neg_apply] at hu
  linear_combination hu

end Zeta.RiemannSiegel

end MercuriSource36

/- Source module Zeta.Analysis.Complex.Exponential. -/
section MercuriSource37

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Explicit bounds for the exponential

An unrestricted bound `‖z‖² e^{‖z‖}/2` for the quadratic Taylor remainder `exp z - 1 - z`, and two
numerical values of `exp`. Mathlib's `Complex.norm_exp_sub_one_sub_id_le` needs `‖z‖ ≤ 1`, and
`Complex.norm_exp_sub_sum_le_norm_mul_exp` loses the factor `1/2`, which the Riemann–Siegel saddle
estimate (`riemann_siegel_first.tex`, `lem:rsf_inner_sharp`) cannot afford.

## Main results

* `Real.exp_sub_one_sub_id_le`: `e^r - 1 - r ≤ (r²/2) e^r` for `r ≥ 0`;
* `Complex.norm_exp_sub_one_sub_id_le'`: `‖e^z - 1 - z‖ ≤ (‖z‖²/2) e^{‖z‖}`, for every `z`;
* `Real.exp_pi_div_four_le`, `Real.exp_half_add_pi_div_three_le`: `e^{π/4} ≤ 11/5` and
  `e^{1/2 + π/3} ≤ 47/10`.
-/

open scoped Nat Real

namespace Real

private theorem hasDerivAt_sq_div_two_sub_one_add_exp_neg_mul (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - 1 + exp (-y) * (1 + y)) (x - x * exp (-x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ exp (-y)) (-exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h3 : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  rw [show x - x * exp (-x) = x + (-exp (-x) * (1 + x) + exp (-x) * 1) by ring]
  exact (h1.sub_const 1).add (h2.mul h3)

/-- The quadratic Taylor remainder of the real exponential: `e^r - 1 - r ≤ (r²/2) e^r` for
`r ≥ 0`. -/
theorem exp_sub_one_sub_id_le {r : ℝ} (hr : 0 ≤ r) : exp r - 1 - r ≤ r ^ 2 / 2 * exp r := by
  have hd := hasDerivAt_sq_div_two_sub_one_add_exp_neg_mul
  have hmono : MonotoneOn (fun y : ℝ ↦ y ^ 2 / 2 - 1 + exp (-y) * (1 + y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have hx0 : (0 : ℝ) < x := hx
    nlinarith [exp_le_one_iff.2 (neg_nonpos.2 hx0.le)]
  have hkey : 0 ≤ r ^ 2 / 2 - 1 + exp (-r) * (1 + r) := by
    simpa using hmono Set.self_mem_Ici hr hr
  have he : exp (-r) * exp r = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : 0 ≤ (r ^ 2 / 2 - 1 + exp (-r) * (1 + r)) * exp r := mul_nonneg hkey (exp_pos r).le
  have h3 : (r ^ 2 / 2 - 1 + exp (-r) * (1 + r)) * exp r
      = r ^ 2 / 2 * exp r - exp r + (1 + r) := by linear_combination (1 + r) * he
  rw [h3] at h2
  linarith

/-- An explicit upper bound for `e^{π/4}`. -/
theorem exp_pi_div_four_le : exp (π / 4) ≤ 11 / 5 := by
  have h : π / 4 ≤ 0.7854 := by linarith [pi_lt_d4]
  refine (exp_le_exp.2 h).trans ?_
  refine (exp_bound' (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- An explicit upper bound for `e^{1/2 + π/3}`. -/
theorem exp_half_add_pi_div_three_le : exp (1 / 2 + π / 3) ≤ 47 / 10 := by
  -- `1/2 + π/3 ≤ 1.5472 = 4 · 0.3868`, and the quartic power keeps `exp_bound'` inside its
  -- radius of validity: `1.4723 ^ 4 = 4.6988 ≤ 4.7`
  have h : 1 / 2 + π / 3 ≤ (4 : ℕ) * 0.3868 := by push_cast; linarith [pi_lt_d4]
  have hb : exp 0.3868 ≤ 1.4723 := by
    refine (exp_bound' (by norm_num) (by norm_num) (n := 6) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc exp (1 / 2 + π / 3) ≤ exp ((4 : ℕ) * 0.3868) := exp_le_exp.2 h
    _ = exp 0.3868 ^ 4 := exp_nat_mul _ 4
    _ ≤ 1.4723 ^ 4 := pow_le_pow_left₀ (exp_pos _).le hb 4
    _ ≤ 47 / 10 := by norm_num

end Real

namespace Complex

/-- The quadratic Taylor remainder of the complex exponential, for every `z`. -/
theorem norm_exp_sub_one_sub_id_le' (z : ℂ) : ‖exp z - 1 - z‖ ≤ ‖z‖ ^ 2 / 2 * Real.exp ‖z‖ := by
  have h := norm_exp_sub_sum_le_exp_norm_sub_sum z 2
  have hz : ∑ m ∈ Finset.range 2, z ^ m / (m ! : ℂ) = 1 + z := by
    simp [Finset.sum_range_succ]
  have hr : ∑ m ∈ Finset.range 2, ‖z‖ ^ m / (m ! : ℝ) = 1 + ‖z‖ := by
    simp [Finset.sum_range_succ]
  rw [hz, hr] at h
  rw [sub_sub]
  refine h.trans ?_
  linarith [Real.exp_sub_one_sub_id_le (norm_nonneg z)]

end Complex

end MercuriSource37

/- Source module Zeta.RiemannSiegel.Linear. -/
section MercuriSource38

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The linear Riemann–Siegel coefficient, and the explicit bounds it needs

The sharp first-order estimate of `riemann_siegel_first.tex`, `sec:rsf_sharp`, retains the next
classical coefficient `C₁(p) = −Ψ'''(p)/(96π²)`. This file defines `C₁` through the moments `N₁`
and `N₃`, the form in which it appears in the estimate, and collects the four explicit numerical
bounds that the estimate uses: on `M`, on `Ψ`, on `M'''` and on `Ψ'''`.

The first-order formula uses the bounds on `M` and on `M'''` as well as those on `Ψ` and on `C₁`:
the phase swap there multiplies a complex modulus, and `|Ψ| ≤ 2|M|` bounds it in the wrong
direction.

All four are restricted to `p ∈ [0, 1]`: every majorant below carries a factor `e^{πc²}` with
`c = 1/2 − p`, which is unbounded in `p`, and the estimate uses only `p = √T − ν ∈ [0, 1)`.

The proved bound `|Ψ'''| ≤ 1220` is far above the true value, about `28.99`. `Ψ'''` is small by
oscillatory cancellation inside `∫ e^{2πiy²}`, which a bound through `‖∫ ·‖ ≤ ∫ ‖·‖` cannot detect
(`riemann_siegel_first.tex`, `rem:rsf_psi3_refuted`).

## Main results

* `Zeta.RiemannSiegel.norm_modelIntegral_le'`, `Zeta.RiemannSiegel.abs_correction_le'`:
  `|M(p)| ≤ 11/10` and `|Ψ(p)| ≤ 11/5` on the unit interval;
* `Zeta.RiemannSiegel.norm_iteratedDeriv_three_modelIntegral_le`:
  `|M'''(p)| ≤ √2 e^{π/4}(20π + 10π² + π³)` on the unit interval, and
  `Zeta.RiemannSiegel.norm_iteratedDeriv_three_modelIntegral_le'`, its numerical form `≤ 610`;
* `Zeta.RiemannSiegel.abs_iteratedDeriv_three_correction_le`: `|Ψ'''(p)| ≤ 1220`;
* `Zeta.RiemannSiegel.correctionLinear`: the coefficient `C₁`, with
  `Zeta.RiemannSiegel.correctionLinear_eq` identifying it with `−Ψ'''/(96π²)` and
  `Zeta.RiemannSiegel.abs_correctionLinear_le` bounding it by `13/10`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The model integral is bounded by `11/10` on the unit interval. -/
theorem norm_modelIntegral_le' {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ‖modelIntegral (p : ℂ) (1 / 2)‖ ≤ 11 / 10 := by
  refine (norm_modelIntegral_le p).trans ?_
  have hexp : Real.exp (π * (1 / 2 - p) ^ 2) ≤ Real.exp (π / 4) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, mul_nonneg h0 (sub_nonneg.2 h1)])
  linarith [Real.exp_pi_div_four_le]

/-- The correction function is bounded by `11/5` on the unit interval. -/
theorem abs_correction_le' {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : |correction p| ≤ 11 / 5 :=
  (abs_correction_le h0 h1).trans Real.exp_pi_div_four_le

/-- A weighted model moment is bounded by the corresponding Gaussian moments, once its weight
`‖v − p‖ ^ n` is dominated by a cubic in the centred contour parameter. -/
private theorem norm_modelMoment_le_of_norm_pow_le (n : ℕ) (p C₀ C₁ C₂ C₃ : ℝ)
    (hpt : ∀ w : ℝ, ‖line (1 / 2) w - (p : ℂ)‖ ^ n
      ≤ C₀ + C₁ * |w + (1 / 2 - p) / 2| + C₂ * (w + (1 / 2 - p) / 2) ^ 2
        + C₃ * |w + (1 / 2 - p) / 2| ^ 3) :
    ‖modelMoment n (p : ℂ) (1 / 2)‖
      ≤ Real.exp (π * (1 / 2 - p) ^ 2) *
        (C₀ / 2 + C₁ / (4 * π) + C₂ / (16 * π) + C₃ / (16 * π ^ 2)) := by
  have ha : (1 : ℝ) / 2 = (0 : ℤ) + 1 / 2 := by norm_num
  have hb : (0 : ℝ) < 4 * π := by positivity
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hsqrt : Real.sqrt (π / (4 * π)) = 1 / 2 := by
    rw [show π / (4 * π) = (1 / 2 : ℝ) ^ 2 by rw [div_eq_iff (by positivity)]; ring,
      Real.sqrt_sq (by norm_num)]
  have hmajint : Integrable fun w : ℝ ↦ Real.exp (π * (1 / 2 - p) ^ 2) *
      (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
        (C₀ + C₁ * |w + (1 / 2 - p) / 2| + C₂ * (w + (1 / 2 - p) / 2) ^ 2
          + C₃ * |w + (1 / 2 - p) / 2| ^ 3)) :=
    ((integrable_exp_neg_mul_sq_mul_poly hb C₀ C₁ C₂ C₃).comp_add_right
      ((1 / 2 - p) / 2)).const_mul _
  have hlhs : Integrable fun w : ℝ ↦
      Real.sqrt 2 * ‖modelMomentIntegrand n (p : ℂ) (1 / 2) w‖ :=
    (integrable_modelMomentIntegrand n (p : ℂ) ha).norm.const_mul _
  have hstep : ∀ w : ℝ, Real.sqrt 2 * ‖modelMomentIntegrand n (p : ℂ) (1 / 2) w‖
      ≤ Real.exp (π * (1 / 2 - p) ^ 2) *
        (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
          (C₀ + C₁ * |w + (1 / 2 - p) / 2| + C₂ * (w + (1 / 2 - p) / 2) ^ 2
            + C₃ * |w + (1 / 2 - p) / 2| ^ 3)) := by
    intro w
    calc Real.sqrt 2 * ‖modelMomentIntegrand n (p : ℂ) (1 / 2) w‖
        = ‖line (1 / 2) w - (p : ℂ)‖ ^ n *
            (Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖) := by
          rw [modelMomentIntegrand, norm_mul, norm_pow]; ring
      _ ≤ ‖line (1 / 2) w - (p : ℂ)‖ ^ n *
            ‖exp (2 * π * I * (line (1 / 2) w - (p : ℂ)) ^ 2)‖ := by
          gcongr
          exact (le_div_iff₀' (Real.sqrt_pos.2 two_pos)).mp (norm_modelIntegrand_le (p : ℂ) ha w)
      _ ≤ (C₀ + C₁ * |w + (1 / 2 - p) / 2| + C₂ * (w + (1 / 2 - p) / 2) ^ 2
            + C₃ * |w + (1 / 2 - p) / 2| ^ 3) *
            (Real.exp (π * (1 / 2 - p) ^ 2) *
              Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2)) := by
          rw [norm_exp_two_pi_mul_I_mul_line_sub_sq]
          gcongr
          exact hpt w
      _ = _ := by ring
  calc ‖modelMoment n (p : ℂ) (1 / 2)‖
      ≤ Real.sqrt 2 * ∫ w : ℝ, ‖modelMomentIntegrand n (p : ℂ) (1 / 2) w‖ := by
        rw [modelMoment]; exact norm_one_add_I_mul_integral_le _
    _ = ∫ w : ℝ, Real.sqrt 2 * ‖modelMomentIntegrand n (p : ℂ) (1 / 2) w‖ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ w : ℝ, Real.exp (π * (1 / 2 - p) ^ 2) *
          (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
            (C₀ + C₁ * |w + (1 / 2 - p) / 2| + C₂ * (w + (1 / 2 - p) / 2) ^ 2
              + C₃ * |w + (1 / 2 - p) / 2| ^ 3)) := integral_mono hlhs hmajint hstep
    _ = Real.exp (π * (1 / 2 - p) ^ 2) * ∫ u : ℝ, Real.exp (-(4 * π) * u ^ 2) *
          (C₀ + C₁ * |u| + C₂ * u ^ 2 + C₃ * |u| ^ 3) := by
        rw [integral_const_mul]
        exact congrArg _ (integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(4 * π) * u ^ 2) *
          (C₀ + C₁ * |u| + C₂ * u ^ 2 + C₃ * |u| ^ 3)) ((1 / 2 - p) / 2))
    _ = _ := by
        rw [integral_exp_neg_mul_sq_mul_poly hb, hsqrt]
        field_simp
        ring

/-- A Gaussian bound for the first moment `N₁` on the unit interval. -/
private theorem norm_modelMoment_one_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ‖modelMoment 1 (p : ℂ) (1 / 2)‖
      ≤ Real.exp (π * (1 / 2 - p) ^ 2) * (Real.sqrt 2 * (1 / 8 + 1 / (4 * π))) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine (norm_modelMoment_le_of_norm_pow_le 1 p (Real.sqrt 2 / 4) (Real.sqrt 2) 0 0
    fun w ↦ ?_).trans_eq ?_
  · have hc : |1 / 2 - p| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hle := norm_line_sub_ofReal_le' (1 / 2) w p
    rw [pow_one]
    nlinarith [Real.sqrt_nonneg 2, abs_nonneg (w + (1 / 2 - p) / 2)]
  · field_simp
    ring

/-- A Gaussian bound for the third moment `N₃` on the unit interval. -/
private theorem norm_modelMoment_three_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ‖modelMoment 3 (p : ℂ) (1 / 2)‖
      ≤ Real.exp (π * (1 / 2 - p) ^ 2) *
        (Real.sqrt 2 * (1 / 64 + 1 / (16 * π) + 1 / (8 * π ^ 2))) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  refine (norm_modelMoment_le_of_norm_pow_le 3 p (Real.sqrt 2 / 32) (Real.sqrt 2 / 8)
    (Real.sqrt 2 / 2) (2 * Real.sqrt 2) fun w ↦ ?_).trans_eq ?_
  · set X := |w + (1 / 2 - p) / 2| with hX
    have hXsq : X ^ 2 = (w + (1 / 2 - p) / 2) ^ 2 := by rw [hX]; exact sq_abs _
    have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hc : |1 / 2 - p| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hc2 : (1 / 2 - p) ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg (1 / 2 - p), sq_abs (1 / 2 - p)]
    have hY0 : (0 : ℝ) ≤ ‖line (1 / 2) w - (p : ℂ)‖ := norm_nonneg _
    have hYsq : ‖line (1 / 2) w - (p : ℂ)‖ ^ 2 = 2 * X ^ 2 + (1 / 2 - p) ^ 2 / 2 := by
      rw [norm_line_sub_ofReal_sq, hXsq]
    have hYle : ‖line (1 / 2) w - (p : ℂ)‖ ≤ Real.sqrt 2 * (X + 1 / 4) := by
      have hle := norm_line_sub_ofReal_le' (1 / 2) w p
      nlinarith
    calc ‖line (1 / 2) w - (p : ℂ)‖ ^ 3
        = ‖line (1 / 2) w - (p : ℂ)‖ ^ 2 * ‖line (1 / 2) w - (p : ℂ)‖ := by ring
      _ ≤ (2 * X ^ 2 + 1 / 8) * (Real.sqrt 2 * (X + 1 / 4)) := by
          rw [hYsq]
          exact mul_le_mul (by linarith) hYle hY0 (by positivity)
      _ = Real.sqrt 2 / 32 + Real.sqrt 2 / 8 * X + Real.sqrt 2 / 2 * X ^ 2
            + 2 * Real.sqrt 2 * X ^ 3 := by ring
      _ = _ := by rw [← hXsq]
  · field_simp
    ring

/-- The third derivative of the model integral is bounded on the unit interval
(`riemann_siegel_first.tex`, `lem:rsf_psi3`). -/
theorem norm_iteratedDeriv_three_modelIntegral_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ‖iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖
      ≤ Real.sqrt 2 * Real.exp (π / 4) * (20 * π + 10 * π ^ 2 + π ^ 3) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hπ' : π ≠ 0 := hπ.ne'
  have hexp : Real.exp (π * (1 / 2 - p) ^ 2) ≤ Real.exp (π / 4) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)])
  rw [iteratedDeriv_three_modelIntegral (p : ℂ) (by norm_num : (1 : ℝ) / 2 = (0 : ℤ) + 1 / 2)]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hπ, Complex.norm_I, mul_one]
  calc 48 * π ^ 2 * ‖modelMoment 1 (p : ℂ) (1 / 2)‖
        + 64 * π ^ 3 * ‖modelMoment 3 (p : ℂ) (1 / 2)‖
      ≤ 48 * π ^ 2 * (Real.exp (π * (1 / 2 - p) ^ 2) * (Real.sqrt 2 * (1 / 8 + 1 / (4 * π))))
          + 64 * π ^ 3 * (Real.exp (π * (1 / 2 - p) ^ 2) *
            (Real.sqrt 2 * (1 / 64 + 1 / (16 * π) + 1 / (8 * π ^ 2)))) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_modelMoment_one_le h0 h1) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_modelMoment_three_le h0 h1) (by positivity))
    _ = Real.exp (π * (1 / 2 - p) ^ 2) * (Real.sqrt 2 * (20 * π + 10 * π ^ 2 + π ^ 3)) := by
        field_simp
        ring
    _ ≤ Real.exp (π / 4) * (Real.sqrt 2 * (20 * π + 10 * π ^ 2 + π ^ 3)) := by
        gcongr
    _ = Real.sqrt 2 * Real.exp (π / 4) * (20 * π + 10 * π ^ 2 + π ^ 3) := by ring

/-- The third derivative of the model integral is bounded by `610` on the unit interval. -/
theorem norm_iteratedDeriv_three_modelIntegral_le' {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ‖iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖ ≤ 610 := by
  refine (norm_iteratedDeriv_three_modelIntegral_le h0 h1).trans ?_
  have hs2 : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hK : 20 * π + 10 * π ^ 2 + π ^ 3 ≤ 193 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  calc Real.sqrt 2 * Real.exp (π / 4) * (20 * π + 10 * π ^ 2 + π ^ 3)
      ≤ 1.415 * (11 / 5) * 193 :=
        mul_le_mul (mul_le_mul hs2 Real.exp_pi_div_four_le (Real.exp_pos _).le (by norm_num)) hK
          (by positivity) (by norm_num)
    _ ≤ 610 := by norm_num

/-- The third derivative of the correction function is bounded by `1220` on the unit interval
(`riemann_siegel_first.tex`, `lem:rsf_psi3`). -/
theorem abs_iteratedDeriv_three_correction_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |iteratedDeriv 3 correction p| ≤ 1220 := by
  have hunit : ‖exp (-((π / 8 : ℝ) * I))‖ = 1 := by simp [Complex.norm_exp]
  rw [iteratedDeriv_three_correction p, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |(exp (-((π / 8 : ℝ) * I)) *
          iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)).re|
      ≤ 2 * ‖exp (-((π / 8 : ℝ) * I)) *
          iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖ := by
        gcongr
        exact Complex.abs_re_le_norm _
    _ = 2 * ‖iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖ := by
        rw [norm_mul, hunit, one_mul]
    _ ≤ 2 * 610 := by
        gcongr
        exact norm_iteratedDeriv_three_modelIntegral_le' h0 h1
    _ = 1220 := by norm_num

/-- The linear coefficient is the classical one: `C₁(p) = −Ψ'''(p)/(96π²)`. -/
theorem correctionLinear_eq (p : ℝ) :
    correctionLinear p = -iteratedDeriv 3 correction p / (96 * π ^ 2) :=
  (neg_iteratedDeriv_three_correction_div_eq p).symm

/-- The linear coefficient is bounded by `13/10` on the unit interval. -/
theorem abs_correctionLinear_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    |correctionLinear p| ≤ 13 / 10 := by
  have hpos : (0 : ℝ) < 96 * π ^ 2 := by positivity
  rw [correctionLinear_eq, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith [abs_iteratedDeriv_three_correction_le h0 h1, Real.pi_gt_d2, Real.pi_pos]

end Zeta.RiemannSiegel

end MercuriSource38

/- Source module Zeta.RiemannSiegel.Saddle. -/
section MercuriSource39

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The saddle-point reduction of the Riemann–Siegel integral

The Riemann–Siegel contour integral `I(s, a)` of `Zeta.RiemannSiegel.contourIntegral` is taken over
the line `L(a)` with `a = ν + 1/2`, `ν = ⌊√T⌋`, `T = t/2π`, which passes within `1/2` of the saddle
`√T` of the integrand. Writing `p = √T - ν` and `v = x - ν`, the substitution `x ↦ x - ν` carries
`L(a)` onto `L(1/2)`, the contour of the model integral `M(p)` of
`Zeta.RiemannSiegel.modelIntegral`, and the true integrand becomes the model integrand times
`e^Δ`, where

`Δ(x) = iπx² - s Log x + (log T)/4 + i(ϑ(t) + π/8) - 2πi(x - √T)²`

is the **saddle discrepancy** (`riemann_siegel_first.tex`, `def:rsf_discrepancy`). Since `Δ` is
*defined* as this difference of logarithms, the factorisation
`Zeta.RiemannSiegel.integrand_eq_modelFun_mul` is exact and unconditional; all the analytic content
of the chapter is then the single statement that `Δ` is small, which is what makes `√T` a saddle:
the terms of `Δ` linear in `x - √T` cancel, leaving
`Δ = -½ log (1 + u) - 2πiT (log (1 + u) - u + u²/2)` with `u = (x - √T)/√T`, hence
`|Δ| ≲ |x - √T|³/√T`.

## Main results

* `Zeta.RiemannSiegel.norm_modelIntegrand_le_exp_neg_mul_sq`: the Gaussian majorant for the model
  integrand along `L(½)`;
* `Zeta.RiemannSiegel.leadingTheta`: the leading Stirling phase `ϑ(t)`;
* `Zeta.RiemannSiegel.saddleDiscrepancy`, `Zeta.RiemannSiegel.saddleFactor`: the discrepancy `Δ` and
  the constant `(-1)^ν T^{-1/4} e^{-i(ϑ + π/8)}` accompanying it;
* `Zeta.RiemannSiegel.integrand_eq_modelFun_mul`: the exact factorisation of the integrand;
* `Zeta.RiemannSiegel.norm_modelIntegrand_mul_exp_saddleDiscrepancy`: the modulus of the
  renormalised integrand;
* `Zeta.RiemannSiegel.contourIntegral_eq_modelIntegrand_mul`,
  `Zeta.RiemannSiegel.contourIntegral_sub_mul_modelIntegral`: its integrated forms, the second
  isolating the error `I(s, a) - saddleFactor * M(p)`;
* `Zeta.RiemannSiegel.saddleDiscrepancy_eq_log_sub_logTaylor`,
  `Zeta.RiemannSiegel.saddleDiscrepancy_eq_tsum`: the two forms of the series expansion of `Δ`;
* `Zeta.RiemannSiegel.norm_saddleDiscrepancy_le`: the explicit bound
  `|Δ| ≤ (|y| + 4π|y|³/3)/√T` for `|y| ≤ √T/2`, `y = x - √T`;
* `Zeta.RiemannSiegel.saddleLinear`, `Zeta.RiemannSiegel.norm_saddleLinear_le`,
  `Zeta.RiemannSiegel.norm_saddleDiscrepancy_sub_linear_le`: the polynomial
  `P₁(y) = -y/2 - 2πiy³/3` carrying the `T^{-1/2}` term of `Δ`, its modulus
  `|P₁(y)| ≤ |y|/2 + 2π|y|³/3`, and the resulting `|Δ - P₁(y)/√T| ≤ (|y|²/2 + π|y|⁴)/T`;
* `Zeta.RiemannSiegel.norm_saddleDiscrepancy_le'`,
  `Zeta.RiemannSiegel.exp_norm_saddleDiscrepancy_mul_exp_le`: the bound `|Δ| ≤ ½ + 2π|y|²/3` and
  the exponent budget it buys, `e^{|Δ|}e^{-2π|y|²} ≤ e^{1/2}e^{-4π|y|²/3}`.

`saddleLinear` and `exp_norm_saddleDiscrepancy_mul_exp_le` are what the sharp first-order estimate
of `sec:rsf_sharp` runs on: it evaluates the `T^{-1/2}` term exactly, and integrates the
remainder against the narrowed Gaussian `e^{-4π|y|²/3}` that survives `e^{|Δ|}`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- **The Gaussian majorant for the model integrand along `L(½)`**: `|m_p| ≤ e^{π/4}e^{-4πξ²}/√2`
in the centred parameter `ξ = w + (½ - p)/2`, whenever the fractional part `p` lies within `½` of
the contour. -/
theorem norm_modelIntegrand_le_exp_neg_mul_sq {p : ℝ} (hκ : |1 / 2 - p| ≤ 1 / 2) (w : ℝ) :
    ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ Real.exp (π / 4) * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) / Real.sqrt 2 := by
  refine (norm_modelIntegrand_le (p : ℂ) (by norm_num : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2) w).trans ?_
  rw [norm_exp_two_pi_mul_I_mul_line_sub_sq p w,
    div_le_div_iff_of_pos_right (Real.sqrt_pos.2 two_pos)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (by nlinarith [Real.pi_pos, sq_le_sq' (abs_le.1 hκ).1 (abs_le.1 hκ).2])) (Real.exp_nonneg _)

/-- The **leading Stirling phase** `ϑ(t) = (t/2) log (t/2π) - t/2 - π/8`, the leading term of the
Riemann–Siegel theta function `Real.riemannSiegelTheta`. -/
noncomputable def leadingTheta (t : ℝ) : ℝ :=
  t / 2 * Real.log (t / (2 * π)) - t / 2 - π / 8

/-- **The leading phase, shorn of its constant term**, `T = t/2π`. -/
theorem leadingTheta_add_pi_div_eight (t : ℝ) :
    leadingTheta t + π / 8 = π * (t / (2 * π)) * (Real.log (t / (2 * π)) - 1) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [leadingTheta]
  field_simp
  ring

/-- The **saddle discrepancy**
`Δ(x) = iπx² - s Log x + (log T)/4 + i(ϑ(t) + π/8) - 2πi(x - √T)²`,
the logarithm of the ratio of the Riemann–Siegel integrand `Zeta.RiemannSiegel.integrand` at
`s = ½ + it` to its Gaussian model at the saddle `√T`, `T = t/2π`. The logarithm is the branch
`Zeta.RiemannSiegel.slantLog` adapted to the contour. -/
noncomputable def saddleDiscrepancy (t : ℝ) (x : ℂ) : ℂ :=
  π * I * x ^ 2 - (1 / 2 + t * I) * slantLog x + (Real.log (t / (2 * π)) : ℂ) / 4
    + I * ((leadingTheta t : ℂ) + π / 8)
    - 2 * π * I * (x - (Real.sqrt (t / (2 * π)) : ℂ)) ^ 2

/-- The **saddle factor** `(-1)^ν T^{-1/4} e^{-i(ϑ(t) + π/8)}` with `T = t/2π`, the constant of
modulus `T^{-1/4}` relating the Riemann–Siegel integral to the model integral. -/
noncomputable def saddleFactor (t : ℝ) (ν : ℕ) : ℂ :=
  (-1) ^ ν * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ)
    * exp (-(I * ((leadingTheta t : ℂ) + π / 8)))

theorem saddleFactor_ne_zero {t : ℝ} (ht : 0 < t) (ν : ℕ) : saddleFactor t ν ≠ 0 := by
  have hT0 : 0 < t / (2 * π) := by positivity
  rw [saddleFactor]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (exp_ne_zero _)
  exact_mod_cast (Real.rpow_pos_of_pos hT0 _).ne'

/-- **The modulus of the saddle factor**, `T = t/2π`. -/
theorem norm_saddleFactor {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    ‖saddleFactor t ν‖ = (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  have hT0 : 0 < t / (2 * π) := by positivity
  rw [saddleFactor, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hT0 _)]
  simp

/-- **The exact factorisation of the Riemann–Siegel integrand**: with `T = t/2π`, `p = √T - ν` and
`v = x - ν`, the integrand at `s = ½ + it` is `e^Δ` times the model integrand at `v`. -/
theorem integrand_eq_modelFun_mul {t : ℝ} (ht : 0 < t) (ν : ℕ) {x : ℂ} (hx : x ≠ 0) :
    integrand (1 / 2 + t * I) x
      = saddleFactor t ν * modelFun ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (x - ν)
        * exp (saddleDiscrepancy t x) := by
  have hT0 : 0 < t / (2 * π) := by positivity
  have hinv : ((-1 : ℂ) ^ ν)⁻¹ = (-1) ^ ν := by rw [← inv_pow, inv_neg_one]
  have hdiv : ∀ E : ℂ, E / (2 * I * ((-1 : ℂ) ^ ν * Complex.sin (π * (x - ν))))
      = (-1) ^ ν * (E / (2 * I * Complex.sin (π * (x - ν)))) := fun E ↦ by
    rw [show (2 : ℂ) * I * ((-1 : ℂ) ^ ν * Complex.sin (π * (x - ν)))
        = (-1 : ℂ) ^ ν * (2 * I * Complex.sin (π * (x - ν))) by ring,
      div_mul_eq_div_div_swap, div_eq_mul_inv, hinv, mul_comm]
  -- the kernel's denominator is antiperiodic
  have hsin : Complex.sin (π * x) = (-1) ^ ν * Complex.sin (π * (x - ν)) := by
    rw [show ((π : ℂ) * x) = π * (x - ν) + ν * π by ring]
    exact Complex.sin_antiperiodic.add_nat_mul_eq ν
  have hrpow : (((t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
      = exp (-((Real.log (t / (2 * π)) : ℂ) / 4)) := by
    rw [Real.rpow_def_of_pos hT0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  -- the numerators, where the whole content of the identity sits
  have hnum : exp (-(1 / 2 + (t : ℂ) * I) * slantLog x) * exp ((π : ℂ) * I * x ^ 2)
      = exp (-((Real.log (t / (2 * π)) : ℂ) / 4)) * exp (-(I * ((leadingTheta t : ℂ) + π / 8)))
        * exp (2 * π * I * (x - (Real.sqrt (t / (2 * π)) : ℂ)) ^ 2)
        * exp (saddleDiscrepancy t x) := by
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, saddleDiscrepancy]
    congr 1
    ring
  rw [integrand, kernel_eq_div_two_mul_I_mul_sin, slantCpow_eq_exp_mul_slantLog hx,
    modelFun_eq_div_two_mul_I_mul_sin, hsin, saddleFactor, hrpow,
    show ((x - (ν : ℂ)) - ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ))
      = x - (Real.sqrt (t / (2 * π)) : ℂ) by push_cast; ring, hdiv]
  linear_combination ((-1 : ℂ) ^ ν / (2 * I * Complex.sin (π * (x - ν)))) * hnum

/-- **The contour of the model integral is the contour of the Riemann-Siegel integral translated
by `ν`**: recentring `L(ν + ½)` at `S` is recentring `L(½)` at `p = S - ν`. -/
theorem line_sub_ofReal_sub {ν : ℕ} {S p : ℝ} (hp : p = S - ν) (w : ℝ) :
    line ((ν : ℝ) + 1 / 2) w - (S : ℂ) = line (1 / 2) w - (p : ℂ) := by
  rw [hp, line, line]
  push_cast
  ring

/-- **The factorisation along the contour** `L(ν + ½)`, which the substitution `x ↦ x - ν` carries
onto the contour `L(½)` of the model integral. -/
theorem contourIntegrand_eq_modelIntegrand_mul {t : ℝ} (ht : 0 < t) (ν : ℕ) (w : ℝ) :
    contourIntegrand (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) w
      = saddleFactor t ν
        * (modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))) := by
  have hline : line ((ν : ℝ) + 1 / 2) w - (ν : ℂ) = line (1 / 2) w := by
    simpa using line_sub_ofReal_sub (S := (ν : ℝ)) (p := 0) (by ring) w
  have hx0 : line ((ν : ℝ) + 1 / 2) w ≠ 0 := line_ne_zero (by positivity) w
  rw [contourIntegrand, integrand_eq_modelFun_mul ht ν hx0, modelIntegrand, hline]
  ring

/-- **The renormalised integrand**: along `L(ν + ½)` the model integrand against `e^Δ` is the
Riemann–Siegel integrand divided by the modulus `T^{-1/4}` of the saddle factor. -/
theorem norm_modelIntegrand_mul_exp_saddleDiscrepancy {t : ℝ} (ht : 0 < t) (ν : ℕ) (w : ℝ) :
    ‖modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
        * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))‖
      = ‖contourIntegrand (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) w‖
          / (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  have hR0 : (t / (2 * π)) ^ (-(1 / 4) : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [contourIntegrand_eq_modelIntegrand_mul ht ν w, norm_mul (saddleFactor t ν),
    norm_saddleFactor ht]
  field_simp

/-- **Absolute convergence of the perturbed model integral.** -/
theorem integrable_modelIntegrand_mul_exp_saddleDiscrepancy {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    Integrable fun w : ℝ ↦ modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
      * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) := by
  have hint : Integrable (contourIntegrand (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)) :=
    integrable_contourIntegrand _ (by positivity) (c := Real.sqrt 2 / 2) (by positivity)
      fun w ↦ norm_sin_pi_mul_line_ge (n := (ν : ℤ)) (by push_cast; ring) w
  refine (hint.const_mul (saddleFactor t ν)⁻¹).congr (.of_forall fun w ↦ ?_)
  change (saddleFactor t ν)⁻¹ * contourIntegrand (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) w = _
  rw [contourIntegrand_eq_modelIntegrand_mul ht ν w, ← mul_assoc,
    inv_mul_cancel₀ (saddleFactor_ne_zero ht ν), one_mul]

/-- **Absolute convergence of the perturbation of the model integral.** -/
theorem integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    Integrable fun w : ℝ ↦ modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1) := by
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  exact (((integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht ν).sub
    (integrable_modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ) hhalf)).congr
    (.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring))

/-- **The Riemann–Siegel contour integral as a perturbation of the model integral**
(`riemann_siegel_first.tex`, `lem:rsf_factor`). -/
theorem contourIntegral_eq_modelIntegrand_mul {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
      = saddleFactor t ν
        * ((1 + I) * ∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
            * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))) := by
  rw [contourIntegral]
  simp only [contourIntegrand_eq_modelIntegrand_mul ht ν]
  rw [integral_const_mul]
  ring

/-- **The error committed by replacing the integrand by its model at the saddle**
(`riemann_siegel_first.tex`, `lem:rsf_factor`, last display). -/
theorem contourIntegral_sub_mul_modelIntegral {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * modelIntegral ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2)
      = saddleFactor t ν
        * ((1 + I) * ∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
            * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) := by
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  have hsplit : (∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1))
      = (∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)))
        - ∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w := by
    simp only [mul_sub, mul_one]
    exact integral_sub (integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht ν)
      (integrable_modelIntegrand _ hhalf)
  rw [contourIntegral_eq_modelIntegrand_mul ht ν, modelIntegral, hsplit]
  ring

/-- The second Taylor polynomial of `log (1 + ·)`. -/
private theorem logTaylor_two (z : ℂ) : Complex.logTaylor 2 z = z := by
  simp [Complex.logTaylor_succ, Complex.logTaylor_zero]

/-- The third Taylor polynomial of `log (1 + ·)`. -/
private theorem logTaylor_three (z : ℂ) : Complex.logTaylor 3 z = z - z ^ 2 / 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Complex.logTaylor_succ, Pi.add_apply, logTaylor_two]
  push_cast
  ring

/-- The fourth Taylor polynomial of `log (1 + ·)`. -/
private theorem logTaylor_four (z : ℂ) : Complex.logTaylor 4 z = z - z ^ 2 / 2 + z ^ 3 / 3 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Complex.logTaylor_succ, Pi.add_apply, logTaylor_three]
  push_cast
  ring

/-- The tail of the logarithmic series past its `(n+1)`-st Taylor polynomial, on the disc of
radius `½`. -/
private theorem norm_log_sub_logTaylor_le_of_norm_le_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) (n : ℕ) :
    ‖Complex.log (1 + u) - Complex.logTaylor (n + 1) u‖ ≤ 2 * ‖u‖ ^ (n + 1) / (n + 1) := by
  have hu1 : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine (Complex.norm_log_sub_logTaylor_le n hu1).trans ?_
  calc ‖u‖ ^ (n + 1) * (1 - ‖u‖)⁻¹ / ((n : ℝ) + 1)
      ≤ ‖u‖ ^ (n + 1) * 2 / ((n : ℝ) + 1) := by gcongr
    _ = 2 * ‖u‖ ^ (n + 1) / ((n : ℝ) + 1) := by ring

/-- **The modulus of a saddle discrepancy in split form** `-A/2 - 2πiT·B`, the shape taken by `Δ`
and by `Δ - P₁(y)/√T` alike once the logarithm is expanded. -/
private theorem norm_neg_half_sub_two_pi_mul_I_mul_le {T α β : ℝ} (hT : 0 ≤ T) {A B : ℂ}
    (hA : ‖A‖ ≤ α) (hB : ‖B‖ ≤ β) :
    ‖-(1 / 2) * A - 2 * π * I * (T : ℂ) * B‖ ≤ 1 / 2 * α + 2 * π * T * β := by
  have hfac : ‖2 * (π : ℂ) * I * (T : ℂ)‖ = 2 * π * T := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hT]
  calc ‖-(1 / 2) * A - 2 * π * I * (T : ℂ) * B‖
      ≤ ‖-(1 / 2) * A‖ + ‖2 * (π : ℂ) * I * (T : ℂ) * B‖ := norm_sub_le _ _
    _ = 1 / 2 * ‖A‖ + 2 * π * T * ‖B‖ := by rw [norm_mul, norm_mul, hfac]; norm_num
    _ ≤ 1 / 2 * α + 2 * π * T * β :=
        add_le_add (by linarith)
          (mul_le_mul_of_nonneg_left hB (mul_nonneg (by positivity) hT))

/-- **The series form of the saddle discrepancy**, in the parametrisation `x = √T (1 + u)`. Here
`Complex.logTaylor 3 u = u - u²/2`, so the second factor is the tail `∑_{k ≥ 3}` of the logarithmic
series. -/
theorem saddleDiscrepancy_eq_log_sub_logTaylor {t : ℝ} (ht : 0 < t) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    saddleDiscrepancy t ((Real.sqrt (t / (2 * π)) : ℂ) * (1 + u))
      = -(1 / 2) * Complex.log (1 + u)
        - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
          * (Complex.log (1 + u) - Complex.logTaylor 3 u) := by
  have hT0 : 0 < t / (2 * π) := by positivity
  have hS : 0 < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  have hur : -(1 / 2 : ℝ) ≤ u.re := by
    linarith [neg_abs_le u.re, (Complex.abs_re_le_norm u).trans hu]
  have h1u : (1 : ℂ) + u ≠ 0 := fun h ↦ by
    rw [show u = -1 by linear_combination h] at hur
    norm_num at hur
  -- the point lies in the right half-plane, where the slanted branch is the principal one
  have hre : 0 < ((Real.sqrt (t / (2 * π)) : ℂ) * (1 + u)).re := by
    have h1 : (0 : ℝ) < (1 + u).re := by rw [Complex.add_re, Complex.one_re]; linarith
    rw [Complex.re_ofReal_mul]
    positivity
  have hlog : Complex.log ((Real.sqrt (t / (2 * π)) : ℂ) * (1 + u))
      = (Real.log (t / (2 * π)) : ℂ) / 2 + Complex.log (1 + u) := by
    rw [Complex.log_ofReal_mul hS h1u, Real.log_sqrt hT0.le]
    push_cast
    ring
  have hS2 : ((Real.sqrt (t / (2 * π)) : ℂ)) ^ 2 = ((t / (2 * π) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hT0.le]
  have ht2 : (t : ℂ) = 2 * π * ((t / (2 * π) : ℝ) : ℂ) := by push_cast; field_simp
  have hϑ : ((leadingTheta t : ℝ) : ℂ) + (π : ℂ) / 8
      = π * ((t / (2 * π) : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℂ) - 1) := by
    rw [show ((leadingTheta t : ℝ) : ℂ) + (π : ℂ) / 8 = ((leadingTheta t + π / 8 : ℝ) : ℂ) by
      push_cast; ring, leadingTheta_add_pi_div_eight]
    push_cast
    ring
  rw [saddleDiscrepancy, slantLog_eq_log hre, hlog, hϑ, logTaylor_three, ht2, ← hS2]
  ring

/-- **The saddle discrepancy as the tail of the logarithmic series**
(`riemann_siegel_first.tex`, `lem:rsf_discrepancy_bound`). -/
theorem saddleDiscrepancy_eq_tsum {t : ℝ} (ht : 0 < t) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    saddleDiscrepancy t ((Real.sqrt (t / (2 * π)) : ℂ) * (1 + u))
      = -(1 / 2) * Complex.log (1 + u)
        - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
          * ∑' k : ℕ, (-1) ^ (k + 2) * u ^ (k + 3) / ((k : ℂ) + 3) := by
  have hu1 : ‖u‖ < 1 := hu.trans_lt (by norm_num)
  have hsum := Complex.hasSum_taylorSeries_log hu1
  have htail : Complex.log (1 + u) - Complex.logTaylor 3 u
      = ∑' k : ℕ, (-1) ^ (k + 2) * u ^ (k + 3) / ((k : ℂ) + 3) := by
    have h := hsum.summable.sum_add_tsum_nat_add 3
    rw [hsum.tsum_eq] at h
    rw [Complex.logTaylor, ← h, add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    rw [show k + 3 + 1 = (k + 2) + 2 by ring, pow_add]
    push_cast
    ring
  rw [saddleDiscrepancy_eq_log_sub_logTaylor ht hu, htail]

/-- **The explicit bound for the saddle discrepancy**
(`riemann_siegel_first.tex`, `lem:rsf_discrepancy_bound`): with `y = x - √T`,
`|Δ(x)| ≤ (|y| + 4π|y|³/3)/√T` whenever `|y| ≤ √T/2`. -/
theorem norm_saddleDiscrepancy_le {t : ℝ} (ht : 0 < t) {x : ℂ}
    (hx : ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ≤ Real.sqrt (t / (2 * π)) / 2) :
    ‖saddleDiscrepancy t x‖
      ≤ (‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖
          + 4 * π / 3 * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 3) / Real.sqrt (t / (2 * π)) := by
  have hT0 : 0 < t / (2 * π) := by positivity
  have hS : 0 < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set n : ℝ := ‖x - (S : ℂ)‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hSne : ((S : ℝ) : ℂ) ≠ 0 := by simpa using hS.ne'
  -- reparametrise by `u = y/√T`
  have hxu : x = (S : ℂ) * (1 + (x - (S : ℂ)) / (S : ℂ)) := by field_simp; ring
  have hunorm : ‖(x - (S : ℂ)) / (S : ℂ)‖ = n / S := by
    rw [norm_div, hn, Complex.norm_real, Real.norm_of_nonneg hS.le]
  have hu : ‖(x - (S : ℂ)) / (S : ℂ)‖ ≤ 1 / 2 := by
    rw [hunorm, div_le_iff₀ hS]
    linarith [hx]
  have hTS : t / (2 * π) = S ^ 2 := (Real.sq_sqrt hT0.le).symm
  -- the two series bounds
  have hlog : ‖Complex.log (1 + (x - (S : ℂ)) / (S : ℂ))‖ ≤ 3 / 2 * (n / S) := by
    rw [← hunorm]
    exact Complex.norm_log_one_add_half_le_self hu
  have htail : ‖Complex.log (1 + (x - (S : ℂ)) / (S : ℂ))
      - Complex.logTaylor 3 ((x - (S : ℂ)) / (S : ℂ))‖ ≤ 2 / 3 * (n / S) ^ 3 := by
    have h := norm_log_sub_logTaylor_le_of_norm_le_half hu 2
    rw [hunorm] at h
    norm_num at h
    linarith
  have hΔ : saddleDiscrepancy t x
      = -(1 / 2) * Complex.log (1 + (x - (S : ℂ)) / (S : ℂ))
        - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
          * (Complex.log (1 + (x - (S : ℂ)) / (S : ℂ))
            - Complex.logTaylor 3 ((x - (S : ℂ)) / (S : ℂ))) := by
    conv_lhs => rw [hxu]
    exact saddleDiscrepancy_eq_log_sub_logTaylor ht hu
  rw [hΔ]
  refine (norm_neg_half_sub_two_pi_mul_I_mul_le hT0.le hlog htail).trans ?_
  rw [show 1 / 2 * (3 / 2 * (n / S)) + 2 * π * (t / (2 * π)) * (2 / 3 * (n / S) ^ 3)
      = (3 / 4 * n + 4 * π / 3 * n ^ 3) / S by rw [hTS]; field_simp; ring]
  gcongr
  linarith

/-- The **linear part of the saddle discrepancy**, `P₁(y) = -y/2 - 2πiy³/3`
(`riemann_siegel_first.tex`, `lem:rsf_delta_split`). "Linear" refers to the order in
`ζ = T^{-1/2}`: `P₁(y)/√T` is the `ζ`-linear part of `Δ`, and `P₁` is a cubic in `y`. -/
noncomputable def saddleLinear (y : ℂ) : ℂ := -(y / 2) - 2 * π * I / 3 * y ^ 3

/-- **The linear part of the saddle discrepancy is a cubic in `|y|`.** -/
theorem norm_saddleLinear_le (y : ℂ) : ‖saddleLinear y‖ ≤ ‖y‖ / 2 + 2 * π / 3 * ‖y‖ ^ 3 := by
  rw [saddleLinear]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_neg, norm_div, norm_mul, norm_pow, norm_div, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

/-- **The saddle discrepancy with its linear part split off**
(`riemann_siegel_first.tex`, `lem:rsf_delta_split`): with `y = x - √T` and `T = t/2π`,
`|Δ(x) - P₁(y)/√T| ≤ (|y|²/2 + π|y|⁴)/T` whenever `|y| ≤ √T/2`. -/
theorem norm_saddleDiscrepancy_sub_linear_le {t : ℝ} (ht : 0 < t) {x : ℂ}
    (hx : ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ≤ Real.sqrt (t / (2 * π)) / 2) :
    ‖saddleDiscrepancy t x
        - saddleLinear (x - (Real.sqrt (t / (2 * π)) : ℂ)) / (Real.sqrt (t / (2 * π)) : ℂ)‖
      ≤ (1 / 2 * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 2
          + π * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 4) / (t / (2 * π)) := by
  have hT0 : 0 < t / (2 * π) := by positivity
  have hS : 0 < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  set S : ℝ := Real.sqrt (t / (2 * π))
  set n : ℝ := ‖x - (S : ℂ)‖ with hn
  have hSne : ((S : ℝ) : ℂ) ≠ 0 := by simpa using hS.ne'
  have hS0 : S ≠ 0 := hS.ne'
  have hTS : t / (2 * π) = S ^ 2 := (Real.sq_sqrt hT0.le).symm
  have hTS' : ((t / (2 * π) : ℝ) : ℂ) = (S : ℂ) ^ 2 := by rw [hTS]; push_cast; ring
  -- reparametrise by `u = y/√T`
  set u : ℂ := (x - (S : ℂ)) / (S : ℂ) with hu_def
  have hunorm : ‖u‖ = n / S := by
    rw [hu_def, norm_div, hn, Complex.norm_real, Real.norm_of_nonneg hS.le]
  have hu : ‖u‖ ≤ 1 / 2 := by
    rw [hunorm, div_le_iff₀ hS]
    linarith [hx]
  have hxS : x - (S : ℂ) = (S : ℂ) * u := by
    rw [hu_def]
    field_simp
  have hxu : x = (S : ℂ) * (1 + u) := by linear_combination hxS
  -- subtracting `P₁(y)/√T` promotes the second-order Taylor polynomial to the third-order one
  have hkey : saddleDiscrepancy t x - saddleLinear (x - (S : ℂ)) / (S : ℂ)
      = -(1 / 2) * (Complex.log (1 + u) - Complex.logTaylor 2 u)
        - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
          * (Complex.log (1 + u) - Complex.logTaylor 4 u) := by
    have hΔ : saddleDiscrepancy t x
        = -(1 / 2) * Complex.log (1 + u) - 2 * π * I * ((t / (2 * π) : ℝ) : ℂ)
            * (Complex.log (1 + u) - Complex.logTaylor 3 u) := by
      conv_lhs => rw [hxu]
      exact saddleDiscrepancy_eq_log_sub_logTaylor ht hu
    rw [hΔ, logTaylor_two, logTaylor_three, logTaylor_four, saddleLinear, hxS, hTS']
    field_simp
    ring
  -- the two Taylor remainders
  have hlog2 : ‖Complex.log (1 + u) - Complex.logTaylor 2 u‖ ≤ ‖u‖ ^ 2 := by
    have h := norm_log_sub_logTaylor_le_of_norm_le_half hu 1
    norm_num at h
    linarith
  have hlog4 : ‖Complex.log (1 + u) - Complex.logTaylor 4 u‖ ≤ ‖u‖ ^ 4 / 2 := by
    have h := norm_log_sub_logTaylor_le_of_norm_le_half hu 3
    norm_num at h
    linarith
  rw [hkey]
  refine (norm_neg_half_sub_two_pi_mul_I_mul_le hT0.le hlog2 hlog4).trans_eq ?_
  rw [hunorm, hTS]
  field_simp

/-- **The saddle discrepancy is bounded by a quadratic** (`riemann_siegel_first.tex`,
`lem:rsf_delta_exp`): `|Δ(x)| ≤ ½ + 2π|y|²/3` for `y = x - √T` with `|y| ≤ √T/2`. -/
theorem norm_saddleDiscrepancy_le' {t : ℝ} (ht : 0 < t) {x : ℂ}
    (hx : ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ≤ Real.sqrt (t / (2 * π)) / 2) :
    ‖saddleDiscrepancy t x‖ ≤ 1 / 2 + 2 * π / 3 * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 2 := by
  have hT0 : 0 < t / (2 * π) := by positivity
  have hS : 0 < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  set S : ℝ := Real.sqrt (t / (2 * π))
  set n : ℝ := ‖x - (S : ℂ)‖
  have hcube : 0 ≤ π * (n ^ 2 * (S - 2 * n)) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (sq_nonneg n) (by linarith))
  refine (norm_saddleDiscrepancy_le ht hx).trans ?_
  rw [div_le_iff₀ hS]
  nlinarith [hcube]

/-- **The exponent budget at Taylor radius `½`** (`riemann_siegel_first.tex`, `lem:rsf_delta_exp`):
against the Gaussian `e^{-2π|y|²}`, the factor `e^{|Δ|}` costs a third of the exponent and a
constant `e^{1/2}`, for `y = x - √T` with `|y| ≤ √T/2`. -/
theorem exp_norm_saddleDiscrepancy_mul_exp_le {t : ℝ} (ht : 0 < t) {x : ℂ}
    (hx : ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ≤ Real.sqrt (t / (2 * π)) / 2) :
    Real.exp ‖saddleDiscrepancy t x‖
        * Real.exp (-(2 * π) * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 2)
      ≤ Real.exp (1 / 2)
          * Real.exp (-(4 * π / 3) * ‖x - (Real.sqrt (t / (2 * π)) : ℂ)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [norm_saddleDiscrepancy_le' ht hx]

end Zeta.RiemannSiegel

end MercuriSource39

/- Source module Zeta.RiemannSiegel.InnerSharp. -/
section MercuriSource40

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The sharp inner saddle-point estimate

The crude inner estimate `Zeta.RiemannSiegel.norm_integral_inner_le` bounds `|e^Δ - 1|` by `2|Δ|`
and integrates in absolute value, discarding the cancellation that produces the next classical
Riemann–Siegel coefficient. This file subtracts the `T^{-1/2}`-linear part `P₁(y)/√T` of the
saddle discrepancy (`Zeta.RiemannSiegel.saddleLinear`) before estimating, and so bounds the
*second-order* remainder (`riemann_siegel_first.tex`, `lem:rsf_inner_sharp`).

Two features distinguish it from the crude chain. The splitting radius is
`Zeta.RiemannSiegel.sharpSplitRadius`, proportional to `√T`, chosen so
that `|y| ≤ √T/2` holds on the whole inner region and the Taylor radius `1/2` of
`Zeta.RiemannSiegel.norm_saddleDiscrepancy_le` is available with no further hypothesis. And the two
contributions are integrated against *different* Gaussians: the linear discrepancy against the
model Gaussian `e^{-4πξ²}`, and the exponential remainder against the widened `e^{-8πξ²/3}` left
over after `e^{|Δ|}` has eaten a third of the exponent.

## Main results

* `Zeta.RiemannSiegel.sharpSplitRadius`: the splitting radius `W = (√T - 1)/(2√2)`;
* `Zeta.RiemannSiegel.integrable_modelIntegrand_mul_saddleLinear_div`: absolute convergence of the
  linear term against the model integrand;
* `Zeta.RiemannSiegel.norm_integral_inner_sub_linear_le`
  (`riemann_siegel_first.tex`, `lem:rsf_inner_sharp`): over `|w| ≤ W`, the model integrand against
  `e^Δ - 1 - P₁(y)/√T` contributes at most `(299/100) T^{-1}`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The splitting radius of the sharp saddle estimate `W = (√T - 1)/(2√2)`, `T = t/2π`
(`riemann_siegel_first.tex`, `sec:rsf_sharp`). -/
noncomputable def sharpSplitRadius (t : ℝ) : ℝ :=
  (Real.sqrt (t / (2 * π)) - 1) / (2 * Real.sqrt 2)

/-- An explicit upper bound for `√2`. -/
theorem sqrt_two_le : Real.sqrt 2 ≤ 1.41422 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

/-- `x ↦ xᵏ e^{-bx²}` is antitone past the point where `b x² ≥ k`. -/
theorem pow_mul_exp_neg_mul_sq_le {b A₀ A : ℝ} {k : ℕ} (hb : 0 < b) (hA₀ : 0 < A₀)
    (hbA : (k : ℝ) ≤ b * A₀ ^ 2) (hA : A₀ ≤ A) :
    A ^ k * Real.exp (-b * A ^ 2) ≤ A₀ ^ k * Real.exp (-b * A₀ ^ 2) := by
  have hx : 0 ≤ b * (A ^ 2 - A₀ ^ 2) := mul_nonneg hb.le (by nlinarith)
  have hA₀' : A₀ ≠ 0 := hA₀.ne'
  -- `(A/A₀)ᵏ ≤ e^{b(A² - A₀²)}`, which is `1 + x/k ≤ e^{x/k}` raised to the `k`-th power
  have hexp : A ^ k ≤ A₀ ^ k * Real.exp (b * (A ^ 2 - A₀ ^ 2)) := by
    rw [← div_le_iff₀' (pow_pos hA₀ k), ← div_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using Real.one_le_exp hx
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hlin : A / A₀ ≤ 1 + b * (A ^ 2 - A₀ ^ 2) / k := by
      rw [div_le_iff₀ hA₀, ← sub_nonneg,
        show (1 + b * (A ^ 2 - A₀ ^ 2) / (k : ℝ)) * A₀ - A
          = (b * A₀ * (A + A₀) - k) * (A - A₀) / (k : ℝ) by field_simp; ring]
      have hkA : (k : ℝ) ≤ b * A₀ * (A + A₀) := by
        nlinarith [mul_nonneg (mul_nonneg hb.le hA₀.le) (sub_nonneg.2 hA),
          mul_pos hb (pow_pos hA₀ 2)]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hk0.le
    have hd : 0 ≤ b * (A ^ 2 - A₀ ^ 2) / k := div_nonneg hx hk0.le
    calc (A / A₀) ^ k ≤ (1 + b * (A ^ 2 - A₀ ^ 2) / k) ^ k :=
          pow_le_pow_left₀ (div_nonneg (by linarith) hA₀.le) hlin k
      _ ≤ Real.exp (b * (A ^ 2 - A₀ ^ 2) / k) ^ k :=
          pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp (b * (A ^ 2 - A₀ ^ 2) / k)]) k
      _ = Real.exp (b * (A ^ 2 - A₀ ^ 2)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  calc A ^ k * Real.exp (-b * A ^ 2)
      ≤ A₀ ^ k * Real.exp (b * (A ^ 2 - A₀ ^ 2)) * Real.exp (-b * A ^ 2) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = A₀ ^ k * Real.exp (-b * A₀ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Absolute convergence of the linear term of the saddle discrepancy against the model
integrand: `P₁` is a cubic, so the integrand is a combination of the model moments of orders
one and three. -/
theorem integrable_modelIntegrand_mul_saddleLinear_div (p S : ℂ) :
    Integrable fun w : ℝ ↦ modelIntegrand p (1 / 2) w
      * (saddleLinear (line (1 / 2) w - p) / S) := by
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  refine (((integrable_modelMomentIntegrand 1 p hhalf).const_mul (-(1 / 2) / S)).add
    ((integrable_modelMomentIntegrand 3 p hhalf).const_mul
      (-(2 * (π : ℂ) * I / 3) / S))).congr (.of_forall fun w ↦ ?_)
  simp only [Pi.add_apply, modelMomentIntegrand, saddleLinear]
  ring

/-- Above the threshold `T ≥ 16` the saddle `√T` is at least `4`. -/
theorem four_le_sqrt {t : ℝ} (ht : 16 ≤ t / (2 * π)) : 4 ≤ Real.sqrt (t / (2 * π)) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

/-- The fractional part of `√T` keeps the centre of the model Gaussian within `1/2` of the
contour. -/
private theorem sq_sub_le {p : ℝ} (hκ : |1 / 2 - p| ≤ 1 / 2) : (1 / 2 - p) ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_le_sq' (abs_le.1 hκ).1 (abs_le.1 hκ).2]

/-- The distance to the saddle is dominated by the centred contour parameter on the unit
interval of fractional parts. -/
private theorem norm_line_sub_ofReal_sq_le_of_abs_le {p : ℝ} (hκ : |1 / 2 - p| ≤ 1 / 2) (w : ℝ) :
    ‖line (1 / 2) w - (p : ℂ)‖ ^ 2 ≤ 2 * (w + (1 / 2 - p) / 2) ^ 2 + 1 / 8 := by
  rw [norm_line_sub_ofReal_sq]
  linarith [sq_sub_le hκ]

/-- The even powers of the distance to the saddle, against the centred contour parameter. -/
private theorem pow_four_le {Y u : ℝ} (hQ : Y ^ 2 ≤ 2 * u ^ 2 + 1 / 8) :
    Y ^ 4 ≤ (2 * u ^ 2 + 1 / 8) ^ 2 :=
  (pow_le_pow_left₀ (sq_nonneg Y) hQ 2).trans_eq' (by ring)

/-- The quadratic weight of the linear discrepancy, as an even polynomial in the centred contour
parameter. -/
private theorem discrepancy_weight_le {Y u : ℝ} (hQ : Y ^ 2 ≤ 2 * u ^ 2 + 1 / 8) :
    1 / 2 * Y ^ 2 + π * Y ^ 4 ≤ 1 / 16 + π / 64 + (1 + π / 2) * u ^ 2 + 4 * π * u ^ 4 := by
  have h4 : π * Y ^ 4 ≤ 4 * π * u ^ 4 + π / 2 * u ^ 2 + π / 64 := by
    have h := mul_le_mul_of_nonneg_left (pow_four_le hQ) Real.pi_pos.le
    nlinarith [h]
  linarith

/-- The quadratic weight of the exponential remainder, as an even polynomial in the centred
contour parameter. -/
private theorem exp_remainder_weight_le {Y u : ℝ} (hQ : Y ^ 2 ≤ 2 * u ^ 2 + 1 / 8) :
    Y ^ 2 + 8 * π / 3 * Y ^ 4 + 16 * π ^ 2 / 9 * Y ^ 6
      ≤ 1 / 8 + π / 24 + π ^ 2 / 288 + (2 + 4 * π / 3 + π ^ 2 / 6) * u ^ 2
        + (32 * π / 3 + 8 * π ^ 2 / 3) * u ^ 4 + 128 * π ^ 2 / 9 * u ^ 6 := by
  have h6 : Y ^ 6 ≤ (2 * u ^ 2 + 1 / 8) ^ 3 :=
    (pow_le_pow_left₀ (sq_nonneg Y) hQ 3).trans_eq' (by ring)
  have e4 : 8 * π / 3 * Y ^ 4 ≤ 8 * π / 3 * (2 * u ^ 2 + 1 / 8) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_four_le hQ) (by positivity)
  have e6 : 16 * π ^ 2 / 9 * Y ^ 6 ≤ 16 * π ^ 2 / 9 * (2 * u ^ 2 + 1 / 8) ^ 3 :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  nlinarith [e4, e6, hQ]

/-- The pointwise majorant for the linear discrepancy on the inner region: the model integrand
against `Δ - P₁(y)/√T`, dominated by the model Gaussian times an even polynomial of degree four. -/
private theorem norm_modelIntegrand_mul_saddleDiscrepancy_sub_linear_le {t : ℝ} (ht : 0 < t)
    {ν : ℕ} {p S w : ℝ} (hS : S = Real.sqrt (t / (2 * π))) (hp : p = S - ν)
    (hκ : |1 / 2 - p| ≤ 1 / 2) (hu : ‖line (1 / 2) w - (p : ℂ)‖ ≤ S / 2) :
    ‖modelIntegrand (p : ℂ) (1 / 2) w
        * (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)
            - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖
      ≤ 11 / 5 / (Real.sqrt 2 * (t / (2 * π)))
          * (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2)
              * (1 / 16 + π / 64 + (1 + π / 2) * (w + (1 / 2 - p) / 2) ^ 2
                  + 4 * π * (w + (1 / 2 - p) / 2) ^ 4)) := by
  subst hS
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hT0 : (0 : ℝ) < t / (2 * π) := by positivity
  have hxy := line_sub_ofReal_sub hp w
  have hx : ‖line ((ν : ℝ) + 1 / 2) w - ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)‖
      ≤ Real.sqrt (t / (2 * π)) / 2 := by rw [hxy]; exact hu
  have hd := norm_saddleDiscrepancy_sub_linear_le ht hx
  rw [hxy] at hd
  -- the model integrand is dominated by its Gaussian numerator, of peak `e^{π/4}`
  have h8 := norm_modelIntegrand_le_exp_neg_mul_sq hκ w
  -- abbreviations for the distance to the saddle and for the second-order remainder
  set Y : ℝ := ‖line (1 / 2) w - (p : ℂ)‖ with hYdef
  set R : ℂ := saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)
    - saddleLinear (line (1 / 2) w - (p : ℂ)) / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ) with hRdef
  calc ‖modelIntegrand (p : ℂ) (1 / 2) w * R‖
      = ‖modelIntegrand (p : ℂ) (1 / 2) w‖ * ‖R‖ := norm_mul _ _
    _ ≤ Real.exp (π / 4) * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) / Real.sqrt 2
          * ((1 / 2 * Y ^ 2 + π * Y ^ 4) / (t / (2 * π))) :=
        mul_le_mul h8 hd (norm_nonneg _) (by positivity)
    _ ≤ 11 / 5 * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) / Real.sqrt 2
          * ((1 / 16 + π / 64 + (1 + π / 2) * (w + (1 / 2 - p) / 2) ^ 2
              + 4 * π * (w + (1 / 2 - p) / 2) ^ 4) / (t / (2 * π))) :=
        mul_le_mul
          ((div_le_div_iff_of_pos_right hs2).2
            (mul_le_mul_of_nonneg_right Real.exp_pi_div_four_le (Real.exp_nonneg _)))
          ((div_le_div_iff_of_pos_right hT0).2
            (discrepancy_weight_le (norm_line_sub_ofReal_sq_le_of_abs_le hκ w)))
          (div_nonneg (by positivity) hT0.le) (by positivity)
    _ = _ := by field_simp

/-- The pointwise majorant for the exponential remainder on the inner region: the model
integrand against `e^Δ - 1 - Δ`, dominated by the widened Gaussian times an even polynomial of
degree six. -/
private theorem norm_modelIntegrand_mul_exp_sub_one_sub_self_le {t : ℝ} (ht : 0 < t)
    {ν : ℕ} {p S w : ℝ} (hS : S = Real.sqrt (t / (2 * π))) (hp : p = S - ν)
    (hκ : |1 / 2 - p| ≤ 1 / 2) (hu : ‖line (1 / 2) w - (p : ℂ)‖ ≤ S / 2) :
    ‖modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
            - saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))‖
      ≤ 47 / 10 / (2 * Real.sqrt 2 * (t / (2 * π)))
          * (Real.exp (-(8 * π / 3) * (w + (1 / 2 - p) / 2) ^ 2)
              * (1 / 8 + π / 24 + π ^ 2 / 288
                  + (2 + 4 * π / 3 + π ^ 2 / 6) * (w + (1 / 2 - p) / 2) ^ 2
                  + (32 * π / 3 + 8 * π ^ 2 / 3) * (w + (1 / 2 - p) / 2) ^ 4
                  + 128 * π ^ 2 / 9 * (w + (1 / 2 - p) / 2) ^ 6)) := by
  subst hS
  have hpi := Real.pi_pos
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  have hT0 : (0 : ℝ) < t / (2 * π) := by positivity
  have hTS : Real.sqrt (t / (2 * π)) ^ 2 = t / (2 * π) := Real.sq_sqrt hT0.le
  have hxy := line_sub_ofReal_sub hp w
  have hx : ‖line ((ν : ℝ) + 1 / 2) w - ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)‖
      ≤ Real.sqrt (t / (2 * π)) / 2 := by rw [hxy]; exact hu
  have hd1 := norm_saddleDiscrepancy_le ht hx
  have hd3 := exp_norm_saddleDiscrepancy_mul_exp_le ht hx
  rw [hxy] at hd1 hd3
  have hsq := sq_sub_le hκ
  -- the model integrand, as a Gaussian in the distance to the saddle
  have h8 : ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ Real.exp (2 * π * (1 / 2 - p) ^ 2)
        * Real.exp (-(2 * π) * ‖line (1 / 2) w - (p : ℂ)‖ ^ 2) / Real.sqrt 2 := by
    refine (norm_modelIntegrand_le (p : ℂ) hhalf w).trans ?_
    rw [norm_exp_two_pi_mul_I_mul_line_sub_sq' p w]
  -- the squared discrepancy, in the units of the second-order error
  have hΔsq : ‖saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)‖ ^ 2
      ≤ (‖line (1 / 2) w - (p : ℂ)‖ ^ 2 + 8 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 4
          + 16 * π ^ 2 / 9 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 6) / (t / (2 * π)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hd1 2
    rw [div_pow, hTS] at h
    refine h.trans_eq ?_
    congr 1
    ring
  -- the peak of the widened Gaussian, after the exponent budget has been spent
  have hEc : Real.exp (2 * π * (1 / 2 - p) ^ 2)
      * (Real.exp (1 / 2) * Real.exp (-(2 * π / 3) * (1 / 2 - p) ^ 2)) ≤ 47 / 10 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact (Real.exp_le_exp.2 (by nlinarith)).trans Real.exp_half_add_pi_div_three_le
  have hsplit : Real.exp (-(4 * π / 3) * ‖line (1 / 2) w - (p : ℂ)‖ ^ 2)
      = Real.exp (-(2 * π / 3) * (1 / 2 - p) ^ 2)
        * Real.exp (-(8 * π / 3) * (w + (1 / 2 - p) / 2) ^ 2) := by
    rw [← Real.exp_add, norm_line_sub_ofReal_sq]
    congr 1
    ring
  -- abbreviations for the distance to the saddle and for the discrepancy itself
  set Y : ℝ := ‖line (1 / 2) w - (p : ℂ)‖ with hYdef
  set D : ℂ := saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w) with hDdef
  calc ‖modelIntegrand (p : ℂ) (1 / 2) w * (exp D - 1 - D)‖
      = ‖modelIntegrand (p : ℂ) (1 / 2) w‖ * ‖exp D - 1 - D‖ := norm_mul _ _
    _ ≤ Real.exp (2 * π * (1 / 2 - p) ^ 2) * Real.exp (-(2 * π) * Y ^ 2) / Real.sqrt 2
          * (‖D‖ ^ 2 / 2 * Real.exp ‖D‖) :=
        mul_le_mul h8 (Complex.norm_exp_sub_one_sub_id_le' _) (norm_nonneg _) (by positivity)
    _ = Real.exp (2 * π * (1 / 2 - p) ^ 2) / (2 * Real.sqrt 2) * ‖D‖ ^ 2
          * (Real.exp ‖D‖ * Real.exp (-(2 * π) * Y ^ 2)) := by ring
    _ ≤ Real.exp (2 * π * (1 / 2 - p) ^ 2) / (2 * Real.sqrt 2)
          * ((Y ^ 2 + 8 * π / 3 * Y ^ 4 + 16 * π ^ 2 / 9 * Y ^ 6) / (t / (2 * π)))
          * (Real.exp (1 / 2) * Real.exp (-(4 * π / 3) * Y ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΔsq (by positivity)) hd3 (by positivity)
          (mul_nonneg (by positivity) (div_nonneg (by positivity) hT0.le))
    _ = Real.exp (2 * π * (1 / 2 - p) ^ 2)
          * (Real.exp (1 / 2) * Real.exp (-(2 * π / 3) * (1 / 2 - p) ^ 2)) / (2 * Real.sqrt 2)
          * ((Y ^ 2 + 8 * π / 3 * Y ^ 4 + 16 * π ^ 2 / 9 * Y ^ 6) / (t / (2 * π)))
          * Real.exp (-(8 * π / 3) * (w + (1 / 2 - p) / 2) ^ 2) := by
        rw [hsplit]
        ring
    _ ≤ 47 / 10 / (2 * Real.sqrt 2)
          * ((1 / 8 + π / 24 + π ^ 2 / 288
              + (2 + 4 * π / 3 + π ^ 2 / 6) * (w + (1 / 2 - p) / 2) ^ 2
              + (32 * π / 3 + 8 * π ^ 2 / 3) * (w + (1 / 2 - p) / 2) ^ 4
              + 128 * π ^ 2 / 9 * (w + (1 / 2 - p) / 2) ^ 6) / (t / (2 * π)))
          * Real.exp (-(8 * π / 3) * (w + (1 / 2 - p) / 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ ?_ ?_) (Real.exp_nonneg _)
        · exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)).2 hEc
        · exact (div_le_div_iff_of_pos_right hT0).2
            (exp_remainder_weight_le (norm_line_sub_ofReal_sq_le_of_abs_le hκ w))
        · exact div_nonneg (by positivity) hT0.le
        · positivity
    _ = _ := by field_simp

/-- The numerical constant of the sharp inner estimate. -/
private theorem sharp_inner_constant_le :
    11 / 5 * (1 / 2 * (1 / 8 + π / 64 + 5 / (16 * π)))
      + 47 / 20 * ((π ^ 3 + 21 * π ^ 2 + 189 * π + 837) / (288 * π)) * Real.sqrt (3 / 8)
      ≤ 299 / 100 := by
  have hπ1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hπ2 : π < 3.1416 := Real.pi_lt_d4
  have hs : Real.sqrt (3 / 8) ≤ 0.6124 := by
    rw [show (0.6124 : ℝ) = Real.sqrt (0.6124 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hA : 11 / 5 * (1 / 2 * (1 / 8 + π / 64 + 5 / (16 * π))) ≤ 0.3010 := by
    have h1 : (5 : ℝ) / (16 * π) ≤ 5 / (16 * 3.1415) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hBR : (π ^ 3 + 21 * π ^ 2 + 189 * π + 837) / (288 * π) ≤ 1.845 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hprod : (π ^ 3 + 21 * π ^ 2 + 189 * π + 837) / (288 * π) * Real.sqrt (3 / 8)
      ≤ 1.845 * 0.6124 :=
    mul_le_mul hBR hs (Real.sqrt_nonneg _) (by norm_num)
  linarith

/-- The sharp inner saddle-point estimate (`riemann_siegel_first.tex`, `lem:rsf_inner_sharp`):
over the region `|w| ≤ W = (√T - 1)/(2√2)` about the saddle, the model integrand against the
second-order remainder `e^Δ - 1 - P₁(y)/√T` contributes at most `(299/100) T^{-1}`. -/
theorem norm_integral_inner_sub_linear_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * ∫ w in Set.Icc (-sharpSplitRadius t) (sharpSplitRadius t),
        modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
              - saddleLinear (line (1 / 2) w - ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ))
                  / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ))‖
      ≤ 299 / 100 / (t / (2 * π)) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  -- abbreviations for the splitting radius, the saddle `√T` and the fractional part `p`
  set W : ℝ := sharpSplitRadius t with hWdef
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ) with hpdef
  clear_value p S W
  have hS4 : 4 ≤ S := by rw [hSdef]; exact four_le_sqrt ht
  have hW : W = (S - 1) / (2 * Real.sqrt 2) := by rw [hWdef, hSdef, sharpSplitRadius]
  have hκ : |1 / 2 - p| ≤ 1 / 2 := by
    rw [abs_le, hpdef]
    constructor <;> linarith
  -- on the inner region the expansion parameter stays inside the Taylor radius `1/2`
  have hy : ∀ w ∈ Set.Icc (-W) W, ‖line (1 / 2) w - (p : ℂ)‖ ≤ S / 2 := fun w hw ↦ by
    have habs : |w| ≤ W := abs_le.2 ⟨hw.1, hw.2⟩
    rw [hW, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)] at habs
    exact (norm_line_sub_ofReal_le (1 / 2) w p).trans
      (by linarith [(abs_le.1 hκ).1, (abs_le.1 hκ).2])
  -- the Gaussian majorant: two Gaussians in the centred parameter, of different widths
  set maj : ℝ → ℝ := fun w ↦
    11 / 5 / (Real.sqrt 2 * (t / (2 * π))) *
      (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
        (1 / 16 + π / 64 + (1 + π / 2) * (w + (1 / 2 - p) / 2) ^ 2
          + 4 * π * (w + (1 / 2 - p) / 2) ^ 4))
    + 47 / 10 / (2 * Real.sqrt 2 * (t / (2 * π))) *
      (Real.exp (-(8 * π / 3) * (w + (1 / 2 - p) / 2) ^ 2) *
        (1 / 8 + π / 24 + π ^ 2 / 288
          + (2 + 4 * π / 3 + π ^ 2 / 6) * (w + (1 / 2 - p) / 2) ^ 2
          + (32 * π / 3 + 8 * π ^ 2 / 3) * (w + (1 / 2 - p) / 2) ^ 4
          + 128 * π ^ 2 / 9 * (w + (1 / 2 - p) / 2) ^ 6)) with hmajdef
  clear_value maj
  have hc1 : (0 : ℝ) < 11 / 5 / (Real.sqrt 2 * (t / (2 * π))) :=
    div_pos (by norm_num) (mul_pos hs2 hT0)
  have hc2 : (0 : ℝ) < 47 / 10 / (2 * Real.sqrt 2 * (t / (2 * π))) :=
    div_pos (by norm_num) (by positivity)
  have hmaj0 : ∀ w : ℝ, 0 ≤ maj w := fun w ↦ by
    rw [hmajdef]
    exact add_nonneg (mul_nonneg hc1.le (by positivity)) (mul_nonneg hc2.le (by positivity))
  have hint1 : Integrable fun w : ℝ ↦ 11 / 5 / (Real.sqrt 2 * (t / (2 * π))) *
      (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
        (1 / 16 + π / 64 + (1 + π / 2) * (w + (1 / 2 - p) / 2) ^ 2
          + 4 * π * (w + (1 / 2 - p) / 2) ^ 4)) :=
    ((integrable_exp_neg_mul_sq_mul_even_quartic (b := 4 * π) (by positivity) _ _
      _).comp_add_right _).const_mul _
  have hint2 : Integrable fun w : ℝ ↦ 47 / 10 / (2 * Real.sqrt 2 * (t / (2 * π))) *
      (Real.exp (-(8 * π / 3) * (w + (1 / 2 - p) / 2) ^ 2) *
        (1 / 8 + π / 24 + π ^ 2 / 288
          + (2 + 4 * π / 3 + π ^ 2 / 6) * (w + (1 / 2 - p) / 2) ^ 2
          + (32 * π / 3 + 8 * π ^ 2 / 3) * (w + (1 / 2 - p) / 2) ^ 4
          + 128 * π ^ 2 / 9 * (w + (1 / 2 - p) / 2) ^ 6)) :=
    ((integrable_exp_neg_mul_sq_mul_even_poly (b := 8 * π / 3) (by positivity) _ _ _
      _).comp_add_right _).const_mul _
  have hmajint : Integrable maj := by rw [hmajdef]; exact hint1.add hint2
  -- the value of the majorant integral, by the even moments of a Gaussian
  have hsqrt1 : Real.sqrt (π / (4 * π)) = 1 / 2 := by
    rw [show π / (4 * π) = (1 / 2 : ℝ) ^ 2 by rw [div_eq_iff (by positivity)]; ring,
      Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt (π / (8 * π / 3)) = Real.sqrt (3 / 8) := by
    rw [show π / (8 * π / 3) = (3 : ℝ) / 8 by rw [div_eq_iff (by positivity)]; ring]
  have hmajval : ∫ w : ℝ, maj w
      = 11 / 5 / (Real.sqrt 2 * (t / (2 * π))) * (1 / 2 * (1 / 8 + π / 64 + 5 / (16 * π)))
        + 47 / 10 / (2 * Real.sqrt 2 * (t / (2 * π)))
          * ((π ^ 3 + 21 * π ^ 2 + 189 * π + 837) / (288 * π) * Real.sqrt (3 / 8)) := by
    rw [hmajdef, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_sq_mul_even_quartic_comp_add_right
        (by positivity : (0 : ℝ) < 4 * π),
      integral_exp_neg_mul_sq_mul_even_poly_comp_add_right
        (by positivity : (0 : ℝ) < 8 * π / 3), hsqrt1, hsqrt2]
    have hπ0 : π ≠ 0 := Real.pi_ne_zero
    have hs2' : Real.sqrt 2 ≠ 0 := hs2.ne'
    have hT0' : t / (2 * π) ≠ 0 := hT0.ne'
    field_simp
    ring
  -- integrability of the second-order remainder against the model integrand
  have hExp : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) := by
    have h := integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht0 ν
    rwa [← hSdef, ← hpdef] at h
  have hLin := integrable_modelIntegrand_mul_saddleLinear_div (p : ℂ) (S : ℂ)
  have hFint : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
          - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)) :=
    (((hExp.sub (integrable_modelIntegrand (p : ℂ) hhalf)).sub hLin)).congr
      (.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
  -- the pointwise majorant on the inner region
  have key : ∀ w ∈ Set.Icc (-W) W, ‖modelIntegrand (p : ℂ) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
          - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖ ≤ maj w := by
    intro w hw
    have hu := hy w hw
    rw [show modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
              - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))
        = modelIntegrand (p : ℂ) (1 / 2) w
            * (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)
                - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))
          + modelIntegrand (p : ℂ) (1 / 2) w
            * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
                - saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) by ring, hmajdef]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_modelIntegrand_mul_saddleDiscrepancy_sub_linear_le ht0 hSdef hpdef hκ hu)
      (norm_modelIntegrand_mul_exp_sub_one_sub_self_le ht0 hSdef hpdef hκ hu))
  calc ‖(1 + I) * ∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
            - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖
      ≤ Real.sqrt 2 * ∫ w in Set.Icc (-W) W, ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1
              - saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖ :=
        norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * ∫ w in Set.Icc (-W) W, maj w :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hFint.norm.integrableOn
          hmajint.integrableOn measurableSet_Icc key) hs2.le
    _ ≤ Real.sqrt 2 * ∫ w : ℝ, maj w :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hmajint (.of_forall hmaj0)) hs2.le
    _ = (11 / 5 * (1 / 2 * (1 / 8 + π / 64 + 5 / (16 * π)))
          + 47 / 20 * ((π ^ 3 + 21 * π ^ 2 + 189 * π + 837) / (288 * π)) * Real.sqrt (3 / 8))
            / (t / (2 * π)) := by
        rw [hmajval]
        field_simp
        ring
    _ ≤ 299 / 100 / (t / (2 * π)) := by
        gcongr
        exact sharp_inner_constant_le

end Zeta.RiemannSiegel

end MercuriSource40

/- Source module Zeta.RiemannSiegel.LinearTail. -/
section MercuriSource41

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The linear term of the sharp saddle estimate outside the inner region

`Zeta.RiemannSiegel.norm_integral_inner_sub_linear_le` subtracts the `T^{-1/2}`-linear part
`P₁(y)/√T` of the saddle discrepancy over the inner region `|w| ≤ W` only. What the assembly needs
subtracted is the *moment*: the same integrand over the whole contour `L(1/2)`, which is
`-M'''(p)/(96π²)` by `Zeta.RiemannSiegel.neg_half_modelMoment_one_sub_eq`. The difference between
the two is the tail estimated here (`riemann_siegel_first.tex`, `lem:rsf_linear_tail`).

The tail is a Gaussian one taken against a cubic in the contour parameter, which is what
`integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le` supplies. At the sharp splitting
radius `W = (√T - 1)/(2√2)` the surviving exponent `4π(W - 1/4)²` grows linearly in `T`, so the
Gaussian factor beats the lone `√T` that the linear term carries and the bound `T^{-1}/200` is
uniform over `T ≥ 16`.

## Main results

* `Zeta.RiemannSiegel.norm_integral_linear_tail_le`
  (`riemann_siegel_first.tex`, `lem:rsf_linear_tail`): outside the inner region the linear term
  contributes at most `T^{-1}/200`;
* `Zeta.RiemannSiegel.norm_integral_linear_add_iteratedDeriv_three_modelIntegral_le`: the same
  estimate in the form the assembly consumes: over the inner region the linear term is
  `-M'''(p)T^{-1/2}/(96π²)` to within `T^{-1}/200`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The pointwise majorant for the linear term: the model integrand against `P₁(y)`, dominated
by the model Gaussian in the centred contour parameter `ξ = w + (1/2 - p)/2` times a cubic in
`|ξ|`. -/
private theorem norm_modelIntegrand_mul_saddleLinear_le {p : ℝ} (hκ : |1 / 2 - p| ≤ 1 / 2)
    (w : ℝ) :
    ‖modelIntegrand (p : ℂ) (1 / 2) w * saddleLinear (line (1 / 2) w - (p : ℂ))‖
      ≤ 11 / 5 / Real.sqrt 2 * (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2)
          * (27 / 100 + 182 / 100 * |w + (1 / 2 - p) / 2|
              + 445 / 100 * (w + (1 / 2 - p) / 2) ^ 2
              + 593 / 100 * |w + (1 / 2 - p) / 2| ^ 3)) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2u : Real.sqrt 2 ≤ 1.41422 := sqrt_two_le
  have hπu : π ≤ 3.1416 := Real.pi_lt_d4.le
  have hsp : Real.sqrt 2 * π ≤ 1.41422 * 3.1416 :=
    mul_le_mul hs2u hπu Real.pi_pos.le (by norm_num)
  set u : ℝ := w + (1 / 2 - p) / 2 with hu
  have hu0 : (0 : ℝ) ≤ |u| := abs_nonneg u
  have husq : |u| ^ 2 = u ^ 2 := sq_abs u
  -- the model integrand, dominated by its Gaussian numerator of peak `e^{π/4} ≤ 11/5`
  have h8 : ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ 11 / 5 / Real.sqrt 2 * Real.exp (-(4 * π) * u ^ 2) :=
    (norm_modelIntegrand_le_exp_neg_mul_sq hκ w).trans (by
      rw [← hu, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs2]
      exact mul_le_mul_of_nonneg_right Real.exp_pi_div_four_le (Real.exp_nonneg _))
  -- the linear part of the discrepancy, as a cubic in the centred parameter
  have hY : ‖line (1 / 2) w - (p : ℂ)‖ ≤ Real.sqrt 2 * |u| + Real.sqrt 2 / 4 := by
    refine (norm_line_sub_ofReal_le' (1 / 2) w p).trans ?_
    rw [show Real.sqrt 2 * |u| + Real.sqrt 2 / 4 = Real.sqrt 2 * (|u| + 1 / 4) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [hu]; linarith) hs2.le
  have hcubic : ‖line (1 / 2) w - (p : ℂ)‖ / 2 + 2 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 3
      ≤ 27 / 100 + 182 / 100 * |u| + 445 / 100 * |u| ^ 2 + 593 / 100 * |u| ^ 3 := by
    have hY0 : (0 : ℝ) ≤ ‖line (1 / 2) w - (p : ℂ)‖ := norm_nonneg _
    have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcube : ‖line (1 / 2) w - (p : ℂ)‖ ^ 3
        ≤ 2 * Real.sqrt 2 * (|u| ^ 3 + 3 / 4 * |u| ^ 2 + 3 / 16 * |u| + 1 / 64) := by
      refine (pow_le_pow_left₀ hY0 hY 3).trans (le_of_eq ?_)
      rw [show (Real.sqrt 2 * |u| + Real.sqrt 2 / 4) ^ 3
          = Real.sqrt 2 * Real.sqrt 2 ^ 2
            * (|u| ^ 3 + 3 / 4 * |u| ^ 2 + 3 / 16 * |u| + 1 / 64) by ring, hs2sq]
      ring
    have hcube' : 2 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 3
        ≤ 4 * Real.sqrt 2 * π / 3 * |u| ^ 3 + Real.sqrt 2 * π * |u| ^ 2
          + Real.sqrt 2 * π / 4 * |u| + Real.sqrt 2 * π / 48 := by
      have h := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 2 * π / 3)
      calc 2 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 3
          ≤ 2 * π / 3 * (2 * Real.sqrt 2
              * (|u| ^ 3 + 3 / 4 * |u| ^ 2 + 3 / 16 * |u| + 1 / 64)) := h
        _ = _ := by ring
    -- the four coefficients, compared once and for all
    have hc0 : Real.sqrt 2 / 8 + Real.sqrt 2 * π / 48 ≤ 27 / 100 := by linarith
    have hc1 : Real.sqrt 2 / 2 + Real.sqrt 2 * π / 4 ≤ 182 / 100 := by linarith
    have hc2 : Real.sqrt 2 * π ≤ 445 / 100 := by linarith
    have hc3 : 4 * Real.sqrt 2 * π / 3 ≤ 593 / 100 := by linarith
    have p1 := mul_le_mul_of_nonneg_right hc1 hu0
    have p2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg |u|)
    have p3 := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0 3)
    linarith
  calc ‖modelIntegrand (p : ℂ) (1 / 2) w * saddleLinear (line (1 / 2) w - (p : ℂ))‖
      = ‖modelIntegrand (p : ℂ) (1 / 2) w‖ * ‖saddleLinear (line (1 / 2) w - (p : ℂ))‖ :=
        norm_mul _ _
    _ ≤ 11 / 5 / Real.sqrt 2 * Real.exp (-(4 * π) * u ^ 2)
          * (27 / 100 + 182 / 100 * |u| + 445 / 100 * |u| ^ 2 + 593 / 100 * |u| ^ 3) :=
        mul_le_mul h8 ((norm_saddleLinear_le _).trans hcubic) (norm_nonneg _) (by positivity)
    _ = _ := by rw [husq]; ring

/-- The radius `A = W - 1/4` surviving the recentring of the model Gaussian is at least
`81/100` above the threshold `T ≥ 16`. -/
private theorem le_sharpSplitRadius_sub_quarter {t : ℝ} (ht : 16 ≤ t / (2 * π)) :
    81 / 100 ≤ sharpSplitRadius t - 1 / 4 := by
  have hs2u : Real.sqrt 2 ≤ 1.41422 := sqrt_two_le
  have hS4 : 4 ≤ Real.sqrt (t / (2 * π)) := four_le_sqrt ht
  rw [sharpSplitRadius, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

/-- The numerical bound closing the linear tail estimate: past `A = 81/100` the Gaussian factor
`e^{-4πA²}` beats the single power of `√T` that the linear term carries. -/
private theorem linear_tail_constant_le {S A : ℝ} (hS : 0 ≤ S) (hA : 81 / 100 ≤ A)
    (hSA : S ≤ 5 * A) :
    S * (Real.exp (-(4 * π) * A ^ 2)
        * (27 / 100 / A + 182 / 100 + 2 * (445 / 100) * A + 2 * (593 / 100) * A ^ 2))
      ≤ π / 110 := by
  have hπ : (3.14 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have hA0 : (0 : ℝ) < A := by linarith
  -- the tail polynomial is dominated by a single monomial
  have hP : 27 / 100 / A + 182 / 100 + 2 * (445 / 100) * A + 2 * (593 / 100) * A ^ 2
      ≤ 27 * A ^ 2 := by
    have h1 : 27 / 100 / A ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hA0 (by norm_num)]
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hA) hA0.le]
  -- `A³e^{-4πA²}` is decreasing past `81/100`, where already `4π(81/100)² ≥ 3`
  have hmono : A ^ 3 * Real.exp (-(4 * π) * A ^ 2)
      ≤ (81 / 100 : ℝ) ^ 3 * Real.exp (-(4 * π) * (81 / 100 : ℝ) ^ 2) :=
    pow_mul_exp_neg_mul_sq_le (by positivity) (by norm_num) (by push_cast; nlinarith) hA
  -- and at `A = 81/100` the Gaussian is already smaller than `e^{-8}`
  have hnum : 135 * ((81 / 100 : ℝ) ^ 3 * Real.exp (-(4 * π) * (81 / 100 : ℝ) ^ 2))
      ≤ π / 110 := by
    have hthr : Real.exp (-(4 * π) * (81 / 100 : ℝ) ^ 2) * 2900 ≤ 1 := by
      rw [show -(4 * π) * (81 / 100 : ℝ) ^ 2 = -(4 * π * (81 / 100 : ℝ) ^ 2) by ring]
      exact exp_neg_mul_le_one (n := 8) (by norm_num) (by push_cast; nlinarith)
    nlinarith [Real.exp_pos (-(4 * π) * (81 / 100 : ℝ) ^ 2)]
  calc S * (Real.exp (-(4 * π) * A ^ 2)
        * (27 / 100 / A + 182 / 100 + 2 * (445 / 100) * A + 2 * (593 / 100) * A ^ 2))
      ≤ S * (Real.exp (-(4 * π) * A ^ 2) * (27 * A ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le) hS
    _ ≤ 5 * A * (Real.exp (-(4 * π) * A ^ 2) * (27 * A ^ 2)) :=
        mul_le_mul_of_nonneg_right hSA (by positivity)
    _ = 135 * (A ^ 3 * Real.exp (-(4 * π) * A ^ 2)) := by ring
    _ ≤ 135 * ((81 / 100 : ℝ) ^ 3 * Real.exp (-(4 * π) * (81 / 100 : ℝ) ^ 2)) := by gcongr
    _ ≤ π / 110 := hnum

/-- The linear term outside the inner region (`riemann_siegel_first.tex`,
`lem:rsf_linear_tail`): over `|w| > W = (√T - 1)/(2√2)` the `T^{-1/2}`-linear part `P₁(y)/√T` of
the saddle discrepancy contributes at most `T^{-1}/200`. -/
theorem norm_integral_linear_tail_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * ∫ w in (Set.Icc (-sharpSplitRadius t) (sharpSplitRadius t))ᶜ,
        modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * (saddleLinear (line (1 / 2) w - ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ))
              / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ))‖
      ≤ 1 / 200 / (t / (2 * π)) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2u : Real.sqrt 2 ≤ 1.41422 := sqrt_two_le
  have hπ : (3.14 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have hA81 : 81 / 100 ≤ sharpSplitRadius t - 1 / 4 := le_sharpSplitRadius_sub_quarter ht
  have hS4 : 4 ≤ Real.sqrt (t / (2 * π)) := four_le_sqrt ht
  -- abbreviations for the splitting radius, the saddle `√T` and the fractional part `p`
  set W : ℝ := sharpSplitRadius t with hWdef
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ) with hpdef
  have hW : W = (S - 1) / (2 * Real.sqrt 2) := by rw [hWdef, hSdef, sharpSplitRadius]
  have hTS : S ^ 2 = t / (2 * π) := by rw [hSdef]; exact Real.sq_sqrt hT0.le
  clear_value p S W
  have hS0 : (0 : ℝ) < S := by linarith
  have hκ : |1 / 2 - p| ≤ 1 / 2 := by
    rw [abs_le, hpdef]
    constructor <;> linarith
  -- the radius surviving the recentring of the model Gaussian
  set A : ℝ := W - 1 / 4 with hAdef
  have hA0 : (0 : ℝ) < A := by linarith
  have hAW : A + |(1 / 2 - p) / 2| ≤ W := by
    rw [hAdef, abs_div, abs_two]
    linarith
  have hbA : (1 : ℝ) ≤ 4 * π * A ^ 2 := by nlinarith
  have hSA : S ≤ 5 * A := by
    have hkey : (S + 5 / 4) * (2 * Real.sqrt 2) ≤ 5 * (S - 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hs2u hS0.le]
    have h5 : S + 5 / 4 ≤ 5 * ((S - 1) / (2 * Real.sqrt 2)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    rw [hAdef, hW]
    linarith
  -- the Gaussian majorant: the model Gaussian against a cubic in the centred parameter
  set maj : ℝ → ℝ := fun w ↦ 11 / 5 / Real.sqrt 2 *
    (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
      (27 / 100 + 182 / 100 * |w + (1 / 2 - p) / 2|
        + 445 / 100 * (w + (1 / 2 - p) / 2) ^ 2
        + 593 / 100 * |w + (1 / 2 - p) / 2| ^ 3)) with hmajdef
  have hmajint : Integrable maj := by
    rw [hmajdef]
    exact ((integrable_exp_neg_mul_sq_mul_poly (b := 4 * π) (by positivity) _ _ _
      _).comp_add_right _).const_mul _
  clear_value maj
  -- integrability of the linear term against the model integrand
  have hFint := integrable_modelIntegrand_mul_saddleLinear_div (p : ℂ) (S : ℂ)
  -- the pointwise majorant, valid on the whole line
  have key : ∀ w ∈ (Set.Icc (-W) W)ᶜ, ‖modelIntegrand (p : ℂ) (1 / 2) w
      * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖ ≤ maj w / S := by
    intro w _
    rw [show modelIntegrand (p : ℂ) (1 / 2) w
          * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))
        = modelIntegrand (p : ℂ) (1 / 2) w * saddleLinear (line (1 / 2) w - (p : ℂ))
            / (S : ℂ) by ring, norm_div, Complex.norm_real, Real.norm_of_nonneg hS0.le,
      div_le_div_iff_of_pos_right hS0]
    simp only [hmajdef]
    exact norm_modelIntegrand_mul_saddleLinear_le hκ w
  -- the Gaussian tail against the cubic, at the surviving radius `A`
  have htail : ∫ w in (Set.Icc (-W) W)ᶜ, maj w
      ≤ 11 / 5 / Real.sqrt 2 * (Real.exp (-(4 * π) * A ^ 2) / (4 * π)
          * (27 / 100 / A + 182 / 100 + 2 * (445 / 100) * A + 2 * (593 / 100) * A ^ 2)) := by
    simp only [hmajdef]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le (b := 4 * π)
      (by positivity) hA0 hAW hbA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  calc ‖(1 + I) * ∫ w in (Set.Icc (-W) W)ᶜ, modelIntegrand (p : ℂ) (1 / 2) w
        * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖
      ≤ Real.sqrt 2 * ∫ w in (Set.Icc (-W) W)ᶜ, ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))‖ :=
        norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * ∫ w in (Set.Icc (-W) W)ᶜ, maj w / S :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hFint.norm.integrableOn
          (hmajint.div_const S).integrableOn measurableSet_Icc.compl key) hs2.le
    _ = Real.sqrt 2 * (∫ w in (Set.Icc (-W) W)ᶜ, maj w) / S := by
        rw [integral_div]
        ring
    _ ≤ Real.sqrt 2 * (11 / 5 / Real.sqrt 2 * (Real.exp (-(4 * π) * A ^ 2) / (4 * π)
          * (27 / 100 / A + 182 / 100 + 2 * (445 / 100) * A + 2 * (593 / 100) * A ^ 2))) / S := by
        gcongr
    _ = 11 / (20 * π) * (S * (Real.exp (-(4 * π) * A ^ 2)
          * (27 / 100 / A + 182 / 100 + 2 * (445 / 100) * A + 2 * (593 / 100) * A ^ 2)))
            / S ^ 2 := by
        field_simp
        ring
    _ ≤ 1 / 200 / S ^ 2 := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 20 * π)]
        linarith [linear_tail_constant_le hS0.le (by linarith) hSA]
    _ = 1 / 200 / (t / (2 * π)) := by rw [hTS]

/-- The linear term over the inner region is the third derivative of the model integral
(`riemann_siegel_first.tex`, `lem:rsf_linear_tail`, second display): the truncated linear integral
differs from `-M'''(p)T^{-1/2}/(96π²)` by at most `T^{-1}/200`. -/
theorem norm_integral_linear_add_iteratedDeriv_three_modelIntegral_le {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) {ν : ℕ} (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * (∫ w in Set.Icc (-sharpSplitRadius t) (sharpSplitRadius t),
          modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
            * (saddleLinear (line (1 / 2) w - ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ))
                / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)))
        + iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2))
            ((Real.sqrt (t / (2 * π)) - ν : ℝ)) / (96 * (π : ℂ) ^ 2)
          / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)‖
      ≤ 1 / 200 / (t / (2 * π)) := by
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ) with hpdef
  set W : ℝ := sharpSplitRadius t with hWdef
  set F : ℝ → ℂ := fun w ↦ modelIntegrand (p : ℂ) (1 / 2) w
    * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)) with hFdef
  have hFeq : ∀ w : ℝ, F w = -(1 / 2) / (S : ℂ) * modelMomentIntegrand 1 (p : ℂ) (1 / 2) w
      + -(2 * (π : ℂ) * I / 3) / (S : ℂ) * modelMomentIntegrand 3 (p : ℂ) (1 / 2) w := fun w ↦ by
    rw [hFdef]
    simp only [modelMomentIntegrand, saddleLinear]
    ring
  have h1 := integrable_modelMomentIntegrand 1 (p : ℂ) hhalf
  have h3 := integrable_modelMomentIntegrand 3 (p : ℂ) hhalf
  have hFint : Integrable F := integrable_modelIntegrand_mul_saddleLinear_div (p : ℂ) (S : ℂ)
  -- the full-line integral is the moment identity of `lem:rsf_c1`
  have hfull : (1 + I) * ∫ w : ℝ, F w
      = -(iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2))
          / (S : ℂ) := by
    rw [funext hFeq, integral_add (h1.const_mul _) (h3.const_mul _), integral_const_mul,
      integral_const_mul,
      show (1 + I) * ((-(1 / 2) / (S : ℂ) * ∫ w : ℝ, modelMomentIntegrand 1 (p : ℂ) (1 / 2) w)
            + -(2 * (π : ℂ) * I / 3) / (S : ℂ) * ∫ w : ℝ, modelMomentIntegrand 3 (p : ℂ) (1 / 2) w)
          = (-(1 / 2) * modelMoment 1 (p : ℂ) (1 / 2)
              - 2 * (π : ℂ) * I / 3 * modelMoment 3 (p : ℂ) (1 / 2)) / (S : ℂ) by
        simp only [modelMoment]; ring,
      neg_half_modelMoment_one_sub_eq (p : ℂ) hhalf]
    ring
  -- and the inner region is the whole line minus the tail
  have hsplit : (∫ w in Set.Icc (-W) W, F w) + ∫ w in (Set.Icc (-W) W)ᶜ, F w = ∫ w : ℝ, F w :=
    integral_add_compl measurableSet_Icc hFint
  have hrewrite : (1 + I) * (∫ w in Set.Icc (-W) W, F w)
      + iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
        / (S : ℂ) = -((1 + I) * ∫ w in (Set.Icc (-W) W)ᶜ, F w) := by
    rw [← hsplit] at hfull
    linear_combination hfull
  rw [hrewrite, norm_neg]
  exact norm_integral_linear_tail_le ht hν hν'

end Zeta.RiemannSiegel

end MercuriSource41

/- Source module Zeta.RiemannSiegel.Phase. -/
section MercuriSource42

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Gaussian majorant for the Riemann–Siegel phase

Along the slanted contour `Zeta.RiemannSiegel.line a` the modulus of the Riemann–Siegel integrand
`x^{-1/2-it} e^{iπx²}` is `‖x‖^{-1/2} e^{φ(w)}`, where
`φ(w) = t · slantArg (L(a)(w)) - 2πw(a + w)` (`riemann_siegel.tex`, `sec:rs_bound`). This file
bounds `φ` by a Gaussian, `φ(w) ≤ -πw² + B|w|`, which makes the shifted contour integral small: the
constant `B = 2π|T - a²|/a` measures how far the crossing point `a` sits from the saddle `√T`, and
vanishes when the contour crosses exactly at the saddle.

Everything reduces to elementary inequalities for `arctan`, stated here for the normalised argument
`g(r) = arctan(1 + 2r) - π/4` of the contour point `L(a)(ra)`, which is independent of `a`, whence
the name `Zeta.RiemannSiegel.lineArg`.

That majorant discards a factor `4` in the Gaussian exponent, which is irrelevant when the region
of interest starts at `|w| ≍ T^{1/12}` and fatal when it starts at `|w| ≍ √T/(2√2)`, so the sharp
forms are recorded here as well (`riemann_siegel.tex`, `lem:rs_arctan_sharp` onwards). The gain
comes from never estimating `g` itself but only the *defect* `ψ(r) = r - g(r)`, in terms of which
`λ g - r - r² = ε g - r² - ψ` identically, with `ε = λ - 1`. The sharp phase bound splits at
`w = -a/2`, and is sharp to leading order on the half carrying the saddle: at `ε = 0` and `|w| ≪ a`
it reads `φ(w) ≤ -4πw² + O(w³/a)`, against the truth `φ(w) = -4πw² + O(w³/a)`. The linear term
`B|w|` is the same in both, and cannot be improved: it is the displacement of the crossing
point from the saddle.

## Main results

* `Zeta.RiemannSiegel.lineArg_eq_arctan`: the Möbius form `g(r) = arctan(r/(1 + r))`;
* `Zeta.RiemannSiegel.strictMono_lineArg`: `g` is strictly increasing, with `g(0) = 0`;
* `Zeta.RiemannSiegel.lineArg_le`, `Zeta.RiemannSiegel.lineArg_le_self`: the quadratic majorant
  `g(r) ≤ r + r²/2`, and `g(r) ≤ r` for `r ≥ 0`;
* `Zeta.RiemannSiegel.lineArg_le_sub_div`: the sharp majorant `ψ(r) ≥ r²/(1 + |r|)`, `r ≥ -½`;
* `Zeta.RiemannSiegel.mul_lineArg_sub_le`: the perturbed majorant
  `λ g(r) - r - r² ≤ -r²/2 + |λ - 1| |r|` for `|λ - 1| ≤ 1`;
* `Zeta.RiemannSiegel.mul_lineArg_sub_le'`,
  `Zeta.RiemannSiegel.mul_lineArg_sub_le_of_le_neg_half`: the sharp perturbed majorants on the two
  ranges `r ≥ -½` and `r ≤ -½`;
* `Zeta.RiemannSiegel.phase`, `Zeta.RiemannSiegel.norm_slantCpow_mul_exp_eq_phase`: the exponent
  `φ` and the factorisation of the integrand's modulus through it;
* `Zeta.RiemannSiegel.phase_le`: the Gaussian majorant `φ(w) ≤ -πw² + B|w|`;
* `Zeta.RiemannSiegel.phase_le'`, `Zeta.RiemannSiegel.phase_le_of_le_neg_half`: the sharp Gaussian
  majorants `φ(w) ≤ -2πw² - (1 - |ε|) 2πaw²/(a + |w|) + B|w|` and `φ(w) ≤ -πw²`.
-/

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

/-- The **normalised argument along the slanted contour**, `g(r) = arctan(1 + 2r) - π/4`: the value
of `Zeta.RiemannSiegel.slantArg` at the contour point `L(a)(ra)`, which depends only on `r`. -/
noncomputable def lineArg (r : ℝ) : ℝ := Real.arctan (1 + 2 * r) - π / 4

@[simp]
theorem lineArg_zero : lineArg 0 = 0 := by simp [lineArg, Real.arctan_one]

private theorem lineArg_neg_half : lineArg (-(1 / 2)) = -(π / 4) := by norm_num [lineArg]

/-- The normalised argument is strictly increasing. -/
theorem strictMono_lineArg : StrictMono lineArg := fun _ _ h ↦ by
  simpa [lineArg] using Real.arctan_lt_arctan_iff.2 (by linarith)

theorem lineArg_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lineArg r :=
  lineArg_zero ▸ strictMono_lineArg.monotone hr

theorem lineArg_nonpos {r : ℝ} (hr : r ≤ 0) : lineArg r ≤ 0 :=
  lineArg_zero ▸ strictMono_lineArg.monotone hr

/-- The derivative of the normalised argument. -/
theorem hasDerivAt_lineArg (r : ℝ) : HasDerivAt lineArg (2 / (1 + (1 + 2 * r) ^ 2)) r := by
  have h : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have h' := h.arctan.sub_const (π / 4)
  rw [show 1 / (1 + (1 + 2 * r) ^ 2) * 2 = 2 / (1 + (1 + 2 * r) ^ 2) by ring] at h'
  exact h'

/-- The normalised argument as a single arctangent, `g(r) = arctan(r/(1 + r))` on `(-1, ∞)`. -/
theorem lineArg_eq_arctan {r : ℝ} (hr : -1 < r) : lineArg r = Real.arctan (r / (1 + r)) := by
  have h := Real.arctan_add (x := 1 + 2 * r) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one, show (1 + 2 * r + -1) / (1 - (1 + 2 * r) * -1)
      = r / (1 + r) by
    rw [show (1 : ℝ) - (1 + 2 * r) * -1 = 2 * (1 + r) by ring,
      show (1 : ℝ) + 2 * r + -1 = 2 * r by ring, mul_div_mul_left _ _ two_ne_zero]] at h
  rw [lineArg]
  linarith

/-- The sharp majorant for the normalised argument on `[0, ∞)`, `g(r) ≤ r/(1 + r)`: the
`r ≥ 0` half of `Zeta.RiemannSiegel.lineArg_le_sub_div`. -/
private theorem lineArg_le_div {r : ℝ} (hr : 0 ≤ r) : lineArg r ≤ r / (1 + r) := by
  rw [lineArg_eq_arctan (by linarith)]
  exact Real.arctan_le_self (by positivity)

/-- The normalised argument is dominated by the identity on `[0, ∞)`. -/
theorem lineArg_le_self {r : ℝ} (hr : 0 ≤ r) : lineArg r ≤ r :=
  (lineArg_le_div hr).trans <| by rw [div_le_iff₀ (by linarith)]; nlinarith

/-- The sharp majorant for the normalised argument on `[-½, 0]`: the `r ≤ 0` half of
`Zeta.RiemannSiegel.lineArg_le_sub_div`. -/
private theorem lineArg_le_div_one_sub {r : ℝ} (hr : -(1 / 2) ≤ r) (hr0 : r ≤ 0) :
    lineArg r ≤ (r - 2 * r ^ 2) / (1 - r) := by
  have hne : (1 : ℝ) - r ≠ 0 := ne_of_gt (by linarith)
  have hd : ∀ x : ℝ, x < 1 → HasDerivAt (fun y : ℝ ↦ 2 * y + 1 - 1 / (1 - y) - lineArg y)
      (2 - (0 * (1 - x) - 1 * (0 - 1)) / (1 - x) ^ 2 - 2 / (1 + (1 + 2 * x) ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    exact (h1.sub ((hasDerivAt_const x (1 : ℝ)).div
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      (sub_ne_zero_of_ne hx.ne'))).sub (hasDerivAt_lineArg x)
  have hanti : AntitoneOn (fun y : ℝ ↦ 2 * y + 1 - 1 / (1 - y) - lineArg y)
      (Set.Icc (-(1 / 2) : ℝ) 0) := by
    have hmem : ∀ x ∈ interior (Set.Icc (-(1 / 2) : ℝ) 0), -(1 / 2) < x ∧ x < 0 := fun x hx ↦ by
      rwa [interior_Icc, Set.mem_Ioo] at hx
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun x ↦ 2 - (0 * (1 - x) - 1 * (0 - 1)) / (1 - x) ^ 2 - 2 / (1 + (1 + 2 * x) ^ 2))
      (fun x hx ↦ (hd x (by linarith [(Set.mem_Icc.1 hx).2])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (by linarith [(hmem x hx).2])).hasDerivWithinAt) fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := hmem x hx
    have hden : (0 : ℝ) < 1 + (1 + 2 * x) ^ 2 := by positivity
    have hden' : (0 : ℝ) < (1 - x) ^ 2 := pow_pos (by linarith) 2
    rw [show (0 * (1 - x) - 1 * (0 - 1)) / (1 - x) ^ 2 = 1 / (1 - x) ^ 2 by ring]
    -- `1 + (1 + 2x)² + 2(1 - x)² - 2(1 - x)²(1 + (1 + 2x)²) = 2x²(5 + 4x - 4x²) ≥ 0` on `[-½, 0]`
    have hkey : (2 : ℝ) ≤ 1 / (1 - x) ^ 2 + 2 / (1 + (1 + 2 * x) ^ 2) := by
      rw [div_add_div _ _ hden'.ne' hden.ne', le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ 5 + 4 * x - 4 * x ^ 2)]
    linarith
  have h := hanti (Set.mem_Icc.2 ⟨hr, hr0⟩) (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩) hr0
  norm_num [lineArg_zero] at h
  rw [show (r - 2 * r ^ 2) / (1 - r) = 2 * r + 1 - (1 - r)⁻¹ by field_simp; ring]
  linarith

/-- The quadratic majorant for `arctan`, `arctan(1 + 2r) ≤ π/4 + r + r²/2`. -/
theorem lineArg_le (r : ℝ) : lineArg r ≤ r + r ^ 2 / 2 := by
  rcases le_total 0 r with hr | hr
  · nlinarith [lineArg_le_self hr, sq_nonneg r]
  rcases le_total (-(1 / 2) : ℝ) r with hr' | hr'
  · refine (lineArg_le_div_one_sub hr' hr).trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - r)]
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith : (0 : ℝ) ≤ 3 - r)]
  · -- `g(r) ≤ g(-½) = -π/4 < -½ ≤ r + r²/2`
    have h : lineArg r ≤ -(π / 4) := lineArg_neg_half ▸ strictMono_lineArg.monotone hr'
    linarith [Real.pi_gt_three, sq_nonneg (r + 1)]

/-- The sharp majorant for the normalised argument (`riemann_siegel.tex`,
`lem:rs_arctan_sharp`): the defect `ψ(r) = r - g(r)` is at least `r²/(1 + |r|)` for `r ≥ -½`. The
threshold `-½` is not sharp; the bound holds down to `r = -1.082…`. -/
theorem lineArg_le_sub_div {r : ℝ} (hr : -(1 / 2) ≤ r) : lineArg r ≤ r - r ^ 2 / (1 + |r|) := by
  rcases le_total 0 r with h | h
  · have hne : (1 : ℝ) + r ≠ 0 := by positivity
    have heq : r - r ^ 2 / (1 + r) = r / (1 + r) := by field_simp; ring
    rw [abs_of_nonneg h, heq]
    exact lineArg_le_div h
  · have hne : (1 : ℝ) - r ≠ 0 := (show (0 : ℝ) < 1 - r by linarith).ne'
    have heq : r - r ^ 2 / (1 + -r) = (r - 2 * r ^ 2) / (1 - r) := by
      rw [show (1 : ℝ) + -r = 1 - r by ring]
      field_simp
      ring
    rw [abs_of_nonpos h, heq]
    exact lineArg_le_div_one_sub hr h

/-- The cost of perturbing the normalised argument, `c g(r) ≤ |c| (|r| + ψ(r))` in terms of
the defect `ψ(r) = r - g(r)`. -/
theorem mul_lineArg_le (c r : ℝ) : c * lineArg r ≤ |c| * (|r| + (r - lineArg r)) := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
    nlinarith [lineArg_nonneg h, lineArg_le_self h, le_abs_self c, abs_nonneg c]
  · rw [abs_of_nonpos h]
    nlinarith [lineArg_nonpos h, neg_abs_le c, abs_nonneg c]

/-- The perturbed majorant for the normalised argument. -/
theorem mul_lineArg_sub_le {lam r : ℝ} (hone : |lam - 1| ≤ 1) :
    lam * lineArg r - r - r ^ 2 ≤ -(r ^ 2 / 2) + |lam - 1| * |r| := by
  -- The two terms are bounded together: `|g r| ≤ |r|` fails (`g'` attains `2` at `r = -1/2`),
  -- and the global bound `|g| ≤ 2|r|` would double `B` in `phase_le`. For `r < 0` the loss is
  -- absorbed by the slack in `lineArg_le`.
  linarith [mul_lineArg_le (lam - 1) r, mul_nonneg (abs_nonneg (lam - 1)) (sq_nonneg r),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - |lam - 1|)
      (by linarith [lineArg_le r] : (0 : ℝ) ≤ r ^ 2 / 2 + (r - lineArg r))]

/-- The sharp perturbed majorant for the normalised argument (`riemann_siegel.tex`,
`lem:rs_arctan_perturbed_sharp`), on the range `r ≥ -½`. -/
theorem mul_lineArg_sub_le' {lam r : ℝ} (hone : |lam - 1| ≤ 1) (hr : -(1 / 2) ≤ r) :
    lam * lineArg r - r - r ^ 2
      ≤ -r ^ 2 - (1 - |lam - 1|) * (r ^ 2 / (1 + |r|)) + |lam - 1| * |r| := by
  linarith [mul_lineArg_le (lam - 1) r,
    mul_le_mul_of_nonneg_left
      (by linarith [lineArg_le_sub_div hr] : r ^ 2 / (1 + |r|) ≤ r - lineArg r)
      (by linarith : (0 : ℝ) ≤ 1 - |lam - 1|)]

/-- The sharp perturbed majorant for the normalised argument (`riemann_siegel.tex`,
`lem:rs_arctan_perturbed_sharp`), on the range `r ≤ -½`. -/
theorem mul_lineArg_sub_le_of_le_neg_half {lam r : ℝ} (hlam : 2 / π ≤ lam) (hr : r ≤ -(1 / 2)) :
    lam * lineArg r - r - r ^ 2 ≤ -(r ^ 2 / 2) := by
  have hg : lineArg r ≤ -(π / 4) := lineArg_neg_half ▸ strictMono_lineArg.monotone hr
  have hg0 : lineArg r ≤ 0 := by linarith [Real.pi_pos]
  -- multiplying `λ ≥ 2/π` by the negative number `g(r)`, then `g(r) ≤ -π/4`
  have h2 : 2 / π * lineArg r ≤ -(1 / 2) := by
    have h := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 / π)
    rwa [show 2 / π * -(π / 4) = -(1 / 2) by field_simp; norm_num] at h
  linarith [mul_le_mul_of_nonpos_right hlam hg0, sq_nonneg (r + 1)]

theorem slantArg_line_eq_lineArg {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) = lineArg (w / a) := by
  rw [slantArg_line ha, lineArg, show (a + 2 * w) / a = 1 + 2 * (w / a) by field_simp]

/-- The **Riemann–Siegel phase**: the exponent controlling the modulus of the integrand
`x^{-1/2-it} e^{iπx²}` along the slanted contour `L(a)`. -/
noncomputable def phase (t a w : ℝ) : ℝ := t * slantArg (line a w) - 2 * π * w * (a + w)

/-- The Riemann–Siegel phase exponentiates to the modulus of the integrand. -/
theorem norm_slantCpow_mul_exp_eq_phase {a : ℝ} (ha : a ≠ 0) (t w : ℝ) :
    ‖slantCpow (line a w) (-(1 / 2 + (t : ℂ) * I)) * exp (π * I * line a w ^ 2)‖
      = ‖line a w‖ ^ (-(1 / 2) : ℝ) * Real.exp (phase t a w) := by
  rw [norm_mul, norm_slantCpow (line_ne_zero ha w), Complex.norm_exp_pi_mul_I_mul_sq,
    line_re, line_im, phase,
    show (-(1 / 2 + (t : ℂ) * I)).re = -(1 / 2) by simp,
    show (-(1 / 2 + (t : ℂ) * I)).im = -t by simp,
    show Real.exp (slantArg (line a w) * -t) = (Real.exp (t * slantArg (line a w)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring,
    div_eq_mul_inv, inv_inv, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Rescaling by `2πa²` turns a majorant for `λ g(r) - r - r²` at `λ = T/a²`, `r = w/a` into one
for the phase. -/
private theorem phase_le_of_le {t a : ℝ} (ha : 0 < a) {w R : ℝ}
    (h : t / (2 * π) / a ^ 2 * lineArg (w / a) - w / a - (w / a) ^ 2 ≤ R) :
    phase t a w ≤ 2 * π * a ^ 2 * R := by
  have ha' : a ≠ 0 := ha.ne'
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * π * a ^ 2)
  rw [show 2 * π * a ^ 2 * (t / (2 * π) / a ^ 2 * lineArg (w / a) - w / a - (w / a) ^ 2)
      = t * lineArg (w / a) - 2 * π * w * (a + w) by field_simp; ring] at h2
  rwa [phase, slantArg_line_eq_lineArg ha]

/-- The perturbation `λ = T/a²` of the ideal value `1` is within range of the perturbed
majorants. -/
private theorem abs_div_sq_sub_one_le {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hT : t / (2 * π) ≤ 2 * a ^ 2) : |t / (2 * π) / a ^ 2 - 1| ≤ 1 := by
  have ha₂ : (0 : ℝ) < a ^ 2 := by positivity
  have h0 : 0 ≤ t / (2 * π) / a ^ 2 := by positivity
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ ha₂]
  linarith

/-- The perturbation `λ = T/a²` measured against the saddle. -/
private theorem abs_div_sq_sub_one_eq {t a : ℝ} (ha : 0 < a) :
    |t / (2 * π) / a ^ 2 - 1| = |t / (2 * π) - a ^ 2| / a ^ 2 := by
  have ha' : a ≠ 0 := ha.ne'
  have ha₂ : (0 : ℝ) < a ^ 2 := by positivity
  rw [show t / (2 * π) / a ^ 2 - 1 = (t / (2 * π) - a ^ 2) / a ^ 2 by field_simp,
    abs_div, abs_of_pos ha₂]

/-- The Gaussian majorant for the Riemann–Siegel phase, with constant `B = 2π|T - a²|/a` for
`T = t/2π`: the distance from the crossing point `a` to the saddle `√T` of the integrand. -/
theorem phase_le {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hT : t / (2 * π) ≤ 2 * a ^ 2) (w : ℝ) :
    phase t a w ≤ -(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w| := by
  have ha' : a ≠ 0 := ha.ne'
  refine (phase_le_of_le ha
    (mul_lineArg_sub_le (r := w / a) (abs_div_sq_sub_one_le ht ha hT))).trans_eq ?_
  rw [abs_div_sq_sub_one_eq ha, abs_div, abs_of_pos ha]
  field_simp

/-- The sharp Gaussian majorant for the Riemann–Siegel phase (`riemann_siegel.tex`,
`lem:rs_phase_sharp`), on the half `w ≥ -a/2` of the contour carrying the saddle. -/
theorem phase_le' {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hT : t / (2 * π) ≤ 2 * a ^ 2)
    {w : ℝ} (hw : -(a / 2) ≤ w) :
    phase t a w
      ≤ -(2 * π * w ^ 2)
        - (1 - |t / (2 * π) - a ^ 2| / a ^ 2) * (2 * π * a * w ^ 2 / (a + |w|))
        + 2 * π * |t / (2 * π) - a ^ 2| / a * |w| := by
  have ha' : a ≠ 0 := ha.ne'
  have hr : -(1 / 2 : ℝ) ≤ w / a := by rw [le_div_iff₀ ha]; linarith
  refine (phase_le_of_le ha
    (mul_lineArg_sub_le' (r := w / a) (abs_div_sq_sub_one_le ht ha hT) hr)).trans_eq ?_
  rw [abs_div_sq_sub_one_eq ha, abs_div, abs_of_pos ha,
    show (1 : ℝ) + |w| / a = (a + |w|) / a by field_simp]
  field_simp

/-- The sharp Gaussian majorant for the Riemann–Siegel phase (`riemann_siegel.tex`,
`lem:rs_phase_sharp`) on the half `w ≤ -a/2` of the contour away from the saddle, where the
crossing point is passed and no linear term survives. -/
theorem phase_le_of_le_neg_half {t a : ℝ} (ha : 0 < a) (hT : 2 / π * a ^ 2 ≤ t / (2 * π))
    {w : ℝ} (hw : w ≤ -(a / 2)) :
    phase t a w ≤ -(π * w ^ 2) := by
  have ha' : a ≠ 0 := ha.ne'
  have hlam : 2 / π ≤ t / (2 * π) / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hT
  have hr : w / a ≤ -(1 / 2 : ℝ) := by rw [div_le_iff₀ ha]; linarith
  refine (phase_le_of_le ha
    (mul_lineArg_sub_le_of_le_neg_half (r := w / a) hlam hr)).trans_eq ?_
  field_simp

end Zeta.RiemannSiegel

end MercuriSource42

/- Source module Zeta.RiemannSiegel.Bound. -/
section MercuriSource43

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The order-zero bound for the shifted Riemann–Siegel integral

On the critical line `s = 1/2 + it` the contour integral `Zeta.RiemannSiegel.contourIntegral` over
the far contour `L(a)` is *small*, of size `O(t^{-1/4})`, and it is this smallness that makes the
Riemann–Siegel formula an approximation (`riemann_siegel.tex`, `sec:rs_bound`).

The bound is `2^{5/4} a^{-1/2} e^{B²/4π}`, with `B = 2π|T - a²|/a`: along a half-integer contour the
integrand has modulus `‖x‖^{-1/2} e^{φ(w)} / (2|sin πx|)` with `‖x‖ ≥ a/√2` and `2|sin πx| ≥ √2`,
while the phase estimate `Zeta.RiemannSiegel.phase_le` dominates `e^{φ}` by the Gaussian
`e^{-πw² + B|w|}`, of integral at most `2 e^{B²/4π}`.

The crossing point `a` is taken at the half-integer `⌊√T⌋ + 1/2` nearest the saddle `√T` of the
integrand, `T = t/2π`. Crossing at the saddle itself would make `B = 0`, but there the lower bound
on `|sin πx|` degenerates; the resulting loss, a factor `e^{B²/4π} ≤ 37.12`, is exactly what the
first-order theory recovers as the classical correction term `Ψ(p)`.

## Main results

* `Zeta.RiemannSiegel.norm_contourIntegrand_le`: the Gaussian majorant for the integrand;
* `Zeta.RiemannSiegel.norm_contourIntegrand_le'`: its sharp form for `|w| ≥ 1`, which keeps both the
  phase and the full exponential decay of the kernel's denominator;
* `Zeta.RiemannSiegel.norm_contourIntegral_le`: `|I(1/2 + it, a)| ≤ 2^{5/4} a^{-1/2} e^{B²/4π}`;
* `Zeta.RiemannSiegel.norm_contourIntegral_le_ninetyFive`,
  `Zeta.RiemannSiegel.norm_contourIntegral_le_hundredFiftyOne`: the numerical forms
  `≤ 95 T^{-1/4}` and `≤ 151 t^{-1/4}`, valid for `t ≥ 32π`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The gap between `T` and `a²` at a crossing point `a` within `½` of the saddle `S = √T`. -/
theorem abs_sub_sq_le {T S a : ℝ} (hTS : S ^ 2 = T) (h0 : 0 ≤ S + a) (h1 : S - 1 / 2 ≤ a)
    (h2 : a ≤ S + 1 / 2) : |T - a ^ 2| ≤ a + 1 / 4 := by
  rw [← hTS, show S ^ 2 - a ^ 2 = (S - a) * (S + a) by ring, abs_mul, abs_of_nonneg h0]
  calc |S - a| * (S + a) ≤ 1 / 2 * (S + a) := by
        gcongr
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ ≤ a + 1 / 4 := by linarith

/-- The comparison `T ≤ c⁴a²` in the `rpow` exponents of the order-zero bound. -/
theorem rpow_neg_half_le_mul_rpow_neg_quarter {T a c : ℝ} (ha : 0 < a) (hT : 0 < T) (hc : 0 < c)
    (h : T ≤ c ^ 4 * a ^ 2) : a ^ (-(1 / 2) : ℝ) ≤ c * T ^ (-(1 / 4) : ℝ) := by
  have key : T ^ (1 / 4 : ℝ) ≤ c * a ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow hT.le h (by norm_num)).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c 4,
        ← Real.rpow_natCast a 2, ← Real.rpow_mul hc.le, ← Real.rpow_mul ha.le]
      norm_num
  rw [Real.rpow_neg ha.le, Real.rpow_neg hT.le, inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hT _)]
  linarith

/-- The triangle bound for a multiplicative perturbation `E - 1`. -/
theorem norm_mul_sub_one_le (A E : ℂ) : ‖A * (E - 1)‖ ≤ ‖A * E‖ + ‖A‖ := by
  rw [mul_sub, mul_one]
  exact norm_sub_le _ _

/-- The crossing point controls the contour: `|x|^{-1/2} ≤ 2^{1/4} a^{-1/2}` along `L(a)`,
since `|x| ≥ a/√2`. -/
private theorem norm_line_rpow_neg_half_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖line a w‖ ^ (-(1 / 2) : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hlb : (0 : ℝ) < a / Real.sqrt 2 := by positivity
  have hxlb : a / Real.sqrt 2 ≤ ‖line a w‖ := norm_line_ge a w
  rw [show 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) = (a / Real.sqrt 2) ^ (-(1 / 2) : ℝ) by
    rw [Real.div_rpow ha0.le hs2.le, Real.rpow_neg hs2.le,
      show Real.sqrt 2 ^ (1 / 2 : ℝ) = 2 ^ (1 / 4 : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
      div_inv_eq_mul]
    ring]
  exact Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num) (Set.mem_Ioi.2 hlb)
    (Set.mem_Ioi.2 (hlb.trans_le hxlb)) hxlb

/-- The Gaussian majorant for the Riemann–Siegel integrand on the critical line. -/
theorem norm_contourIntegrand_le {t a : ℝ} {n : ℤ} (ht : 0 ≤ t) (ha : a = n + 1 / 2) (ha0 : 0 < a)
    (hT : t / (2 * π) ≤ 2 * a ^ 2) (w : ℝ) :
    ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) / Real.sqrt 2 *
        Real.exp (-(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w|) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsinlb : Real.sqrt 2 / 2 ≤ ‖sin ((π : ℂ) * line a w)‖ := norm_sin_pi_mul_line_ge ha w
  have hpow := norm_line_rpow_neg_half_le ha0 w
  have hph : Real.exp (phase t a w)
      ≤ Real.exp (-(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w|) :=
    Real.exp_le_exp.2 (phase_le ht ha0 hT w)
  rw [norm_contourIntegrand, norm_slantCpow_mul_exp_eq_phase ha0.ne' t w, div_mul_eq_mul_div]
  gcongr
  linarith

/-- The sharp majorant for the integrand outside the unit interval: beyond `|w| = 1` the
kernel's denominator contributes its full exponential decay `e^{π|w|}`, and the phase appears
as is (`riemann_siegel_first.tex`, `lem:rsf_outer_sharp`). The only hypothesis on `a` is
positivity: away from the real axis the lower bound on `|sin (πx)|` is uniform. -/
theorem norm_contourIntegrand_le' {t a : ℝ} (ha0 : 0 < a) {w : ℝ} (hw : 1 ≤ |w|) :
    ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ 100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
        * Real.exp (phase t a w - π * |w|) := by
  have hE : (0 : ℝ) < Real.exp (π * |w|) := Real.exp_pos _
  have hsin : 99 / 200 * Real.exp (π * |w|) ≤ ‖sin ((π : ℂ) * line a w)‖ :=
    mul_exp_le_norm_sin_pi_mul_line a hw
  have hpow := norm_line_rpow_neg_half_le ha0 w
  have hEp : (0 : ℝ) < Real.exp (phase t a w) := Real.exp_pos _
  have hsin2 : (0 : ℝ) < 2 * ‖sin ((π : ℂ) * line a w)‖ := by nlinarith
  have hK0 : (0 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg ha0.le _)
  rw [norm_contourIntegrand, norm_slantCpow_mul_exp_eq_phase ha0.ne' t w, div_le_iff₀ hsin2,
    Real.exp_sub]
  calc ‖line a w‖ ^ (-(1 / 2) : ℝ) * Real.exp (phase t a w)
      ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) * Real.exp (phase t a w) :=
        mul_le_mul_of_nonneg_right hpow hEp.le
    _ = 100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
          * (Real.exp (phase t a w) / Real.exp (π * |w|)) * (99 / 100 * Real.exp (π * |w|)) := by
        field_simp
    _ ≤ 100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
          * (Real.exp (phase t a w) / Real.exp (π * |w|))
          * (2 * ‖sin ((π : ℂ) * line a w)‖) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (mul_nonneg (by norm_num) hK0) (by positivity))

/-- The order-zero bound for the shifted Riemann–Siegel integral, in which `B = 2π|T - a²|/a`
measures the distance, in units of the contour, from the crossing point `a` to the saddle `√T`. -/
theorem norm_contourIntegral_le {t a : ℝ} {n : ℤ} (ht : 0 ≤ t) (ha : a = n + 1 / 2) (ha0 : 0 < a)
    (hT : t / (2 * π) ≤ 2 * a ^ 2) :
    ‖contourIntegral (1 / 2 + t * I) a‖
      ≤ 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) *
        Real.exp ((2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π)) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  set B := 2 * π * |t / (2 * π) - a ^ 2| / a
  set K := 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) / Real.sqrt 2 with hKdef
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hint := integrable_contourIntegrand (1 / 2 + (t : ℂ) * I) ha0 (by positivity)
    (norm_sin_pi_mul_line_ge ha)
  have hbody : ∫ w : ℝ, ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ K * (2 * Real.exp (B ^ 2 / (4 * π))) := by
    calc ∫ w : ℝ, ‖contourIntegrand (1 / 2 + t * I) a w‖
        ≤ ∫ w : ℝ, K * Real.exp (-(π * w ^ 2) + B * |w|) :=
          integral_mono hint.norm ((integrable_exp_neg_pi_mul_sq_add_mul_abs B).const_mul K)
            fun w ↦ norm_contourIntegrand_le ht ha ha0 hT w
      _ = K * ∫ w : ℝ, Real.exp (-(π * w ^ 2) + B * |w|) := integral_const_mul K _
      _ ≤ K * (2 * Real.exp (B ^ 2 / (4 * π))) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_pi_mul_sq_add_mul_abs_le B) hK0
  have hconst : Real.sqrt 2 * (K * 2) = 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) := by
    rw [hKdef, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    field_simp
  calc ‖contourIntegral (1 / 2 + t * I) a‖
      ≤ Real.sqrt 2 * ∫ w : ℝ, ‖contourIntegrand (1 / 2 + t * I) a w‖ := by
        rw [contourIntegral]; exact norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * (K * (2 * Real.exp (B ^ 2 / (4 * π)))) :=
        mul_le_mul_of_nonneg_left hbody hs2.le
    _ = 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) * Real.exp (B ^ 2 / (4 * π)) := by
        rw [← hconst]; ring

private theorem exp_three_point_six_le : Real.exp 3.60643 ≤ 37.12 := by
  have hexp4 : Real.exp 4 ≤ 54.5981501 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4).trans (by norm_num)
  have hq : (1.4710186 : ℝ) ≤ Real.exp 0.39357 := by
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.39357)]
  have hsplit : Real.exp 3.60643 * Real.exp 0.39357 = Real.exp 4 := by
    rw [← Real.exp_add]; norm_num
  linarith [mul_nonneg (Real.exp_pos (3.60643 : ℝ)).le (sub_nonneg.2 hq)]

private theorem two_rpow_five_div_four_le : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 2.379 := by
  rw [show (2 : ℝ) ^ (5 / 4 : ℝ) = 2 * Real.sqrt (Real.sqrt 2) by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (5 / 4 : ℝ) = 1 + 1 / 2 * (1 / 2) by norm_num, Real.rpow_add two_pos, Real.rpow_one]]
  have hs : Real.sqrt (Real.sqrt 2) ≤ 1.1895 :=
    (Real.sqrt_le_left (by norm_num)).2 ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
  linarith

private theorem two_mul_pi_rpow_one_div_four_le : (2 * π : ℝ) ^ (1 / 4 : ℝ) ≤ 1.5833 := by
  rw [show (2 * π : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (2 * π)) by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
    norm_num]
  exact (Real.sqrt_le_left (by norm_num)).2
    ((Real.sqrt_le_left (by norm_num)).2 (by nlinarith [Real.pi_lt_d6]))

/-- The numerical form of the order-zero bound, at the half-integer crossing point nearest the
saddle: `|I(1/2 + it, ⌊√T⌋ + 1/2)| ≤ 95 T^{-1/4}` for `t ≥ 32π`. -/
theorem norm_contourIntegral_le_ninetyFive {t a : ℝ} {n : ℤ} (ht : 32 * π ≤ t) (ha : a = n + 1 / 2)
    (hn : (n : ℝ) ≤ Real.sqrt (t / (2 * π))) (hn' : Real.sqrt (t / (2 * π)) < n + 1) :
    ‖contourIntegral (1 / 2 + t * I) a‖ ≤ 95 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  have hpi := Real.pi_pos
  have ht0 : (0 : ℝ) ≤ t := by nlinarith
  have hT0 : (0 : ℝ) ≤ t / (2 * π) := by positivity
  have hT16 : (16 : ℝ) ≤ t / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  set S := Real.sqrt (t / (2 * π)) with hSdef
  have hS0 : (0 : ℝ) ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = t / (2 * π) := Real.sq_sqrt hT0
  have hS4 : (4 : ℝ) ≤ S := by nlinarith
  have haS : S - 1 / 2 ≤ a := by rw [ha]; linarith
  have haS' : a ≤ S + 1 / 2 := by rw [ha]; linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have ha35 : (7 : ℝ) / 2 ≤ a := by linarith
  have hTle : t / (2 * π) ≤ 2 * a ^ 2 := by nlinarith
  -- the crossing point is within `1/2` of the saddle, so `B ≤ 15π/7`
  have habs : |t / (2 * π) - a ^ 2| ≤ a + 1 / 4 := abs_sub_sq_le hSsq (by linarith) haS haS'
  have hB0 : (0 : ℝ) ≤ 2 * π * |t / (2 * π) - a ^ 2| / a := by positivity
  have hB : 2 * π * |t / (2 * π) - a ^ 2| / a ≤ 15 * π / 7 := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 2 * π),
      mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ a - 7 / 2)]
  have hBsq : (2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π) ≤ 3.60643 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hB, hB0, Real.pi_lt_d6, mul_nonneg hpi.le
      (by linarith [Real.pi_lt_d6] : (0 : ℝ) ≤ 3.141593 - π)]
  -- the loss from crossing at a half-integer
  have hexp : Real.exp ((2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π)) ≤ 37.12 :=
    (Real.exp_le_exp.2 hBsq).trans exp_three_point_six_le
  -- `a^{-1/2} ≤ 1.07 T^{-1/4}`, since `a ≥ (7/8)√T`
  have hrpow : a ^ (-(1 / 2) : ℝ) ≤ 1.07 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) :=
    rpow_neg_half_le_mul_rpow_neg_quarter ha0 (by linarith) (by norm_num) (by nlinarith)
  refine (norm_contourIntegral_le ht0 ha ha0 hTle).trans ?_
  have hTpow : (0 : ℝ) ≤ (t / (2 * π)) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg hT0 _
  calc 2 ^ (5 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) *
        Real.exp ((2 * π * |t / (2 * π) - a ^ 2| / a) ^ 2 / (4 * π))
      ≤ 2.379 * (1.07 * (t / (2 * π)) ^ (-(1 / 4) : ℝ)) * 37.12 :=
        mul_le_mul (mul_le_mul two_rpow_five_div_four_le hrpow (by positivity) (by norm_num)) hexp
          (Real.exp_pos _).le (by positivity)
    _ ≤ 95 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by linarith

/-- The order-zero bound in terms of `t`: `|I(1/2 + it, a)| ≤ 151 t^{-1/4}`. -/
theorem norm_contourIntegral_le_hundredFiftyOne {t a : ℝ} {n : ℤ} (ht : 32 * π ≤ t)
    (ha : a = n + 1 / 2) (hn : (n : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hn' : Real.sqrt (t / (2 * π)) < n + 1) :
    ‖contourIntegral (1 / 2 + t * I) a‖ ≤ 151 * t ^ (-(1 / 4) : ℝ) := by
  have hpi := Real.pi_pos
  have ht0 : (0 : ℝ) < t := by nlinarith
  refine (norm_contourIntegral_le_ninetyFive ht ha hn hn').trans ?_
  have hsplit : (t / (2 * π)) ^ (-(1 / 4) : ℝ)
      = t ^ (-(1 / 4) : ℝ) * (2 * π) ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow ht0.le (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π),
      div_inv_eq_mul]
  have h0 : (0 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht0.le _
  rw [hsplit]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 two_mul_pi_rpow_one_div_four_le)]

end Zeta.RiemannSiegel

end MercuriSource43

/- Source module Zeta.RiemannSiegel.Inner. -/
section MercuriSource44

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The inner saddle-point estimate

The error committed by replacing the Riemann–Siegel integrand by its Gaussian model at the saddle is
`Zeta.RiemannSiegel.contourIntegral_sub_mul_modelIntegral`: the model integrand integrated against
`e^Δ - 1`, with `Δ` the saddle discrepancy `Zeta.RiemannSiegel.saddleDiscrepancy`. That integral is
estimated by splitting the contour at `|w| = W`, `W = T^{1/12}` the **splitting radius**
`Zeta.RiemannSiegel.splitRadius`; this file treats the inner region `|w| ≤ W`
(`riemann_siegel_first.tex`, `lem:rsf_inner`).

The exponent `1/12` enters only through `splitRadius_pow_six`, `√T = W^6`, in the parametrisation of
which every estimate on the inner region becomes a polynomial inequality in `W` alone.

## Main results

* `Zeta.RiemannSiegel.splitRadius`: the splitting radius `W = T^{1/12}`;
* `Zeta.RiemannSiegel.norm_integral_inner_le` (`riemann_siegel_first.tex`, `lem:rsf_inner`): the
  inner integral is at most `21 T^{-1/2}`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The **splitting radius** `W = T^{1/12}`, `T = t/2π` (`riemann_siegel_first.tex`,
`sec:rsf_saddle`). -/
noncomputable def splitRadius (t : ℝ) : ℝ := (t / (2 * π)) ^ ((12 : ℝ)⁻¹)

theorem splitRadius_pos {t : ℝ} (ht : 0 < t) : 0 < splitRadius t :=
  Real.rpow_pos_of_pos (by positivity) _

theorem splitRadius_pow_twelve {t : ℝ} (ht : 0 < t) : splitRadius t ^ 12 = t / (2 * π) := by
  have hT : (0 : ℝ) < t / (2 * π) := by positivity
  rw [splitRadius, ← Real.rpow_natCast _ 12, ← Real.rpow_mul hT.le]
  norm_num

theorem splitRadius_pow_six {t : ℝ} (ht : 0 < t) :
    splitRadius t ^ 6 = Real.sqrt (t / (2 * π)) := by
  rw [← splitRadius_pow_twelve ht, show splitRadius t ^ 12 = (splitRadius t ^ 6) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (splitRadius_pos ht).le 6)]

theorem le_splitRadius {t c : ℝ} (hc : 0 < c) (ht : c ^ 12 ≤ t / (2 * π)) :
    c ≤ splitRadius t := by
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp
    (lt_of_lt_of_le (by positivity) ht)
  refine le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (splitRadius_pos ht0).le ?_
  rwa [splitRadius_pow_twelve ht0]

/-- Powers of `W` below the sixth, against the sixth. -/
private theorem mul_pow_le_pow_six {W : ℝ} (hW0 : 0 < W) (hW : (3.16 : ℝ) ≤ W) {j k : ℕ}
    (hjk : j + k = 6) : (3.16 : ℝ) ^ j * W ^ k ≤ W ^ 6 := by
  rw [show W ^ 6 = W ^ j * W ^ k by rw [← pow_add, hjk]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hW j) (pow_nonneg hW0.le k)

/-- **The two pointwise hypotheses of the inner region**, in the parametrisation `√T = W^6` that
turns both into polynomial inequalities in `W` alone. -/
private theorem inner_pointwise_bounds {W : ℝ} (hW0 : 0 < W) (hW : (3.16 : ℝ) ≤ W) :
    1 / 2 + 1.415 * W ≤ W ^ 6 / 2
      ∧ 1 / 2 + 1.415 * W + 4 * π / 3 * (1 / 2 + 1.415 * W) ^ 3 ≤ W ^ 6 := by
  have h1 : (3.16 : ℝ) ^ 5 * W ^ 1 ≤ W ^ 6 := mul_pow_le_pow_six hW0 hW rfl
  have h2 : (3.16 : ℝ) ^ 4 * W ^ 2 ≤ W ^ 6 := mul_pow_le_pow_six hW0 hW rfl
  have h3 : (3.16 : ℝ) ^ 3 * W ^ 3 ≤ W ^ 6 := mul_pow_le_pow_six hW0 hW rfl
  have h4 : (3.16 : ℝ) ^ 6 * W ^ 0 ≤ W ^ 6 := mul_pow_le_pow_six hW0 hW rfl
  -- clearing `π` from the cubic term, so that both halves are rational in `W`
  have hc : 4 * π / 3 ≤ 4.1888 := by linarith [Real.pi_lt_d4]
  have hcube := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ (1 / 2 + 1.415 * W) ^ 3 by positivity)
  norm_num at h1 h4
  exact ⟨by nlinarith, by nlinarith⟩

/-- **The numerical constant of the inner estimate.** -/
private theorem two_mul_exp_mul_moment_sum_le :
    2 * Real.exp (π / 4) * ((0.854 + 4 * π / 3 * 0.854 ^ 3) * Real.sqrt (π / (4 * π))
        + (1.415 + 3 * (4 * π / 3) * 0.854 ^ 2 * 1.415) / (4 * π)
        + 3 * (4 * π / 3) * 0.854 * 1.415 ^ 2 * (Real.sqrt (π / (4 * π)) / (2 * (4 * π)))
        + 4 * π / 3 * 1.415 ^ 3 / (4 * π) ^ 2) ≤ 21 := by
  have hπ1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hπ2 : π < 3.1416 := Real.pi_lt_d4
  have hsq : Real.sqrt (π / (4 * π)) = 1 / 2 := by
    rw [show π / (4 * π) = (1 / 2 : ℝ) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by norm_num)
  have hform : (0.854 + 4 * π / 3 * 0.854 ^ 3) * Real.sqrt (π / (4 * π))
      + (1.415 + 3 * (4 * π / 3) * 0.854 ^ 2 * 1.415) / (4 * π)
      + 3 * (4 * π / 3) * 0.854 * 1.415 ^ 2 * (Real.sqrt (π / (4 * π)) / (2 * (4 * π)))
      + 4 * π / 3 * 1.415 ^ 3 / (4 * π) ^ 2
      = 0.854 / 2 + 2 * π / 3 * 0.854 ^ 3 + 1.415 / (4 * π) + 0.854 ^ 2 * 1.415
        + 0.854 * 1.415 ^ 2 / 4 + 1.415 ^ 3 / (12 * π) := by
    rw [hsq]
    field_simp
    ring
  rw [hform]
  have hbr0 : (0 : ℝ) ≤ 0.854 / 2 + 2 * π / 3 * 0.854 ^ 3 + 1.415 / (4 * π) + 0.854 ^ 2 * 1.415
      + 0.854 * 1.415 ^ 2 / 4 + 1.415 ^ 3 / (12 * π) := by positivity
  have hbr : 0.854 / 2 + 2 * π / 3 * 0.854 ^ 3 + 1.415 / (4 * π) + 0.854 ^ 2 * 1.415
      + 0.854 * 1.415 ^ 2 / 4 + 1.415 ^ 3 / (12 * π) ≤ 3.4 := by
    have h1 : (1.415 : ℝ) / (4 * π) ≤ 1.415 / (4 * 3.1415) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : (1.415 : ℝ) ^ 3 / (12 * π) ≤ 1.415 ^ 3 / (12 * 3.1415) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    nlinarith
  have hE : Real.exp (π / 4) ≤ 2.72 :=
    (Real.exp_le_exp.2 (by linarith : π / 4 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have h := mul_le_mul hE hbr hbr0 (by norm_num : (0 : ℝ) ≤ 2.72)
  linarith

/-- The cube of a linear function of `|u|`, collected into a cubic in `|u|` of the shape that
`integral_exp_neg_mul_sq_mul_poly` integrates. -/
private theorem add_mul_abs_add_cube_eq (c A B u : ℝ) :
    A + B * |u| + c * (A + B * |u|) ^ 3
      = A + c * A ^ 3 + (B + 3 * c * A ^ 2 * B) * |u| + 3 * c * A * B ^ 2 * u ^ 2
        + c * B ^ 3 * |u| ^ 3 := by
  rw [← sq_abs u]
  ring

/-- **The pointwise estimate on the inner region**: the perturbed model integrand is a Gaussian
times the size of the saddle discrepancy. -/
private theorem norm_modelIntegrand_mul_exp_sub_one_le {t : ℝ} (ht : 0 < t) {ν : ℕ} {p S w : ℝ}
    (hS : S = Real.sqrt (t / (2 * π))) (hp : p = S - ν) (hκ : |1 / 2 - p| ≤ 1 / 2)
    (hu : ‖line (1 / 2) w - (p : ℂ)‖ ≤ S / 2)
    (hΔ : ‖line (1 / 2) w - (p : ℂ)‖ + 4 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 3 ≤ S) :
    ‖modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ 2 * Real.exp (π / 4) / (Real.sqrt 2 * S) *
        (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
          (‖line (1 / 2) w - (p : ℂ)‖
            + 4 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 3)) := by
  have hs2' : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hS0 : 0 < S := by rw [hS]; exact Real.sqrt_pos.2 (by positivity)
  have hS0' : S ≠ 0 := hS0.ne'
  -- the contour of the model integral is the contour of `I(s, a)` translated by `ν`
  have hxy := line_sub_ofReal_sub hp w
  have hx : ‖line ((ν : ℝ) + 1 / 2) w - ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)‖
      ≤ Real.sqrt (t / (2 * π)) / 2 := by
    rw [← hS, hxy]
    exact hu
  have hd1 := norm_saddleDiscrepancy_le ht hx
  rw [← hS, hxy] at hd1
  -- abbreviations for the distance to the saddle and for the discrepancy itself
  set Y : ℝ := ‖line (1 / 2) w - (p : ℂ)‖ with hYdef
  set D : ℂ := saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w) with hDdef
  -- the discrepancy is at most one, so `e^Δ - 1` costs a factor two
  have hΔ1 : ‖D‖ ≤ 1 := hd1.trans ((div_le_one hS0).2 hΔ)
  have h7 : ‖exp D - 1‖ ≤ 2 * ((Y + 4 * π / 3 * Y ^ 3) / S) :=
    (Complex.norm_exp_sub_one_le hΔ1).trans (by linarith)
  -- the model integrand is dominated by its Gaussian numerator, of peak `e^{π/4}`
  have h8 := norm_modelIntegrand_le_exp_neg_mul_sq hκ w
  calc ‖modelIntegrand (p : ℂ) (1 / 2) w * (exp D - 1)‖
      = ‖modelIntegrand (p : ℂ) (1 / 2) w‖ * ‖exp D - 1‖ := norm_mul _ _
    _ ≤ Real.exp (π / 4) * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) / Real.sqrt 2
          * (2 * ((Y + 4 * π / 3 * Y ^ 3) / S)) :=
        mul_le_mul h8 h7 (norm_nonneg _) (by positivity)
    _ = 2 * Real.exp (π / 4) / (Real.sqrt 2 * S) *
          (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) * (Y + 4 * π / 3 * Y ^ 3)) := by
        field_simp

/-- **The inner saddle-point estimate** (`riemann_siegel_first.tex`, `lem:rsf_inner`): over the
region `|w| ≤ W = T^{1/12}` about the saddle, where the saddle discrepancy satisfies `|Δ| ≤ 1`, the
perturbation `e^Δ - 1` of the model integrand contributes at most `21 T^{-1/2}`. -/
theorem norm_integral_inner_le {t : ℝ} (ht : 10 ^ 6 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * ∫ w in Set.Icc (-splitRadius t) (splitRadius t),
        modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ 21 / Real.sqrt (t / (2 * π)) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hhalf : (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 := by norm_num
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2' : Real.sqrt 2 ≠ 0 := hs2.ne'
  have hsqrt2 : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  -- abbreviations for the splitting radius, the saddle `√T` and the fractional part `p`;
  -- their values are cleared, since every use goes through the equations below
  set W : ℝ := splitRadius t with hWdef
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ) with hpdef
  clear_value p S W
  have hS0 : 0 < S := by rw [hSdef]; exact Real.sqrt_pos.2 hT0
  have hS0' : S ≠ 0 := hS0.ne'
  have hW0 : 0 < W := by rw [hWdef]; exact splitRadius_pos ht0
  have hW6 : W ^ 6 = S := by rw [hWdef, hSdef]; exact splitRadius_pow_six ht0
  have hW316 : (3.16 : ℝ) ≤ W := by
    rw [hWdef]
    exact le_splitRadius (by norm_num) (le_trans (by norm_num) ht)
  have hκ : |1 / 2 - p| ≤ 1 / 2 := by
    rw [abs_le, hpdef]
    constructor <;> linarith
  -- the two pointwise hypotheses of the inner region, as inequalities in `W`
  obtain ⟨hMS, hMΔ⟩ := inner_pointwise_bounds hW0 hW316
  rw [hW6] at hMS hMΔ
  have hy : ∀ w ∈ Set.Icc (-W) W, ‖line (1 / 2) w - (p : ℂ)‖ ≤ 1 / 2 + 1.415 * W := fun w hw ↦
    (norm_line_sub_ofReal_le (1 / 2) w p).trans (by
      nlinarith [abs_le.2 ⟨hw.1, hw.2⟩, hκ, abs_nonneg w,
        mul_le_mul_of_nonneg_right hsqrt2 (abs_nonneg w)])
  have hQ : ∀ w : ℝ, ‖line (1 / 2) w - (p : ℂ)‖ ≤ 0.854 + 1.415 * |w + (1 / 2 - p) / 2| :=
    fun w ↦ (norm_line_sub_ofReal_le' (1 / 2) w p).trans (by
      nlinarith [mul_le_mul_of_nonneg_right hsqrt2 (abs_nonneg (w + (1 / 2 - p) / 2)),
        mul_le_mul_of_nonneg_left hκ (Real.sqrt_nonneg 2), abs_nonneg (1 / 2 - p)])
  -- the Gaussian majorant: a cubic in `|w + (½ - p)/2|` against a Gaussian centred there
  set c₀ : ℝ := 0.854 + 4 * π / 3 * 0.854 ^ 3 with hc₀
  set c₁ : ℝ := 1.415 + 3 * (4 * π / 3) * 0.854 ^ 2 * 1.415 with hc₁
  set c₂ : ℝ := 3 * (4 * π / 3) * 0.854 * 1.415 ^ 2 with hc₂
  set c₃ : ℝ := 4 * π / 3 * 1.415 ^ 3 with hc₃
  set maj : ℝ → ℝ := fun w ↦ 2 * Real.exp (π / 4) / (Real.sqrt 2 * S) *
    (Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
      (c₀ + c₁ * |w + (1 / 2 - p) / 2| + c₂ * (w + (1 / 2 - p) / 2) ^ 2
        + c₃ * |w + (1 / 2 - p) / 2| ^ 3)) with hmajdef
  clear_value maj c₃ c₂ c₁ c₀
  have hC0 : (0 : ℝ) ≤ 2 * Real.exp (π / 4) / (Real.sqrt 2 * S) :=
    div_nonneg (by positivity) (mul_nonneg hs2.le hS0.le)
  have hpoly0 : ∀ w : ℝ, (0 : ℝ) ≤ c₀ + c₁ * |w + (1 / 2 - p) / 2|
      + c₂ * (w + (1 / 2 - p) / 2) ^ 2 + c₃ * |w + (1 / 2 - p) / 2| ^ 3 := by
    intro w
    rw [hc₀, hc₁, hc₂, hc₃]
    positivity
  have hmaj0 : ∀ w : ℝ, 0 ≤ maj w := fun w ↦ by
    rw [hmajdef]
    exact mul_nonneg hC0 (mul_nonneg (Real.exp_nonneg _) (hpoly0 w))
  have hmajint : Integrable maj := by
    rw [hmajdef]
    exact ((integrable_exp_neg_mul_sq_mul_poly (b := 4 * π) (by positivity) c₀ c₁ c₂
      c₃).comp_add_right ((1 / 2 - p) / 2)).const_mul _
  -- the value of the majorant integral, by the absolute moments of a Gaussian
  set BR : ℝ := c₀ * Real.sqrt (π / (4 * π)) + c₁ / (4 * π)
    + c₂ * (Real.sqrt (π / (4 * π)) / (2 * (4 * π))) + c₃ / (4 * π) ^ 2 with hBR
  clear_value BR
  have hmajval : ∫ w : ℝ, maj w = 2 * Real.exp (π / 4) / (Real.sqrt 2 * S) * BR := by
    rw [hBR, hmajdef, integral_const_mul]
    congr 1
    rw [show (∫ w : ℝ, Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) *
          (c₀ + c₁ * |w + (1 / 2 - p) / 2| + c₂ * (w + (1 / 2 - p) / 2) ^ 2
            + c₃ * |w + (1 / 2 - p) / 2| ^ 3))
        = ∫ w : ℝ, (fun u : ℝ ↦ Real.exp (-(4 * π) * u ^ 2) *
          (c₀ + c₁ * |u| + c₂ * u ^ 2 + c₃ * |u| ^ 3)) (w + (1 / 2 - p) / 2) from rfl,
      integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(4 * π) * u ^ 2) *
        (c₀ + c₁ * |u| + c₂ * u ^ 2 + c₃ * |u| ^ 3)) ((1 / 2 - p) / 2),
      integral_exp_neg_mul_sq_mul_poly (by positivity)]
  -- the numerical value of the resulting constant, `2e^{π/4} · 3.379 ≤ 21`
  have hnum : 2 * Real.exp (π / 4) * BR ≤ 21 := by
    rw [hBR, hc₀, hc₁, hc₂, hc₃]
    exact two_mul_exp_mul_moment_sum_le
  -- integrability of the perturbed model integrand
  have hFint : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1) := by
    have h1 := integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht0 ν
    rw [← hSdef, ← hpdef] at h1
    have hsub : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
        * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))
          - modelIntegrand (p : ℂ) (1 / 2) w :=
      h1.sub (integrable_modelIntegrand (p : ℂ) hhalf)
    exact hsub.congr (.of_forall fun w ↦ by ring)
  -- the pointwise majorant on the inner region
  have key : ∀ w ∈ Set.Icc (-W) W, ‖modelIntegrand (p : ℂ) (1 / 2) w
      * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖ ≤ maj w := by
    intro w hw
    have hu : ‖line (1 / 2) w - (p : ℂ)‖ ≤ S / 2 := (hy w hw).trans hMS
    have hΔ : ‖line (1 / 2) w - (p : ℂ)‖
        + 4 * π / 3 * ‖line (1 / 2) w - (p : ℂ)‖ ^ 3 ≤ S := by
      refine le_trans ?_ hMΔ
      gcongr <;> exact hy w hw
    refine (norm_modelIntegrand_mul_exp_sub_one_le ht0 hSdef hpdef hκ hu hΔ).trans ?_
    rw [hmajdef]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) hC0
    rw [hc₀, hc₁, hc₂, hc₃, ← add_mul_abs_add_cube_eq (4 * π / 3) 0.854 1.415]
    gcongr <;> exact hQ w
  calc ‖(1 + I) * ∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ Real.sqrt 2 * ∫ w in Set.Icc (-W) W, ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖ :=
        norm_one_add_I_mul_integral_le _
    _ ≤ Real.sqrt 2 * ∫ w in Set.Icc (-W) W, maj w :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hFint.norm.integrableOn
          hmajint.integrableOn measurableSet_Icc key) hs2.le
    _ ≤ Real.sqrt 2 * ∫ w : ℝ, maj w :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hmajint (.of_forall hmaj0)) hs2.le
    _ = 2 * Real.exp (π / 4) * BR / S := by
        rw [hmajval]
        field_simp
    _ ≤ 21 / S := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hnum (inv_pos.2 hS0).le

end Zeta.RiemannSiegel

end MercuriSource44

/- Source module Zeta.RiemannSiegel.Outer. -/
section MercuriSource45

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The outer saddle-point estimate

Companion to `Zeta/RiemannSiegel/Inner.lean`: the region `|w| > W` of the contour, `W` the splitting
radius `Zeta.RiemannSiegel.splitRadius`, `W = T^{1/12}` (`riemann_siegel_first.tex`,
`lem:rsf_outer`). There the saddle discrepancy `Δ` is not small, so `e^Δ` and `1` are bounded
separately, the first by the order-zero Gaussian majorant
`Zeta.RiemannSiegel.norm_contourIntegrand_le` for the true integrand and the second by the
Gaussian numerator of the model. Both tails are super-polynomially small, and the
whole estimate is a `T`-uniform `T^{-1/2}`.

As in the inner region, the uniformity in `T` is obtained by substituting `√T = W^6`
(`splitRadius_pow_six`) and `W ≥ 3.16` (`le_splitRadius`): what has to be proved is the
single-variable inequality `320 W^6 ≤ e^{πW²/2}`, and that follows from the fourteenth term of
the exponential series.

## Main results

* `Zeta.RiemannSiegel.norm_integral_outer_le` (`riemann_siegel_first.tex`, `lem:rsf_outer`): the
  outer integral is at most `T^{-1/2}`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The uniformity in `T` of the outer estimate, as a polynomial inequality in `W = T^{1/12}`
alone. -/
private theorem mul_pow_six_le_exp {W : ℝ} (hW : (3.16 : ℝ) ≤ W) :
    320 * W ^ 6 ≤ Real.exp (π * W ^ 2 / 2) := by
  have hW0 : (0 : ℝ) < W := lt_of_lt_of_le (by norm_num) hW
  have hπ : (3.14 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have hfact : ((Nat.factorial 14 : ℕ) : ℝ) = 87178291200 := by
    norm_num [Nat.factorial]
  have hy : (0 : ℝ) ≤ π * W ^ 2 / 2 := by positivity
  -- the fourteenth term of the exponential series
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (π * W ^ 2 / 2) hy 14)
  rw [hfact, le_div_iff₀ (by norm_num : (0 : ℝ) < 87178291200),
    show (π * W ^ 2 / 2) ^ 14 = π ^ 14 * W ^ 6 * W ^ 22 / 2 ^ 14 by ring,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 14)]
  have hπ14 : (3.14 : ℝ) ^ 14 ≤ π ^ 14 := pow_le_pow_left₀ (by norm_num) hπ 14
  have hW22 : (3.16 : ℝ) ^ 22 ≤ W ^ 22 := pow_le_pow_left₀ (by norm_num) hW 22
  have hstep : (320 : ℝ) * 87178291200 * 2 ^ 14 ≤ π ^ 14 * W ^ 22 :=
    le_trans (by norm_num) (mul_le_mul hπ14 hW22 (by positivity) (by positivity))
  calc 320 * W ^ 6 * 87178291200 * 2 ^ 14
      = 320 * 87178291200 * 2 ^ 14 * W ^ 6 := by ring
    _ ≤ π ^ 14 * W ^ 22 * W ^ 6 := mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = π ^ 14 * W ^ 6 * W ^ 22 := by ring

/-- The pointwise majorant for the true integrand: renormalised by the saddle factor, the
Riemann–Siegel integrand along `L(ν + ½)` is a Gaussian of half the model's width. -/
private theorem norm_modelIntegrand_mul_exp_saddleDiscrepancy_le {t : ℝ} (ht : 0 < t) {ν : ℕ}
    (hS : (1000 : ℝ) ≤ Real.sqrt (t / (2 * π))) (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) (w : ℝ) :
    ‖modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
        * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))‖
      ≤ 1100 * Real.exp (-(π / 2) * w ^ 2) := by
  have hπ1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hπ2 : π < 3.1416 := Real.pi_lt_d4
  have hT0 : (0 : ℝ) < t / (2 * π) := by positivity
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  have hSsq : S ^ 2 = t / (2 * π) := Real.sq_sqrt hT0.le
  set a : ℝ := (ν : ℝ) + 1 / 2 with hadef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have haS1 : a - 1 / 2 ≤ S := by rw [hadef]; linarith
  have haS2 : S ≤ a + 1 / 2 := by rw [hadef]; linarith
  have ha1 : (999.5 : ℝ) ≤ a := by linarith
  have ha : a = ((ν : ℤ) : ℝ) + 1 / 2 := by rw [hadef]; push_cast; ring
  -- the crossing point is far enough out that the order-zero majorant applies
  have hTa : t / (2 * π) ≤ 2 * a ^ 2 := by rw [← hSsq]; nlinarith
  -- and near enough to the saddle that its Gaussian offset `B` is bounded
  have hTa2 : |t / (2 * π) - a ^ 2| ≤ a + 1 / 4 :=
    abs_sub_sq_le hSsq (by linarith) (by linarith) (by linarith)
  -- the Gaussian majorant of the order-zero bound, with half its exponent traded for a constant
  have hAM : -(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w|
      ≤ 7 + -(π / 2) * w ^ 2 := by
    have hB : 2 * π * |t / (2 * π) - a ^ 2| / a ≤ 6.29 := by
      rw [div_le_iff₀ ha0]
      nlinarith [mul_le_mul_of_nonneg_left hTa2 (by positivity : (0 : ℝ) ≤ 2 * π),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 3.1416 - π) (by linarith : (0 : ℝ) ≤ a)]
    nlinarith [mul_le_mul_of_nonneg_right hB (abs_nonneg w), sq_nonneg (|w| - 2.11),
      abs_nonneg w, sq_abs w, mul_nonneg (by linarith : (0 : ℝ) ≤ π - 3.1415) (sq_nonneg w)]
  -- the constants: the fourth root of two against the square root, and `T ≤ 1.001⁴a²`
  have hKR : 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) / Real.sqrt 2
      ≤ 1.001 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
    have h2rpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hcore : a ^ (-(1 / 2) : ℝ) ≤ 1.001 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) :=
      rpow_neg_half_le_mul_rpow_neg_quarter ha0 hT0 (by norm_num)
        (by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 999.5) ha0.le])
    rw [div_le_iff₀ hs2]
    nlinarith [Real.rpow_nonneg ha0.le (-(1 / 2) : ℝ), Real.rpow_nonneg hT0.le (-(1 / 4) : ℝ),
      hs2.le]
  -- the numerical constant `e^7`
  have hE : Real.exp 7 ≤ 1097 := by
    rw [show (7 : ℝ) = (7 : ℕ) by norm_num, ← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 7).trans (by norm_num)
  rw [norm_modelIntegrand_mul_exp_saddleDiscrepancy ht ν w,
    div_le_iff₀ (Real.rpow_pos_of_pos hT0 _)]
  calc ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) / Real.sqrt 2 *
        Real.exp (-(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w|) :=
        norm_contourIntegrand_le ht.le ha ha0 hTa w
    _ ≤ 1.001 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) * (Real.exp 7 * Real.exp (-(π / 2) * w ^ 2)) := by
        refine mul_le_mul hKR ?_ (Real.exp_nonneg _) (by positivity)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 hAM
    _ = 1.001 * Real.exp 7 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * Real.exp (-(π / 2) * w ^ 2)) := by
        ring
    _ ≤ 1100 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * Real.exp (-(π / 2) * w ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1100 * Real.exp (-(π / 2) * w ^ 2) * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by ring

/-- The pointwise majorant for the model integrand on the outer region `|w| > W`. -/
private theorem norm_modelIntegrand_le_outer {p W w : ℝ} (hκ : |1 / 2 - p| ≤ 1 / 2)
    (hW : (1 : ℝ) ≤ W) (hw : W < |w|) :
    ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ 1.93 * (Real.exp (-(π * W ^ 2))
        * Real.exp (-(2 * π) * (w + (1 / 2 - p) / 2) ^ 2)) := by
  have hπ := Real.pi_pos
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2' : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  -- the Gaussian numerator, of peak `e^{π/4}` and centre `-(½ - p)/2`
  have h8 := norm_modelIntegrand_le_exp_neg_mul_sq hκ w
  -- the shifted centre is still at distance at least `W - ¼` from the origin
  have h1 : |w| ≤ |w + (1 / 2 - p) / 2| + |(1 / 2 - p) / 2| := by
    simpa using abs_add_le (w + (1 / 2 - p) / 2) (-((1 / 2 - p) / 2))
  have hd : |(1 / 2 - p) / 2| ≤ 1 / 4 := by rw [abs_div, abs_two]; linarith
  have habs : W - 1 / 4 ≤ |w + (1 / 2 - p) / 2| := by linarith
  have h2u : W ^ 2 ≤ 2 * (w + (1 / 2 - p) / 2) ^ 2 := by
    rw [← sq_abs (w + (1 / 2 - p) / 2)]
    nlinarith [abs_nonneg (w + (1 / 2 - p) / 2)]
  have hexp : Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2)
      ≤ Real.exp (-(π * W ^ 2)) * Real.exp (-(2 * π) * (w + (1 / 2 - p) / 2) ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hπ.le (sub_nonneg.2 h2u)])
  have hconst : Real.exp (π / 4) / Real.sqrt 2 ≤ 1.93 := by
    rw [div_le_iff₀ hs2]
    nlinarith [(Real.exp_le_exp.2 (by linarith [Real.pi_lt_d4] : π / 4 ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.72)]
  calc ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ Real.exp (π / 4) * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) / Real.sqrt 2 := h8
    _ = Real.exp (π / 4) / Real.sqrt 2 * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) := by
        ring
    _ ≤ 1.93 * (Real.exp (-(π * W ^ 2))
          * Real.exp (-(2 * π) * (w + (1 / 2 - p) / 2) ^ 2)) :=
        mul_le_mul hconst hexp (Real.exp_nonneg _) (by norm_num)

/-- The outer saddle-point estimate (`riemann_siegel_first.tex`, `lem:rsf_outer`): the
contribution to the model integral of the region `|w| > W = T^{1/12}`, away from the saddle. -/
theorem norm_integral_outer_le {t : ℝ} (ht : 10 ^ 6 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * ∫ w in (Set.Icc (-splitRadius t) (splitRadius t))ᶜ,
        modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ 1 / Real.sqrt (t / (2 * π)) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hπ1 : (3.14 : ℝ) ≤ π := by linarith [Real.pi_gt_d4]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2' : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hS1000 : (1000 : ℝ) ≤ Real.sqrt (t / (2 * π)) :=
    Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hκ : |1 / 2 - (Real.sqrt (t / (2 * π)) - ν)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  -- the two pointwise majorants, and integrability of the perturbed model integrand
  have hGpt := norm_modelIntegrand_mul_exp_saddleDiscrepancy_le ht0 hS1000 hν hν'
  have hFint := integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν
  -- abbreviations for the splitting radius, the saddle `√T` and the fractional part `p`
  set W : ℝ := splitRadius t with hWdef
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ) with hpdef
  have hW0 : 0 < W := by rw [hWdef]; exact splitRadius_pos ht0
  have hW6 : W ^ 6 = S := by rw [hWdef, hSdef]; exact splitRadius_pow_six ht0
  have hW316 : (3.16 : ℝ) ≤ W := by
    rw [hWdef]
    exact le_splitRadius (by norm_num) (le_trans (by norm_num) ht)
  clear_value p S W
  have hS0 : (0 : ℝ) < S := by linarith
  -- the two Gaussian majorants
  set majG : ℝ → ℝ := fun w ↦ 1100 * Real.exp (-(π / 2) * w ^ 2) with hmajG
  set majH : ℝ → ℝ := fun w ↦ 1.93 * (Real.exp (-(π * W ^ 2))
    * Real.exp (-(2 * π) * (w + (1 / 2 - p) / 2) ^ 2)) with hmajH
  have hmajGint : Integrable majG :=
    (integrable_exp_neg_mul_sq (b := π / 2) (by positivity)).const_mul _
  have hmajHint : Integrable majH :=
    (((integrable_exp_neg_mul_sq (b := 2 * π)
      (by positivity)).comp_add_right ((1 / 2 - p) / 2)).const_mul _).const_mul _
  -- the two tail integrals
  have htailG : ∫ w in (Set.Icc (-W) W)ᶜ, majG w ≤ 223 * Real.exp (-(π / 2) * W ^ 2) := by
    rw [hmajG, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_le (b := π / 2)
      (by positivity) hW0) (by norm_num)).trans ?_
    have hpiW : (1100 : ℝ) ≤ 223 * (π / 2 * W) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hπ1) (sub_nonneg.2 hW316)]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < π / 2 * W)]
    nlinarith [Real.exp_pos (-(π / 2) * W ^ 2)]
  have htailH : ∫ w in (Set.Icc (-W) W)ᶜ, majH w ≤ 1.37 * Real.exp (-(π / 2) * W ^ 2) := by
    have hval : ∫ w : ℝ, majH w
        = 1.93 * (Real.exp (-(π * W ^ 2)) * Real.sqrt (π / (2 * π))) := by
      rw [hmajH, integral_const_mul, integral_const_mul,
        show (∫ w : ℝ, Real.exp (-(2 * π) * (w + (1 / 2 - p) / 2) ^ 2))
          = ∫ w : ℝ, (fun u : ℝ ↦ Real.exp (-(2 * π) * u ^ 2)) (w + (1 / 2 - p) / 2) from rfl,
        integral_add_right_eq_self (fun u : ℝ ↦ Real.exp (-(2 * π) * u ^ 2)) ((1 / 2 - p) / 2),
        integral_gaussian]
    have hsqrt : Real.sqrt (π / (2 * π)) ≤ 0.708 :=
      (Real.sqrt_le_left (by norm_num)).2 (by rw [div_le_iff₀ (by positivity)]; nlinarith [hπ1])
    have hEE : Real.exp (-(π * W ^ 2)) ≤ Real.exp (-(π / 2) * W ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, sq_nonneg W])
    refine (setIntegral_le_integral hmajHint (.of_forall fun w ↦ by positivity)).trans ?_
    rw [hval]
    nlinarith [Real.exp_pos (-(π * W ^ 2)), Real.sqrt_nonneg (π / (2 * π))]
  calc ‖(1 + I) * ∫ w in (Set.Icc (-W) W)ᶜ, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ Real.sqrt 2 * ∫ w in (Set.Icc (-W) W)ᶜ, ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖ :=
        norm_one_add_I_mul_integral_le _
    -- the pointwise bound on the outer region
    _ ≤ Real.sqrt 2 * ∫ w in (Set.Icc (-W) W)ᶜ, (majG w + majH w) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hFint.norm.integrableOn
          (hmajGint.add hmajHint).integrableOn measurableSet_Icc.compl fun w hw ↦ ?_) hs2.le
        simp only [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hw
        exact (norm_mul_sub_one_le _ _).trans
          (add_le_add (hGpt w) (norm_modelIntegrand_le_outer hκ (by linarith) hw))
    _ ≤ 320 * Real.exp (-(π / 2) * W ^ 2) := by
        rw [integral_add hmajGint.integrableOn hmajHint.integrableOn]
        nlinarith [add_le_add htailG htailH, (Real.exp_pos (-(π / 2) * W ^ 2)).le]
    -- and the final numerical step: `320 e^{-πW²/2} ≤ W^{-6} = T^{-1/2}`
    _ ≤ 1 / S := by
        rw [show Real.exp (-(π / 2) * W ^ 2) = 1 / Real.exp (π * W ^ 2 / 2) by
              rw [one_div, ← Real.exp_neg]; congr 1; ring,
          ← hW6, mul_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith [mul_pow_six_le_exp hW316]

end Zeta.RiemannSiegel

end MercuriSource45

/- Source module Zeta.RiemannSiegel.OuterSharp. -/
section MercuriSource46

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The sharp outer saddle-point estimate

Companion to `Zeta/RiemannSiegel/InnerSharp.lean`: the region `|w| > W` of the contour, at the
sharp splitting radius `W = Zeta.RiemannSiegel.sharpSplitRadius t = (√T - 1)/(2√2)`
(`riemann_siegel_first.tex`, `lem:rsf_outer_sharp`). As in the crude estimate
`Zeta.RiemannSiegel.norm_integral_outer_le`, `e^Δ` and `1` are bounded separately there. At the
sharp radius `|w| = W` is `O(1)`, so two of the crude bounds are replaced by sharp ones.

The kernel's denominator is bounded below by `(99/200) e^{π|w|}`
(`Zeta.RiemannSiegel.mul_exp_le_norm_sin_pi_mul_line`), as recorded in
`Zeta.RiemannSiegel.norm_contourIntegrand_le'`. The phase enters the bound: by
`Zeta.RiemannSiegel.phase_le'` the true tail decays like `e^{-23w²/4}` on the near side
`w ≥ -a/2` of the contour. On the far side `w ≤ -a/2`, where the contour is at distance
`a/2 ≥ 7/4` from the origin, the weaker `e^{-πw²}` of `Zeta.RiemannSiegel.phase_le_of_le_neg_half`
is used.

The uniformity in `T` is run in the radius, through the antitonicity of
`x ↦ x e^{-bx²}` past `bx² ≥ 1`: each of the three Gaussian tails reduces to a rational inequality
at the threshold `T = 16`, where `W = 1.06066…` and `A = W - 1/4 = 0.81066…`.

## Main results

* `Zeta.RiemannSiegel.norm_integral_outer_le'` (`riemann_siegel_first.tex`,
  `lem:rsf_outer_sharp`): over `|w| > W` the model integrand against `e^Δ - 1` contributes at most
  `T^{-1}/20`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- An explicit lower bound for `√2`. -/
private theorem le_sqrt_two : (1.41421 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)

/-- The sharp phase estimate against the kernel's exponential decay, on the near side
`w ≥ -a/2` of the contour and outside the splitting radius (`riemann_siegel_first.tex`,
`eq:rsf_outer_sharp_pointwise`, first line). -/
private theorem phase_sub_pi_mul_abs_le {t a W w : ℝ} (ht : 0 ≤ t) (ha : 7 / 2 ≤ a)
    (hD : |t / (2 * π) - a ^ 2| ≤ a + 1 / 4) (hT : t / (2 * π) ≤ 2 * a ^ 2)
    (hW : 106 / 100 ≤ W) (hWa : 2 * Real.sqrt 2 * W ≤ a) (hw : W ≤ |w|)
    (hw' : -(a / 2) ≤ w) :
    phase t a w - π * |w| ≤ -(23 / 4 * w ^ 2) := by
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hs2 : (1.41421 : ℝ) ≤ Real.sqrt 2 := le_sqrt_two
  have ha0 : (0 : ℝ) < a := by linarith
  have hph := phase_le' ht ha0 hT hw'
  set r : ℝ := |w|
  have hr0 : (0 : ℝ) < r := by linarith
  have hrsq : r ^ 2 = w ^ 2 := sq_abs w
  set D : ℝ := |t / (2 * π) - a ^ 2|
  -- the two consequences of `|T - a²| ≤ a + 1/4`: `ε ≤ 15/49` and `B ≤ 15π/7`
  have hε : D / a ^ 2 ≤ 15 / 49 := by
    rw [div_le_iff₀ (pow_pos ha0 2)]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (by linarith : (0 : ℝ) ≤ 15 * a + 7 / 2)]
  have hB : 2 * π * D / a ≤ 15 * π / 7 := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 ha),
      mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * π)]
  -- the contour factor `ar/(a + r)`, increasing in `r`
  have hWa' : 2.82842 * W ≤ a := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs2) (by linarith : (0 : ℝ) ≤ W)]
  have hQ : 73 / 100 * W ≤ a * r / (a + r) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hWa') (by linarith : (0 : ℝ) ≤ r - 73 / 100 * W),
      mul_nonneg (by linarith : (0 : ℝ) ≤ W) (sub_nonneg.2 hw), sq_nonneg W]
  set Q : ℝ := a * r / (a + r) with hQdef
  set B : ℝ := 2 * π * D / a
  set ε : ℝ := D / a ^ 2
  -- the pointwise inequality, divided by `r = |w| > 0`
  have hbracket : 0 ≤ (2 * π - 23 / 4) * r + (1 - ε) * (2 * π * Q) - (B - π) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * π - 23 / 4)
      (by linarith : (0 : ℝ) ≤ r - 106 / 100), Real.pi_pos,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)
        (by nlinarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * π * Q - 2 * π * (73 / 100 * (106 / 100)))]
  have hden : a + r ≠ 0 := ne_of_gt (by linarith)
  have hkey : (1 - ε) * (2 * π * a * w ^ 2 / (a + r)) = r * ((1 - ε) * (2 * π * Q)) := by
    rw [hQdef, ← hrsq]
    field_simp
  rw [hkey] at hph
  nlinarith [mul_nonneg hr0.le hbracket]

/-- The pointwise majorant for the true integrand outside the unit interval: the model
integrand against `e^Δ`, which is the Riemann–Siegel integrand along `L(ν + ½)` renormalised by the
saddle factor (`riemann_siegel_first.tex`, `lem:rsf_outer_sharp`, the true tail). -/
private theorem sqrt_two_mul_norm_modelIntegrand_mul_exp_saddleDiscrepancy_le {t : ℝ} (ht : 0 < t)
    {ν : ℕ} (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) (hS : 4 ≤ Real.sqrt (t / (2 * π)))
    {w : ℝ} (hw : 1 ≤ |w|) :
    Real.sqrt 2 * ‖modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
        * exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w))‖
      ≤ 19 / 10 * Real.exp (phase t ((ν : ℝ) + 1 / 2) w - π * |w|) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := div_pos ht (by positivity)
  have hs2u : Real.sqrt 2 ≤ 1.41422 := sqrt_two_le
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set a : ℝ := (ν : ℝ) + 1 / 2 with hadef
  have ha0 : (0 : ℝ) < a := by rw [hadef]; positivity
  have haS : S ≤ a + 1 / 2 := by rw [hadef]; linarith
  have ha : (7 : ℝ) / 2 ≤ a := by rw [hadef]; linarith
  have hS0 : (0 : ℝ) ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = t / (2 * π) := Real.sq_sqrt hT0.le
  -- the constant `P = (100/99)√2 2^{1/4} (S/a)^{1/2} ≤ 19/10`, via `T ≤ 1.07⁴a²`
  have h2rpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 1.19 := by
    rw [show (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt 2) by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num]
    exact (Real.sqrt_le_left (by norm_num)).2 ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
  have hconst : Real.sqrt 2 * (100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ)))
      ≤ 19 / 10 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
    have hcore : a ^ (-(1 / 2) : ℝ) ≤ 1.07 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) :=
      rpow_neg_half_le_mul_rpow_neg_quarter ha0 hT0 (by norm_num)
        (by nlinarith [mul_le_mul haS haS hS0 (by linarith : (0 : ℝ) ≤ a + 1 / 2)])
    calc Real.sqrt 2 * (100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ)))
        = Real.sqrt 2 * (100 / 99) * 2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ 1.41422 * (100 / 99) * 1.19 * (1.07 * (t / (2 * π)) ^ (-(1 / 4) : ℝ)) :=
          mul_le_mul (mul_le_mul (by linarith) h2rpow (by positivity) (by norm_num)) hcore
            (Real.rpow_nonneg ha0.le _) (by norm_num)
      _ ≤ 19 / 10 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
          nlinarith [Real.rpow_nonneg hT0.le (-(1 / 4) : ℝ)]
  rw [norm_modelIntegrand_mul_exp_saddleDiscrepancy ht ν w, ← mul_div_assoc,
    div_le_iff₀ (Real.rpow_pos_of_pos hT0 _)]
  calc Real.sqrt 2 * ‖contourIntegrand (1 / 2 + t * I) a w‖
      ≤ Real.sqrt 2 * (100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ))
          * Real.exp (phase t a w - π * |w|)) := by
        gcongr
        exact norm_contourIntegrand_le' ha0 hw
    _ = Real.sqrt 2 * (100 / 99 * (2 ^ (1 / 4 : ℝ) * a ^ (-(1 / 2) : ℝ)))
          * Real.exp (phase t a w - π * |w|) := by ring
    _ ≤ 19 / 10 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) * Real.exp (phase t a w - π * |w|) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg _)
    _ = 19 / 10 * Real.exp (phase t a w - π * |w|) * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by ring

/-- The pointwise majorant for the model integrand, its Gaussian numerator centred at
`-(½ - p)/2` (`riemann_siegel_first.tex`, `lem:rsf_outer_sharp`, the model tail). -/
private theorem sqrt_two_mul_norm_modelIntegrand_le {p : ℝ} (hκ : |1 / 2 - p| ≤ 1 / 2) (w : ℝ) :
    Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ 11 / 5 * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  calc Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ Real.sqrt 2 * (Real.exp (π / 4)
          * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left (norm_modelIntegrand_le_exp_neg_mul_sq hκ w) hs2.le
    _ = Real.exp (π / 4) * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) := by field_simp
    _ ≤ 11 / 5 * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) :=
        mul_le_mul_of_nonneg_right Real.exp_pi_div_four_le (Real.exp_nonneg _)

/-- A Gaussian tail against an inverse square: `c₁e^{-bA²}/(bA) ≤ c₂/S²`, from the threshold
bound `Ae^{-bA²} ≤ m` and the comparison `S² ≤ kA²`. -/
private theorem mul_exp_div_le_div_sq {b A S k m c₁ c₂ : ℝ} (hA0 : 0 < A) (hS0 : 0 < S)
    (hc₁ : 0 ≤ c₁) (hk : 0 ≤ k) (hb : 0 < b) (hSsq : S ^ 2 ≤ k * A ^ 2)
    (hkey : A * Real.exp (-b * A ^ 2) ≤ m) (hnum : c₁ * (k * m) ≤ c₂ * b) :
    c₁ * (Real.exp (-b * A ^ 2) / (b * A)) ≤ c₂ / S ^ 2 := by
  have hE0 : (0 : ℝ) < Real.exp (-b * A ^ 2) := Real.exp_pos _
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (pow_pos hS0 2)]
  linarith [mul_le_mul_of_nonneg_left hSsq (mul_nonneg hc₁ hE0.le),
    mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg hc₁ hk) hA0.le),
    mul_le_mul_of_nonneg_right hnum hA0.le]

/-- The near-side Gaussian tail is at most `T^{-1}/25` (`riemann_siegel_first.tex`,
`lem:rsf_outer_sharp`, the first of the three numerical steps). -/
private theorem outer_true_constant_le {S W : ℝ} (hW : 106 / 100 ≤ W)
    (hSW : S = 2 * Real.sqrt 2 * W + 1) :
    19 / 10 * (Real.exp (-(23 / 4) * W ^ 2) / (23 / 4 * W)) ≤ 1 / 25 / S ^ 2 := by
  have hs2u : Real.sqrt 2 ≤ 1.41422 := sqrt_two_le
  have hW0 : (0 : ℝ) < W := by linarith
  have hS0 : (0 : ℝ) < S := by rw [hSW]; nlinarith [le_sqrt_two]
  have hSsq : S ^ 2 ≤ 14.229 * W ^ 2 := by
    have hSle : S ≤ 3.772 * W := by rw [hSW]; nlinarith
    nlinarith
  -- the Gaussian factor at the threshold beats the quadratic
  have hthr : Real.exp (-(23 / 4) * (106 / 100 : ℝ) ^ 2) * 403 ≤ 1 := by
    rw [show -(23 / 4) * (106 / 100 : ℝ) ^ 2 = -(23 / 4 * (106 / 100 : ℝ) ^ 2) by ring]
    exact exp_neg_mul_le_one (n := 6) (by norm_num) (by norm_num)
  have hkey : W * Real.exp (-(23 / 4) * W ^ 2) ≤ 1 / 130 := by
    have hmono := pow_mul_exp_neg_mul_sq_le (b := 23 / 4) (A₀ := 106 / 100) (A := W) (k := 1)
      (by norm_num) (by norm_num) (by norm_num) hW
    nlinarith [Real.exp_pos (-(23 / 4) * (106 / 100 : ℝ) ^ 2)]
  exact mul_exp_div_le_div_sq hW0 hS0 (by norm_num) (by norm_num) (by norm_num) hSsq hkey
    (by norm_num)

/-- The far-side Gaussian tail is at most `T^{-1}/200` (`riemann_siegel_first.tex`,
`lem:rsf_outer_sharp`, the second of the three numerical steps). -/
private theorem outer_far_constant_le {S a : ℝ} (ha : 7 / 2 ≤ a) (hS0 : 0 < S)
    (hSa : S ≤ a + 1 / 2) :
    19 / 10 * (Real.exp (-π * (a / 2) ^ 2) / (π * (a / 2))) ≤ 1 / 200 / S ^ 2 := by
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hSsq : S ^ 2 ≤ 256 / 49 * (a / 2) ^ 2 := by nlinarith
  -- the Gaussian factor at the threshold `a = 7/2`
  have hthr : Real.exp (-π * (7 / 4 : ℝ) ^ 2) * 2900 ≤ 1 := by
    rw [show -π * (7 / 4 : ℝ) ^ 2 = -(π * (7 / 4 : ℝ) ^ 2) by ring]
    exact exp_neg_mul_le_one (n := 8) (by norm_num) (by push_cast; nlinarith)
  have hkey : a / 2 * Real.exp (-π * (a / 2) ^ 2) ≤ 7 / 11600 := by
    have hmono := pow_mul_exp_neg_mul_sq_le (b := π) (A₀ := 7 / 4) (A := a / 2) (k := 1)
      Real.pi_pos (by norm_num) (by push_cast; nlinarith) (by linarith)
    nlinarith [Real.exp_pos (-π * (7 / 4 : ℝ) ^ 2)]
  exact mul_exp_div_le_div_sq (by linarith) hS0 (by norm_num) (by norm_num) Real.pi_pos hSsq hkey
    (by linarith)

/-- The model Gaussian tail is at most `T^{-1}/200` (`riemann_siegel_first.tex`,
`lem:rsf_outer_sharp`, the third of the three numerical steps). -/
private theorem outer_model_constant_le {S A : ℝ} (hA : 81 / 100 ≤ A) (hS0 : 0 < S)
    (hSA : S ≤ 5 * A) :
    11 / 5 * (Real.exp (-(4 * π) * A ^ 2) / (4 * π * A)) ≤ 1 / 200 / S ^ 2 := by
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hA0 : (0 : ℝ) < A := by linarith
  have hSsq : S ^ 2 ≤ 25 * A ^ 2 := by nlinarith
  have hthr : Real.exp (-(4 * π) * (81 / 100 : ℝ) ^ 2) * 2900 ≤ 1 := by
    rw [show -(4 * π) * (81 / 100 : ℝ) ^ 2 = -(4 * π * (81 / 100 : ℝ) ^ 2) by ring]
    exact exp_neg_mul_le_one (n := 8) (by norm_num) (by push_cast; nlinarith)
  have hkey : A * Real.exp (-(4 * π) * A ^ 2) ≤ 81 / 290000 := by
    have hmono := pow_mul_exp_neg_mul_sq_le (b := 4 * π) (A₀ := 81 / 100) (A := A) (k := 1)
      (by positivity) (by norm_num) (by push_cast; nlinarith) hA
    nlinarith [Real.exp_pos (-(4 * π) * (81 / 100 : ℝ) ^ 2)]
  exact mul_exp_div_le_div_sq hA0 hS0 (by norm_num) (by norm_num) (by positivity) hSsq hkey
    (by linarith)

/-- The true tail of the outer region on the near side of the contour `w ≥ -a/2`. -/
private theorem integral_true_near_le {t p a W S : ℝ} (ht : 0 ≤ t)
    (hGint : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * exp (saddleDiscrepancy t (line a w)))
    (hGpt : ∀ w : ℝ, 1 ≤ |w| → Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
      * exp (saddleDiscrepancy t (line a w))‖ ≤ 19 / 10 * Real.exp (phase t a w - π * |w|))
    (ha : 7 / 2 ≤ a) (hD : |t / (2 * π) - a ^ 2| ≤ a + 1 / 4) (hTa : t / (2 * π) ≤ 2 * a ^ 2)
    (hW : 106 / 100 ≤ W) (hWa : 2 * Real.sqrt 2 * W ≤ a) (hSW : S = 2 * Real.sqrt 2 * W + 1) :
    ∫ w in (Set.Icc (-W) W)ᶜ ∩ Set.Ici (-(a / 2)),
        Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
          * exp (saddleDiscrepancy t (line a w))‖ ≤ 1 / 25 / S ^ 2 := by
  have hTint : Integrable fun w : ℝ ↦ 19 / 10 * Real.exp (-(23 / 4) * w ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 23 / 4)).const_mul _
  refine (setIntegral_mono_on (hGint.norm.const_mul _).integrableOn hTint.integrableOn
    (measurableSet_Icc.compl.inter measurableSet_Ici) fun w hw ↦ ?_).trans ?_
  · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le,
      Set.mem_Ici] at hw
    refine (hGpt w (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (by norm_num))
    exact (phase_sub_pi_mul_abs_le ht ha hD hTa hW hWa hw.1.le hw.2).trans_eq (by ring)
  · refine (setIntegral_mono_set hTint.integrableOn (.of_forall fun w ↦ by positivity)
      (Filter.EventuallySubset.of_subset Set.inter_subset_left)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_le
      (by norm_num : (0 : ℝ) < 23 / 4) (by linarith : (0 : ℝ) < W))
      (by norm_num)).trans (outer_true_constant_le hW hSW)

/-- The true tail of the outer region on the far side of the contour `w ≤ -a/2`. -/
private theorem integral_true_far_le {t p a W S : ℝ}
    (hGint : Integrable fun w : ℝ ↦ modelIntegrand (p : ℂ) (1 / 2) w
      * exp (saddleDiscrepancy t (line a w)))
    (hGpt : ∀ w : ℝ, 1 ≤ |w| → Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
      * exp (saddleDiscrepancy t (line a w))‖ ≤ 19 / 10 * Real.exp (phase t a w - π * |w|))
    (ha : 7 / 2 ≤ a) (hTa' : 2 / π * a ^ 2 ≤ t / (2 * π)) (hS0 : 0 < S) (haS : S ≤ a + 1 / 2) :
    ∫ w in (Set.Icc (-W) W)ᶜ \ Set.Ici (-(a / 2)),
        Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
          * exp (saddleDiscrepancy t (line a w))‖ ≤ 1 / 200 / S ^ 2 := by
  have hFarint : Integrable fun w : ℝ ↦ 19 / 10 * Real.exp (-π * w ^ 2) :=
    (integrable_exp_neg_mul_sq Real.pi_pos).const_mul _
  have hlt : ∀ w ∈ (Set.Icc (-W) W)ᶜ \ Set.Ici (-(a / 2)), w < -(a / 2) := fun w hw ↦ by
    simpa only [Set.mem_Ici, not_le] using hw.2
  refine (setIntegral_mono_on (hGint.norm.const_mul _).integrableOn hFarint.integrableOn
    (measurableSet_Icc.compl.diff measurableSet_Ici) fun w hw ↦ ?_).trans ?_
  · have hwa : w ≤ -(a / 2) := (hlt w hw).le
    refine (hGpt w (by rw [abs_of_neg (by linarith)]; linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hph := phase_le_of_le_neg_half (by linarith : (0 : ℝ) < a) hTa' hwa
    have habs : (0 : ℝ) ≤ π * |w| := by positivity
    linarith
  · have hsub : (Set.Icc (-W) W)ᶜ \ Set.Ici (-(a / 2)) ⊆ (Set.Icc (-(a / 2)) (a / 2))ᶜ :=
      fun w hw ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
        exact Or.inl (hlt w hw)
    refine (setIntegral_mono_set hFarint.integrableOn (.of_forall fun w ↦ by positivity)
      (Filter.EventuallySubset.of_subset hsub)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_le Real.pi_pos
      (by linarith : (0 : ℝ) < a / 2)) (by norm_num)).trans (outer_far_constant_le ha hS0 haS)

/-- The tail of the model integrand alone over the outer region `|w| > W`. -/
private theorem integral_model_le {p W S : ℝ} (hHint : Integrable (modelIntegrand (p : ℂ) (1 / 2)))
    (hHpt : ∀ w : ℝ, Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ 11 / 5 * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2))
    (hd : |(1 / 2 - p) / 2| ≤ 1 / 4) (hA : 81 / 100 ≤ W - 1 / 4) (hS0 : 0 < S)
    (hSA : S ≤ 5 * (W - 1 / 4)) :
    ∫ w in (Set.Icc (-W) W)ᶜ, Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖
      ≤ 1 / 200 / S ^ 2 := by
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hbA : (1 : ℝ) ≤ 4 * π * (W - 1 / 4) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 81 / 100)
      hA 2) (by positivity : (0 : ℝ) ≤ 4 * π)
    linarith
  have hMint : Integrable fun w : ℝ ↦ 11 / 5 * Real.exp (-(4 * π) * (w + (1 / 2 - p) / 2) ^ 2) :=
    ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 4 * π)).comp_add_right
      ((1 / 2 - p) / 2)).const_mul _
  refine (setIntegral_mono_on (hHint.norm.const_mul _).integrableOn hMint.integrableOn
    measurableSet_Icc.compl fun w _ ↦ hHpt w).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_comp_add_right_le
    (by positivity : (0 : ℝ) < 4 * π) (by linarith : (0 : ℝ) < W - 1 / 4) (by linarith) hbA)
    (by norm_num)).trans (outer_model_constant_le hA hS0 hSA)

/-- The sharp outer saddle-point estimate (`riemann_siegel_first.tex`, `lem:rsf_outer_sharp`):
the contribution to the model integral of the region `|w| > W = (√T - 1)/(2√2)` is at most
`T^{-1}/20`. -/
theorem norm_integral_outer_le' {t : ℝ} (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖(1 + I) * ∫ w in (Set.Icc (-sharpSplitRadius t) (sharpSplitRadius t))ᶜ,
        modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ 1 / 20 / (t / (2 * π)) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have hπ : (3.1415 : ℝ) ≤ π := Real.pi_gt_d4.le
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs2u : Real.sqrt 2 ≤ 1.41422 := sqrt_two_le
  have hS4 : 4 ≤ Real.sqrt (t / (2 * π)) := four_le_sqrt ht
  have hκ : |1 / 2 - (Real.sqrt (t / (2 * π)) - ν)| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith
  -- the two pointwise majorants and the three integrability facts, before the abbreviations
  have hGpt := fun (w : ℝ) (hw : (1 : ℝ) ≤ |w|) ↦
    sqrt_two_mul_norm_modelIntegrand_mul_exp_saddleDiscrepancy_le ht0 hν' hS4 hw
  have hHpt := sqrt_two_mul_norm_modelIntegrand_le hκ
  have hGint := integrable_modelIntegrand_mul_exp_saddleDiscrepancy ht0 ν
  have hHint := integrable_modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ)
    (show (1 / 2 : ℝ) = (0 : ℤ) + 1 / 2 by norm_num)
  have hFint := integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν
  -- abbreviations: the saddle `√T`, the fractional part `p`, the crossing point `a`, the radii
  set S : ℝ := Real.sqrt (t / (2 * π)) with hSdef
  set p : ℝ := S - (ν : ℝ)
  set a : ℝ := (ν : ℝ) + 1 / 2 with hadef
  set W : ℝ := sharpSplitRadius t with hWdef
  have hTS : S ^ 2 = t / (2 * π) := Real.sq_sqrt hT0.le
  have hSW : S = 2 * Real.sqrt 2 * W + 1 := by
    rw [hWdef, hSdef, sharpSplitRadius]
    field_simp
    ring
  have hW106 : 106 / 100 ≤ W := by
    rw [hWdef, sharpSplitRadius, ← hSdef, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    nlinarith
  have ha : (7 : ℝ) / 2 ≤ a := by rw [hadef]; linarith
  have haS : S ≤ a + 1 / 2 := by rw [hadef]; linarith
  have haS' : a ≤ S + 1 / 2 := by rw [hadef]; linarith
  clear_value S p a W
  have hS0 : (0 : ℝ) < S := by linarith
  have hW0 : (0 : ℝ) < W := by linarith
  have hD : |t / (2 * π) - a ^ 2| ≤ a + 1 / 4 :=
    abs_sub_sq_le hTS (by linarith) (by linarith) haS'
  have hTa : t / (2 * π) ≤ 2 * a ^ 2 := by rw [← hTS]; nlinarith
  have hTa' : 2 / π * a ^ 2 ≤ t / (2 * π) := by
    rw [← hTS, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    nlinarith [mul_nonneg (sub_nonneg.2 hπ) (sq_nonneg S)]
  have hWa : 2 * Real.sqrt 2 * W ≤ a := by linarith
  have hA81 : 81 / 100 ≤ W - 1 / 4 := by linarith
  have hSA : S ≤ 5 * (W - 1 / 4) := by
    nlinarith [mul_le_mul_of_nonneg_right hs2u hW0.le]
  have hd : |(1 / 2 - p) / 2| ≤ 1 / 4 := by
    rw [abs_div, abs_two]
    linarith [(abs_le.1 hκ).1, (abs_le.1 hκ).2]
  -- the three tails
  have hnear := integral_true_near_le ht0.le hGint hGpt ha hD hTa hW106 hWa hSW
  have hfar := integral_true_far_le (W := W) hGint hGpt ha hTa' hS0 haS
  have hmodel := integral_model_le hHint hHpt hd hA81 hS0 hSA
  -- the assembly
  have hGsplit := integral_inter_add_sdiff (s := (Set.Icc (-W) W)ᶜ)
    (t := Set.Ici (-(a / 2))) measurableSet_Ici
    ((hGint.norm.const_mul (Real.sqrt 2)).integrableOn (s := (Set.Icc (-W) W)ᶜ))
  calc ‖(1 + I) * ∫ w in (Set.Icc (-W) W)ᶜ, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line a w)) - 1)‖
      ≤ Real.sqrt 2 * ∫ w in (Set.Icc (-W) W)ᶜ, ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line a w)) - 1)‖ :=
        norm_one_add_I_mul_integral_le _
    _ = ∫ w in (Set.Icc (-W) W)ᶜ, Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line a w)) - 1)‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ w in (Set.Icc (-W) W)ᶜ, (Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
            * exp (saddleDiscrepancy t (line a w))‖
          + Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖) := by
        refine setIntegral_mono_on (hFint.norm.const_mul _).integrableOn
          ((hGint.norm.const_mul _).add (hHint.norm.const_mul _)).integrableOn
          measurableSet_Icc.compl fun w _ ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_mul_sub_one_le _ _) hs2.le
    _ = (∫ w in (Set.Icc (-W) W)ᶜ, Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w
            * exp (saddleDiscrepancy t (line a w))‖)
          + ∫ w in (Set.Icc (-W) W)ᶜ, Real.sqrt 2 * ‖modelIntegrand (p : ℂ) (1 / 2) w‖ :=
        integral_add (hGint.norm.const_mul _).integrableOn (hHint.norm.const_mul _).integrableOn
    _ ≤ (1 / 25 / S ^ 2 + 1 / 200 / S ^ 2) + 1 / 200 / S ^ 2 := by
        rw [← hGsplit]
        exact add_le_add (add_le_add hnear hfar) hmodel
    _ = 1 / 20 / S ^ 2 := by ring
    _ = 1 / 20 / (t / (2 * π)) := by rw [hTS]

end Zeta.RiemannSiegel

end MercuriSource46

/- Source module Zeta.RiemannSiegel.Theta. -/
section MercuriSource47

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The leading Stirling form of the Riemann–Siegel theta function

The saddle-point reduction of `Zeta/RiemannSiegel/FirstOrder.lean` produces the *Stirling* phase
`ϑ(t) = (t/2) log (t/2π) - t/2 - π/8` (`Zeta.RiemannSiegel.leadingTheta`), whereas the exact
Riemann–Siegel formula produces the true `θ = riemannSiegelTheta`. This file quantifies the
difference (`riemann_siegel_first.tex`, `lem:rsf_theta`).

The error splits into two *independent* contributions at `w_t = ¼ + it/2`, and both must be
bounded, since the order-`2` Stirling polynomial itself contributes at orders `t^{-1}` and
`t^{-3}`:

* the elementary part `Im S_2(w_t) - (t/2) log π - ϑ(t)`, whose expansion begins `1/(48t)`;
  `Re w_t = ¼` also contributes at order `t^{-1}` (for instance
  `Im 1/(12 w_t) = -(t/2)/(12‖w_t‖²)` is *not* `-1/(6t)`), so every such contribution is
  collected before any estimate is made;
* the remainder `Im ρ_2(w_t)`, controlled by the `‖·‖`-form
  `Complex.Stirling.norm_logGammaRemainderIoi_le'`. The project's
  `riemannSiegelThetaStirlingErrorBound` records the weaker `(¼+N)^{-2M}` form, which uses only
  `Re w_t` and is therefore bounded in `t`.

Both halves hold for every `t > 0`, so the sharp estimate carries no threshold; the two forms that
do carry one (`t ≥ 32π` and `t ≥ 10³`) are deduced from it.

## Main results

* `Zeta.RiemannSiegel.abs_riemannSiegelTheta_sub_leading_sub_inv_le`
  (`riemann_siegel_first.tex`, `lem:rsf_theta_sharp`):
  `|θ(t) - ϑ(t) - 1/(48t)| ≤ 319/(2880t³) + 12/t⁴` for every `t > 0`, which is what pins the
  coefficient of `t^{-1}`;
* `Zeta.RiemannSiegel.abs_riemannSiegelTheta_sub_leading_le'`: `|θ(t) - ϑ(t)| ≤ 101/(4800t)` for
  `t ≥ 32π`, the threshold at which the sharp first-order formula applies it;
* `Zeta.RiemannSiegel.abs_riemannSiegelTheta_sub_leading_le`
  (`riemann_siegel_first.tex`, `lem:rsf_theta`): `|θ(t) - ϑ(t)| ≤ 1/(40t)` for `t ≥ 10³`.
-/

open Complex Complex.Stirling

open scoped Nat Real

namespace Zeta.RiemannSiegel

-- A `def`, so that `w_t` stays an atom for the `simp only`, `norm_num` and `positivity` calls
-- below.
/-- The **Stirling argument** `w_t = ¼ + i t/2` of the Riemann–Siegel theta function. -/
private noncomputable def thetaArg (t : ℝ) : ℂ := 1 / 4 + Complex.I * (t / 2)

private theorem thetaArg_re (t : ℝ) : (thetaArg t).re = 1 / 4 := by simp [thetaArg]

private theorem thetaArg_im (t : ℝ) : (thetaArg t).im = t / 2 := by simp [thetaArg]

private theorem normSq_thetaArg (t : ℝ) :
    Complex.normSq (thetaArg t) = 1 / 16 + t ^ 2 / 4 := by
  rw [Complex.normSq_apply, thetaArg_re, thetaArg_im]; ring

private theorem norm_thetaArg (t : ℝ) : ‖thetaArg t‖ = Real.sqrt (1 / 16 + t ^ 2 / 4) := by
  rw [← Real.sqrt_sq (norm_nonneg (thetaArg t)), Complex.sq_norm, normSq_thetaArg]

private theorem half_le_norm_thetaArg {t : ℝ} (ht : 0 ≤ t) : t / 2 ≤ ‖thetaArg t‖ := by
  have h := Complex.abs_im_le_norm (thetaArg t)
  rwa [thetaArg_im, abs_of_nonneg (by linarith)] at h

/-! ### The four elementary contributions

Each term of `Im S_2(w_t) - (t/2) log π - ϑ(t)` is pinned to its leading order with an `O(t^{-3})`
error. The leading terms `1/(16t)`, `1/(8t)`, `-1/(6t)` and `0` sum to `1/(48t)`. -/

/-- The logarithmic term, `(t/2)(log ‖w_t‖ - log (t/2)) = 1/(16t) + O(t^{-3})`. -/
private theorem abs_mul_log_norm_thetaArg_sub_le {t : ℝ} (ht : 0 < t) :
    |t / 2 * (Real.log ‖thetaArg t‖ - Real.log (t / 2)) - 1 / (16 * t)| ≤ 1 / (64 * t ^ 3) := by
  have htne : t ≠ 0 := ht.ne'
  set x : ℝ := 1 / (4 * t ^ 2) with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  -- `‖w_t‖/(t/2) = √(1 + x)`, so the logarithmic difference is `(log (1 + x))/2`
  have hkey : Real.log ‖thetaArg t‖ - Real.log (t / 2) = Real.log (1 + x) / 2 := by
    have hq : (1 / 16 + t ^ 2 / 4) / ((t / 2) ^ 2) = 1 + x := by rw [hx]; field_simp; ring
    rw [norm_thetaArg, show t / 2 = Real.sqrt ((t / 2) ^ 2) from (Real.sqrt_sq (by linarith)).symm,
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), ← sub_div,
      ← Real.log_div (by positivity) (pow_pos (by linarith : (0 : ℝ) < t / 2) 2).ne', hq]
  -- `x - x² ≤ log (1 + x) ≤ x`
  have h1x : (0 : ℝ) < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hlow : x - x ^ 2 ≤ Real.log (1 + x) := by
    have hb : (1 + x)⁻¹ ≤ 1 - x + x ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h1x]
      nlinarith [pow_nonneg hx0.le 3]
    linarith [Real.one_sub_inv_le_log_of_pos h1x]
  have hval1 : t / 4 * (x - x ^ 2) = 1 / (16 * t) - 1 / (64 * t ^ 3) := by
    rw [hx]; field_simp; ring
  have hval2 : t / 4 * x = 1 / (16 * t) := by rw [hx]; field_simp; ring
  rw [hkey, show t / 2 * (Real.log (1 + x) / 2) = t / 4 * Real.log (1 + x) by ring, abs_le]
  constructor <;>
    linarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ t / 4),
      mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℝ) ≤ t / 4),
      (by positivity : (0 : ℝ) ≤ 1 / (64 * t ^ 3))]

/-- The argument term, `π/8 - (arg w_t)/4 = 1/(8t) + O(t^{-3})`. -/
private theorem abs_arg_thetaArg_sub_le {t : ℝ} (ht : 0 < t) :
    |π / 8 - Complex.arg (thetaArg t) / 4 - 1 / (8 * t)| ≤ 1 / (32 * t ^ 3) := by
  have htne : t ≠ 0 := ht.ne'
  have hy0 : (0 : ℝ) < (2 * t)⁻¹ := by positivity
  -- `arg w_t = arctan (2t) = π/2 - arctan (2t)⁻¹`, so the term is `(arctan (2t)⁻¹)/4`
  have harg : Complex.arg (thetaArg t) = Real.arctan (2 * t) := by
    rw [Complex.arg_eq_arctan (by rw [thetaArg_re]; norm_num), thetaArg_re, thetaArg_im]
    congr 1; ring
  have hG : π / 8 - Complex.arg (thetaArg t) / 4 = Real.arctan (2 * t)⁻¹ / 4 := by
    rw [harg, Real.arctan_inv_of_pos (by linarith : (0 : ℝ) < 2 * t)]; ring
  -- `y - y³ ≤ arctan y ≤ y` at `y = (2t)⁻¹`
  have hup : Real.arctan (2 * t)⁻¹ ≤ (2 * t)⁻¹ := Real.arctan_le_self hy0.le
  have hlow : (2 * t)⁻¹ - ((2 * t)⁻¹) ^ 3 ≤ Real.arctan (2 * t)⁻¹ := by
    refine le_trans ?_ (Real.div_one_add_sq_le_arctan hy0.le)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg hy0.le 5]
  have hval1 : (2 * t)⁻¹ / 4 = 1 / (8 * t) := by field_simp; ring
  have hval2 : ((2 * t)⁻¹) ^ 3 / 4 = 1 / (32 * t ^ 3) := by field_simp; ring
  rw [hG, abs_le]
  constructor <;> linarith [(by positivity : (0 : ℝ) ≤ 1 / (32 * t ^ 3))]

/-- The first Bernoulli term, `Im (1/(12 w_t)) = -1/(6t) + O(t^{-3})`. The shift `Re w_t = ¼`
matters: the exact value is `-(t/2)/(12‖w_t‖²)`, not `-1/(6t)`. -/
private theorem abs_im_inv_thetaArg_sub_le {t : ℝ} (ht : 0 < t) :
    |(1 / 12 * (thetaArg t)⁻¹).im + 1 / (6 * t)| ≤ 1 / (24 * t ^ 3) := by
  have htne : t ≠ 0 := ht.ne'
  have him : (1 / 12 * (thetaArg t)⁻¹).im = -(t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) := by
    rw [show (1 : ℂ) / 12 = ((1 / 12 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
      Complex.inv_im, normSq_thetaArg, thetaArg_im]
    field_simp
  rw [him, show -(t / 2) / (12 * (1 / 16 + t ^ 2 / 4)) + 1 / (6 * t)
      = 1 / (96 * t * (1 / 16 + t ^ 2 / 4)) from by field_simp; ring,
    abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [ht]

/-- The second Bernoulli term is already `O(t^{-3})`: `|Im (1/(360 w_t³))| ≤ 1/(45t³)`. -/
private theorem abs_im_inv_thetaArg_cube_le {t : ℝ} (ht : 0 < t) :
    |(1 / 360 * ((thetaArg t) ^ 3)⁻¹).im| ≤ 1 / (45 * t ^ 3) := by
  have htne : t ≠ 0 := ht.ne'
  have hn : t / 2 ≤ ‖thetaArg t‖ := half_le_norm_thetaArg ht.le
  calc |(1 / 360 * ((thetaArg t) ^ 3)⁻¹).im|
      ≤ ‖(1 / 360 * ((thetaArg t) ^ 3)⁻¹ : ℂ)‖ := Complex.abs_im_le_norm _
    _ = 1 / 360 / ‖thetaArg t‖ ^ 3 := by
        rw [norm_mul, norm_inv, norm_pow, show ‖(1 / 360 : ℂ)‖ = 1 / 360 by norm_num]
        ring
    _ ≤ 1 / 360 / (t / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 3)
          (pow_le_pow_left₀ (by linarith) hn 3)
    _ = 1 / (45 * t ^ 3) := by field_simp; ring

/-! ### The elementary half of the theta estimate

The remainder half is `abs_riemannSiegelTheta_sub_approximant_two_le`, in `Zeta/Zeros/HardyZ.lean`.
-/

/-- The elementary half of the theta estimate (`riemann_siegel_first.tex`,
`lem:rsf_theta_sharp`, step (i)): the four centred errors of the order-`2` Stirling polynomial,
around the exact leading value `1/(16t) + 1/(8t) - 1/(6t) = 1/(48t)`. -/
private theorem abs_im_logGammaStirling_two_sub_leading_sub_inv_le {t : ℝ} (ht : 0 < t) :
    |(logGammaStirling 2 (thetaArg t)).im - t / 2 * Real.log π - leadingTheta t - 1 / (48 * t)|
      ≤ 319 / (2880 * t ^ 3) := by
  have htne : t ≠ 0 := ht.ne'
  -- expand the order-2 Stirling polynomial at `w_t`, leaving the two Bernoulli terms folded
  have h1 : ((thetaArg t - 1 / 2) * Complex.log (thetaArg t)).im
      = t / 2 * Real.log ‖thetaArg t‖ - Complex.arg (thetaArg t) / 4 := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.log_re,
      Complex.log_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      thetaArg_re, thetaArg_im]
    ring
  have h2 : ((1 / 2 : ℂ) * ((Real.log (2 * π) : ℝ) : ℂ)).im = 0 := by simp
  have hexp : (logGammaStirling 2 (thetaArg t)).im
      = t / 2 * Real.log ‖thetaArg t‖ - Complex.arg (thetaArg t) / 4 - t / 2
        + (1 / 12 * (thetaArg t)⁻¹).im - (1 / 360 * ((thetaArg t) ^ 3)⁻¹).im := by
    rw [logGammaStirling_two]
    simp only [Complex.sub_im, Complex.add_im]
    rw [h1, h2, thetaArg_im]
    ring
  have hleading : leadingTheta t
      = t / 2 * Real.log (t / 2) - t / 2 * Real.log π - t / 2 - π / 8 := by
    rw [leadingTheta, show t / (2 * π) = t / 2 / π by ring,
      Real.log_div (by positivity) Real.pi_ne_zero]
    ring
  -- the leading terms `1/(16t) + 1/(8t) - 1/(6t) = 1/(48t)` are all that survives against `ϑ`
  have hid : (logGammaStirling 2 (thetaArg t)).im - t / 2 * Real.log π - leadingTheta t
        - 1 / (48 * t)
      = (t / 2 * (Real.log ‖thetaArg t‖ - Real.log (t / 2)) - 1 / (16 * t))
        + (π / 8 - Complex.arg (thetaArg t) / 4 - 1 / (8 * t))
        + ((1 / 12 * (thetaArg t)⁻¹).im + 1 / (6 * t))
        - (1 / 360 * ((thetaArg t) ^ 3)⁻¹).im := by
    rw [hexp, hleading]
    ring
  have hA := abs_le.1 (abs_mul_log_norm_thetaArg_sub_le ht)
  have hG := abs_le.1 (abs_arg_thetaArg_sub_le ht)
  have hC := abs_le.1 (abs_im_inv_thetaArg_sub_le ht)
  have hE := abs_le.1 (abs_im_inv_thetaArg_cube_le ht)
  have hsum : 1 / (64 * t ^ 3) + 1 / (32 * t ^ 3) + 1 / (24 * t ^ 3) + 1 / (45 * t ^ 3)
      = 319 / (2880 * t ^ 3) := by ring
  rw [hid, abs_le]
  constructor <;> linarith [hA.1, hA.2, hG.1, hG.2, hC.1, hC.2, hE.1, hE.2]

/-! ### The theta estimate, sharp and in its two thresholded forms -/

/-- Leading term of the Stirling phase error (`riemann_siegel_first.tex`,
`lem:rsf_theta_sharp`): the deviation of the Riemann–Siegel theta function from the leading
Stirling phase `ϑ = leadingTheta` has leading term `1/(48t)`. -/
theorem abs_riemannSiegelTheta_sub_leading_sub_inv_le {t : ℝ} (ht : 0 < t) :
    |riemannSiegelTheta t - leadingTheta t - 1 / (48 * t)|
      ≤ 319 / (2880 * t ^ 3) + 12 / t ^ 4 := by
  rw [show riemannSiegelTheta t - leadingTheta t - 1 / (48 * t)
      = (riemannSiegelTheta t - ((logGammaStirling 2 (thetaArg t)).im - t / 2 * Real.log π))
        + ((logGammaStirling 2 (thetaArg t)).im - t / 2 * Real.log π - leadingTheta t
            - 1 / (48 * t)) from by ring]
  refine (abs_add_le _ _).trans ?_
  -- step (ii), the Euler-Maclaurin remainder, in the `thetaArg` spelling of step (i)
  have hrem : |riemannSiegelTheta t
      - ((logGammaStirling 2 (thetaArg t)).im - t / 2 * Real.log π)| ≤ 12 / t ^ 4 := by
    simpa [riemannSiegelThetaApproximant, thetaArg] using
      abs_riemannSiegelTheta_sub_approximant_two_le ht
  linarith [hrem, abs_im_logGammaStirling_two_sub_leading_sub_inv_le ht]

/-- Leading Stirling form of `θ` at the sharp first-order threshold `t ≥ 32π`, in the form
`1.01/(48t)`. -/
theorem abs_riemannSiegelTheta_sub_leading_le' {t : ℝ} (ht : 32 * π ≤ t) :
    |riemannSiegelTheta t - leadingTheta t| ≤ 101 / (4800 * t) := by
  have h100 : (100 : ℝ) ≤ t := le_trans (by linarith [Real.pi_gt_d2]) ht
  have ht0 : (0 : ℝ) < t := by linarith
  have ht2 : (10000 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht3 : (1000000 : ℝ) ≤ t ^ 3 := by nlinarith
  -- the two `O(t^{-3})` terms are each at most `1/(9600t)`, and `1/48 + 1/4800 = 101/4800`
  have h3 : (319 : ℝ) / (2880 * t ^ 3) ≤ 1 / (9600 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 2880 * t)]
  have h4 : (12 : ℝ) / t ^ 4 ≤ 1 / (9600 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht3 ht0.le]
  have hval : (1 : ℝ) / (48 * t) + (1 / (9600 * t) + 1 / (9600 * t)) = 101 / (4800 * t) := by
    ring
  have hsharp := abs_riemannSiegelTheta_sub_leading_sub_inv_le ht0
  rw [abs_le] at hsharp ⊢
  constructor <;> linarith [hsharp.1, hsharp.2, (by positivity : (0 : ℝ) < 1 / (48 * t))]

/-- Leading Stirling form of `θ` (`riemann_siegel_first.tex`, `lem:rsf_theta`): the
Riemann–Siegel theta function agrees with the leading Stirling phase `ϑ = leadingTheta` to within
`1/(40t)`. -/
theorem abs_riemannSiegelTheta_sub_leading_le {t : ℝ} (ht : 10 ^ 3 ≤ t) :
    |riemannSiegelTheta t - leadingTheta t| ≤ 1 / (40 * t) := by
  have ht0 : (0 : ℝ) < t := by linarith
  refine (abs_riemannSiegelTheta_sub_leading_le' (by linarith [Real.pi_lt_d2])).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

end Zeta.RiemannSiegel

end MercuriSource47

/- Source module Zeta.Analysis.SpecialFunctions.Sqrt. -/
section MercuriSource48

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# A telescoping bound for sums of inverse square roots

The bound `∑_{n ≤ ν} n^{-1/2} ≤ 2√ν`, which Mathlib does not record.

## Main results

* `Real.sum_one_div_sqrt_le`: `∑_{n = 1}^{ν} n^{-1/2} ≤ 2√ν`.
-/

namespace Real

/-- The inverse square roots up to `ν` sum to at most `2√ν`. -/
theorem sum_one_div_sqrt_le (ν : ℕ) :
    ∑ n ∈ Finset.Icc 1 ν, 1 / Real.sqrt n ≤ 2 * Real.sqrt ν := by
  induction ν with
  | zero => simp
  | succ k ih =>
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hb0 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have ha : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk0
    have hb : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    -- `1/√(k+1) ≤ 2(√(k+1) − √k)`, since `2(b − a) = 2/(b + a)` and `a ≤ b`
    have key : 1 / Real.sqrt ((k : ℝ) + 1)
        ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
      rw [div_le_iff₀ hb0]
      nlinarith [sq_nonneg (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))]
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith

end Real

end MercuriSource48

/- Source module Zeta.RiemannSiegel.Entire. -/
section MercuriSource49

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Riemann–Siegel contour integral is entire

The contour integral `I(s, a) = ∫_{L(a)} x^{-s} G(x) dx` of `Zeta/RiemannSiegel/Integral.lean` is
an entire function of `s` (`riemann_siegel_zero.tex`, `lem:rsz_entire`). This is differentiation
under the integral sign: the integrand is `e^{-s Log x} G(x)` in the branch
`Zeta.RiemannSiegel.slantLog`, so its `s`-derivative is `-Log x` times itself, and the Gaussian
majorant `Zeta.RiemannSiegel.norm_contourIntegrand_le_exp` (uniform for `s` in a box)
survives multiplication by `‖Log L(a)(w)‖ = O(|w|)`.

## Main results

* `Zeta.RiemannSiegel.hasDerivAt_contourIntegrand`: the `s`-derivative of the integrand;
* `Zeta.RiemannSiegel.differentiable_contourIntegral`,
  `Zeta.RiemannSiegel.differentiable_contourIntegral_of_le_half`: `s ↦ I(s, a)` is entire.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The `s`-derivative of the Riemann–Siegel integrand. -/
theorem hasDerivAt_contourIntegrand {a : ℝ} (ha0 : 0 < a) (s : ℂ) (w : ℝ) :
    HasDerivAt (fun u ↦ contourIntegrand u a w)
      (-slantLog (line a w) * contourIntegrand s a w) s := by
  -- the branch cut is invisible to `slantCpow_eq_exp_mul_slantLog`, so this is `d/ds e^{-s Log x}`
  have hexp : ∀ u : ℂ, contourIntegrand u a w
      = exp (-u * slantLog (line a w)) * kernel (line a w) := fun u ↦ by
    rw [contourIntegrand, integrand, slantCpow_eq_exp_mul_slantLog (line_ne_zero ha0.ne' w)]
  simp only [hexp]
  exact (((hasDerivAt_neg' (𝕜 := ℂ) s).mul_const (slantLog (line a w))).cexp.mul_const
    (kernel (line a w))).congr_deriv (by ring)

/-- The Riemann–Siegel contour integral is an entire function of `s`
(`riemann_siegel_zero.tex`, `lem:rsz_entire`), along any contour whose kernel denominator is
bounded below. -/
theorem differentiable_contourIntegral {a c : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) :
    Differentiable ℂ fun s ↦ contourIntegral s a := by
  have hsin0 : ∀ w : ℝ, sin (π * line a w) ≠ 0 := fun w ↦
    norm_pos_iff.1 (lt_of_lt_of_le hc (hsin w))
  intro s₀
  simp only [contourIntegral]
  -- the Gaussian majorant, uniform on the unit ball about `s₀` …
  obtain ⟨M, hMle⟩ : ∃ M : ℝ, ∀ s : ℂ, |s.re| ≤ |s₀.re| + 1 → |s.im| ≤ |s₀.im| + 1 →
      ∀ w : ℝ, ‖contourIntegrand s a w‖ ≤ M * Real.exp (-(π / 2) * w ^ 2) :=
    ⟨_, fun _ ↦ norm_contourIntegrand_le_exp ha0 hc hsin⟩
  -- … and the at most linear growth of the logarithmic factor the derivative contributes
  obtain ⟨N, hN0, hNle⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w : ℝ, ‖slantLog (line a w)‖ ≤ N + 2 * |w| :=
    ⟨_, by positivity, norm_slantLog_line_le ha0⟩
  have hint : Integrable fun w : ℝ ↦ Real.exp (-(π / 2) * w ^ 2) * (M * N + 2 * M * |w|) := by
    simpa using integrable_exp_neg_mul_sq_mul_poly (by positivity) (M * N) (2 * M) 0 0
  have hbound : ∀ w : ℝ, ∀ s ∈ Metric.ball s₀ 1,
      ‖-slantLog (line a w) * contourIntegrand s a w‖
        ≤ Real.exp (-(π / 2) * w ^ 2) * (M * N + 2 * M * |w|) := by
    intro w s hs
    have hd : ‖s - s₀‖ ≤ 1 := by rw [Metric.mem_ball, Complex.dist_eq] at hs; exact hs.le
    have hre : |s.re| ≤ |s₀.re| + 1 := sub_le_iff_le_add'.1 <|
      ((abs_sub_abs_le_abs_sub s.re s₀.re).trans
        (by simpa using Complex.abs_re_le_norm (s - s₀))).trans hd
    have him : |s.im| ≤ |s₀.im| + 1 := sub_le_iff_le_add'.1 <|
      ((abs_sub_abs_le_abs_sub s.im s₀.im).trans
        (by simpa using Complex.abs_im_le_norm (s - s₀))).trans hd
    rw [norm_mul, norm_neg]
    calc ‖slantLog (line a w)‖ * ‖contourIntegrand s a w‖
        ≤ (N + 2 * |w|) * (M * Real.exp (-(π / 2) * w ^ 2)) :=
          mul_le_mul (hNle w) (hMle s hre him w) (norm_nonneg _) (by linarith [abs_nonneg w])
      _ = _ := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s₀)
    (F := fun (s : ℂ) (w : ℝ) ↦ contourIntegrand s a w)
    (F' := fun (s : ℂ) (w : ℝ) ↦ -slantLog (line a w) * contourIntegrand s a w)
    (bound := fun w ↦ Real.exp (-(π / 2) * w ^ 2) * (M * N + 2 * M * |w|))
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s ↦
      (continuous_contourIntegrand s ha0 hsin0).aestronglyMeasurable)
    (integrable_contourIntegrand s₀ ha0 hc hsin)
    (((continuous_slantLog_line ha0).neg.mul
      (continuous_contourIntegrand s₀ ha0 hsin0)).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)
    hint
    (Filter.Eventually.of_forall fun w s _ ↦
      hasDerivAt_contourIntegrand ha0 s w)).2.differentiableAt.const_mul (1 + I)

/-- The contour integral is entire along a contour crossing the real axis inside `(0, ½]`. -/
theorem differentiable_contourIntegral_of_le_half {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Differentiable ℂ fun s ↦ contourIntegral s a :=
  differentiable_contourIntegral ha0 (c := min (1 / 2) (a / Real.sqrt 2))
    (lt_min (by norm_num) (by positivity))
    fun w ↦ (min_le_min le_rfl (norm_line_ge a w)).trans
      (norm_sin_pi_mul_line_ge_min ha0.le ha w)

end Zeta.RiemannSiegel

end MercuriSource49

/- Source module Zeta.Analysis.SpecialFunctions.GammaIntegral. -/
section MercuriSource50

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Euler's integral with a complex rate

Mathlib's `Complex.integral_cpow_mul_exp_neg_mul_Ioi` evaluates `∫_0^∞ t^{a-1} e^{-rt} dt` as
`(1/r)^a Γ(a)` only for a *real* rate `r > 0`. This file extends it to a *complex* rate `b` with
`Re b > 0` (`riemann_siegel_zero.tex`, `lem:rsz_gamma_cplx`).

## Main results

* `Real.integrableOn_rpow_mul_exp_neg_mul_Ioi`: the real majorant `t^c e^{-δt}` is integrable;
* `Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi`: absolute convergence for `Re b > 0`;
* `Complex.integral_cpow_mul_exp_neg_mul_Ioi'`: `∫_0^∞ t^{a-1} e^{-bt} dt = (1/b)^a Γ(a)`, the
  strict generalisation of `Complex.integral_cpow_mul_exp_neg_mul_Ioi` to a complex rate;
* `Complex.integral_cpow_neg_mul_exp_neg_mul_Ioi`: the reindexed form
  `∫_0^∞ ρ^{-s} e^{-bρ} dρ = Γ(1-s) b^{s-1}`;
* `Real.integral_rpow_neg_mul_exp_neg_mul_Ioi`: its real counterpart
  `∫_0^∞ ρ^{-c} e^{-rρ} dρ = Γ(1-c) r^{c-1}`.
-/

open Filter MeasureTheory Set Topology

open scoped Real

namespace Real

/-- The real majorant of Euler's integrand, `t ↦ t^c e^{-δt}`, is integrable on `(0, ∞)` for
`c > -1` and `δ > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {c δ : ℝ} (hc : -1 < c) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ c * exp (-δ * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hc one_pos hδ

end Real

namespace Complex

/-- Euler's integrand with a complex rate is absolutely integrable on `(0, ∞)` when the rate has
positive real part. -/
theorem integrableOn_cpow_mul_exp_neg_mul_Ioi {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-(b * t))) (Ioi 0) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : (-1 : ℝ) < a.re - 1) hb).mono'
    (ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (fun t ht ↦ ?_) (by fun_prop))
      measurableSet_Ioi) ?_
  · exact (continuousAt_ofReal_cpow_const t (a - 1) (Or.inr (mem_Ioi.1 ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.1 ht), norm_exp]
    simp [mul_re, neg_mul]

/-- **Euler's integral with a complex rate.** -/
theorem integral_cpow_mul_exp_neg_mul_Ioi' {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * exp (-(b * t)) = (1 / b) ^ a * Gamma a := by
  set F : ℂ → ℂ := fun z ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * exp (-(z * t)) with hF
  set G : ℂ → ℂ := fun z ↦ (1 / z) ^ a * Gamma a with hG
  have hUopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  -- differentiation under the integral sign, uniformly on a ball where `Re z ≥ (Re z₀)/2`
  have hFdiff : ∀ z ∈ {z : ℂ | 0 < z.re}, DifferentiableAt ℂ F z := by
    intro b₀ hb₀
    have hb₀' : 0 < b₀.re := hb₀
    have hδ : 0 < b₀.re / 2 := by positivity
    have hball : ∀ z ∈ Metric.ball b₀ (b₀.re / 2), b₀.re / 2 ≤ z.re := by
      intro z hz
      have h1 : |(z - b₀).re| ≤ ‖z - b₀‖ := abs_re_le_norm _
      have h2 : ‖z - b₀‖ < b₀.re / 2 := by simpa [dist_eq] using hz
      have h3 : |z.re - b₀.re| < b₀.re / 2 := by simpa [sub_re] using h1.trans_lt h2
      linarith [(abs_lt.1 h3).1]
    have hbound := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : (-1 : ℝ) < a.re) hδ
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (F := fun (z : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (a - 1) * exp (-(z * t)))
      (F' := fun (z : ℂ) (t : ℝ) ↦ -(t : ℂ) * ((t : ℂ) ^ (a - 1) * exp (-(z * t))))
      (x₀ := b₀) (bound := fun t : ℝ ↦ t ^ a.re * Real.exp (-(b₀.re / 2) * t))
      (Metric.ball_mem_nhds b₀ hδ)
      (eventually_of_mem (Metric.ball_mem_nhds b₀ hδ) fun z hz ↦
        MeasureTheory.Integrable.aestronglyMeasurable
          (integrableOn_cpow_mul_exp_neg_mul_Ioi ha (lt_of_lt_of_le hδ (hball z hz))))
      (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hb₀')
      (continuous_ofReal.neg.aestronglyMeasurable.mul
        (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hb₀').aestronglyMeasurable)
      ?_ hbound ?_
    · exact key.2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : (0 : ℝ) < t := mem_Ioi.1 ht
      have h1 : t * t ^ (a.re - 1) = t ^ a.re := by
        rw [mul_comm, ← Real.rpow_add_one ht0.ne']
        congr 1
        ring
      have h2 : (-(z * (t : ℂ))).re = -(z.re * t) := by simp [mul_re]
      rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        norm_cpow_eq_rpow_re_of_pos ht0, norm_exp, h2, sub_re, one_re, ← mul_assoc, h1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht0.le _)
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hball z hz) ht0.le)
    · filter_upwards with t z _
      have h0 : HasDerivAt (fun z : ℂ ↦ z * (t : ℂ)) ((t : ℂ)) z := by
        simpa using (hasDerivAt_id z).mul_const ((t : ℂ))
      exact ((h0.neg.cexp).const_mul ((t : ℂ) ^ (a - 1))).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
  have hGdiff : ∀ z ∈ {z : ℂ | 0 < z.re}, DifferentiableAt ℂ G z := by
    intro b₀ hb₀
    have hb₀' : 0 < b₀.re := hb₀
    have hne : b₀ ≠ 0 := fun h ↦ by simp [h] at hb₀'
    have hslit : (1 / b₀) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [one_div, inv_re]
      exact div_pos hb₀' (normSq_pos.2 hne)
    exact ((differentiableAt_const 1 |>.div differentiableAt_id hne).cpow_const hslit).mul_const _
  have hFan : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (hFdiff z hz).differentiableWithinAt) hUopen
  have hGan : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (hGdiff z hz).differentiableWithinAt) hUopen
  -- the two sides already agree on the positive reals `1 + ε/2`, which accumulate at `1`
  have hone : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_num
  have hagree : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨u, huopen, h1u, hus⟩ := hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 huopen 1 h1u
    have hr : (0 : ℝ) < 1 + ε / 2 := by linarith
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hus ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, hone, dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        show (1 + ε / 2 - 1 : ℝ) = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, hone, ofReal_inj]
      intro hcon
      linarith
    · simp only [hF, hG]
      exact integral_cpow_mul_exp_neg_mul_Ioi ha hr
  exact hFan.eqOn_of_preconnected_of_frequently_eq hGan
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) hagree hb

/-- **Euler's integral with a complex rate, reindexed**, with the principal branch of the power
(`riemann_siegel_zero.tex`, `lem:rsz_gamma_cplx`). -/
theorem integral_cpow_neg_mul_exp_neg_mul_Ioi {s b : ℂ} (hs : s.re < 1) (hb : 0 < b.re) :
    ∫ ρ : ℝ in Ioi 0, (ρ : ℂ) ^ (-s) * exp (-(b * ρ)) = Gamma (1 - s) * b ^ (s - 1) := by
  have ha : 0 < (1 - s).re := by simpa using hs
  have harg : b.arg ≠ π := fun h ↦ absurd (arg_eq_pi_iff.1 h).1 (not_lt.2 hb.le)
  have hpow : (1 / b) ^ (1 - s) = b ^ (s - 1) := by
    rw [one_div, inv_cpow _ _ harg, ← cpow_neg, neg_sub]
  calc ∫ ρ : ℝ in Ioi 0, (ρ : ℂ) ^ (-s) * exp (-(b * ρ))
      = (1 / b) ^ (1 - s) * Gamma (1 - s) := by
        simpa only [show (1 - s) - 1 = -s by ring] using integral_cpow_mul_exp_neg_mul_Ioi' ha hb
    _ = Gamma (1 - s) * b ^ (s - 1) := by rw [hpow]; ring

end Complex

namespace Real

/-- **Euler's integral in real form**, the real counterpart of
`Complex.integral_cpow_neg_mul_exp_neg_mul_Ioi`. -/
theorem integral_rpow_neg_mul_exp_neg_mul_Ioi {c r : ℝ} (hc : c < 1) (hr : 0 < r) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (-c) * exp (-(r * ρ)) = Gamma (1 - c) * r ^ (c - 1) := by
  have hint : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (-(c : ℂ)) * Complex.exp (-((r : ℂ) * ρ))
      = ((∫ ρ in Ioi (0 : ℝ), ρ ^ (-c) * exp (-(r * ρ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : (0 : ℝ) < ρ := hρ
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hρ0.le, Complex.ofReal_exp]
    push_cast
    ring
  have h := Complex.integral_cpow_neg_mul_exp_neg_mul_Ioi (s := (c : ℂ)) (b := (r : ℂ))
    (by simpa using hc) (by simpa using hr)
  rw [hint, show (1 : ℂ) - (c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr.le,
    ← Complex.ofReal_mul] at h
  exact_mod_cast h

end Real

end MercuriSource50

/- Source module Zeta.RiemannSiegel.Hankel. -/
section MercuriSource51

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Hankel ray integral

The contour `Zeta.RiemannSiegel.line` through the *origin* is the diagonal
`L(0)(w) = √2 w e^{iπ/4}`, whose two halves are the Hankel rays `ρ e^{iπ/4}` and `ρ e^{-3iπ/4}`.
Along them the Riemann–Siegel integrand collapses to a single integral over the positive reals
(`riemann_siegel_zero.tex`, `lem:rsz_hankel`): `I(s, 0) = -e^{iπ(1+s)/4} sin (πs/2) Φ(s)`, where
`Φ(s) = ∫_0^∞ ρ^{-s} e^{-πρ²} / sin (πρ e^{iπ/4}) dρ`.

The hypothesis `Re s < 0` is exactly what makes `Φ` converge: the kernel has a simple pole at the
origin, so the integrand is `O(ρ^{-Re s - 1})` there. It is therefore also the hypothesis under
which `L(0)` may be used at all, passing as it does straight through that pole (the contours of
`Zeta/RiemannSiegel/Shift.lean` all pass beside it).

What is proved here concerns `I(s, 0)`; identifying it with `I(s, ½)` is separate.

## Main results

* `Zeta.RiemannSiegel.hankelIntegrand`, `Zeta.RiemannSiegel.hankelIntegral`: the integrand of `Φ`
  and `Φ` itself;
* `Zeta.RiemannSiegel.norm_hankelIntegrand_le`: the bound `O(ρ^{-Re s - 1} e^{-πρ²})`;
* `Zeta.RiemannSiegel.integrableOn_hankelIntegrand`: absolute convergence of `Φ(s)` for
  `Re s < 0`;
* `Zeta.RiemannSiegel.exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq`: the Gaussian factor
  of the kernel is real on the ray;
* `Zeta.RiemannSiegel.integrand_ofReal_mul_exp_pi_div_four_mul_I`,
  `Zeta.RiemannSiegel.integrand_neg_ofReal_mul_exp_pi_div_four_mul_I`: the integrand on the two
  rays;
* `Zeta.RiemannSiegel.integrable_contourIntegrand_zero`: absolute integrability along `L(0)`;
* `Zeta.RiemannSiegel.contourIntegral_zero_eq_neg_exp_mul_sin_mul_hankelIntegral`:
  `I(s, 0) = -e^{iπ(1+s)/4} sin (πs/2) Φ(s)`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The Hankel ray integrand `ρ ↦ ρ^{-s} e^{-πρ²} / sin (πρ e^{iπ/4})`, the restriction of the
Riemann–Siegel integrand to the diagonal ray with the constant phases stripped off. -/
noncomputable def hankelIntegrand (s : ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ (-s) * exp (-(π * (ρ : ℂ) ^ 2)) / sin (π * ρ * exp ((π / 4 : ℝ) * I))

/-- The Hankel ray integral `Φ(s) = ∫_0^∞ ρ^{-s} e^{-πρ²} / sin (πρ e^{iπ/4}) dρ`. The
integrand is integrable only for `Re s < 0` (`integrableOn_hankelIntegrand`); elsewhere the value
is the junk value `0`. -/
noncomputable def hankelIntegral (s : ℂ) : ℂ :=
  ∫ ρ in Set.Ioi (0 : ℝ), hankelIntegrand s ρ

/-! ### Convergence -/

/-- Linear lower bound for the kernel denominator along the diagonal ray. -/
theorem norm_sin_pi_mul_ray_ge' {ρ : ℝ} (hρ : 0 ≤ ρ) :
    π * ρ / Real.sqrt 2 ≤ ‖sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))‖ := by
  have h := sinh_le_norm_sin_pi_mul_line 0 (ρ / Real.sqrt 2)
  rw [line_zero, show (Real.sqrt 2 * (ρ / Real.sqrt 2) : ℝ) = ρ by
      field_simp, ← mul_assoc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ / Real.sqrt 2),
    ← mul_div_assoc] at h
  exact (Real.self_le_sinh_iff.2 (by positivity)).trans h

/-- The Hankel ray integrand is continuous away from the origin. -/
theorem continuousOn_hankelIntegrand (s : ℂ) :
    ContinuousOn (hankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  have hsin : ∀ ρ ∈ Set.Ioi (0 : ℝ), sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I)) ≠ 0 :=
    fun ρ (hρ : (0 : ℝ) < ρ) ↦
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (norm_sin_pi_mul_ray_ge' hρ.le))
  refine ContinuousOn.div (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop) hsin
  exact ContinuousOn.cpow (by fun_prop) continuousOn_const fun ρ hρ ↦
    mem_slitPlane_iff.2 (Or.inl (by simpa using hρ))

/-- The Hankel ray integrand is `O(ρ^{-Re s - 1} e^{-πρ²})`. -/
theorem norm_hankelIntegrand_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖hankelIntegrand s ρ‖ ≤ Real.sqrt 2 / π * (ρ ^ (-s.re - 1) * Real.exp (-π * ρ ^ 2)) := by
  have hden := norm_sin_pi_mul_ray_ge' hρ.le
  rw [hankelIntegrand, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ,
    show (-((π : ℂ) * (ρ : ℂ) ^ 2)) = (((-π * ρ ^ 2 : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_exp, Complex.ofReal_re, Complex.neg_re]
  calc ρ ^ (-s.re) * Real.exp (-π * ρ ^ 2) / ‖sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))‖
      ≤ ρ ^ (-s.re) * Real.exp (-π * ρ ^ 2) / (π * ρ / Real.sqrt 2) := by gcongr
    _ = Real.sqrt 2 / π * (ρ ^ (-s.re - 1) * Real.exp (-π * ρ ^ 2)) := by
        rw [Real.rpow_sub hρ, Real.rpow_one]
        field_simp

/-- Absolute convergence of the Hankel ray integral `Φ(s)`, for `Re s < 0`. -/
theorem integrableOn_hankelIntegrand {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (hankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos
      (by linarith : (-1 : ℝ) < -s.re - 1)).const_mul (Real.sqrt 2 / π))
    ((continuousOn_hankelIntegrand s).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using norm_hankelIntegrand_le s hρ

/-! ### The integrand on the two rays -/

/-- On the diagonal ray the Gaussian factor of the kernel is real: `e^{iπx²} = e^{-πρ²}` at
`x = ρ e^{iπ/4}`. -/
theorem exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq (ρ : ℝ) :
    exp ((π : ℂ) * I * ((ρ : ℂ) * exp ((π / 4 : ℝ) * I)) ^ 2) = exp (-(π * (ρ : ℂ) ^ 2)) := by
  congr 1
  linear_combination ((π : ℂ) * I * (ρ : ℂ) ^ 2) * Complex.exp_pi_div_four_mul_I_mul_self
    + ((π : ℂ) * (ρ : ℂ) ^ 2) * Complex.I_sq

/-- The Riemann–Siegel integrand on the outgoing Hankel ray `ρ e^{iπ/4}`. -/
theorem integrand_ofReal_mul_exp_pi_div_four_mul_I (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    integrand s ((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) * hankelIntegrand s ρ := by
  rw [integrand, kernel_eq_div_two_mul_I_mul_sin,
    slantCpow_ofReal_mul_exp_pi_div_four_mul_I hρ (-s),
    exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq,
    show ((π / 4 : ℝ) : ℂ) * I * (-s) = ((-(π / 4) : ℝ) : ℂ) * I * s by push_cast; ring,
    hankelIntegrand, mul_assoc ((π : ℂ)) ((ρ : ℂ))]
  field_simp

/-- The Riemann–Siegel integrand on the incoming Hankel ray `ρ e^{-3iπ/4}`. -/
theorem integrand_neg_ofReal_mul_exp_pi_div_four_mul_I (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    integrand s (-((ρ : ℂ) * exp ((π / 4 : ℝ) * I)))
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) * hankelIntegrand s ρ := by
  rw [integrand, slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I hρ (-s),
    show ((-(3 * π / 4) : ℝ) : ℂ) * I * (-s) = ((3 * π / 4 : ℝ) : ℂ) * I * s by push_cast; ring,
    kernel_neg, kernel_eq_div_two_mul_I_mul_sin,
    exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq, hankelIntegrand,
    mul_assoc ((π : ℂ)) ((ρ : ℂ))]
  field_simp

/-! ### The contour through the origin -/

/-- The Riemann–Siegel contour integrand along `L(0)`, on the outgoing ray. -/
theorem contourIntegrand_zero_of_pos (s : ℂ) {w : ℝ} (hw : 0 < w) :
    contourIntegrand s 0 w
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) * hankelIntegrand s (Real.sqrt 2 * w) := by
  rw [contourIntegrand, line_zero]
  exact integrand_ofReal_mul_exp_pi_div_four_mul_I s (mul_pos (Real.sqrt_pos.2 two_pos) hw)

/-- The Riemann–Siegel contour integrand along `L(0)`, on the incoming ray. -/
theorem contourIntegrand_zero_of_neg (s : ℂ) {w : ℝ} (hw : w < 0) :
    contourIntegrand s 0 w
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) * hankelIntegrand s (Real.sqrt 2 * -w) := by
  rw [contourIntegrand, line_zero,
    show ((Real.sqrt 2 * w : ℝ) : ℂ) = -(((Real.sqrt 2 * -w : ℝ)) : ℂ) by push_cast; ring, neg_mul]
  exact integrand_neg_ofReal_mul_exp_pi_div_four_mul_I s
    (mul_pos (Real.sqrt_pos.2 two_pos) (neg_pos.2 hw))

/-- Absolute convergence of the Hankel ray integral in the parametrisation by `L(0)`, in which
the ray is traversed at speed `√2`. -/
theorem integrableOn_hankelIntegrand_comp_mul_left {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun w : ℝ ↦ hankelIntegrand s (Real.sqrt 2 * w)) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_Ioi_comp_mul_left_iff (hankelIntegrand s) 0 (Real.sqrt_pos.2 two_pos)).2
    (by simpa using integrableOn_hankelIntegrand hs)

/-- The contour through the origin is integrable on the outgoing ray. -/
theorem integrableOn_contourIntegrand_zero_Ioi {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (contourIntegrand s 0) (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun ((integrableOn_hankelIntegrand_comp_mul_left hs).const_mul _)
    (fun _ hw ↦ (contourIntegrand_zero_of_pos s hw).symm) measurableSet_Ioi

/-- The contour through the origin is integrable on the incoming ray. -/
theorem integrableOn_contourIntegrand_zero_Iic {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (contourIntegrand s 0) (Set.Iic (0 : ℝ)) := by
  have hneg : IntegrableOn (fun w : ℝ ↦ hankelIntegrand s (Real.sqrt 2 * -w))
      (Set.Iio (0 : ℝ)) := by
    simpa using (integrableOn_hankelIntegrand_comp_mul_left hs).comp_neg
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  exact IntegrableOn.congr_fun (hneg.const_mul _)
    (fun w hw ↦ (contourIntegrand_zero_of_neg s hw).symm) measurableSet_Iio

/-- The Riemann–Siegel contour integrand is absolutely integrable along `L(0)`. -/
theorem integrable_contourIntegrand_zero {s : ℂ} (hs : s.re < 0) :
    Integrable (contourIntegrand s 0) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨integrableOn_contourIntegrand_zero_Iic hs, integrableOn_contourIntegrand_zero_Ioi hs⟩

/-- The Hankel-ray representation of the Riemann–Siegel contour integral through the origin
(`riemann_siegel_zero.tex`, `lem:rsz_hankel`): for `Re s < 0`,
`I(s, 0) = -e^{iπ(1+s)/4} sin (πs/2) Φ(s)`. -/
theorem contourIntegral_zero_eq_neg_exp_mul_sin_mul_hankelIntegral {s : ℂ} (hs : s.re < 0) :
    contourIntegral s 0
      = -(exp ((π / 4 : ℝ) * I * (1 + s)) * sin ((π : ℂ) * s / 2)) * hankelIntegral s := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs2.ne'
  -- each ray is a rescaling of `Φ`
  have hscale : ∀ c : ℂ, (∫ w in Set.Ioi (0 : ℝ), c * hankelIntegrand s (Real.sqrt 2 * w))
      = c * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := fun c ↦ by
    rw [integral_const_mul, integral_comp_mul_left_Ioi (hankelIntegrand s) 0 hs2, mul_zero,
      Complex.real_smul, hankelIntegral]
    push_cast
    ring
  have hIoi : (∫ w in Set.Ioi (0 : ℝ), contourIntegrand s 0 w)
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ contourIntegrand_zero_of_pos s hw]
    exact hscale _
  have hIic : (∫ w in Set.Iic (0 : ℝ), contourIntegrand s 0 w)
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := by
    have hflip := integral_comp_neg_Ioi (0 : ℝ) (contourIntegrand s 0)
    rw [neg_zero] at hflip
    rw [← hflip, setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      simpa only [neg_neg] using contourIntegrand_zero_of_neg s (neg_lt_zero.2 hw)]
    exact hscale _
  -- the two constant phases combine into the sine of the functional equation
  have hsum : exp ((-(π / 4) : ℝ) * I * s) / (2 * I) + -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I))
      = -(exp ((π / 4 : ℝ) * I * s) * sin ((π : ℂ) * s / 2)) := by
    rw [show ((-(π / 4) : ℝ) : ℂ) * I * s
        = ((π / 4 : ℝ) : ℂ) * I * s + -((π : ℂ) * s / 2 * I) by push_cast; ring,
      show ((3 * π / 4 : ℝ) : ℂ) * I * s
        = ((π / 4 : ℝ) : ℂ) * I * s + (π : ℂ) * s / 2 * I by push_cast; ring,
      exp_add, exp_add, ← sub_eq_add_neg, div_sub_div_same, ← mul_sub,
      div_eq_iff (by simp : (2 * I : ℂ) ≠ 0)]
    linear_combination (-exp (((π / 4 : ℝ) : ℂ) * I * s)) *
      Complex.exp_mul_I_sub_exp_neg_mul_I ((π : ℂ) * s / 2)
  -- the velocity `1 + i` of the contour, normalised, is the rotation `e^{iπ/4}`
  have hrot : (1 + I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = exp ((π / 4 : ℝ) * I) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 :=
      mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [inv_eq_one_div, mul_one_div, div_eq_iff hne, Complex.exp_pi_div_four_mul_I]
    push_cast
    linear_combination (-(1 : ℂ) / 2 - I / 2) * h2
  rw [contourIntegral, ← intervalIntegral.integral_Iic_add_Ioi
      (integrableOn_contourIntegrand_zero_Iic hs) (integrableOn_contourIntegrand_zero_Ioi hs),
    hIic, hIoi,
    show ((π / 4 : ℝ) : ℂ) * I * (1 + s) = ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I * s by
      ring, exp_add]
  linear_combination
    ((1 + I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) * hsum
      - (exp (((π / 4 : ℝ) : ℂ) * I * s) * sin ((π : ℂ) * s / 2) * hankelIntegral s) * hrot

end Zeta.RiemannSiegel

end MercuriSource51

/- Source module Zeta.RiemannSiegel.Deform. -/
section MercuriSource52

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Deforming the Riemann–Siegel contour onto the diagonal

For `Re s < 0` the Riemann–Siegel integrand `x^{-s} G(x)` is absolutely integrable along the
contour `L(0)` through the origin even though the kernel `G` has a simple pole there, because the
power `x^{-s}` vanishes to order `-Re s > 0`. This file identifies the resulting integral `I(s, 0)`
with `I(s, ½)`, which combined with `Zeta/RiemannSiegel/Hankel.lean` is the Hankel-ray
representation of `I(s, ½)` (`riemann_siegel_zero.tex`, `lem:rsz_hankel`).

The deformation is carried out in two steps.

*No integer is crossed.* For `0 < b ≤ a ≤ ½` the closed slanted strip between `L(b)` and `L(a)`
contains no integer, so the two contour integrals agree by the rotated-rectangle Cauchy argument of
`Zeta/RiemannSiegel/Shift.lean` with the residue replaced by zero.

*The crossing point may be sent to the origin.* Along `L(a)` the integrand is dominated, uniformly
in `a ∈ (0, ½]`, by an integrable function of the contour parameter alone, so `a → 0` may be taken
under the integral sign. The majorant must carry the singular factor `|w|^{-Re s - 1}`, integrable
precisely because `Re s < 0`; the lower bound `Zeta.RiemannSiegel.norm_sin_pi_mul_line_ge_min`,
uniform as `a → 0`, produces it.

## Main results

* `Zeta.RiemannSiegel.contourIntegral_eq_contourIntegral_of_le_half`: `I(s, a) = I(s, b)` for
  `0 < b ≤ a ≤ ½`;
* `Zeta.RiemannSiegel.norm_contourIntegrand_le_of_le_half`: the majorant, uniform in `a`;
* `Zeta.RiemannSiegel.contourIntegral_zero_eq_contourIntegral_half`: `I(s, 0) = I(s, ½)`;
* `Zeta.RiemannSiegel.contourIntegral_half_eq_neg_exp_mul_sin_mul_hankelIntegral`: the Hankel-ray
  representation `I(s, ½) = -e^{iπ(1+s)/4} sin (πs/2) Φ(s)`.
-/

open Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

/-! ### Moving between two contours that cross inside `(0, ½]` -/

/-- The Riemann–Siegel contour integral is independent of the crossing point inside
`(0, ½]`. -/
theorem contourIntegral_eq_contourIntegral_of_le_half (s : ℂ) {a b : ℝ} (hb0 : 0 < b)
    (hba : b ≤ a) (ha : a ≤ 1 / 2) : contourIntegral s a = contourIntegral s b := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have ha0 : 0 < a := hb0.trans_le hba
  have hβ0 : 0 < b / Real.sqrt 2 := div_pos hb0 hs2
  have hβα : b / Real.sqrt 2 ≤ a / Real.sqrt 2 := by gcongr
  -- the rotated rectangle contains no pole of the integrand
  have key : ∀ᶠ H : ℝ in atTop, RectangleIntegral (rotatedIntegrand s)
      (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I)
      (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I) = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
    set z : ℂ := ((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I with hzdef
    set w : ℂ := ((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I with hwdef
    have hzre : z.re = b / Real.sqrt 2 := by rw [hzdef]; simp
    have hwre : w.re = a / Real.sqrt 2 := by rw [hwdef]; simp
    have hzw2 : z.im ≤ w.im := by rw [hzdef, hwdef]; simpa using (by linarith : -H ≤ H)
    refine HolomorphicOn.vanishesOnRectangle (U := Rectangle z w) (fun ζ hζ ↦ ?_) subset_rfl
    obtain ⟨hr1, hr2, -, -⟩ := (mem_Rect (by rw [hzre, hwre]; exact hβα) hzw2 ζ).1 hζ
    rw [hzre] at hr1; rw [hwre] at hr2
    refine (differentiableAt_rotatedIntegrand s (hβ0.trans_le hr1) fun k hk ↦ ?_)
      |>.differentiableWithinAt
    -- the abscissa of a rotated integer misses `[b/√2, a/√2] ⊆ (0, 1/2]`
    have hkre : (k : ℝ) / Real.sqrt 2 = ζ.re := by
      rw [hk, ← Complex.ofReal_intCast, re_exp_pi_div_four_mul_I_mul_ofReal]
    have hk1 : b ≤ (k : ℝ) := (div_le_div_iff_of_pos_right hs2).1 (by rw [hkre]; exact hr1)
    have hk2 : (k : ℝ) ≤ a := (div_le_div_iff_of_pos_right hs2).1 (by rw [hkre]; exact hr2)
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by exact_mod_cast hb0.trans_le hk1 : (0 : ℤ) < k)
    linarith
  -- the truncated rectangle converges to the difference of the two contour integrals
  have hlim := tendsto_RectangleIntegral_rotatedIntegrand s hβ0 hβα
    (integrable_contourIntegrand_of_le_half s ha0 ha)
    (integrable_contourIntegrand_of_le_half s hb0 (hba.trans ha))
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim
    (Tendsto.congr' (by filter_upwards [key] with H hH using hH.symm) tendsto_const_nhds))

/-! ### A majorant uniform in the crossing point -/

/-- A majorant for the Riemann–Siegel integrand along `L(a)`, uniform over `0 < a ≤ ½`. -/
theorem norm_contourIntegrand_le_of_le_half {s : ℂ} (hs : s.re ≤ 0) {a : ℝ} (ha0 : 0 < a)
    (ha : a ≤ 1 / 2) {w : ℝ} (hw : w ≠ 0) :
    ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * |s.im| / 4 + (-s.re + 1) / 2 + 1) *
          ((1 + |w| ^ (-s.re - 1)) *
            Real.exp (-(π * w ^ 2) + (2 * (-s.re) + 2 + π) * |w|)) := by
  have hpi := Real.pi_pos
  set p : ℝ := -s.re with hp
  have hp0 : (0 : ℝ) ≤ p := by rw [hp]; linarith
  have hw0 : (0 : ℝ) < |w| := abs_pos.2 hw
  have hxpos : (0 : ℝ) < ‖line a w‖ := norm_pos_iff.2 (line_ne_zero ha0.ne' w)
  have hwx : |w| ≤ ‖line a w‖ := by simpa using Complex.abs_im_le_norm (line a w)
  have hxub : ‖line a w‖ ≤ 1 / 2 + 2 * |w| := (norm_line_le ha0.le w).trans (by linarith)
  have hZ0 : (0 : ℝ) ≤ |w| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg w) _
  have hG0 : (0 : ℝ) < Real.exp (-(2 * π * w ^ 2) + π * |w|) := Real.exp_pos _
  -- the modulus of the integrand, factor by factor
  have hquot : Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖)
      ≤ (1 + 1 / (2 * ‖line a w‖)) * Real.exp (-(2 * π * w ^ 2) + π * |w|) := by
    have hnum : Real.exp (-(2 * π * (a + w) * w)) ≤ Real.exp (-(2 * π * w ^ 2) + π * |w|) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg w),
        mul_le_mul_of_nonneg_left (neg_le_abs w) ha0.le])
    have hden : 1 / (2 * ‖sin (π * line a w)‖) ≤ 1 + 1 / (2 * ‖line a w‖) := by
      have hmin := norm_sin_pi_mul_line_ge_min ha0.le ha w
      have hinv : (0 : ℝ) ≤ 1 / (2 * ‖line a w‖) := by positivity
      rcases min_cases (1 / 2 : ℝ) ‖line a w‖ with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hmin
      · linarith [one_div_le_one_div_of_le one_pos
          (by linarith : (1 : ℝ) ≤ 2 * ‖sin (π * line a w)‖)]
      · linarith [one_div_le_one_div_of_le (by linarith)
          (by linarith : 2 * ‖line a w‖ ≤ 2 * ‖sin (π * line a w)‖)]
    rw [div_eq_mul_one_div]
    exact (mul_le_mul hnum hden (by positivity) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hmodulus : ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * |s.im| / 4) *
        ((‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2) *
          Real.exp (-(2 * π * w ^ 2) + π * |w|)) := by
    have hrp : ‖line a w‖ ^ p * (1 + 1 / (2 * ‖line a w‖))
        = ‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2 := by
      rw [Real.rpow_sub hxpos, Real.rpow_one]
      field_simp
    rw [norm_contourIntegrand_eq_exp s ha0, Real.exp_add, ← Real.rpow_def_of_pos hxpos,
      Complex.neg_re, ← hp]
    calc ‖line a w‖ ^ p * Real.exp (slantArg (line a w) * s.im) *
          (Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖))
        ≤ ‖line a w‖ ^ p * Real.exp (3 * π * |s.im| / 4) *
          ((1 + 1 / (2 * ‖line a w‖)) * Real.exp (-(2 * π * w ^ 2) + π * |w|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (slantArg_line_mul_im_le s ha0 w)) (Real.rpow_nonneg hxpos.le _))
            hquot (by positivity) (by positivity)
      _ = _ := by rw [← hrp]; ring
  -- the two powers of the modulus, as exponentials in `|w|`
  have hE1 : (1 : ℝ) ≤ Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) :=
    Real.one_le_exp (by nlinarith [abs_nonneg w])
  have hpow : ‖line a w‖ ^ p ≤ Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) := by
    rw [Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_le_sub_one_of_pos hxpos, abs_nonneg w])
  have hpowSub : ‖line a w‖ ^ (p - 1)
      ≤ |w| ^ (p - 1) + Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) := by
    rcases le_or_gt 0 (p - 1) with hq | hq
    · have hpos : (0 : ℝ) < 1 / 2 + 2 * |w| := by positivity
      refine le_add_of_nonneg_of_le hZ0 ((Real.rpow_le_rpow hxpos.le hxub hq).trans ?_)
      rw [Real.rpow_def_of_pos hpos]
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_le_sub_one_of_pos hpos, abs_nonneg w])
    · linarith [Real.rpow_le_rpow_of_nonpos hw0 hwx hq.le,
        (Real.exp_pos ((p + 1) * (1 / 2 + 2 * |w|))).le]
  -- both powers are absorbed by `3/2 (1 + |w|^{p-1})` times the exponential
  have hbracket : ‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2
      ≤ (1 + |w| ^ (p - 1)) * (3 / 2 * Real.exp ((p + 1) * (1 / 2 + 2 * |w|))) := by
    nlinarith [hpow, hpowSub, mul_nonneg hZ0 (sub_nonneg.2 hE1)]
  -- the target Gaussian exceeds the one just produced by the factor `e^{1 + π w²} ≥ 3/2`
  have he : (3 : ℝ) / 2 ≤ Real.exp (1 + π * w ^ 2) := by
    linarith [Real.add_one_le_exp (1 + π * w ^ 2), mul_nonneg hpi.le (sq_nonneg w)]
  have hgauss : 3 / 2 * (Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) *
        Real.exp (-(2 * π * w ^ 2) + π * |w|))
      ≤ Real.exp ((p + 1) / 2 + 1) * Real.exp (-(π * w ^ 2) + (2 * p + 2 + π) * |w|) :=
    (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  rw [show 3 * π * |s.im| / 4 + (p + 1) / 2 + 1 = 3 * π * |s.im| / 4 + ((p + 1) / 2 + 1) by ring,
    Real.exp_add, mul_assoc]
  refine hmodulus.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  calc (‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2) * Real.exp (-(2 * π * w ^ 2) + π * |w|)
      ≤ (1 + |w| ^ (p - 1)) * (3 / 2 * (Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) *
          Real.exp (-(2 * π * w ^ 2) + π * |w|))) := by
        nlinarith [mul_le_mul_of_nonneg_right hbracket hG0.le]
    _ ≤ (1 + |w| ^ (p - 1)) * (Real.exp ((p + 1) / 2 + 1) *
          Real.exp (-(π * w ^ 2) + (2 * p + 2 + π) * |w|)) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = _ := by ring

/-! ### The contour through the origin -/

/-- The Riemann–Siegel contour may be pushed onto the pole at the origin for `Re s < 0`
(`riemann_siegel_zero.tex`, `lem:rsz_deform`). -/
theorem contourIntegral_zero_eq_contourIntegral_half {s : ℂ} (hs : s.re < 0) :
    contourIntegral s 0 = contourIntegral s (1 / 2) := by
  let α : ℕ → ℝ := fun n ↦ 1 / 2 * (1 / ((n : ℝ) + 1))
  have hα0 : ∀ n, 0 < α n := fun n ↦ by positivity
  have hαle : ∀ n, α n ≤ 1 / 2 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
    simpa [α] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hαtend : Tendsto α atTop (𝓝 0) := by
    simpa [α] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  have hne : ∀ᵐ w : ℝ, w ≠ 0 := by rw [ae_iff]; simp
  -- the majorant
  have hgint : Integrable fun w : ℝ ↦
      Real.exp (3 * π * |s.im| / 4 + (-s.re + 1) / 2 + 1) *
        ((1 + |w| ^ (-s.re - 1)) *
          Real.exp (-(π * w ^ 2) + (2 * (-s.re) + 2 + π) * |w|)) := by
    have h1 := integrable_exp_neg_pi_mul_sq_add_mul_abs (2 * (-s.re) + 2 + π)
    have h2 := integrable_rpow_abs_mul_exp_neg_pi_mul_sq_add_mul_abs
      (q := -s.re - 1) (by linarith) (2 * (-s.re) + 2 + π)
    refine ((h1.add h2).const_mul
      (Real.exp (3 * π * |s.im| / 4 + (-s.re + 1) / 2 + 1))).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.add_apply]
    ring
  -- dominated convergence along the contours `L(α n)`
  have hlim : Tendsto (fun n : ℕ ↦ ∫ w : ℝ, contourIntegrand s (α n) w) atTop
      (𝓝 (∫ w : ℝ, contourIntegrand s 0 w)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (integrable_contourIntegrand_of_le_half s (hα0 n) (hαle n)).aestronglyMeasurable)
      hgint (fun n ↦ ?_) ?_
    · filter_upwards [hne] with w hw using
        norm_contourIntegrand_le_of_le_half hs.le (hα0 n) (hαle n) hw
    · filter_upwards [hne] with w hw
      have hslit : exp ((π / 4 : ℝ) * I) * line 0 w ∈ slitPlane := by
        refine mem_slitPlane_iff.2 (Or.inr ?_)
        rw [exp_pi_div_four_mul_I_mul_line]
        simpa using mul_ne_zero (Real.sqrt_pos.2 two_pos).ne' hw
      have hnotInt : ∀ k : ℤ, line 0 w ≠ (k : ℂ) := fun k hk ↦
        hw (by simpa [line_im] using congrArg Complex.im hk)
      have hcont : ContinuousAt (integrand s) (line 0 w) :=
        (differentiableAt_integrand s hslit hnotInt).continuousAt
      have hline : Tendsto (fun n : ℕ ↦ line (α n) w) atTop (𝓝 (line 0 w)) :=
        ((by unfold line; fun_prop : Continuous fun t : ℝ ↦ line t w).tendsto 0).comp hαtend
      exact hcont.tendsto.comp hline
  have h1 : Tendsto (fun n : ℕ ↦ contourIntegral s (α n)) atTop (𝓝 (contourIntegral s 0)) := by
    simpa only [contourIntegral] using hlim.const_mul _
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards with n using
    contourIntegral_eq_contourIntegral_of_le_half s (hα0 n) (hαle n) le_rfl

/-- The Hankel-ray representation of the Riemann–Siegel contour integral
(`riemann_siegel_zero.tex`, `lem:rsz_hankel`): for `Re s < 0`,
`I(s, ½) = -e^{iπ(1+s)/4} sin (πs/2) Φ(s)`. -/
theorem contourIntegral_half_eq_neg_exp_mul_sin_mul_hankelIntegral {s : ℂ} (hs : s.re < 0) :
    contourIntegral s (1 / 2)
      = -(exp ((π / 4 : ℝ) * I * (1 + s)) * sin ((π : ℂ) * s / 2)) * hankelIntegral s := by
  rw [← contourIntegral_zero_eq_contourIntegral_half hs]
  exact contourIntegral_zero_eq_neg_exp_mul_sin_mul_hankelIntegral hs

end Zeta.RiemannSiegel

end MercuriSource52

/- Source module Zeta.RiemannSiegel.Mirror. -/
section MercuriSource53

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The mirror Riemann–Siegel contour integral

Siegel's identity pairs the Riemann–Siegel contour integral `I(s, a)` of
`Zeta/RiemannSiegel/Integral.lean` with its reflection across the real axis,
`Ĩ(s, a) = conj (I(conj s, a))` (`riemann_siegel_zero.tex`, `def:rsz_mirror`). Defined by
conjugation, `Ĩ` uses the branch of the power already fixed for `I` and inherits everything
already proved about `I`.

The functional-equation factor `χ` that completes Siegel's identity lives in
`Zeta/Analysis/SpecialFunctions/GammaFactor.lean`.

## Main results

* `Zeta.RiemannSiegel.mirrorContourIntegral`, `Zeta.RiemannSiegel.mirrorHankelIntegral`: the
  mirrors of `Zeta.RiemannSiegel.contourIntegral` and `Zeta.RiemannSiegel.hankelIntegral`;
* `Zeta.RiemannSiegel.mirrorContourIntegral_one_sub_eq`:
  `Ĩ(1-s, ½) = -e^{-iπ(2-s)/4} cos(πs/2) Φ̃(1-s)` for `Re s > 1`;
* `Zeta.RiemannSiegel.mirrorHankelIntegral_eq_integral`: `Φ̃` as an integral,
  `Φ̃(s) = ∫_0^∞ ρ^{-s} e^{-πρ²} / sin (πρ e^{-iπ/4}) dρ`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The mirror Riemann–Siegel contour integral `Ĩ(s, a) = conj (I(conj s, a))`. -/
noncomputable def mirrorContourIntegral (s : ℂ) (a : ℝ) : ℂ :=
  starRingEnd ℂ (contourIntegral (starRingEnd ℂ s) a)

/-- The mirror Hankel ray integrand `ρ ↦ ρ^{-s} e^{-πρ²} / sin (πρ e^{-iπ/4})`, the pointwise
conjugate of `Zeta.RiemannSiegel.hankelIntegrand`. -/
noncomputable def mirrorHankelIntegrand (s : ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ (-s) * exp (-(π * (ρ : ℂ) ^ 2)) / sin (π * ρ * exp (-((π / 4 : ℝ) * I)))

/-- The mirror Hankel ray integral `Φ̃(s) = conj (Φ(conj s))`. -/
noncomputable def mirrorHankelIntegral (s : ℂ) : ℂ :=
  starRingEnd ℂ (hankelIntegral (starRingEnd ℂ s))

/-- The mirror Hankel ray integrand is the conjugate of the Hankel ray integrand. -/
theorem mirrorHankelIntegrand_eq_conj (s : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mirrorHankelIntegrand s ρ = starRingEnd ℂ (hankelIntegrand (starRingEnd ℂ s) ρ) := by
  have hcpow : ((ρ : ℂ)) ^ (-s) = starRingEnd ℂ ((ρ : ℂ) ^ (-(starRingEnd ℂ s))) := by
    simpa [Complex.conj_ofReal] using Complex.conj_cpow (ρ : ℂ) (-s)
      (by rw [Complex.arg_ofReal_of_nonneg hρ]; exact fun h ↦ Real.pi_ne_zero h.symm)
  have hexp : exp (-((π : ℂ) * (ρ : ℂ) ^ 2))
      = starRingEnd ℂ (exp (-((π : ℂ) * (ρ : ℂ) ^ 2))) := by
    rw [← Complex.exp_conj]; simp
  have hsin : sin ((π : ℂ) * ρ * exp (-((π / 4 : ℝ) * I)))
      = starRingEnd ℂ (sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))) := by
    rw [← Complex.sin_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [mirrorHankelIntegrand, hankelIntegrand, map_div₀, map_mul, ← hcpow, ← hexp, ← hsin]

/-- Absolute convergence of the mirror Hankel ray integral `Φ̃(s)`, for `Re s < 0`. -/
theorem integrableOn_mirrorHankelIntegrand {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (mirrorHankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_hankelIntegrand (s := starRingEnd ℂ s) (by simpa using hs)
  have heq : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      mirrorHankelIntegrand s ρ = starRingEnd ℂ (hankelIntegrand (starRingEnd ℂ s) ρ) :=
    fun ρ hρ ↦ mirrorHankelIntegrand_eq_conj s (le_of_lt hρ)
  refine Integrable.mono' h.norm ?_ ?_
  · refine (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using (heq ρ hρ).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using
      (heq ρ hρ ▸ (Complex.norm_conj _)).le

/-- The mirror Hankel ray integral as an integral,
`Φ̃(s) = ∫_0^∞ ρ^{-s} e^{-πρ²} / sin (πρ e^{-iπ/4}) dρ`
(`riemann_siegel_zero.tex`, `def:rsz_phi_mirror`). -/
theorem mirrorHankelIntegral_eq_integral (s : ℂ) :
    mirrorHankelIntegral s = ∫ ρ in Set.Ioi (0 : ℝ), mirrorHankelIntegrand s ρ := by
  rw [mirrorHankelIntegral, hankelIntegral, ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦
    (mirrorHankelIntegrand_eq_conj s (le_of_lt hρ)).symm

/-- The mirror contour integral in Hankel form:
`Ĩ(1-s, ½) = -e^{-iπ(2-s)/4} cos (πs/2) Φ̃(1-s)` for `Re s > 1`
(`riemann_siegel_zero.tex`, `lem:rsz_mirror`). -/
theorem mirrorContourIntegral_one_sub_eq {s : ℂ} (hs : 1 < s.re) :
    mirrorContourIntegral (1 - s) (1 / 2)
      = -(exp (-((π / 4 : ℝ) * I * (2 - s))) * cos ((π : ℂ) * s / 2)) *
          mirrorHankelIntegral (1 - s) := by
  have hz : ((1 : ℂ) - (starRingEnd ℂ) s).re < 0 := by
    simp only [sub_re, one_re, conj_re]
    linarith
  have hexp : (starRingEnd ℂ) (exp ((π / 4 : ℝ) * I * (1 + ((1 : ℂ) - (starRingEnd ℂ) s))))
      = exp (-((π / 4 : ℝ) * I * (2 - s))) := by
    rw [← exp_conj]
    congr 1
    simp only [map_mul, map_add, map_one, map_sub, conj_conj, conj_I, conj_ofReal]
    ring
  have hsin : (starRingEnd ℂ) (sin ((π : ℂ) * ((1 : ℂ) - (starRingEnd ℂ) s) / 2))
      = cos ((π : ℂ) * s / 2) := by
    rw [← sin_conj, show (starRingEnd ℂ) ((π : ℂ) * ((1 : ℂ) - (starRingEnd ℂ) s) / 2)
        = (π : ℂ) / 2 - (π : ℂ) * s / 2 by
      simp only [map_div₀, map_mul, map_sub, map_one, conj_conj, conj_ofReal, map_ofNat]
      ring]
    exact sin_pi_div_two_sub _
  rw [mirrorContourIntegral, mirrorHankelIntegral, map_sub, map_one,
    contourIntegral_half_eq_neg_exp_mul_sin_mul_hankelIntegral hz, map_mul, map_neg, map_mul,
    hexp, hsin]

end Zeta.RiemannSiegel

end MercuriSource53

/- Source module Zeta.RiemannSiegel.Mordell. -/
section MercuriSource54

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Riemann's Mordell integral

Siegel's identity rests on one auxiliary function of a *complex* parameter `u`: the integral

`N(u, a) = ∫_{L(a)} e^{-2πiux} G(x) dx`

of the Riemann–Siegel kernel `Zeta.RiemannSiegel.kernel` against an exponential, taken along
the slanted contour `Zeta.RiemannSiegel.line` (`riemann_siegel_zero.tex`, `sec:rsz_mordell`).
This is the integral studied by Kronecker and Mordell, at the parameter Riemann needed.

Unlike the contour integral `I(s, a)` of `Zeta/RiemannSiegel/Integral.lean` it can be evaluated in
closed form by elementary means, because the exponential interacts with *both* structural
symmetries of `G`: the quasi-periodicity `G(x + 1) = e^{2πix} G(x)`, and the simple pole
at every integer. Each symmetry yields one of the two difference equations below.

The pole shift applies the rectangle apparatus of `Zeta/RiemannSiegel/Shift.lean`, which takes
the integrand as a parameter. It compares `L(½)` with `L(3/2)`, so the crossed pole is at
`n = 1 > 0`, within that apparatus's hypotheses.

## Main results

* `Zeta.RiemannSiegel.mordellIntegrand`, `Zeta.RiemannSiegel.mordellIntegral`: the integrand
  `x ↦ e^{-2πiux} G(x)` and the integral `N(u, a)` (`def:rsz_mordell`);
* `Zeta.RiemannSiegel.integrable_mordellIntegrand`: absolute convergence (`lem:rsz_mordell_conv`);
* `Zeta.RiemannSiegel.mordellIntegral_sub_mordellIntegral_add_one`: the Gaussian difference
  equation `N(u, a) - N(u + 1, a) = e^{iπ/4} e^{-iπ(u + ½)²}` (`lem:rsz_mordell_gauss`);
* `Zeta.RiemannSiegel.mordellIntegral_sub_exp_mul_mordellIntegral_add_one`: the pole difference
  equation `N(u) - e^{2πiu} N(u + 1) = 1` (`lem:rsz_mordell_pole`);
* `Zeta.RiemannSiegel.mordellIntegral_eq`: the closed form
  `N(u) = (e^{-iπu²} - e^{-iπu}) / (e^{iπu} - e^{-iπu})` (`thm:rsz_mordell`).
-/

open Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

/-- The Mordell integrand `x ↦ e^{-2πiux} G(x)`, the Riemann–Siegel kernel against an
exponential. -/
noncomputable def mordellIntegrand (u x : ℂ) : ℂ :=
  exp (-(2 * π * I * u * x)) * kernel x

/-- Riemann's Mordell integral `N(u, a) = ∫_{L(a)} e^{-2πiux} G(x) dx`, taken along the slanted
contour `Zeta.RiemannSiegel.line`. -/
noncomputable def mordellIntegral (u : ℂ) (a : ℝ) : ℂ :=
  slantIntegral (mordellIntegrand u) a

/-- The Mordell integrand in rotated coordinates, `F(z) = e^{-iπ/4} f(e^{-iπ/4} z)` for
`f(x) = e^{-2πiux} G(x)`. -/
noncomputable def rotatedMordellIntegrand (u : ℂ) : ℂ → ℂ := rotatedFun (mordellIntegrand u)

/-- The rotated Mordell integrand, evaluated at a rotated point. -/
theorem rotatedMordellIntegrand_exp_mul (u x : ℂ) :
    rotatedMordellIntegrand u (exp ((π / 4 : ℝ) * I) * x)
      = exp (-((π / 4 : ℝ) * I)) * mordellIntegrand u x :=
  rotatedFun_exp_mul _ _

/-- The Mordell integrand is holomorphic off the integers. -/
theorem differentiableAt_mordellIntegrand (u : ℂ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    DifferentiableAt ℂ (mordellIntegrand u) x := by
  unfold mordellIntegrand
  exact (by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦ exp (-(2 * π * I * u * x))) x).mul
    (differentiableAt_kernel hx)

/-- The rotated Mordell integrand is holomorphic off the rotated integers. -/
theorem differentiableAt_rotatedMordellIntegrand (u : ℂ) {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * n) :
    DifferentiableAt ℂ (rotatedMordellIntegrand u) z :=
  differentiableAt_rotatedFun (differentiableAt_mordellIntegrand u fun n hcon ↦ hz n (by
    rw [← hcon, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]))

/-- Every integer is a simple pole of the Mordell integrand, with residue
`e^{-2πiun}/(2πi)`. -/
theorem tendsto_sub_mul_mordellIntegrand (u : ℂ) (n : ℤ) :
    Tendsto (fun x ↦ (x - n) * mordellIntegrand u x) (𝓝[≠] (n : ℂ))
      (𝓝 (exp (-(2 * π * I * u * n)) / (2 * π * I))) := by
  rw [div_eq_mul_one_div]
  refine Tendsto.congr (fun x ↦ ?_)
    ((((by fun_prop : Continuous fun x : ℂ ↦ exp (-(2 * π * I * u * x))).tendsto
      (n : ℂ)).mono_left nhdsWithin_le_nhds).mul (tendsto_sub_mul_kernel n))
  rw [mordellIntegrand]; ring

/-- Every rotated integer is a simple pole of the rotated Mordell integrand, with residue
`e^{-2πiun}/(2πi)`. -/
theorem tendsto_sub_mul_rotatedMordellIntegrand (u : ℂ) (n : ℤ) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedMordellIntegrand u z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * n)) (𝓝 (exp (-(2 * π * I * u * n)) / (2 * π * I))) :=
  tendsto_sub_mul_rotatedFun (tendsto_sub_mul_mordellIntegrand u n)

/-! ### The Gaussian bound on the horizontal sides -/

/-- A Gaussian bound for the Mordell integrand away from the real axis. -/
theorem norm_mordellIntegrand_le (u : ℂ) {x : ℂ} (hx : Real.sqrt 2 / 2 ≤ |x.im|) :
    ‖mordellIntegrand u x‖ ≤ Real.exp (2 * π * ‖u‖ * ‖x‖ - 2 * π * x.re * x.im) := by
  -- the denominator is at least `1` in modulus, since `sinh` grows off the real axis
  have hsin : (1 : ℝ) ≤ ‖sin ((π : ℂ) * x)‖ := Complex.one_le_norm_sin_pi_mul hx
  have hnorm : ‖mordellIntegrand u x‖
      = ‖exp (-(2 * π * I * u * x))‖ *
        (Real.exp (-(2 * π * x.re * x.im)) / (2 * ‖sin (π * x)‖)) := by
    rw [mordellIntegrand, norm_mul, kernel_eq_div_two_mul_I_mul_sin, norm_div,
      Complex.norm_exp_pi_mul_I_mul_sq,
      show ‖(2 : ℂ) * I * sin ((π : ℂ) * x)‖ = 2 * ‖sin ((π : ℂ) * x)‖ by simp]
  have hexp : ‖exp (-(2 * π * I * u * x))‖ ≤ Real.exp (2 * π * ‖u‖ * ‖x‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_neg]
    simp [abs_of_pos Real.pi_pos, mul_assoc]
  rw [hnorm, show 2 * π * ‖u‖ * ‖x‖ - 2 * π * x.re * x.im
      = 2 * π * ‖u‖ * ‖x‖ + -(2 * π * x.re * x.im) by ring, Real.exp_add]
  exact mul_le_mul hexp (div_le_self (Real.exp_pos _).le (by linarith)) (by positivity)
    (Real.exp_pos _).le

/-- A Gaussian bound for the rotated Mordell integrand on a horizontal segment far from the
real axis. -/
private theorem norm_rotatedMordellIntegrand_le (u : ℂ) {ξ y : ℝ} (hξ : 0 ≤ ξ) (h2 : 1 ≤ |y - ξ|) :
    ‖rotatedMordellIntegrand u ((ξ : ℂ) + (y : ℂ) * I)‖
      ≤ Real.exp (2 * π * ‖u‖ * (ξ + |y|) + π * ξ ^ 2 - π * |y| ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set x : ℂ := exp (-((π / 4 : ℝ) * I)) * ((ξ : ℂ) + (y : ℂ) * I) with hxdef
  have hxre : x.re = Real.sqrt 2 / 2 * (ξ + y) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_re]; simp
  have hxim : x.im = Real.sqrt 2 / 2 * (y - ξ) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_im]; simp
  have hnx : ‖x‖ = ‖(ξ : ℂ) + (y : ℂ) * I‖ := by
    rw [hxdef, norm_mul, norm_exp_neg_pi_div_four_mul_I, one_mul]
  have hnx2 : ‖x‖ ≤ ξ + |y| := by
    rw [hnx]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [abs_of_nonneg hξ]
  have hxim2 := le_abs_im_of_im_eq_mul (by positivity) hxim h2
  have hbound := norm_mordellIntegrand_le u hxim2
  refine le_trans ?_ (hbound.trans (Real.exp_le_exp.2 ?_))
  · rw [rotatedMordellIntegrand, norm_rotatedFun, ← hxdef]
  · have hprod : 2 * π * x.re * x.im = π * |y| ^ 2 - π * ξ ^ 2 := by
      rw [hxre, hxim, sq_abs]
      linear_combination (π * (y ^ 2 - ξ ^ 2) / 2) * hs2
    rw [hprod]
    have := mul_le_mul_of_nonneg_left hnx2 (by positivity : (0 : ℝ) ≤ 2 * π * ‖u‖)
    linarith

/-- The horizontal sides of the truncated rectangle vanish as the truncation recedes, for the
rotated Mordell integrand. -/
theorem tendsto_HIntegral_rotatedMordellIntegrand (u : ℂ) {β α : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral (rotatedMordellIntegrand u) β α (y H)) atTop (𝓝 0) := by
  refine tendsto_HIntegral_of_norm_le (C₀ := 2 * π * ‖u‖ * α + π * α ^ 2) (C₁ := 2 * π * ‖u‖)
    (T := α + 1) hβα Real.pi_pos (fun ξ v hξ1 hξ2 hv ↦ ?_) hy
  have hξ0 : 0 < ξ := hβ.trans_le hξ1
  have h2 : 1 ≤ |v - ξ| := by
    linarith [abs_sub_abs_le_abs_sub v ξ, abs_of_nonneg hξ0.le]
  refine (norm_rotatedMordellIntegrand_le u hξ0.le h2).trans (Real.exp_le_exp.2 ?_)
  have hsq : ξ ^ 2 ≤ α ^ 2 := by nlinarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hξ2 (by positivity : (0 : ℝ) ≤ 2 * π * ‖u‖),
    mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

/-! ### Convergence -/

/-- The exponent of the Mordell integrand along the contour is a quadratic in the contour
parameter, with leading coefficient the real number `-2π`. -/
private theorem neg_mul_line_add_mul_line_sq (u : ℂ) (a w : ℝ) :
    -(2 * π * I * u * line a w) + π * I * line a w ^ 2
      = (-2 * π : ℂ) * (w : ℂ) ^ 2 + 2 * π * I * (1 + I) * ((a : ℂ) - u) * (w : ℂ)
        + (π * I * (a : ℂ) ^ 2 - 2 * π * I * u * (a : ℂ)) := by
  simp only [line, Complex.ofReal_add]
  -- the velocity of `L(a)` is `1 + I`, whose square is `2I`; the coefficient below is the
  -- cofactor of `I² + 1` in the difference of the two sides
  linear_combination ((π : ℂ) * (w : ℂ) ^ 2 * (I + 2)) * Complex.I_sq

/-- The Mordell integrand along the contour, as a single Gaussian over the kernel's
denominator. -/
theorem mordellIntegrand_line (u : ℂ) (a w : ℝ) :
    mordellIntegrand u (line a w)
      = exp ((-2 * π : ℂ) * (w : ℂ) ^ 2 + 2 * π * I * (1 + I) * ((a : ℂ) - u) * (w : ℂ)
          + (π * I * (a : ℂ) ^ 2 - 2 * π * I * u * (a : ℂ))) / (2 * I * sin (π * line a w)) := by
  rw [mordellIntegrand, kernel_eq_div_two_mul_I_mul_sin, ← mul_div_assoc, ← Complex.exp_add,
    neg_mul_line_add_mul_line_sq u a w]

/-- Absolute convergence of the Mordell integral along any half-integer contour, of either
sign. -/
theorem integrable_mordellIntegrand {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (u : ℂ) :
    Integrable fun w : ℝ ↦ mordellIntegrand u (line a w) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hb : (-2 * π : ℂ).re < 0 := by simpa using Real.pi_pos
  have hline := continuous_line a
  have hcont : Continuous fun w : ℝ ↦ mordellIntegrand u (line a w) := by
    have hker : Continuous fun w : ℝ ↦ kernel (line a w) := by
      simp only [kernel_eq_div_two_mul_I_mul_sin]
      exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by
        simpa [I_ne_zero] using sin_pi_mul_line_ne_zero ha w
    simp only [mordellIntegrand]
    exact (((continuous_const.mul hline).neg).cexp).mul hker
  refine Integrable.mono' (((integrable_cexp_quadratic' hb
    (2 * π * I * (1 + I) * ((a : ℂ) - u))
    (π * I * (a : ℂ) ^ 2 - 2 * π * I * u * (a : ℂ))).norm).div_const (Real.sqrt 2))
    hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [mordellIntegrand_line u a w, norm_div,
    show ‖(2 : ℂ) * I * sin ((π : ℂ) * line a w)‖ = 2 * ‖sin ((π : ℂ) * line a w)‖ by simp]
  gcongr
  linarith [norm_sin_pi_mul_line_ge ha w]

/-! ### The first difference equation: the Gaussian shift -/

/-- The increment of the Mordell integrand in `u` is a Gaussian centred at `u + ½`: the
exponential cancels the pole of the kernel exactly. -/
theorem mordellIntegrand_sub_mordellIntegrand_add_one (u : ℂ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    mordellIntegrand u x - mordellIntegrand (u + 1) x
      = exp (-(π * I * (u + 1 / 2) ^ 2)) * exp (π * I * (x - (u + 1 / 2)) ^ 2) := by
  have hs : sin ((π : ℂ) * x) ≠ 0 := Complex.sin_pi_mul_ne_zero hx
  have hden : (2 : ℂ) * I * sin (π * x) ≠ 0 := by simpa [I_ne_zero] using hs
  -- `1 - e^{-2πix}` factors through the kernel's denominator
  have hnum : (1 : ℂ) - exp (-(2 * π * I * x)) = exp (-(π * I * x)) * (2 * I * sin (π * x)) := by
    rw [show (2 : ℂ) * I * sin (π * x) = exp (π * I * x) - exp (-(π * I * x)) from by
        rw [show ((π : ℂ) * I * x) = ((π : ℂ) * x) * I by ring]
        exact (exp_mul_I_sub_exp_neg_mul_I _).symm,
      mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -((π : ℂ) * I * x) + π * I * x = 0 by ring, Complex.exp_zero,
      show -((π : ℂ) * I * x) + -(π * I * x) = -(2 * π * I * x) by ring]
  have hL : mordellIntegrand u x - mordellIntegrand (u + 1) x
      = exp (-(2 * π * I * u * x)) * exp (π * I * x ^ 2) * (1 - exp (-(2 * π * I * x))) /
        (2 * I * sin (π * x)) := by
    rw [mordellIntegrand, mordellIntegrand, kernel_eq_div_two_mul_I_mul_sin,
      show -(2 * (π : ℂ) * I * (u + 1) * x) = -(2 * π * I * u * x) + -(2 * π * I * x) by ring,
      Complex.exp_add]
    field_simp
  rw [hL, hnum, ← mul_assoc, mul_div_assoc, div_self hden, mul_one, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- The first difference equation for the Mordell integral: the Gaussian shift. The difference
is independent of the abscissa `a` of the contour (`lem:rsz_mordell_gauss`). -/
theorem mordellIntegral_sub_mordellIntegral_add_one {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (u : ℂ) :
    mordellIntegral u a - mordellIntegral (u + 1) a
      = exp ((π / 4 : ℝ) * I) * exp (-(π * I * (u + 1 / 2) ^ 2)) := by
  have hpt : ∀ w : ℝ, mordellIntegrand u (line a w) - mordellIntegrand (u + 1) (line a w)
      = exp (-(π * I * (u + 1 / 2) ^ 2)) * exp (π * I * (line a w - (u + 1 / 2)) ^ 2) := fun w ↦
    mordellIntegrand_sub_mordellIntegrand_add_one u fun k hk ↦
      sin_pi_mul_line_ne_zero ha w (by rw [hk, mul_comm]; exact Complex.sin_int_mul_pi k)
  have hint : ∫ w : ℝ, (mordellIntegrand u (line a w) - mordellIntegrand (u + 1) (line a w))
      = exp (-(π * I * (u + 1 / 2) ^ 2)) *
        ∫ w : ℝ, exp (π * I * (line a w - (u + 1 / 2)) ^ 2) := by
    rw [MeasureTheory.integral_congr_ae (.of_forall hpt), MeasureTheory.integral_const_mul]
  rw [mordellIntegral, mordellIntegral, slantIntegral, slantIntegral, ← mul_sub,
    ← MeasureTheory.integral_sub (integrable_mordellIntegrand ha u)
      (integrable_mordellIntegrand ha (u + 1)), hint]
  linear_combination exp (-(π * I * (u + 1 / 2) ^ 2)) *
    integral_exp_pi_mul_I_mul_line_sub_sq a (u + 1 / 2)

/-! ### The second difference equation: the pole shift -/

/-- Quasi-periodicity of the Mordell integrand, inherited from that of the kernel. -/
theorem mordellIntegrand_add_one (u x : ℂ) :
    mordellIntegrand u (x + 1) = exp (-(2 * π * I * u)) * mordellIntegrand (u - 1) x := by
  rw [mordellIntegrand, mordellIntegrand, kernel_add_one,
    show exp (-(2 * (π : ℂ) * I * u * (x + 1))) * (exp (2 * π * I * x) * kernel x)
      = (exp (-(2 * (π : ℂ) * I * u * (x + 1))) * exp (2 * π * I * x)) * kernel x by ring,
    show exp (-(2 * (π : ℂ) * I * u)) * (exp (-(2 * π * I * (u - 1) * x)) * kernel x)
      = (exp (-(2 * (π : ℂ) * I * u)) * exp (-(2 * π * I * (u - 1) * x))) * kernel x by ring,
    ← Complex.exp_add, ← Complex.exp_add,
    show -(2 * (π : ℂ) * I * u * (x + 1)) + 2 * π * I * x
      = -(2 * (π : ℂ) * I * u) + -(2 * π * I * (u - 1) * x) by ring]

/-- Translating the contour by one, the Mordell integral of parameter `u`. -/
theorem mordellIntegral_add_one (u : ℂ) (a : ℝ) :
    mordellIntegral u (a + 1) = exp (-(2 * π * I * u)) * mordellIntegral (u - 1) a := by
  simp only [mordellIntegral, slantIntegral, line_add_one, mordellIntegrand_add_one]
  rw [MeasureTheory.integral_const_mul]
  ring

/-- The second difference equation for the Mordell integral: the pole shift
(`lem:rsz_mordell_pole`). -/
theorem mordellIntegral_sub_exp_mul_mordellIntegral_add_one (u : ℂ) :
    mordellIntegral u (1 / 2) - exp (2 * π * I * u) * mordellIntegral (u + 1) (1 / 2) = 1 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  -- moving the contour from `L(½)` out to `L(3/2)` crosses the single pole `x = 1` of the kernel,
  -- whose residue there is `e^{-2πiu}/(2πi)`; this is that shift, at the parameter `v`
  have key : ∀ v : ℂ, exp (-(2 * π * I * v)) * mordellIntegral (v - 1) (1 / 2)
      - mordellIntegral v (1 / 2) = exp (-(2 * π * I * v)) := by
    intro v
    have hres : 2 * (π : ℂ) * I * (exp (-(2 * π * I * v * (1 : ℤ))) / (2 * π * I))
        = exp (-(2 * π * I * v)) := by
      -- `field_simp` needs `(π : ℂ) ≠ 0` from the context to clear the denominator
      have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    have hβ : (0 : ℝ) < (((1 : ℤ) : ℝ) - 1 / 2) / Real.sqrt 2 := by
      push_cast; positivity
    have hβα : (((1 : ℤ) : ℝ) - 1 / 2) / Real.sqrt 2 ≤ (((1 : ℤ) : ℝ) + 1 / 2) / Real.sqrt 2 := by
      rw [div_le_div_iff_of_pos_right hs2]; norm_num
    have hpole := slantIntegral_sub_slantIntegral_of_pole (f := mordellIntegrand v)
      (F := rotatedMordellIntegrand v) (n := 1)
      (R := exp (-(2 * π * I * v * (1 : ℤ))) / (2 * π * I)) one_pos
      (rotatedMordellIntegrand_exp_mul v)
      (fun z _ hz ↦ differentiableAt_rotatedMordellIntegrand v hz)
      (tendsto_sub_mul_rotatedMordellIntegrand v 1)
      (tendsto_HIntegral_rotatedMordellIntegrand v hβ hβα
        (by simpa using tendsto_abs_atTop_atTop))
      (tendsto_HIntegral_rotatedMordellIntegrand v hβ hβα tendsto_abs_atTop_atTop)
      (integrable_mordellIntegrand (n := 1) rfl v)
      (integrable_mordellIntegrand (n := 0) (by push_cast; ring) v)
    rw [hres] at hpole
    have h32 : (((1 : ℤ) : ℝ) + 1 / 2) = 1 / 2 + 1 := by push_cast; ring
    have h12 : (((1 : ℤ) : ℝ) - 1 / 2) = 1 / 2 := by push_cast; ring
    rw [h32, h12] at hpole
    rw [← mordellIntegral_add_one v (1 / 2)]
    simpa [mordellIntegral] using hpole
  have h := key (u + 1)
  rw [add_sub_cancel_right] at h
  have he : exp (-(2 * (π : ℂ) * I * (u + 1))) = exp (-(2 * π * I * u)) := by
    rw [show -(2 * (π : ℂ) * I * (u + 1)) = -(2 * π * I * u) + ((-1 : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he] at h
  have hinv : exp (2 * (π : ℂ) * I * u) * exp (-(2 * π * I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination exp (2 * (π : ℂ) * I * u) * h -
    (mordellIntegral u (1 / 2) - 1) * hinv

/-! ### The closed form -/

/-- Closed form of the Mordell integral (`thm:rsz_mordell`): for `u` off the integers,
`N(u) = (e^{-iπu²} - e^{-iπu}) / (e^{iπu} - e^{-iπu})`. -/
theorem mordellIntegral_eq {u : ℂ} (hu : ∀ n : ℤ, u ≠ n) :
    mordellIntegral u (1 / 2)
      = (exp (-(π * I * u ^ 2)) - exp (-(π * I * u))) /
        (exp (π * I * u) - exp (-(π * I * u))) := by
  have hden : exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)) ≠ 0 := by
    rw [show ((π : ℂ) * I * u) = ((π : ℂ) * u) * I by ring, exp_mul_I_sub_exp_neg_mul_I]
    simpa [I_ne_zero] using Complex.sin_pi_mul_ne_zero hu
  -- the Gaussian factor of the first difference equation, in terms of the atoms of the answer
  have hR : exp ((π / 4 : ℝ) * I) * exp (-((π : ℂ) * I * (u + 1 / 2) ^ 2))
      = exp (-((π : ℂ) * I * u ^ 2)) * exp (-((π : ℂ) * I * u)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hP : exp (2 * (π : ℂ) * I * u) = exp ((π : ℂ) * I * u) * exp ((π : ℂ) * I * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : exp ((π : ℂ) * I * u) * exp (-((π : ℂ) * I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hg := mordellIntegral_sub_mordellIntegral_add_one (a := 1 / 2) (n := 0) (by norm_num) u
  have hp := mordellIntegral_sub_exp_mul_mordellIntegral_add_one u
  rw [hR] at hg
  rw [hP] at hp
  have hB : mordellIntegral (u + 1) (1 / 2)
      = mordellIntegral u (1 / 2) - exp (-((π : ℂ) * I * u ^ 2)) * exp (-((π : ℂ) * I * u)) := by
    linear_combination -hg
  rw [hB] at hp
  rw [eq_div_iff hden]
  linear_combination (-exp (-((π : ℂ) * I * u))) * hp +
    (exp ((π : ℂ) * I * u) * exp (-((π : ℂ) * I * u ^ 2)) * exp (-((π : ℂ) * I * u))
      - exp ((π : ℂ) * I * u) * mordellIntegral u (1 / 2)
      + exp (-((π : ℂ) * I * u ^ 2))) * hinv

end Zeta.RiemannSiegel

end MercuriSource54

/- Source module Zeta.RiemannSiegel.Ray. -/
section MercuriSource55

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The Mellin transform of the Mordell integral along the diagonal ray

Riemann's passage from the closed form of the Mordell integral `N(u)`
(`Zeta/RiemannSiegel/Mordell.lean`) to `ζ` multiplies that identity by `u^{-s}` and integrates `u`
over the ray `e^{-iπ/4}(0, ∞)` (`riemann_siegel_zero.tex`, `sec:rsz_mellin`). It is the step that
crosses the critical strip: the left-hand side produces the Riemann–Siegel contour integral
`I(1-s, ½)`, and the right-hand side produces `ζ(1-s)` together with the mirror Hankel integral
`Φ̃(s)`.

The ray is forced. It must lie in the lower half-plane for the geometric series to converge, and
`e^{-iπ/4}` is the unique direction for which the exponential rate is positive *uniformly along*
`L(a)`, because `Re (e^{iπ/4} x) = a/√2` is *constant* on `L(a)`
(`Zeta.RiemannSiegel.re_exp_pi_div_four_mul_I_mul_line`). That constancy is what makes the double
integral absolutely convergent, hence Fubini applicable. The contour in `x` stays fixed.

Two of the three terms are evaluated by one workhorse, `rayIntegral_exp_neg_two_pi_mul_I_mul`: the
ray integral of `u ↦ e^{-2πiuz}` is `(2π)^{s-1} e^{iπ(s-1)/2} Γ(1-s) z^{s-1}`, the last power taken
in the slanted branch `Zeta.RiemannSiegel.slantCpow`. Taking `z = n` gives the Dirichlet series of
`ζ`, and taking `z` on `L(½)` gives, after Fubini, the contour integral. The third, Gaussian, term
is a constant multiple of the mirror Hankel ray integral of
`Zeta/RiemannSiegel/Mirror.lean`.

## Main results

* `Zeta.RiemannSiegel.rayIntegral`: the operator `𝓡F(s) = ω ∫_0^∞ (ρω)^{-s} F(ρω) dρ`,
  `ω = e^{-iπ/4}`;
* `Zeta.RiemannSiegel.rayIntegral_exp_neg_two_pi_mul_I_mul`: its value on an exponential;
* `Zeta.RiemannSiegel.rayIntegral_inv_one_sub_exp`: the geometric term,
  `-(2π)^{s-1} e^{iπ(s-1)/2} Γ(1-s) ζ(1-s)` (`lem:rsz_ray_zeta`);
* `Zeta.RiemannSiegel.rayIntegral_mordellIntegral`: the contour term,
  `(2π)^{s-1} e^{iπ(s-1)/2} Γ(1-s) I(1-s, ½)` (`lem:rsz_ray_contour`);
* `Zeta.RiemannSiegel.rayIntegral_mirrorKernel`: the Gaussian term,
  `e^{iπ(s-1)/4} Φ̃(s) / (2i)` (`lem:rsz_ray_hankel`);
* `Zeta.RiemannSiegel.riemannZeta_add_contourIntegral_half_eq`: the Mellin form of Siegel's
  identity, `ζ(s) + I(s, ½) = (2π)^s e^{-iπ(2-s)/4} Φ̃(1-s) / (2 Γ(s))` for `Re s > 1`
  (`thm:rsz_mellin`).
-/

open Complex MeasureTheory Set

open scoped Real

namespace Zeta.RiemannSiegel

/-! ### The Mellin transform along the diagonal ray -/

/-- The diagonal ray integrand `ρ ↦ (ρω)^{-s} F(ρω)` with `ω = e^{-iπ/4}`, the power being the
principal branch (`arg (ρω) = -π/4`). -/
noncomputable def rayIntegrand (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) : ℂ :=
  ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s) * f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))

/-- The Mellin transform along the diagonal ray, `𝓡F(s) = ω ∫_0^∞ (ρω)^{-s} F(ρω) dρ` with
`ω = e^{-iπ/4}`. The `ω` in front is the velocity of the ray. -/
noncomputable def rayIntegral (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I)) * ∫ ρ in Ioi (0 : ℝ), rayIntegrand f s ρ

/-- The ray is the mirror of the outgoing Hankel ray, `ρω = conj (e^{iπ/4} ρ)`. -/
theorem conj_exp_pi_div_four_mul_I_mul_ofReal (ρ : ℝ) :
    starRingEnd ℂ (exp ((π / 4 : ℝ) * I) * (ρ : ℂ)) = (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, mul_comm]

/-- The abscissa of a point of the ray. -/
theorem re_ofReal_mul_exp_neg_pi_div_four_mul_I (ρ : ℝ) :
    ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))).re = ρ / Real.sqrt 2 := by
  rw [← conj_exp_pi_div_four_mul_I_mul_ofReal, Complex.conj_re,
    re_exp_pi_div_four_mul_I_mul_ofReal]

/-- The ordinate of a point of the ray. -/
theorem im_ofReal_mul_exp_neg_pi_div_four_mul_I (ρ : ℝ) :
    ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))).im = -(ρ / Real.sqrt 2) := by
  rw [mul_comm, Complex.exp_neg_pi_div_four_mul_I_mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Real.sqrt_div_self']
  ring

/-- The ray misses the integers, away from the origin. -/
theorem ofReal_mul_exp_neg_pi_div_four_mul_I_ne_intCast {ρ : ℝ} (hρ : 0 < ρ) (n : ℤ) :
    (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) ≠ (n : ℂ) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  intro h
  have him := im_ofReal_mul_exp_neg_pi_div_four_mul_I ρ
  rw [h, Complex.intCast_im] at him
  have : 0 < ρ / Real.sqrt 2 := div_pos hρ h2
  linarith

/-- The ray lies in the slit plane, away from the origin. -/
theorem ofReal_mul_exp_neg_pi_div_four_mul_I_mem_slitPlane {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by
    rw [re_ofReal_mul_exp_neg_pi_div_four_mul_I]
    exact div_pos hρ (Real.sqrt_pos.2 two_pos)))

/-- The ray integrand in polar form: the ray contributes the constant phase `e^{iπs/4}`. -/
theorem rayIntegrand_eq (f : ℂ → ℂ) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    rayIntegrand f s ρ
      = (ρ : ℂ) ^ (-s) * exp ((π / 4 : ℝ) * I * s) * f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) := by
  have hpi := Real.pi_pos
  have hcpow : ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s)
      = (ρ : ℂ) ^ (-s) * exp ((π / 4 : ℝ) * I * s) := by
    rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.ofReal_mul_exp_mul_I_cpow hρ (by linarith) (by linarith) (-s),
      show ((-(π / 4) : ℝ) : ℂ) * I * (-s) = ((π / 4 : ℝ) : ℂ) * I * s by push_cast; ring]
  rw [rayIntegrand, hcpow]

/-- The modulus of the ray integrand. -/
theorem norm_rayIntegrand (f : ℂ → ℂ) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖rayIntegrand f s ρ‖
      = ρ ^ (-s.re) * Real.exp (-(π / 4 * s.im)) *
          ‖f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))‖ := by
  rw [rayIntegrand_eq f s hρ, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ,
    Complex.norm_exp, Complex.neg_re,
    show (((π / 4 : ℝ) : ℂ) * I * s).re = -(π / 4 * s.im) by
      simp [Complex.mul_re, Complex.mul_im]]

/-- The ray integral depends only on the values on the ray. -/
theorem rayIntegral_congr {f g : ℂ → ℂ} {s : ℂ}
    (h : ∀ ρ : ℝ, 0 < ρ → f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))
      = g ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))) :
    rayIntegral f s = rayIntegral g s := by
  rw [rayIntegral, rayIntegral]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ by
    rw [rayIntegrand, rayIntegrand, h ρ hρ]

/-- The ray integral is additive, given absolute convergence of both summands. -/
theorem rayIntegral_add {f g : ℂ → ℂ} {s : ℂ} (hf : IntegrableOn (rayIntegrand f s) (Ioi 0))
    (hg : IntegrableOn (rayIntegrand g s) (Ioi 0)) :
    rayIntegral (fun u ↦ f u + g u) s = rayIntegral f s + rayIntegral g s := by
  rw [rayIntegral, rayIntegral, rayIntegral, ← mul_add, ← integral_add hf hg]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by
    rw [rayIntegrand, rayIntegrand, rayIntegrand, mul_add]

/-! ### The Mellin transform of an exponential -/

/-- The ray integrand of an exponential, with the rate `2π e^{iπ/4} z` split off. -/
private theorem rayIntegrand_exp_eq (s z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s ρ
      = exp ((π / 4 : ℝ) * I * s) *
          ((ρ : ℂ) ^ (-s) * exp (-(((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z) * ρ))) := by
  rw [rayIntegrand_eq _ s hρ,
    show -(2 * (π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) * z)
      = -(((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z) * ρ) by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination (-(2 * (π : ℂ) * (ρ : ℂ) * z)) *
        Complex.I_mul_exp_neg_pi_div_four_mul_I]
  ring

/-- The modulus of the ray integrand of an exponential. -/
private theorem norm_rayIntegrand_exp (s z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s ρ‖
      = Real.exp (-(π / 4 * s.im)) *
          (ρ ^ (-s.re) * Real.exp (-(2 * π * (exp ((π / 4 : ℝ) * I) * z).re * ρ))) := by
  rw [rayIntegrand_exp_eq s z hρ, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hρ, Complex.neg_re,
    show (((π / 4 : ℝ) : ℂ) * I * s).re = -(π / 4 * s.im) by
      simp [Complex.mul_re, Complex.mul_im],
    show (-(((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z) * (ρ : ℂ))).re
      = -(2 * π * (exp ((π / 4 : ℝ) * I) * z).re * ρ) by
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.re_ofReal_mul]]

/-- The rate attached to the exponential has positive real part. -/
private theorem re_ofReal_two_pi_mul_pos {z : ℂ} (hz : 0 < (exp ((π / 4 : ℝ) * I) * z).re) :
    0 < (((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z)).re := by
  rw [Complex.re_ofReal_mul]
  exact mul_pos (by positivity) hz

/-- Absolute convergence of the ray integral of an exponential. -/
theorem integrableOn_rayIntegrand_exp_neg_two_pi_mul_I_mul {s z : ℂ} (hs : s.re < 1)
    (hz : 0 < (exp ((π / 4 : ℝ) * I) * z).re) :
    IntegrableOn (rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s) (Ioi 0) := by
  have ha : 0 < (1 - s).re := by simpa using hs
  have hb := re_ofReal_two_pi_mul_pos hz
  refine IntegrableOn.congr_fun ((Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi ha hb).const_mul
    (exp ((π / 4 : ℝ) * I * s))) (fun ρ hρ ↦ ?_) measurableSet_Ioi
  rw [rayIntegrand_exp_eq s z hρ, show (1 : ℂ) - s - 1 = -s by ring]

/-- The Mellin transform of an exponential along the ray: the power on the right is taken in
the slanted branch `Zeta.RiemannSiegel.slantCpow`. -/
theorem rayIntegral_exp_neg_two_pi_mul_I_mul {s z : ℂ} (hs : s.re < 1)
    (hz : 0 < (exp ((π / 4 : ℝ) * I) * z).re) :
    rayIntegral (fun u ↦ exp (-(2 * π * I * u * z))) s
      = ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          slantCpow z (s - 1) := by
  have hz0 : exp ((π / 4 : ℝ) * I) * z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hb := re_ofReal_two_pi_mul_pos hz
  have hint : ∫ ρ in Ioi (0 : ℝ), rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s ρ
      = exp ((π / 4 : ℝ) * I * s) *
          (Gamma (1 - s) * (((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z)) ^ (s - 1)) := by
    rw [← Complex.integral_cpow_neg_mul_exp_neg_mul_Ioi hs hb, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ rayIntegrand_exp_eq s z hρ
  have hph : exp (-((π / 4 : ℝ) * I)) * exp ((π / 4 : ℝ) * I * s)
      = exp ((π / 2 : ℝ) * I * (s - 1)) * exp (-((π / 4 : ℝ) * I * (s - 1))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [rayIntegral, hint, Complex.ofReal_mul_cpow (by positivity) hz0, slantCpow]
  linear_combination (Gamma (1 - s) * ((2 * π : ℝ) : ℂ) ^ (s - 1) *
    (exp ((π / 4 : ℝ) * I) * z) ^ (s - 1)) * hph

/-! ### The geometric term -/

/-- The geometric factor factors through the kernel's denominator along the ray. -/
private theorem one_sub_exp_two_pi_mul_I_mul_eq (u : ℂ) :
    1 - exp (2 * π * I * u) = -(exp (π * I * u) * (2 * I * sin (π * u))) := by
  rw [show (2 : ℂ) * I * sin ((π : ℂ) * u) = exp ((π : ℂ) * u * I) - exp (-((π : ℂ) * u * I)) from
    (Complex.exp_mul_I_sub_exp_neg_mul_I _).symm, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (π : ℂ) * I * u + (π : ℂ) * u * I = 2 * π * I * u by ring,
    show (π : ℂ) * I * u + -((π : ℂ) * u * I) = 0 by ring, Complex.exp_zero]
  ring

/-- A lower bound for `1 - e^{2πiu}` along the ray. -/
private theorem le_norm_one_sub_exp_ray {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt 2 * π * ρ * Real.exp (π * ρ / Real.sqrt 2)
      ≤ ‖1 - exp (2 * π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))‖ := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hpi := Real.pi_pos
  set u : ℂ := (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) with hu
  have him : ((π : ℂ) * u).im = -(π * ρ / Real.sqrt 2) := by
    rw [show (π : ℂ) * u = ((π : ℝ) : ℂ) * u by norm_cast, Complex.im_ofReal_mul, hu,
      im_ofReal_mul_exp_neg_pi_div_four_mul_I]
    ring
  have hexp : ‖exp ((π : ℂ) * I * u)‖ = Real.exp (π * ρ / Real.sqrt 2) := by
    rw [Complex.norm_exp, show ((π : ℂ) * I * u).re = -((π : ℂ) * u).im by
      simp [Complex.mul_re, Complex.mul_im], him, neg_neg]
  have hsin : π * ρ / Real.sqrt 2 ≤ ‖sin ((π : ℂ) * u)‖ := by
    refine le_trans (Real.self_le_sinh_iff.2 (by positivity)) ?_
    have h := Complex.sinh_abs_im_le_norm_sin ((π : ℂ) * u)
    rwa [him, abs_neg, abs_of_nonneg (by positivity)] at h
  have hval : 2 * (π * ρ / Real.sqrt 2) = Real.sqrt 2 * π * ρ := by
    rw [show 2 * (π * ρ / Real.sqrt 2) = 2 / Real.sqrt 2 * (π * ρ) by ring, Real.div_sqrt]; ring
  rw [one_sub_exp_two_pi_mul_I_mul_eq, norm_neg, norm_mul, hexp,
    show ‖(2 : ℂ) * I * sin ((π : ℂ) * u)‖ = 2 * ‖sin ((π : ℂ) * u)‖ by simp, ← hval]
  have := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.exp_pos (π * ρ / Real.sqrt 2)]

/-- The ray integrand of the geometric factor is `O(ρ^{-Re s - 1} e^{-πρ/√2})`. -/
private theorem norm_rayIntegrand_inv_one_sub_exp_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s ρ‖
      ≤ Real.exp (-(π / 4 * s.im)) / (Real.sqrt 2 * π) *
          (ρ ^ (-s.re - 1) * Real.exp (-(π / Real.sqrt 2) * ρ)) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hpi := Real.pi_pos
  have hlb := le_norm_one_sub_exp_ray hρ
  rw [norm_rayIntegrand _ s hρ, norm_inv]
  calc ρ ^ (-s.re) * Real.exp (-(π / 4 * s.im)) *
        ‖1 - exp (2 * π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))‖⁻¹
      ≤ ρ ^ (-s.re) * Real.exp (-(π / 4 * s.im)) *
        (Real.sqrt 2 * π * ρ * Real.exp (π * ρ / Real.sqrt 2))⁻¹ := by gcongr
    _ = Real.exp (-(π / 4 * s.im)) / (Real.sqrt 2 * π) *
        (ρ ^ (-s.re - 1) * Real.exp (-(π / Real.sqrt 2) * ρ)) := by
        rw [Real.rpow_sub hρ, Real.rpow_one, mul_inv, mul_inv,
          show -(π / Real.sqrt 2) * ρ = -(π * ρ / Real.sqrt 2) by ring,
          Real.exp_neg (π * ρ / Real.sqrt 2), div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- Absolute convergence of the ray integral of the geometric factor, for `Re s < 0`. -/
theorem integrableOn_rayIntegrand_inv_one_sub_exp {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s) (Ioi 0) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hmaj : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-(π / 4 * s.im)) / (Real.sqrt 2 * π) *
      (ρ ^ (-s.re - 1) * Real.exp (-(π / Real.sqrt 2) * ρ))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)).const_mul _
  have hmeas : AEStronglyMeasurable
      (rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.cpow (by fun_prop) continuousOn_const fun ρ hρ ↦ ?_)
      (ContinuousOn.inv₀ (by fun_prop) fun ρ hρ ↦ ?_)
    · exact ofReal_mul_exp_neg_pi_div_four_mul_I_mem_slitPlane hρ
    · have hρ0 : (0 : ℝ) < ρ := hρ
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (le_norm_one_sub_exp_ray hρ0))
  refine Integrable.mono' hmaj hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using
    norm_rayIntegrand_inv_one_sub_exp_le s hρ

/-- The geometric expansion of the ray integrand. -/
private theorem tsum_rayIntegrand_exp (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑' n : ℕ, rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ
      = -rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s ρ := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  set x : ℂ := (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) with hxdef
  have hq : ‖exp (-(2 * (π : ℂ) * I * x))‖ < 1 := by
    rw [Complex.norm_exp,
      show (-(2 * (π : ℂ) * I * x)).re = 2 * π * x.im by simp [Complex.mul_re, Complex.mul_im],
      Real.exp_lt_one_iff, hxdef, im_ofReal_mul_exp_neg_pi_div_four_mul_I]
    nlinarith [Real.pi_pos, div_pos hρ h2]
  have hqne : exp (-(2 * (π : ℂ) * I * x)) ≠ 0 := Complex.exp_ne_zero _
  have hq0 : (1 : ℂ) - exp (-(2 * (π : ℂ) * I * x)) ≠ 0 :=
    sub_ne_zero_of_ne fun h ↦ by rw [← h] at hq; simp at hq
  have hterm : ∀ n : ℕ, rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ
      = x ^ (-s) * exp (-(2 * (π : ℂ) * I * x)) * exp (-(2 * (π : ℂ) * I * x)) ^ n := fun n ↦ by
    have h : exp (-(2 * (π : ℂ) * I * x)) * exp (-(2 * (π : ℂ) * I * x)) ^ n
        = exp (-(2 * (π : ℂ) * I * x * ((n : ℂ) + 1))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [rayIntegrand, ← hxdef, ← h, ← mul_assoc]
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq, rayIntegrand, ← hxdef,
    show exp (2 * (π : ℂ) * I * x) = (exp (-(2 * (π : ℂ) * I * x)))⁻¹ by
      rw [← Complex.exp_neg]; ring_nf,
    show (1 : ℂ) - (exp (-(2 * (π : ℂ) * I * x)))⁻¹
      = -((1 - exp (-(2 * (π : ℂ) * I * x))) * (exp (-(2 * (π : ℂ) * I * x)))⁻¹) by
      field_simp; ring, inv_neg, mul_inv, inv_inv]
  ring

/-- The geometric term (`riemann_siegel_zero.tex`, `lem:rsz_ray_zeta`): for `Re s < 0`,
`𝓡(u ↦ 1/(1 - e^{2πiu}))(s) = -(2π)^{s-1} e^{iπ(s-1)/2} Γ(1-s) ζ(1-s)`. -/
theorem rayIntegral_inv_one_sub_exp {s : ℂ} (hs : s.re < 0) :
    rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s
      = -(((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          riemannZeta (1 - s)) := by
  have hs1 : s.re < 1 := by linarith
  set C : ℂ := ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s)
    with hC
  -- the rotated rate at `z = n + 1` is positive
  have hzre : ∀ n : ℕ, 0 < (exp ((π / 4 : ℝ) * I) * ((n : ℂ) + 1)).re := fun n ↦ by
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      re_exp_pi_div_four_mul_I_mul_ofReal]
    positivity
  -- each term of the series is a Dirichlet term
  have hval : ∀ n : ℕ, rayIntegral (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s
      = C * (((n : ℂ) + 1) ^ (s - 1)) := fun n ↦ by
    rw [rayIntegral_exp_neg_two_pi_mul_I_mul hs1 (hzre n),
      show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      slantCpow_ofReal (by positivity), hC]
  -- the sum of the Dirichlet terms is `ζ(1-s)`
  have h1 : 1 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hfe : ∀ n : ℕ, ((n : ℂ) + 1) ^ (s - 1) = 1 / ((n : ℂ) + 1) ^ (1 - s) := fun n ↦ by
    rw [one_div, ← Complex.cpow_neg, neg_sub]
  have hzeta : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) ^ (s - 1)) (riemannZeta (1 - s)) := by
    have hsum : Summable fun n : ℕ ↦ ((n : ℂ) + 1) ^ (s - 1) :=
      ((summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h1)).congr fun n ↦ by
        rw [hfe]
        push_cast
        ring_nf
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, ← tsum_congr hfe]
    exact hsum.hasSum
  -- term-by-term integration
  have hInt : ∀ n : ℕ, IntegrableOn
      (rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s) (Ioi 0) :=
    fun n ↦ integrableOn_rayIntegrand_exp_neg_two_pi_mul_I_mul hs1 (hzre n)
  have hnorm : ∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
      ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ‖
        = Real.exp (-(π / 4 * s.im)) *
            (ρ ^ (-s.re) * Real.exp (-(Real.sqrt 2 * π * ((n : ℝ) + 1) * ρ))) := fun n ρ hρ ↦ by
    rw [norm_rayIntegrand_exp s _ hρ,
      show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      re_exp_pi_div_four_mul_I_mul_ofReal,
      show 2 * π * (((n : ℝ) + 1) / Real.sqrt 2) * ρ
        = 2 / Real.sqrt 2 * (π * ((n : ℝ) + 1) * ρ) by ring, Real.div_sqrt]
    ring_nf
  have hSum : Summable fun n : ℕ ↦
      ∫ ρ in Ioi (0 : ℝ), ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ‖ := by
    have hval2 : ∀ n : ℕ,
        (∫ ρ in Ioi (0 : ℝ),
          ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ‖)
          = Real.exp (-(π / 4 * s.im)) * (Real.Gamma (1 - s.re) *
              ((Real.sqrt 2 * π) ^ (s.re - 1) * ((n : ℝ) + 1) ^ (s.re - 1))) := fun n ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ ↦ hnorm n ρ hρ), integral_const_mul,
        Real.integral_rpow_neg_mul_exp_neg_mul_Ioi hs1 (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    refine Summable.congr ?_ fun n ↦ (hval2 n).symm
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (s.re - 1) :=
      Summable.congr ((summable_nat_add_iff 1).2
        (Real.summable_nat_rpow.mpr (by linarith : s.re - 1 < -1))) fun n ↦ by push_cast; ring
    exact ((hbase.mul_left _).mul_left _).mul_left _
  have hleft : (exp (-((π / 4 : ℝ) * I)) *
      ∫ ρ in Ioi (0 : ℝ), ∑' n : ℕ, rayIntegrand
        (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ)
      = -rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s := by
    rw [rayIntegral, ← mul_neg (exp (-((π / 4 : ℝ) * I))), ← integral_neg]
    exact congrArg _
      (setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ tsum_rayIntegrand_exp s hρ)
  have hHS : HasSum (fun n : ℕ ↦ rayIntegral
      (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s)
      (-rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s) := by
    have h := (hasSum_integral_of_summable_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ))) hInt hSum).mul_left (exp (-((π / 4 : ℝ) * I)))
    rwa [hleft] at h
  have hfin : HasSum (fun n : ℕ ↦ rayIntegral
      (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s) (C * riemannZeta (1 - s)) := by
    simpa only [hval] using hzeta.mul_left C
  linear_combination -(hHS.unique hfin)

/-! ### The Gaussian term -/

/-- The ray integrand of the Gaussian factor is a constant multiple of the mirror Hankel ray
integrand. -/
private theorem rayIntegrand_mirrorKernel_eq (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    rayIntegrand (fun u ↦ exp (-(π * I * u ^ 2)) / (exp (π * I * u) - exp (-(π * I * u)))) s ρ
      = exp ((π / 4 : ℝ) * I * s) / (2 * I) * mirrorHankelIntegrand s ρ := by
  have hgauss : exp (-((π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ 2))
      = exp (-((π : ℂ) * (ρ : ℂ) ^ 2)) := by
    congr 1
    linear_combination (-(π : ℂ) * I * (ρ : ℂ) ^ 2) * Complex.exp_neg_pi_div_four_mul_I_mul_self +
      ((π : ℂ) * (ρ : ℂ) ^ 2) * Complex.I_sq
  have hden : exp ((π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))
        - exp (-((π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))))
      = 2 * I * sin ((π : ℂ) * (ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) := by
    rw [show (π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))
        = (π : ℂ) * (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) * I by ring]
    exact Complex.exp_mul_I_sub_exp_neg_mul_I _
  rw [rayIntegrand_eq _ s hρ, hgauss, hden, mirrorHankelIntegrand]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Absolute convergence of the ray integral of the Gaussian factor, for `Re s < 0`. -/
theorem integrableOn_rayIntegrand_mirrorKernel {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (rayIntegrand
      (fun u ↦ exp (-(π * I * u ^ 2)) / (exp (π * I * u) - exp (-(π * I * u)))) s) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_mirrorHankelIntegrand hs).const_mul
    (exp ((π / 4 : ℝ) * I * s) / (2 * I)))
    (fun _ hρ ↦ (rayIntegrand_mirrorKernel_eq s hρ).symm) measurableSet_Ioi

/-- The Gaussian term (`riemann_siegel_zero.tex`, `lem:rsz_ray_hankel`):
`𝓡(u ↦ e^{-iπu²}/(e^{iπu} - e^{-iπu}))(s) = e^{iπ(s-1)/4} Φ̃(s) / (2i)`. -/
theorem rayIntegral_mirrorKernel (s : ℂ) :
    rayIntegral (fun u ↦ exp (-(π * I * u ^ 2)) / (exp (π * I * u) - exp (-(π * I * u)))) s
      = exp ((π / 4 : ℝ) * I * (s - 1)) / (2 * I) * mirrorHankelIntegral s := by
  have hph : exp ((π / 4 : ℝ) * I * (s - 1))
      = exp (-((π / 4 : ℝ) * I)) * exp ((π / 4 : ℝ) * I * s) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [rayIntegral, setIntegral_congr_fun measurableSet_Ioi
      (fun ρ hρ ↦ rayIntegrand_mirrorKernel_eq s hρ),
    -- off `Re s < 0` neither integral converges, and both sides are the junk value `0`
    integral_const_mul, ← mirrorHankelIntegral_eq_integral, hph]
  ring

/-! ### The contour term -/

/-- The double integrand of the contour term,
`(ρ, w) ↦ (ρω)^{-s} e^{-2πiρω L(½)(w)} G(L(½)(w))`. It is a `def` so that the Fubini hypothesis
`Integrable (Function.uncurry ·)` has a head symbol to unify against. -/
private noncomputable def contourRayIntegrand (s : ℂ) (ρ w : ℝ) : ℂ :=
  rayIntegrand (fun u ↦ exp (-(2 * π * I * u * line (1 / 2) w))) s ρ * kernel (line (1 / 2) w)

/-- The double integrand is dominated by a product of a function of `ρ` and one of `w`. -/
private theorem norm_contourRayIntegrand_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ) :
    ‖contourRayIntegrand s ρ w‖
      ≤ Real.exp (-(π / 4 * s.im)) * (ρ ^ (-s.re) * Real.exp (-(π / Real.sqrt 2) * ρ)) *
        (Real.exp (π / 4) * Real.sqrt 2 * Real.exp (-(π * w ^ 2))) := by
  have hconst : Real.exp (π / 4) / (Real.sqrt 2 * ((1 : ℝ) / 2))
      = Real.exp (π / 4) * Real.sqrt 2 := by
    rw [eq_comm, eq_div_iff (by positivity)]
    nlinarith [Real.exp_pos (π / 4), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk := norm_kernel_line_le (a := (1 : ℝ) / 2) (by norm_num) le_rfl w
  rw [show π * ((1 : ℝ) / 2) ^ 2 = π / 4 by ring, hconst] at hk
  rw [contourRayIntegrand, norm_mul, norm_rayIntegrand_exp s _ hρ,
    re_exp_pi_div_four_mul_I_mul_line,
    show -(2 * π * ((1 / 2 : ℝ) / Real.sqrt 2) * ρ) = -(π / Real.sqrt 2) * ρ by ring]
  exact mul_le_mul_of_nonneg_left hk
    (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.exp_pos _).le))

/-- The double integrand is continuous on the open half-plane `{ρ > 0} × ℝ`. -/
private theorem continuousOn_uncurry_contourRayIntegrand (s : ℂ) :
    ContinuousOn (Function.uncurry (contourRayIntegrand s))
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hlinew : Continuous (line (1 / 2)) := continuous_line (1 / 2)
  have hline : Continuous fun z : ℝ × ℝ ↦ line (1 / 2) z.2 := hlinew.comp continuous_snd
  have hpt : Continuous fun z : ℝ × ℝ ↦ ((z.1 : ℂ) * exp (-((π / 4 : ℝ) * I))) := by fun_prop
  have hker : Continuous fun w : ℝ ↦ kernel (line (1 / 2) w) := by
    simp only [kernel_eq_div_two_mul_I_mul_sin]
    exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by
      simpa [Complex.I_ne_zero] using
        sin_pi_mul_line_ne_zero (a := (1 : ℝ) / 2) (n := 0) (by norm_num) w
  change ContinuousOn (fun z : ℝ × ℝ ↦ (((z.1 : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s) *
      exp (-(2 * π * I * ((z.1 : ℂ) * exp (-((π / 4 : ℝ) * I))) * line (1 / 2) z.2)))
      * kernel (line (1 / 2) z.2)) _
  refine ContinuousOn.mul (ContinuousOn.mul
    (ContinuousOn.cpow hpt.continuousOn continuousOn_const fun z hz ↦ ?_)
    (Complex.continuous_exp.comp (((continuous_const.mul hpt).mul hline).neg)).continuousOn)
    (hker.comp continuous_snd).continuousOn
  exact ofReal_mul_exp_neg_pi_div_four_mul_I_mem_slitPlane hz.1

/-- The contour term (`riemann_siegel_zero.tex`, `lem:rsz_ray_contour`): for `Re s < 0`,
`𝓡(N)(s) = (2π)^{s-1} e^{iπ(s-1)/2} Γ(1-s) I(1-s, ½)`. -/
theorem rayIntegral_mordellIntegral {s : ℂ} (hs : s.re < 0) :
    rayIntegral (fun u ↦ mordellIntegral u (1 / 2)) s
      = ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          contourIntegral (1 - s) (1 / 2) := by
  have hpi := Real.pi_pos
  have hs1 : s.re < 1 := by linarith
  -- absolute convergence of the double integral
  have hfub : Integrable (Function.uncurry (contourRayIntegrand s))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hAint : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-(π / 4 * s.im)) *
        (ρ ^ (-s.re) * Real.exp (-(π / Real.sqrt 2) * ρ))) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)).const_mul _
    have hBint : Integrable fun w : ℝ ↦
        Real.exp (π / 4) * Real.sqrt 2 * Real.exp (-(π * w ^ 2)) := by
      simpa [neg_mul] using
        (integrable_exp_neg_mul_sq hpi).const_mul (Real.exp (π / 4) * Real.sqrt 2)
    refine Integrable.mono' (hAint.mul_prod hBint) ?_ ?_
    · rw [Measure.restrict_prod_eq_prod_univ]
      exact (continuousOn_uncurry_contourRayIntegrand s).aestronglyMeasurable
        (measurableSet_Ioi.prod MeasurableSet.univ)
    · rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with z hz
      exact norm_contourRayIntegrand_le s hz.1 z.2
  -- the row integral is the Mordell integral, the constant power pulled inside
  have hrow : ∀ ρ : ℝ, rayIntegrand (fun u ↦ mordellIntegral u (1 / 2)) s ρ
      = (1 + I) * ∫ w : ℝ, contourRayIntegrand s ρ w := fun ρ ↦ by
    have heq : ∀ w : ℝ, contourRayIntegrand s ρ w
        = ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s) *
            mordellIntegrand ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) (line (1 / 2) w) := fun w ↦ by
      rw [contourRayIntegrand, rayIntegrand, mordellIntegrand]
      ring
    rw [integral_congr_ae (.of_forall heq), integral_const_mul, rayIntegrand, mordellIntegral,
      slantIntegral]
    ring
  -- the column integral is the Riemann–Siegel integrand, by the workhorse
  have hcol : ∀ w : ℝ, exp (-((π / 4 : ℝ) * I)) * ∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w
      = ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          contourIntegrand (1 - s) (1 / 2) w := fun w ↦ by
    have hzre : 0 < (exp ((π / 4 : ℝ) * I) * line (1 / 2) w).re := by
      rw [re_exp_pi_div_four_mul_I_mul_line]
      positivity
    rw [show (∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w)
        = (∫ ρ in Ioi (0 : ℝ), rayIntegrand
            (fun u ↦ exp (-(2 * π * I * u * line (1 / 2) w))) s ρ) * kernel (line (1 / 2) w) from
      integral_mul_const _ _, ← mul_assoc, ← rayIntegral,
      rayIntegral_exp_neg_two_pi_mul_I_mul hs1 hzre, contourIntegrand, integrand,
      show -(1 - s) = s - 1 by ring]
    ring
  rw [rayIntegral, setIntegral_congr_fun measurableSet_Ioi (fun ρ _ ↦ hrow ρ),
    integral_const_mul, integral_integral_swap hfub,
    show exp (-((π / 4 : ℝ) * I)) *
        ((1 + I) * ∫ w : ℝ, ∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w)
      = (1 + I) * (exp (-((π / 4 : ℝ) * I)) *
          ∫ w : ℝ, ∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w) by ring,
    ← integral_const_mul, integral_congr_ae (.of_forall hcol), integral_const_mul,
    contourIntegral]
  ring

/-! ### The Mellin form of Siegel's identity -/

/-- The Mordell integral splits along the ray into a geometric part and a Gaussian part. -/
private theorem mordellIntegral_ray_eq {ρ : ℝ} (hρ : 0 < ρ) :
    mordellIntegral ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) (1 / 2)
      = (1 - exp (2 * π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))))⁻¹
        + exp (-(π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ 2)) /
            (exp (π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))
              - exp (-(π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))))  := by
  set u : ℂ := (ρ : ℂ) * exp (-((π / 4 : ℝ) * I))
  have hun : ∀ n : ℤ, u ≠ (n : ℂ) := ofReal_mul_exp_neg_pi_div_four_mul_I_ne_intCast hρ
  have hE : exp ((π : ℂ) * I * u) ≠ 0 := Complex.exp_ne_zero _
  have hsin : exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)) = 2 * I * sin ((π : ℂ) * u) := by
    rw [show (π : ℂ) * I * u = (π : ℂ) * u * I by ring]
    exact Complex.exp_mul_I_sub_exp_neg_mul_I _
  have hD : exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)) ≠ 0 := by
    rw [hsin]
    simpa [Complex.I_ne_zero] using Complex.sin_pi_mul_ne_zero hun
  have hone : (1 : ℂ) - exp (2 * (π : ℂ) * I * u)
      = -(exp ((π : ℂ) * I * u) * (exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)))) := by
    rw [hsin, one_sub_exp_two_pi_mul_I_mul_eq]
  have hinv : exp ((π : ℂ) * I * u) * exp (-((π : ℂ) * I * u)) = 1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * u + -((π : ℂ) * I * u) = 0 by ring, Complex.exp_zero]
  rw [mordellIntegral_eq hun, hone]
  field_simp
  linear_combination -hinv

/-- The Mellin form of Siegel's identity (`riemann_siegel_zero.tex`, `thm:rsz_mellin`): for
`Re s > 1`, `ζ(s) + I(s, ½) = (2π)^s e^{-iπ(2-s)/4} Φ̃(1-s) / (2 Γ(s))`. -/
theorem riemannZeta_add_contourIntegral_half_eq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s + contourIntegral s (1 / 2)
      = ((2 * π : ℝ) : ℂ) ^ s * exp (-((π / 4 : ℝ) * I * (2 - s))) / (2 * Gamma s) *
          mirrorHankelIntegral (1 - s) := by
  have ht : (1 - s).re < 0 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m h ↦ by
    rw [h] at hs
    simp only [Complex.neg_re, Complex.natCast_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hPQ : ((2 * π : ℝ) : ℂ) ^ ((1 - s) - 1) * ((2 * π : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ h2π, show (1 - s) - 1 + s = 0 by ring, Complex.cpow_zero]
  -- the raw identity at `1 - s`
  have hsplit : rayIntegral (fun u ↦ mordellIntegral u (1 / 2)) (1 - s)
      = rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) (1 - s)
        + rayIntegral (fun u ↦ exp (-(π * I * u ^ 2)) /
            (exp (π * I * u) - exp (-(π * I * u)))) (1 - s) := by
    rw [← rayIntegral_add (integrableOn_rayIntegrand_inv_one_sub_exp ht)
      (integrableOn_rayIntegrand_mirrorKernel ht)]
    exact rayIntegral_congr fun ρ hρ ↦ mordellIntegral_ray_eq hρ
  rw [rayIntegral_mordellIntegral ht, rayIntegral_inv_one_sub_exp ht,
    rayIntegral_mirrorKernel (1 - s), show (1 : ℂ) - (1 - s) = s by ring] at hsplit
  -- the phase bookkeeping
  have hph : I * exp ((π / 2 : ℝ) * I * ((1 - s) - 1)) * exp (-((π / 4 : ℝ) * I * (2 - s)))
      = exp ((π / 4 : ℝ) * I * ((1 - s) - 1)) := by
    rw [mul_assoc, ← Complex.exp_add,
      show ((π / 2 : ℝ) : ℂ) * I * ((1 - s) - 1) + -(((π / 4 : ℝ) : ℂ) * I * (2 - s))
        = -((π : ℂ) / 2 * I) + ((π / 4 : ℝ) : ℂ) * I * ((1 - s) - 1) by push_cast; ring,
      Complex.exp_add, ← mul_assoc, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  have hfrac : exp ((π / 4 : ℝ) * I * ((1 - s) - 1)) / (2 * I)
      = exp ((π / 2 : ℝ) * I * ((1 - s) - 1)) * exp (-((π / 4 : ℝ) * I * (2 - s))) / 2 := by
    rw [← hph]
    field_simp
  have hPne : ((2 * π : ℝ) : ℂ) ^ ((1 - s) - 1) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]
  -- name the four transcendental factors, so that `field_simp` cannot reassociate inside them
  set P : ℂ := ((2 * π : ℝ) : ℂ) ^ ((1 - s) - 1)
  set Q : ℂ := ((2 * π : ℝ) : ℂ) ^ s
  set E : ℂ := exp ((π / 2 : ℝ) * I * ((1 - s) - 1))
  set F : ℂ := exp (-((π / 4 : ℝ) * I * (2 - s)))
  -- divide by the nonvanishing prefactor `P E Γ(s)`
  refine mul_left_cancel₀ (a := P * E * Gamma s)
    (mul_ne_zero (mul_ne_zero hPne (Complex.exp_ne_zero _)) hΓ) ?_
  rw [mul_add, hsplit, hfrac]
  field_simp
  linear_combination (-(E * F * mirrorHankelIntegral (1 - s))) * hPQ

end Zeta.RiemannSiegel

end MercuriSource55

/- Source module Zeta.RiemannSiegel.Siegel. -/
section MercuriSource56

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# Siegel's identity

`riemann_siegel_zero.tex`, `sec:rsz_siegel`. Siegel's identity
`ζ(s) = -I(s,½) - e^{-2iθ(t)} conj (I(s,½))` on the critical line is the one input of the
Riemann–Siegel formula outside the contour apparatus of `Zeta/RiemannSiegel/Shift.lean` and
`Zeta/RiemannSiegel/Deform.lean`. This file proves it, in
three steps.

On `Re s > 1` the Mellin form of `Zeta/RiemannSiegel/Ray.lean` expresses `ζ(s) + I(s,½)` through
the mirror Hankel integral `Φ̃(1-s)`, and `Zeta/RiemannSiegel/Mirror.lean` expresses the mirror
contour integral `Ĩ(1-s,½)` through the same `Φ̃(1-s)`; the two are matched by the single
`Γ`-identity `χ(s) cos(πs/2) = (2π)^s/(2Γ(s))`. That is `prop:rsz_general_half`. Both contour
integrals being entire (`Zeta/RiemannSiegel/Entire.lean`) and `χ` being holomorphic off
`{1, 3, 5, …}`, the identity theorem carries the identity to all of `ℂ ∖ {1, 3, 5, …}`. On the
critical line `1-s = s̄`, so the mirror integral is the conjugate of `I(s,½)` and `χ` is the unit
`e^{-2iθ(t)}`.

## Main results

* `Zeta.RiemannSiegel.tendsto_contourIntegral_atTop_nhds_riemannZeta_add_contourIntegral_half`
  (`lem:rsz_limit`);
* `Zeta.RiemannSiegel.riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero_of_one_lt`
  (`prop:rsz_general_half`);
* `Zeta.RiemannSiegel.riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero`
  (`thm:rsz_general`);
* `Zeta.RiemannSiegel.riemannZeta_eq_neg_contourIntegral_sub` (`thm:rsz_siegel`).
-/

open Complex Filter

open scoped Real Topology

namespace Zeta.RiemannSiegel

/-- The far-contour limit `K(s) = lim_ν I(s, ν+½) = ζ(s) + I(s,½)`, for `Re s > 1`. -/
theorem tendsto_contourIntegral_atTop_nhds_riemannZeta_add_contourIntegral_half {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto (fun ν : ℕ ↦ contourIntegral s ((ν : ℝ) + 1 / 2)) atTop
      (𝓝 (riemannZeta s + contourIntegral s (1 / 2))) := by
  have hsum : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum
  -- the `n = 0` term of the Dirichlet series vanishes, so `range (ν+1)` and `Icc 1 ν` agree
  have hcast : ∀ ν : ℕ, ∑ n ∈ Finset.range (ν + 1), 1 / (n : ℂ) ^ s
      = ∑ i ∈ Finset.Icc 1 ν, (i : ℂ) ^ (-s) := fun ν ↦ by
    rw [show Finset.range (ν + 1) = insert 0 (Finset.Icc 1 ν) from by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia,
      Finset.sum_insert (by simp)]
    simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs), Complex.cpow_neg]
  refine ((hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add_const
    (contourIntegral s (1 / 2))).congr fun ν ↦ ?_
  rw [Function.comp_apply, hcast ν, sum_cpow_neg_eq_contourIntegral_sub_contourIntegral s ν]
  ring

/-- The mirror contour integral is entire (`riemann_siegel_zero.tex`, `lem:rsz_entire`). -/
theorem differentiable_mirrorContourIntegral_one_sub {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Differentiable ℂ fun s ↦ mirrorContourIntegral (1 - s) a := fun s ↦ by
  rw [show (fun s : ℂ ↦ mirrorContourIntegral (1 - s) a)
      = starRingEnd ℂ ∘ (fun u : ℂ ↦ contourIntegral (1 - u) a) ∘ starRingEnd ℂ from
    funext fun u ↦ by simp [mirrorContourIntegral]]
  exact differentiableAt_conj_conj_iff.2
    ((differentiable_contourIntegral_of_le_half ha0 ha _).fun_comp' _
      ((differentiableAt_const 1).sub differentiableAt_fun_id))

/-- Siegel's identity on `Re s > 1` (`riemann_siegel_zero.tex`, `prop:rsz_general_half`):
`ζ(s) + I(s,½) + χ(s) Ĩ(1-s,½) = 0`. -/
theorem riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero_of_one_lt {s : ℂ}
    (hs : 1 < s.re) (hodd : ∀ n : ℕ, s ≠ 2 * n + 1) :
    riemannZeta s + contourIntegral s (1 / 2)
      + Complex.chi s * mirrorContourIntegral (1 - s) (1 / 2) = 0 := by
  rw [riemannZeta_add_contourIntegral_half_eq hs, mirrorContourIntegral_one_sub_eq hs,
    show ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) by push_cast; ring]
  linear_combination (-(exp (-((π / 4 : ℝ) * I * (2 - s))) * mirrorHankelIntegral (1 - s))) *
    Complex.chi_mul_cos hodd

private theorem isClosed_range_two_mul_natCast_add_one :
    IsClosed (Set.range fun n : ℕ ↦ 2 * (n : ℂ) + 1) := by
  simpa [Set.range_comp, Function.comp_def] using
    (((Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).trans (Homeomorph.addRight 1)).isClosedMap.comp
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap.comp
        Nat.isClosedEmbedding_coe_real.isClosedMap)).isClosed_range

/-- Siegel's identity (`riemann_siegel_zero.tex`, `thm:rsz_general`):
`ζ(s) + I(s,½) + χ(s) Ĩ(1-s,½) = 0` for every `s ∉ {1, 3, 5, …}`. -/
theorem riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero {s : ℂ}
    (hodd : ∀ n : ℕ, s ≠ 2 * n + 1) :
    riemannZeta s + contourIntegral s (1 / 2)
      + Complex.chi s * mirrorContourIntegral (1 - s) (1 / 2) = 0 := by
  set S : Set ℂ := Set.range fun n : ℕ ↦ 2 * (n : ℂ) + 1 with hS
  have hmem : ∀ z : ℂ, z ∈ Sᶜ ↔ ∀ n : ℕ, z ≠ 2 * n + 1 := fun z ↦ by simp [hS, eq_comm]
  set F : ℂ → ℂ := fun z ↦ riemannZeta z + contourIntegral z (1 / 2)
    + Complex.chi z * mirrorContourIntegral (1 - z) (1 / 2)
  -- `F` is holomorphic off the odd integers
  have hdiff : DifferentiableOn ℂ F Sᶜ := fun z hz ↦ by
    have hz' := (hmem z).1 hz
    exact (((differentiableAt_riemannZeta fun h ↦ hz' 0 (by rw [h]; norm_num)).add
      (differentiable_contourIntegral_of_le_half (by norm_num) le_rfl z)).add
      ((Complex.differentiableAt_chi hz').mul
        (differentiable_mirrorContourIntegral_one_sub (by norm_num) le_rfl z)))
      |>.differentiableWithinAt
  -- the complement of a countable set in `ℂ` is connected
  have hconn : IsPreconnected (Sᶜ : Set ℂ) :=
    ((Set.countable_range _).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hz₀ : (2 + I : ℂ) ∈ (Sᶜ : Set ℂ) :=
    (hmem _).2 fun n h ↦ by simpa using congrArg Complex.im h
  -- `F` vanishes on the open set `{Re z > 1, Im z ≠ 0}`, a neighbourhood of `2 + I`
  have hev : F =ᶠ[𝓝 (2 + I : ℂ)] 0 := by
    have hU : IsOpen {z : ℂ | 1 < z.re ∧ z.im ≠ 0} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_ne.preimage continuous_im)
    filter_upwards [hU.mem_nhds (show 1 < (2 + I : ℂ).re ∧ (2 + I : ℂ).im ≠ 0 by norm_num)]
      with z hz
    exact riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero_of_one_lt hz.1
      fun n h ↦ hz.2 (by simpa using congrArg Complex.im h)
  exact (hdiff.analyticOnNhd isClosed_range_two_mul_natCast_add_one.isOpen_compl)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀ hev ((hmem s).2 hodd)

/-- Siegel's identity on the critical line (`riemann_siegel_zero.tex`, `thm:rsz_siegel`):
for `t > 0` and `s = ½+it`, `ζ(s) = -I(s,½) - e^{-2iθ(t)} conj (I(s,½))`. -/
theorem riemannZeta_eq_neg_contourIntegral_sub {t : ℝ} (ht : 0 < t) :
    riemannZeta (1 / 2 + t * I)
      = -contourIntegral (1 / 2 + t * I) (1 / 2)
        - exp (-(2 * (riemannSiegelTheta t : ℂ)) * I) *
          (starRingEnd ℂ) (contourIntegral (1 / 2 + t * I) (1 / 2)) := by
  have hodd : ∀ n : ℕ, (1 / 2 + (t : ℂ) * I) ≠ 2 * n + 1 := fun n h ↦
    ht.ne' (by simpa using congrArg Complex.im h)
  have hmirror : mirrorContourIntegral (1 - (1 / 2 + (t : ℂ) * I)) (1 / 2)
      = starRingEnd ℂ (contourIntegral (1 / 2 + (t : ℂ) * I) (1 / 2)) := by
    rw [mirrorContourIntegral, show (1 : ℂ) - (1 / 2 + (t : ℂ) * I)
      = starRingEnd ℂ (1 / 2 + (t : ℂ) * I) by norm_num [Complex.ext_iff], Complex.conj_conj]
  have hchi : Complex.chi (1 / 2 + (t : ℂ) * I) = exp (-(2 * (riemannSiegelTheta t : ℂ)) * I) := by
    rw [mul_comm (t : ℂ) I]; exact Complex.chi_half_add_mul_I ht.le
  have h := riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero hodd
  rw [hmirror, hchi] at h
  linear_combination h

end Zeta.RiemannSiegel

end MercuriSource56

/- Source module Zeta.RiemannSiegel.ZeroOrder. -/
section MercuriSource57

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The order-zero Riemann–Siegel formula

Hardy's `Z(t)` is evaluated to within `O(T^{-1/4})` by the main sum
`S(t, ν) = 2 ∑_{n ≤ ν} n^{-1/2} cos (θ(t) − t log n)` of `⌊√T⌋` terms, `T = t/2π`
(`riemann_siegel_zero.tex`, `cha:rs_zero`). This is the asymptotic gain over the `Θ(t)` terms per
point of the Euler–Maclaurin evaluation of `Zeta/Zeros/HardyZ.lean`.

The passage from the contour integral `I(s, a)` of `Zeta/RiemannSiegel/Integral.lean` to the main
sum is exact and unconditional: it is the contour-shift identity
`Zeta.RiemannSiegel.sum_cpow_neg_eq_contourIntegral_sub_contourIntegral` read through the phase
`e^{iθ(t)}`, and it is `mainSum_eq_two_re_exp_mul_contourIntegral_sub` below.

Identifying the remaining `ν`-independent term `2 Re (e^{iθ(t)} I(s, ½))` as `−Z(t)` is Siegel's
identity (`riemann_siegel_zero.tex`, `thm:rsz_siegel`), proved in
`Zeta/RiemannSiegel/Siegel.lean`. The whole chain is therefore unconditional.

## Main definitions

* `Zeta.RiemannSiegel.mainSum`: the main sum `S(t, ν)`;
* `Zeta.RiemannSiegel.mainSumOfPhase`: the same sum with the phase `θ` a parameter, which is what
  an implementation evaluates, at a Stirling approximant of `riemannSiegelTheta`.

## Main results

* `Zeta.RiemannSiegel.mainSum_eq_two_re_exp_mul_contourIntegral_sub`: the exact reduction
  `S(t, ν) = 2 Re (e^{iθ(t)} I(s, ν+½)) − 2 Re (e^{iθ(t)} I(s, ½))`;
* `Zeta.RiemannSiegel.hardyZ_eq_mainSum_sub`: the order-zero formula
  `Z(t) = S(t, ν) − 2 Re (e^{iθ(t)} I(s, ν+½))`;
* `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSum_le_two_mul_norm`: the error is at most
  `2 ‖I(s, ν+½)‖`;
* `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSum_le_hundredNinety`,
  `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSum_le_threeHundredTwo`: the resulting bounds
  `|Z(t) − S(t, ⌊√T⌋)| ≤ 190 T^{-1/4} ≤ 302 t^{-1/4}` for `t ≥ 32π`;
* `Zeta.RiemannSiegel.abs_mainSumOfPhase_sub_mainSumOfPhase_le`: the main sum is `4√ν`-Lipschitz
  in its phase, so a phase error is amplified by at most `4√ν`.
-/

open Complex

open scoped Real

namespace Zeta.RiemannSiegel

/-- The Riemann–Siegel main sum
`S(t, ν) = 2 ∑_{n = 1}^{ν} n^{-1/2} cos (θ(t) − t log n)`. -/
noncomputable def mainSum (t : ℝ) (ν : ℕ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 ν, Real.cos (riemannSiegelTheta t - t * Real.log n) / Real.sqrt n

/-- The exact reduction of the main sum to the contour integral. -/
theorem mainSum_eq_two_re_exp_mul_contourIntegral_sub (t : ℝ) (ν : ℕ) :
    mainSum t ν
      = 2 * (exp (I * riemannSiegelTheta t) *
          contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)).re
        - 2 * (exp (I * riemannSiegelTheta t) * contourIntegral (1 / 2 + t * I) (1 / 2)).re := by
  have hsum : (exp (I * (riemannSiegelTheta t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ν, (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))).re
      = ∑ n ∈ Finset.Icc 1 ν, Real.cos (riemannSiegelTheta t - t * Real.log n) / Real.sqrt n := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    rw [← Complex.ofReal_natCast n]
    exact Complex.re_exp_mul_I_mul_cpow_neg hn0 t (riemannSiegelTheta t)
  rw [mainSum, ← hsum, sum_cpow_neg_eq_contourIntegral_sub_contourIntegral, mul_sub,
    Complex.sub_re]
  ring

/-- The order-zero Riemann–Siegel formula (`riemann_siegel_zero.tex`, `thm:rsz_formula`). -/
theorem hardyZ_eq_mainSum_sub {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    Zeta.hardyZ t = mainSum t ν
      - 2 * (exp (I * riemannSiegelTheta t) *
          contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)).re := by
  set θ : ℝ := riemannSiegelTheta t with hθ
  set J : ℂ := contourIntegral (1 / 2 + t * I) (1 / 2)
  have hphase : exp (I * (θ : ℂ)) * (exp (-(2 * (θ : ℂ)) * I) * (starRingEnd ℂ) J)
      = (starRingEnd ℂ) (exp (I * (θ : ℂ)) * J) := by
    rw [map_mul, ← Complex.exp_conj, ← mul_assoc, ← exp_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, show I * (θ : ℂ) + -(2 * (θ : ℂ)) * I = -I * (θ : ℂ) by ring]
  have hkey : Zeta.hardyZ t = -(2 * (exp (I * (θ : ℂ)) * J).re) := by
    rw [Zeta.hardyZ, ← hθ, show (1 / 2 + I * (t : ℂ)) = 1 / 2 + (t : ℂ) * I by ring,
      riemannZeta_eq_neg_contourIntegral_sub ht, mul_sub, mul_neg, hphase,
      show -(exp (I * (θ : ℂ)) * J) - (starRingEnd ℂ) (exp (I * (θ : ℂ)) * J)
        = -(exp (I * (θ : ℂ)) * J + (starRingEnd ℂ) (exp (I * (θ : ℂ)) * J)) by ring,
      Complex.add_conj]
    simp
  rw [mainSum_eq_two_re_exp_mul_contourIntegral_sub, hkey]
  ring

/-- The order-zero error is at most twice the modulus of the shifted contour integral. -/
theorem abs_hardyZ_sub_mainSum_le_two_mul_norm {t : ℝ} (ht : 0 < t) (ν : ℕ) :
    |Zeta.hardyZ t - mainSum t ν| ≤ 2 * ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)‖ := by
  rw [hardyZ_eq_mainSum_sub ht ν, sub_sub_cancel_left, abs_neg, abs_mul, abs_two]
  gcongr
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, mul_comm I ((riemannSiegelTheta t : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The order-zero bound (`riemann_siegel_zero.tex`, `cor:rsz_bound`), in terms of
`T = t/2π`. -/
theorem abs_hardyZ_sub_mainSum_le_hundredNinety {t : ℝ} (ht : 32 * π ≤ t) :
    |Zeta.hardyZ t - mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊|
      ≤ 190 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set ν : ℕ := ⌊Real.sqrt (t / (2 * π))⌋₊
  have hbound : ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)‖
      ≤ 95 * (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
    refine norm_contourIntegral_le_ninetyFive ht (n := (ν : ℤ)) (by push_cast; ring) ?_ ?_
    · exact_mod_cast Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))
    · exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (t / (2 * π)))
  linarith [abs_hardyZ_sub_mainSum_le_two_mul_norm ht0 ν]

/-- The order-zero bound in terms of `t`. -/
theorem abs_hardyZ_sub_mainSum_le_threeHundredTwo {t : ℝ} (ht : 32 * π ≤ t) :
    |Zeta.hardyZ t - mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊| ≤ 302 * t ^ (-(1 / 4) : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set ν : ℕ := ⌊Real.sqrt (t / (2 * π))⌋₊
  have hbound : ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)‖
      ≤ 151 * t ^ (-(1 / 4) : ℝ) := by
    refine norm_contourIntegral_le_hundredFiftyOne ht (n := (ν : ℤ)) (by push_cast; ring) ?_ ?_
    · exact_mod_cast Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))
    · exact_mod_cast Nat.lt_floor_add_one (Real.sqrt (t / (2 * π)))
  linarith [abs_hardyZ_sub_mainSum_le_two_mul_norm ht0 ν]

/-! ### The main sum at an approximate phase

`mainSum` carries the exact `riemannSiegelTheta`, which no implementation evaluates exactly. The
phase is therefore made a parameter, and the resulting sum is Lipschitz in it.
-/

/-- `mainSum` is `mainSumOfPhase` at the exact phase. -/
theorem mainSum_eq_mainSumOfPhase (t : ℝ) (ν : ℕ) :
    mainSum t ν = mainSumOfPhase (riemannSiegelTheta t) t ν := rfl

/-- The main sum is `4√ν`-Lipschitz in its phase. -/
theorem abs_mainSumOfPhase_sub_mainSumOfPhase_le (θ₁ θ₂ t : ℝ) (ν : ℕ) :
    |mainSumOfPhase θ₁ t ν - mainSumOfPhase θ₂ t ν| ≤ 4 * Real.sqrt ν * |θ₁ - θ₂| := by
  have hterm : ∀ n ∈ Finset.Icc 1 ν,
      |Real.cos (θ₁ - t * Real.log n) / Real.sqrt n
        - Real.cos (θ₂ - t * Real.log n) / Real.sqrt n| ≤ |θ₁ - θ₂| * (1 / Real.sqrt n) := by
    intro n hn
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (Finset.mem_Icc.1 hn).1)
    rw [div_sub_div_same, abs_div, abs_of_pos hs, mul_one_div]
    gcongr ?_ / _
    simpa using Real.abs_cos_sub_cos_le (θ₁ - t * Real.log n) (θ₂ - t * Real.log n)
  calc |mainSumOfPhase θ₁ t ν - mainSumOfPhase θ₂ t ν|
      = 2 * |∑ n ∈ Finset.Icc 1 ν, (Real.cos (θ₁ - t * Real.log n) / Real.sqrt n
              - Real.cos (θ₂ - t * Real.log n) / Real.sqrt n)| := by
        rw [mainSumOfPhase, mainSumOfPhase, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_two]
    _ ≤ 2 * ∑ n ∈ Finset.Icc 1 ν, |θ₁ - θ₂| * (1 / Real.sqrt n) := by
        gcongr; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 2 * (|θ₁ - θ₂| * ∑ n ∈ Finset.Icc 1 ν, 1 / Real.sqrt n) := by rw [← Finset.mul_sum]
    _ ≤ 2 * (|θ₁ - θ₂| * (2 * Real.sqrt ν)) := by gcongr; exact Real.sum_one_div_sqrt_le ν
    _ = 4 * Real.sqrt ν * |θ₁ - θ₂| := by ring

end Zeta.RiemannSiegel

end MercuriSource57

/- Source module Zeta.RiemannSiegel.FirstOrder. -/
section MercuriSource58

/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/

/-!
# The first-order Riemann–Siegel formula

The main theorems of `riemann_siegel_first.tex`, `cha:rs_first`.

`sec:rsf_saddle`: the Riemann–Siegel contour integral `I(½ + it, ν + ½)` agrees, to within
`22 T^{-3/4}` with `T = t/2π`, with the saddle factor `(-1)^ν T^{-1/4} e^{-i(ϑ(t) + π/8)}` times
the model integral `M(p)` at the fractional part `p = √T - ν`. The inner and outer estimates it
combines are in `Zeta/RiemannSiegel/Inner.lean` and `Zeta/RiemannSiegel/Outer.lean`; the
arbitrary-order chapter `cha:rs_general` rests on that crude estimate and on both of them.

`sec:rsf_sharp` sharpens the saddle estimate to `(61/20) T^{-5/4}` (a gain of `≍ 7 T^{1/2}`)
and lowers its threshold from `T ≥ 10⁶` to `T ≥ 16`, at the cost of retaining the first-order
coefficient `-M'''(p)T^{-1/2}/(96π²)`. Feeding it into the order-zero
formula of `Zeta/RiemannSiegel/ZeroOrder.lean` adds the explicit closed-form terms
`(-1)^{ν-1} T^{-1/4} (Ψ(p) + C₁(p)/√T)` to the main sum and improves the error from
`190 T^{-1/4}` to `(25/4) T^{-5/4}`, which at `T = 10⁶` takes the error from `6.0` to
`2.0·10^{-7}` and is what makes certification of individual zeros feasible. Two errors are
incurred: the saddle-point error itself, and the swap of the true phase `θ` for the Stirling
phase `ϑ` carried by the saddle factor, bounded in `Zeta/RiemannSiegel/Theta.lean`.

Siegel's identity (`thm:rsz_siegel`), which the order-zero formula rests on, is proved in
`Zeta/RiemannSiegel/Siegel.lean`, so the formula is unconditional.

## Main results

* `Zeta.RiemannSiegel.norm_contourIntegral_sub_modelIntegral_le`
  (`riemann_siegel_first.tex`, `thm:rsf_saddle`);
* `Zeta.RiemannSiegel.norm_contourIntegral_sub_modelIntegral_sub_moment_le`
  (`riemann_siegel_first.tex`, `thm:rsf_saddle_sharp`);
* `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le`
  (`riemann_siegel_first.tex`, `cor:rsf_formula_sharp`): the first-order formula retaining
  `C₁(p)`, with error `(25/4) T^{-5/4}` for every `t ≥ 32π`;
* `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSum_sub_correction_le`
  (`riemann_siegel_first.tex`, `cor:rsf_formula_drop`): the same with `C₁(p)` dropped;
* `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le`: the
  sharp formula in the form an implementation uses it: main sum at an approximate phase, cutoff
  `ν = ⌊√T⌋`, and the phase error `ε` carried explicitly as a further `4√ν ε`;
* `Zeta.RiemannSiegel.abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le'`: the
  same at the order-`2` Stirling phase, where `ε` is discharged and the whole error is the closed
  form `25/4 T^{-5/4} + T^{-15/4}/32`.

Retaining `C₁` is what makes the phase swap affordable at `t ≥ 32π`: the swap multiplies the
*complex* modulus `‖M - M'''ζ/(96π²)‖`, which is why `Zeta/RiemannSiegel/Linear.lean` bounds `M`
and `M'''` as well as `Ψ` and `C₁`. The `+` sign on `C₁` comes from `C₁ = -Ψ'''/(96π²)`.
-/

open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

/-- The `T`-exponent arithmetic behind the `T^{-3/4}` normalisation. -/
private theorem rpow_neg_quarter_div_sqrt {T : ℝ} (hT : 0 < T) :
    T ^ (-(1 / 4) : ℝ) / Real.sqrt T = T ^ (-(3 / 4) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT]
  norm_num

/-- The `T`-exponent arithmetic behind the `T^{-5/4}` normalisation. -/
private theorem rpow_neg_quarter_div_self {T : ℝ} (hT : 0 < T) :
    T ^ (-(1 / 4) : ℝ) / T = T ^ (-(5 / 4) : ℝ) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one T, ← Real.rpow_add hT]
  norm_num

/-- First-order evaluation of the shifted Riemann–Siegel integral
(`riemann_siegel_first.tex`, `thm:rsf_saddle`). -/
theorem norm_contourIntegral_sub_modelIntegral_le {t : ℝ} (ht : 10 ^ 6 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * modelIntegral ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2)‖
      ≤ 22 * (t / (2 * π)) ^ (-(3 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  -- split at the splitting radius `W = T^{1/12}`; the constants `21` and `1` of the inner and
  -- outer estimates make up the `22`
  have hbound : ‖(1 + I) * ∫ w : ℝ, modelIntegrand ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)‖
      ≤ 22 / Real.sqrt (t / (2 * π)) := by
    rw [← integral_add_compl (s := Set.Icc (-splitRadius t) (splitRadius t)) measurableSet_Icc
      (integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν), mul_add]
    exact (norm_add_le _ _).trans ((add_le_add (norm_integral_inner_le ht hν hν')
      (norm_integral_outer_le ht hν hν')).trans_eq (by ring))
  rw [contourIntegral_sub_mul_modelIntegral ht0 ν, norm_mul, norm_saddleFactor ht0 ν]
  refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le _)).trans_eq ?_
  rw [← rpow_neg_quarter_div_sqrt hT0]
  ring

/-! ### The error splitting -/

/-- The exact splitting of the first-order error into the phase-swap term and the saddle-point
term, for an arbitrary model term `Y`. It is instantiated at
`Y = M(p) - M'''(p)T^{-1/2}/(96π²)` for `cor:rsf_formula_sharp`; only the two estimates fed into
it depend on the model term. -/
private theorem hardyZ_sub_mainSum_add_two_mul_re_eq {t : ℝ} (ht : 0 < t) (ν : ℕ) (Y : ℂ) :
    Zeta.hardyZ t - mainSum t ν
        + 2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I)) * Y)).re
      = -2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * ((exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1)
              * (exp (-((π / 8 : ℝ) * I)) * Y))).re
        - 2 * (exp (I * (riemannSiegelTheta t : ℂ))
            * (contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) - saddleFactor t ν * Y)).re := by
  -- the phase `e^{iθ}` meets `e^{-i(ϑ+π/8)}` in the saddle factor and leaves `e^{i(θ-ϑ)}e^{-iπ/8}`
  have hexp : exp (I * (riemannSiegelTheta t : ℂ)) * exp (-(I * ((leadingTheta t : ℂ) + π / 8)))
      = exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) * exp (-((π / 8 : ℝ) * I)) := by
    rw [← exp_add, ← exp_add]
    exact congrArg _ (by push_cast; ring)
  have hkey : exp (I * (riemannSiegelTheta t : ℂ)) * (saddleFactor t ν * Y)
      = ((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I)) * Y)
        + ((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * ((exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1)
              * (exp (-((π / 8 : ℝ) * I)) * Y)) := by
    rw [saddleFactor, show ((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
      = (-1 : ℂ) ^ ν * (((t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) from by push_cast; ring]
    linear_combination ((-1 : ℂ) ^ ν * (((t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Y) * hexp
  rw [hardyZ_eq_mainSum_sub ht ν,
    show exp (I * (riemannSiegelTheta t : ℂ))
        * contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
      = exp (I * (riemannSiegelTheta t : ℂ)) * (saddleFactor t ν * Y)
        + exp (I * (riemannSiegelTheta t : ℂ))
            * (contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) - saddleFactor t ν * Y) by ring,
    hkey]
  simp only [Complex.add_re]
  ring

/-- The modulus of the saddle factor's scalar, `‖(-1)^ν T^{-1/4}‖ = T^{-1/4}`. -/
private theorem norm_ofReal_neg_one_pow_mul_rpow {t : ℝ} (ht : 0 < t / (2 * π)) (ν : ℕ) :
    ‖((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)‖
      = (t / (2 * π)) ^ (-(1 / 4) : ℝ) := by
  simp [abs_of_pos (Real.rpow_pos_of_pos ht _)]

/-- The phase-swap error: replacing `e^{iϑ}` by the true `e^{iθ}` in the saddle factor costs
at most `2T^{-1/4}φB`, where `φ` bounds the phase drift and `B` the model term `Y`. -/
private theorem abs_two_mul_re_phase_swap_le {t : ℝ} (hT0 : 0 < t / (2 * π)) (ν : ℕ) {Y : ℂ}
    {φ B : ℝ} (hY : ‖Y‖ ≤ B)
    (hphase : ‖exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1‖ ≤ φ) :
    |2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
        * ((exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1)
          * (exp (-((π / 8 : ℝ) * I)) * Y))).re|
      ≤ 2 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * (φ * B)) := by
  have hEY : ‖exp (-((π / 8 : ℝ) * I)) * Y‖ ≤ B := by simpa [Complex.norm_exp] using hY
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  rw [norm_mul, norm_mul, norm_ofReal_neg_one_pow_mul_rpow hT0 ν]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hphase hEY (norm_nonneg _)
    ((norm_nonneg _).trans hphase)) (Real.rpow_nonneg hT0.le _)

/-- Multiplying by the unimodular `e^{iθ}` and taking twice a real part cannot exceed `2R`. -/
private theorem abs_two_mul_re_exp_I_mul_le {t R : ℝ} {Z : ℂ} (h : ‖Z‖ ≤ R) :
    |2 * (exp (I * (riemannSiegelTheta t : ℂ)) * Z).re| ≤ 2 * R := by
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
  simpa [Complex.norm_exp] using h

/-- The first-order error assembly: the phase swap and the saddle-point estimate are the only
two contributions to the distance from `Z(t)` to the main sum corrected by the model term `Y`. -/
private theorem abs_hardyZ_sub_mainSum_add_two_mul_re_le {t : ℝ} (hT0 : 0 < t / (2 * π)) (ν : ℕ)
    {Y : ℂ} {φ B R : ℝ} (hY : ‖Y‖ ≤ B)
    (hphase : ‖exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1‖ ≤ φ)
    (hsaddle : ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2) - saddleFactor t ν * Y‖ ≤ R) :
    |Zeta.hardyZ t - mainSum t ν
        + 2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I)) * Y)).re|
      ≤ 2 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * (φ * B)) + 2 * R := by
  have hb1 := abs_two_mul_re_phase_swap_le hT0 ν hY hphase
  have hb2 := abs_two_mul_re_exp_I_mul_le (t := t) hsaddle
  rw [hardyZ_sub_mainSum_add_two_mul_re_eq
    ((div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0) ν, abs_le]
  rw [abs_le] at hb1 hb2
  constructor <;> linarith

/-! ### The sharp saddle estimate -/

/-- Sharp first-order evaluation of the shifted Riemann–Siegel integral
(`riemann_siegel_first.tex`, `thm:rsf_saddle_sharp`). The retained term
`-M'''(p)T^{-1/2}/(96π²)` is the classical `C₁(p)` of the Riemann–Siegel expansion. -/
theorem norm_contourIntegral_sub_modelIntegral_sub_moment_le {t : ℝ} (ht : 16 ≤ t / (2 * π))
    {ν : ℕ} (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    ‖contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * (modelIntegral ((Real.sqrt (t / (2 * π)) - ν : ℝ)) (1 / 2)
            - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2))
                  ((Real.sqrt (t / (2 * π)) - ν : ℝ)) / (96 * (π : ℂ) ^ 2)
                / ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ))‖
      ≤ 61 / 20 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  -- the three regional estimates, the exact factorisation and the two integrands
  have hinner := norm_integral_inner_sub_linear_le ht hν hν'
  have hlin := norm_integral_linear_add_iteratedDeriv_three_modelIntegral_le ht hν hν'
  have houter := norm_integral_outer_le' ht hν hν'
  have hfac := contourIntegral_sub_mul_modelIntegral ht0 ν
  have hFint := integrable_modelIntegrand_mul_exp_saddleDiscrepancy_sub_one ht0 ν
  have hLint := integrable_modelIntegrand_mul_saddleLinear_div
    ((Real.sqrt (t / (2 * π)) - ν : ℝ) : ℂ) ((Real.sqrt (t / (2 * π)) : ℝ) : ℂ)
  -- abbreviations for the saddle `√T`, the fractional part `p` and the splitting radius
  set S : ℝ := Real.sqrt (t / (2 * π))
  set p : ℝ := S - (ν : ℝ)
  set W : ℝ := sharpSplitRadius t
  set D : ℂ := iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
    / (S : ℂ)
  -- the inner estimate is stated for the difference of the two integrands; split it
  rw [funext fun w : ℝ ↦ mul_sub (modelIntegrand (p : ℂ) (1 / 2) w)
      (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)
      (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)),
    integral_sub hFint.integrableOn hLint.integrableOn] at hinner
  -- the whole line is the inner region, the linear term and the outer region
  have hkey : (1 + I) * (∫ w : ℝ, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) + D
      = (1 + I) * ((∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
              * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1))
            - ∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
                * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ)))
        + ((1 + I) * (∫ w in Set.Icc (-W) W, modelIntegrand (p : ℂ) (1 / 2) w
              * (saddleLinear (line (1 / 2) w - (p : ℂ)) / (S : ℂ))) + D)
        + (1 + I) * ∫ w in (Set.Icc (-W) W)ᶜ, modelIntegrand (p : ℂ) (1 / 2) w
              * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1) := by
    rw [← integral_add_compl measurableSet_Icc hFint]
    ring
  have hbound : ‖(1 + I) * (∫ w : ℝ, modelIntegrand (p : ℂ) (1 / 2) w
        * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) + D‖
      ≤ 61 / 20 / (t / (2 * π)) := by
    rw [hkey]
    refine norm_add₃_le.trans ((add_le_add (add_le_add hinner hlin) houter).trans ?_)
    -- `299/100 + 1/200 + 1/20 = 3045/1000 ≤ 61/20`
    rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hT0]
    norm_num
  rw [show contourIntegral (1 / 2 + t * I) ((ν : ℝ) + 1 / 2)
        - saddleFactor t ν * (modelIntegral (p : ℂ) (1 / 2) - D)
      = saddleFactor t ν * ((1 + I) * (∫ w : ℝ, modelIntegrand (p : ℂ) (1 / 2) w
          * (exp (saddleDiscrepancy t (line ((ν : ℝ) + 1 / 2) w)) - 1)) + D) by
      linear_combination hfac,
    norm_mul, norm_saddleFactor ht0 ν]
  refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le _)).trans_eq ?_
  rw [← rpow_neg_quarter_div_self hT0]
  ring

/-! ### The sharp first-order formula -/

/-- The real part the sharp model term `M(p) - M'''(p)/(96π²)/S` contributes: `Ψ(p) + C₁(p)/S`. -/
private theorem two_mul_re_exp_mul_modelIntegral_sub_moment_eq (p : ℝ) {S : ℝ} (hS : 0 < S) :
    2 * (exp (-((π / 8 : ℝ) * I))
        * (modelIntegral (p : ℂ) (1 / 2)
            - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
              / (S : ℂ))).re
      = correction p + correctionLinear p / S := by
  have hSC : ((S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.ne'
  have hsplit : exp (-((π / 8 : ℝ) * I))
      * (modelIntegral (p : ℂ) (1 / 2)
          - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
            / (S : ℂ))
      = exp (-((π / 8 : ℝ) * I)) * modelIntegral (p : ℂ) (1 / 2)
        + ((-(1 / (96 * π ^ 2 * S)) : ℝ) : ℂ)
            * (exp (-((π / 8 : ℝ) * I))
                * iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)) := by
    push_cast
    field_simp
    ring
  rw [correctionLinear_eq, iteratedDeriv_three_correction p, hsplit, Complex.add_re,
    Complex.re_ofReal_mul, correction]
  field_simp

/-- The sharp first-order Riemann–Siegel formula (`riemann_siegel_first.tex`,
`cor:rsf_formula_sharp`), retaining the classical coefficient `C₁(p)T^{-1/2}` alongside `Ψ(p)`. -/
theorem abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    |Zeta.hardyZ t - mainSum t ν
        + (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ν)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ν) / Real.sqrt (t / (2 * π)))|
      ≤ 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hpi := Real.pi_gt_three
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  have ht32 : 32 * π ≤ t := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)] at ht
    linarith
  have hS0 : (0 : ℝ) < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  have hS4 : (4 : ℝ) ≤ Real.sqrt (t / (2 * π)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hp0 : 0 ≤ Real.sqrt (t / (2 * π)) - (ν : ℝ) := by linarith
  have hp1 : Real.sqrt (t / (2 * π)) - (ν : ℝ) ≤ 1 := by linarith
  have hR0 : (0 : ℝ) ≤ (t / (2 * π)) ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg hT0.le _
  have hphase : ‖exp (I * ((riemannSiegelTheta t - leadingTheta t : ℝ) : ℂ)) - 1‖
      ≤ 101 / (4800 * t) :=
    (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)).trans
      (abs_riemannSiegelTheta_sub_leading_le' ht32)
  have hsaddle := norm_contourIntegral_sub_modelIntegral_sub_moment_le ht hν hν'
  set S : ℝ := Real.sqrt (t / (2 * π))
  set p : ℝ := S - (ν : ℝ)
  set Y : ℂ := modelIntegral (p : ℂ) (1 / 2)
    - iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ) / (96 * (π : ℂ) ^ 2)
      / (S : ℂ)
  -- `‖M(p) - M'''(p)ζ/(96π²)‖ ≤ 11/10 + 610/(96π²·4) ≤ 13/10`
  have hY : ‖Y‖ ≤ 13 / 10 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS0, norm_mul,
      norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      div_div]
    -- `5 · 610 = 3050 ≤ 96π²·4 ≤ 96π²S`
    have hstep : ‖iteratedDeriv 3 (fun q : ℂ ↦ modelIntegral q (1 / 2)) (p : ℂ)‖
        / (96 * π ^ 2 * S) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]
      nlinarith [norm_iteratedDeriv_three_modelIntegral_le' hp0 hp1,
        mul_le_mul_of_nonneg_right (by nlinarith : (9 : ℝ) ≤ π ^ 2) hS0.le, hS4]
    linarith [norm_modelIntegral_le' hp0 hp1]
  -- the model term the splitting produces is `Ψ(p) + C₁(p)/√T`
  have hre : 2 * (((((-1 : ℝ)) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
        * (exp (-((π / 8 : ℝ) * I)) * Y)).re
      = (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ) * (correction p + correctionLinear p / S) := by
    rw [Complex.re_ofReal_mul]
    linear_combination ((-1 : ℝ) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ))
      * two_mul_re_exp_mul_modelIntegral_sub_moment_eq p hS0
  rw [← hre]
  refine (abs_hardyZ_sub_mainSum_add_two_mul_re_le hT0 ν hY hphase hsaddle).trans ?_
  -- `2 · (13/10) · (101/4800) / (2π) = 1313/(48000π) ≤ 1/50`, and `61/10 + 1/50 = 153/25 ≤ 25/4`
  rw [show 2 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) * (101 / (4800 * t) * (13 / 10)))
      = 1313 / (24000 * (2 * π)) * (t / (2 * π)) ^ (-(5 / 4) : ℝ) from by
    rw [← rpow_neg_quarter_div_self hT0]
    field_simp
    ring]
  have hcoef : (1313 : ℝ) / (24000 * (2 * π)) ≤ 1 / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef hR0]

/-- The sharp first-order formula with `C₁` dropped (`riemann_siegel_first.tex`,
`cor:rsf_formula_drop`), the discarded `C₁(p)` reappearing as the leading `T^{-3/4}` error. -/
theorem abs_hardyZ_sub_mainSum_sub_correction_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) {ν : ℕ}
    (hν : (ν : ℝ) ≤ Real.sqrt (t / (2 * π)))
    (hν' : Real.sqrt (t / (2 * π)) ≤ ν + 1) :
    |Zeta.hardyZ t - mainSum t ν
        + (-1) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * correction (Real.sqrt (t / (2 * π)) - ν)|
      ≤ 13 / 10 * (t / (2 * π)) ^ (-(3 / 4) : ℝ) + 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have hS0 : (0 : ℝ) < Real.sqrt (t / (2 * π)) := Real.sqrt_pos.2 hT0
  have hp0 : 0 ≤ Real.sqrt (t / (2 * π)) - (ν : ℝ) := by linarith
  have hp1 : Real.sqrt (t / (2 * π)) - (ν : ℝ) ≤ 1 := by linarith
  -- the discarded term is `(-1)^ν T^{-1/4} C₁(p)/√T`, of modulus `≤ (13/10) T^{-3/4}`
  have hdrop : |(-1 : ℝ) ^ ν * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
        * (correctionLinear (Real.sqrt (t / (2 * π)) - ν) / Real.sqrt (t / (2 * π)))|
      ≤ 13 / 10 * (t / (2 * π)) ^ (-(3 / 4) : ℝ) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos hT0 _), abs_div, abs_of_pos hS0,
      ← rpow_neg_quarter_div_sqrt hT0,
      show (13 : ℝ) / 10 * ((t / (2 * π)) ^ (-(1 / 4) : ℝ) / Real.sqrt (t / (2 * π)))
        = (t / (2 * π)) ^ (-(1 / 4) : ℝ) * (13 / 10 / Real.sqrt (t / (2 * π))) by ring]
    gcongr
    exact abs_correctionLinear_le hp0 hp1
  have hsharp := abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le ht hν hν'
  rw [abs_le] at hsharp hdrop ⊢
  constructor <;> linarith

/-- The sharp first-order formula at an approximate phase, with the cutoff `ν = ⌊√T⌋`
and the phase error `ε` carried explicitly. -/
theorem abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) {θ' ε : ℝ} (hθ : |riemannSiegelTheta t - θ'| ≤ ε) :
    |Zeta.hardyZ t - mainSumOfPhase θ' t ⌊Real.sqrt (t / (2 * π))⌋₊
        + (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
                  / Real.sqrt (t / (2 * π)))|
      ≤ 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ)
        + 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * ε := by
  have hsharp := abs_hardyZ_sub_mainSum_sub_correction_sub_correctionLinear_le ht
    (Nat.floor_le (Real.sqrt_nonneg (t / (2 * π)))) (Nat.lt_floor_add_one _).le
  have hlip : |mainSum t ⌊Real.sqrt (t / (2 * π))⌋₊
      - mainSumOfPhase θ' t ⌊Real.sqrt (t / (2 * π))⌋₊|
      ≤ 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * ε := by
    rw [mainSum_eq_mainSumOfPhase]
    exact (abs_mainSumOfPhase_sub_mainSumOfPhase_le _ _ t _).trans
      (mul_le_mul_of_nonneg_left hθ (by positivity))
  rw [abs_le] at hsharp hlip ⊢
  constructor <;> linarith

/-- The sharp first-order formula with the phase error discharged: the main sum evaluated at
the order-`2` Stirling approximant of `θ`, for every `t ≥ 32π`. -/
theorem abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le' {t : ℝ}
    (ht : 16 ≤ t / (2 * π)) :
    |Zeta.hardyZ t
        - mainSumOfPhase (riemannSiegelThetaApproximant 2 0 t) t ⌊Real.sqrt (t / (2 * π))⌋₊
        + (-1) ^ (⌊Real.sqrt (t / (2 * π))⌋₊ : ℕ) * (t / (2 * π)) ^ (-(1 / 4) : ℝ)
            * (correction (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
              + correctionLinear (Real.sqrt (t / (2 * π)) - ⌊Real.sqrt (t / (2 * π))⌋₊)
                  / Real.sqrt (t / (2 * π)))|
      ≤ 25 / 4 * (t / (2 * π)) ^ (-(5 / 4) : ℝ)
        + 1 / 32 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by
  have hT0 : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  have ht0 : 0 < t := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * π)).mp hT0
  refine (abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le ht
    (abs_riemannSiegelTheta_sub_approximant_two_le ht0)).trans ?_
  -- `4√ν · 12t^{-4} ≤ 48 T^{1/4}/((2π)^4 T^4) = 48/(2π)^4 · T^{-15/4} ≤ T^{-15/4}/32`
  have hq : Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ ≤ (t / (2 * π)) ^ (1 / 4 : ℝ) := by
    refine (Real.sqrt_le_sqrt (Nat.floor_le (Real.sqrt_nonneg _))).trans ?_
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
    norm_num
  have hpow : (t / (2 * π)) ^ (1 / 4 : ℝ) / (t / (2 * π)) ^ (4 : ℕ)
      = (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by
    rw [← Real.rpow_natCast (t / (2 * π)) 4, ← Real.rpow_sub hT0]
    norm_num
  have ht4 : t ^ 4 = (2 * π) ^ 4 * (t / (2 * π)) ^ 4 := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity : ((2 : ℝ) * π) ^ 4 ≠ 0)]
  have hcoef : (48 : ℝ) / (2 * π) ^ 4 ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.28)
      (by linarith [Real.pi_gt_d2] : (6.28 : ℝ) ≤ 2 * π) 4]
  refine add_le_add le_rfl ?_
  calc 4 * Real.sqrt ⌊Real.sqrt (t / (2 * π))⌋₊ * (12 / t ^ 4)
      ≤ 4 * (t / (2 * π)) ^ (1 / 4 : ℝ) * (12 / t ^ 4) := by gcongr
    _ = 48 / (2 * π) ^ 4 * ((t / (2 * π)) ^ (1 / 4 : ℝ) / (t / (2 * π)) ^ (4 : ℕ)) := by
        rw [ht4]
        field_simp
        ring
    _ = 48 / (2 * π) ^ 4 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) := by rw [hpow]
    _ ≤ 1 / 32 * (t / (2 * π)) ^ (-(15 / 4) : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hT0.le _)

end Zeta.RiemannSiegel

open Zeta.RiemannSiegel

/-! ### The packaged approximant

`abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le'` in the form a certificate
consumes it: one approximant, one error bound, and the theorem that the second bounds the first's
distance from `Z`. This mirrors `hardyZApproximantEM` / `hardyZErrorBoundEM` /
`abs_hardyZRemainderEM_le` on the Euler–Maclaurin side, so both methods present the same interface
to `Zeta.Certificates`. The `EM`/`RS` suffixes distinguish the two families, which are siblings
used together in a certificate file. -/

/-- The rigorous first-order Riemann–Siegel error bound: for every `t ≥ 32π`,
`|Z(t) − Z̃^{RS}(t)| ≤ hardyZErrorBoundRS t`. This is the Riemann–Siegel analogue of
`abs_hardyZRemainderEM_le`, and the only fact about the approximant that certifying a sign change
requires. -/
theorem abs_hardyZRemainderRS_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) :
    |hardyZRemainderRS t| ≤ hardyZErrorBoundRS t := by
  refine (le_of_eq (congrArg abs ?_)).trans
    (abs_hardyZ_sub_mainSumOfPhase_sub_correction_sub_correctionLinear_le' ht)
  ring


/-! ### The zeroth-order (linear-free) approximant

`correctionLinear` is defined through `modelMoment`, and its closed form (obtained by
differentiating `cos_mul_correction` three times) divides by `cos(2πp)` four times over, so an
interval evaluation of it loses cancellation wherever `p` approaches `1/4` or `3/4`. Since
`|C₁| ≤ 13/10` uniformly, the linear-free approximant drops the term and charges its size
`T^{-1/4}·(13/10)/√T = (13/10)T^{-3/4}` to the error bound.

Truncating after `C_k` gives error `O(T^{-(2k+3)/4})`, so this bound is of zeroth order,
`O(T^{-3/4})` (the main sum alone is `O(T^{-1/4})`, `abs_hardyZ_sub_mainSum_le_threeHundredTwo`).
Its constant is the first-order remainder plus the discarded term's maximum. -/

/-- The rigorous error bound for the linear-free approximant: for every `t ≥ 32π`,
`|Z(t) − Z̃₀^{RS}(t)| ≤ hardyZErrorBoundRS₀ t`: the first-order bound plus `abs_correctionLinear_le`
on the discarded term. -/
theorem abs_hardyZRemainderRS₀_le {t : ℝ} (ht : 16 ≤ t / (2 * π)) :
    |hardyZRemainderRS₀ t| ≤ hardyZErrorBoundRS₀ t := by
  have hT : (0 : ℝ) < t / (2 * π) := lt_of_lt_of_le (by norm_num) ht
  set T := t / (2 * π) with hTdef
  set ν := ⌊Real.sqrt T⌋₊ with hνdef
  set p := Real.sqrt T - (ν : ℝ) with hpdef
  have hp0 : 0 ≤ p := sub_nonneg.2 (Nat.floor_le (Real.sqrt_nonneg T))
  have hp1 : p ≤ 1 := by
    have := Nat.lt_floor_add_one (Real.sqrt T)
    rw [hpdef]; linarith
  -- `R₀ = R − Y`: the linear-free remainder differs from the full one by the discarded term.
  have hsplit : hardyZRemainderRS₀ t
      = hardyZRemainderRS t
        - (-1) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T) := by
    simp only [hardyZRemainderRS₀, hardyZRemainderRS, hardyZApproximantRS₀, hardyZApproximantRS,
      ← hTdef, ← hνdef, ← hpdef]
    ring
  have hsqrtT : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
  have hdrop : |(-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T)|
      ≤ 13 / 10 * T ^ (-(3 / 4) : ℝ) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hT _), abs_of_pos (Real.sqrt_pos.2 hT), hsqrtT]
    have hpos : (0 : ℝ) < T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hT _
    calc T ^ (-(1 / 4) : ℝ) * (|correctionLinear p| / T ^ (1 / 2 : ℝ))
        ≤ T ^ (-(1 / 4) : ℝ) * (13 / 10 / T ^ (1 / 2 : ℝ)) := by
          gcongr
          exact abs_correctionLinear_le hp0 hp1
      _ = 13 / 10 * (T ^ (-(1 / 4) : ℝ) / T ^ (1 / 2 : ℝ)) := by ring
      _ = 13 / 10 * T ^ (-(3 / 4) : ℝ) := by rw [← Real.rpow_sub hT]; norm_num
  calc |hardyZRemainderRS₀ t|
      = |hardyZRemainderRS t
          + -((-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T))| := by
        rw [hsplit, sub_eq_add_neg]
    _ ≤ |hardyZRemainderRS t|
          + |(-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T)| := by
        rw [← abs_neg ((-1 : ℝ) ^ ν * T ^ (-(1 / 4) : ℝ) * (correctionLinear p / Real.sqrt T))]
        exact abs_add_le _ _
    _ ≤ hardyZErrorBoundRS t + 13 / 10 * T ^ (-(3 / 4) : ℝ) :=
        add_le_add (abs_hardyZRemainderRS_le ht) hdrop

end MercuriSource58

namespace CrowdSharpRiemannSiegel

open Complex Zeta.RiemannSiegel
open scoped Real

private theorem cos_bound_half {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    |Real.cos (2 * π * (q ^ 2 - q - 1 / 16))| ≤ |Real.cos (2 * π * q)| := by
  let u := 2 * π * (q - 1 / 4)
  let v := u * (3 / 4 - q)
  have hu : |u| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by positivity : 0 ≤ 2 * π)).trans_eq (by ring)
  have hvu : |v| ≤ |u| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 3 / 4 - q)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have ha : 2 * π * (q ^ 2 - q - 1 / 16) = -(v + π / 2) := by dsimp [v, u]; ring
  have hb : 2 * π * q = u + π / 2 := by dsimp [u]; ring
  rw [ha, hb, Real.cos_neg, Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, abs_neg,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (hvu.trans (hu.trans (by linarith [Real.pi_pos]))),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (hu.trans (by linarith [Real.pi_pos]))]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg v, Real.pi_pos]) hu hvu

private theorem cos_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |Real.cos (2 * π * (p ^ 2 - p - 1 / 16))| ≤ |Real.cos (2 * π * p)| := by
  rcases le_or_gt p (1 / 2) with h | h
  · exact cos_bound_half hp h
  · have hq := cos_bound_half (q := 1 - p) (by linarith) (by linarith)
    rw [show (1 - p) ^ 2 - (1 - p) - 1 / 16 = p ^ 2 - p - 1 / 16 by ring,
      show 2 * π * (1 - p) = 2 * π - 2 * π * p by ring, Real.cos_two_pi_sub] at hq
    exact hq

private theorem abs_correction_le_one {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : |correction p| ≤ 1 := by
  by_cases hc : Real.cos (2 * π * p) = 0
  · have hsin : |Real.sin (2 * π * p)| = 1 := by
      rw [Real.abs_sin_eq_sqrt_one_sub_cos_sq, hc]
      norm_num
    have hdc : HasDerivAt (fun x : ℝ => Real.cos (2 * π * x))
        (-Real.sin (2 * π * p) * (2 * π)) p := by
      simpa using (((hasDerivAt_id p).const_mul (2 * π)).cos)
    have hdn : HasDerivAt (fun x : ℝ => Real.cos (2 * π * (x ^ 2 - x - 1 / 16)))
        (-Real.sin (2 * π * (p ^ 2 - p - 1 / 16)) * (2 * π * (2 * p - 1))) p := by
      have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 - x - 1 / 16) (2 * p - 1) p := by
        simpa using (((hasDerivAt_id p).pow 2).sub (hasDerivAt_id p)).sub_const (1 / 16)
      exact (hpoly.const_mul (2 * π)).cos
    have hleft := hdc.mul (differentiable_correction p).hasDerivAt
    change HasDerivAt (fun x => Real.cos (2 * π * x) * correction x) _ p at hleft
    rw [funext cos_mul_correction] at hleft
    have heq := hleft.unique hdn
    rw [hc, zero_mul, add_zero] at heq
    have hcancel : Real.sin (2 * π * p) * correction p =
        Real.sin (2 * π * (p ^ 2 - p - 1 / 16)) * (2 * p - 1) := by
      apply mul_left_cancel₀ (by positivity : 2 * π ≠ 0)
      linear_combination -heq
    have he := congrArg abs hcancel
    rw [abs_mul, abs_mul, hsin, one_mul] at he
    rw [he]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h := cos_bound hp hp'
    rw [← cos_mul_correction, abs_mul] at h
    have h' : |Real.cos (2 * π * p)| * |correction p| ≤ |Real.cos (2 * π * p)| * 1 := by simpa using h
    exact le_of_mul_le_mul_left h' (abs_pos.mpr hc)

private theorem hardyZ_abs_eq_norm {t : ℝ} (ht : 0 < t) :
    |Zeta.hardyZ t| = ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let theta := riemannSiegelTheta t
  let u := exp (I * (theta : ℂ))
  let J := contourIntegral s (1 / 2)
  have hphase : u * (exp (-(2 * (theta : ℂ)) * I) * (starRingEnd ℂ) J) =
      (starRingEnd ℂ) (u * J) := by
    unfold u
    rw [map_mul, ← Complex.exp_conj, ← mul_assoc, ← exp_add, map_mul, conj_I,
      conj_ofReal, show I * (theta : ℂ) + -(2 * (theta : ℂ)) * I = -I * theta by ring]
  have hzeta : u * riemannZeta s = -(u * J) - (starRingEnd ℂ) (u * J) := by
    change u * riemannZeta (1 / 2 + (t : ℂ) * I) = _
    rw [riemannZeta_eq_neg_contourIntegral_sub ht]
    change u * (-J - exp (-(2 * (theta : ℂ)) * I) * (starRingEnd ℂ) J) = _
    rw [mul_sub, mul_neg, hphase]
  have hreal : (starRingEnd ℂ) (u * riemannZeta s) = u * riemannZeta s := by
    rw [hzeta, map_sub, map_neg, Complex.conj_conj]
    ring
  have hcoe : ((Zeta.hardyZ t : ℝ) : ℂ) = u * riemannZeta s := by
    unfold Zeta.hardyZ
    rw [mul_comm I (t : ℂ)]
    exact Complex.conj_eq_iff_re.mp hreal
  have hnu : ‖u‖ = 1 := by simp [u, Complex.norm_exp]
  change |Zeta.hardyZ t| = ‖riemannZeta s‖
  calc
    |Zeta.hardyZ t| = ‖((Zeta.hardyZ t : ℝ) : ℂ)‖ := by simp
    _ = ‖riemannZeta s‖ := by rw [hcoe, norm_mul, hnu, one_mul]

theorem uniform_remainder {t : ℝ} (ht : 200 ≤ t) :
    let M := Nat.floor (Real.sqrt (t / (2 * π)))
    abs (‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ - abs (mainSumOfPhase (leadingTheta t) t M)) ≤
      2 * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) := by
  intro M
  let T := t / (2 * π)
  let S := Real.sqrt T
  let R := T ^ (1 / 4 : ℝ)
  have ht0 : 0 < t := by linarith
  have hpi : 0 < 2 * π := by positivity
  have hT25 : 25 ≤ T := by
    apply (le_div_iff₀ hpi).mpr
    linarith [Real.pi_lt_d2]
  have hT0 : 0 < T := by linarith
  have hS5 : 5 ≤ S := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hT25)
  have hR0 : 0 < R := Real.rpow_pos_of_pos hT0 _
  have hR2 : R ^ 2 = S := by
    change R ^ 2 = Real.sqrt T
    rw [pow_two, show R = T ^ (1 / 4 : ℝ) by rfl, ← Real.rpow_add hT0, Real.sqrt_eq_rpow]
    norm_num
  have hcut : (M : ℝ) ≤ S := Nat.floor_le (Real.sqrt_nonneg T)
  have hcut' : S ≤ M + 1 := (Nat.lt_floor_add_one S).le
  have hc := abs_correction_le_one (p := S - M) (by linarith) (by linarith)
  let E : ℝ := (-1) ^ M * T ^ (-(1 / 4 : ℝ)) * correction (S - M)
  have hRinv : T ^ (-(1 / 4 : ℝ)) = R⁻¹ := Real.rpow_neg hT0.le _
  have h3 : T ^ (-(3 / 4 : ℝ)) = R⁻¹ * S⁻¹ := by
    rw [show -(3 / 4 : ℝ) = -(1 / 4) + -(1 / 2) by norm_num, Real.rpow_add hT0,
      hRinv, Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow]
  have h5 : T ^ (-(5 / 4 : ℝ)) = R⁻¹ * T⁻¹ := by
    rw [show -(5 / 4 : ℝ) = -(1 / 4) + -1 by norm_num, Real.rpow_add hT0,
      hRinv, Real.rpow_neg hT0.le, Real.rpow_one]
  have hE : |E| ≤ R⁻¹ := by
    rw [show E = (-1) ^ M * T ^ (-(1 / 4 : ℝ)) * correction (S - M) by rfl,
      hRinv, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.mpr hR0)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR0.le) hc
  have hfirst := abs_hardyZ_sub_mainSum_sub_correction_le (t := t)
    (ν := M) (show 16 ≤ T by linarith) hcut hcut'
  change |Zeta.hardyZ t - mainSum t M + E| ≤
    13 / 10 * T ^ (-(3 / 4 : ℝ)) + 25 / 4 * T ^ (-(5 / 4 : ℝ)) at hfirst
  rw [h3, h5] at hfirst
  have hSi : S⁻¹ ≤ (1 : ℝ) / 5 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 5) hS5
  have hTi : T⁻¹ ≤ (1 : ℝ) / 25 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 25) hT25
  have hErr : |Zeta.hardyZ t - mainSum t M| ≤ (8 / 5 : ℝ) * R⁻¹ := by
    have h := abs_sub (Zeta.hardyZ t - mainSum t M + E) E
    rw [add_sub_cancel_right] at h
    have hp := mul_le_mul_of_nonneg_left hSi (inv_nonneg.mpr hR0.le)
    have hq := mul_le_mul_of_nonneg_left hTi (inv_nonneg.mpr hR0.le)
    linarith only [h, hfirst, hE, hp, hq, inv_nonneg.mpr hR0.le]
  have hphase := abs_riemannSiegelTheta_sub_leading_le' (t := t) (by linarith [Real.pi_lt_d2])
  have hphase' : |riemannSiegelTheta t - leadingTheta t| ≤ 1 / (40 * t) := by
    refine hphase.trans ?_
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  have hlip := abs_mainSumOfPhase_sub_mainSumOfPhase_le (riemannSiegelTheta t) (leadingTheta t) t M
  rw [← mainSum_eq_mainSumOfPhase] at hlip
  have hroot : Real.sqrt M ≤ R := by
    rw [← Real.sqrt_sq hR0.le, hR2]
    exact Real.sqrt_le_sqrt hcut
  have hSsq : S ^ 2 = T := Real.sq_sqrt hT0.le
  have hSt : S ≤ t := by
    have hST : S ≤ T := by nlinarith only [hSsq, hS5]
    have hte : t = T * (2 * π) := (div_mul_cancel₀ t hpi.ne').symm
    have hTt : T ≤ t := by
      rw [hte]
      exact le_mul_of_one_le_right hT0.le (by linarith [Real.pi_gt_three])
    exact hST.trans hTt
  have hPh : |mainSum t M - mainSumOfPhase (leadingTheta t) t M| ≤ R⁻¹ / 10 := by
    calc
      _ ≤ 4 * R * (1 / (40 * t)) := hlip.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hroot (by norm_num)) hphase' (abs_nonneg _) (by positivity))
      _ = R / (10 * t) := by ring
      _ ≤ R⁻¹ / 10 := by
        have hr : R / (10 * t) ≤ 1 / (10 * R) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hR2, hSt])
        convert hr using 1
        field_simp [hR0.ne']
  rw [← hardyZ_abs_eq_norm ht0, hRinv]
  calc
    _ ≤ |Zeta.hardyZ t - mainSumOfPhase (leadingTheta t) t M| := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ |Zeta.hardyZ t - mainSum t M| + |mainSum t M - mainSumOfPhase (leadingTheta t) t M| := abs_sub_le _ _ _
    _ ≤ 2 * R⁻¹ := by linarith only [hErr, hPh, inv_nonneg.mpr hR0.le]

end CrowdSharpRiemannSiegel

namespace SharpBounds


theorem target_theorem : target_conjecture := by
  intro t ht
  exact ⟨_, rfl, CrowdSharpRiemannSiegel.uniform_remainder ht⟩

#print axioms target_theorem

end SharpBounds
