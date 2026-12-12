import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Order.Field


/- Parts of U1.Numerics and U1.Model below are adapted from the authors of
   A Lean 4 formalization of the area law for three-dimensional U(1) lattice
   gauge theory with the Wilson action (arXiv:2611.00393).
   Source: Zenodo release https://doi.org/10.5281/zenodo.24628711,
   archive u1lean-a187a42.zip, commit a187a42. Original Apache License 2.0 below.
   Changes: combined the needed modules and added the normalization from the
   half-period lattice Green function to CrowdSharp's full-period integral. -/

/-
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
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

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

section
/- Upstream module U1.Model.WatsonIntegral. -/
/-!
# The Coulomb potential at the origin, `v_Cb(0) = (−Δ_{ℤ³})⁻¹(0,0)`, and the Debye mass

Paper: Lemma 2.6 and the remark after it, Definition 3.1, Section 6 (`m_D`), supplement §S1.1.1
(label `ssec:D.1`) item 0 (`v_Cb(0) = 0.25273101…`, half of Watson's integral) and §S1.1.3
(label `ssec:D.4`, the rounding rule).

`v_Cb(0)` is the torus integral of the inverse symbol of `−Δ_{ℤ³}`, folded onto `[0, π]³` by the
evenness of `cos` (the form fixed with NUM, who certifies its value from it):
`v_Cb(0) = (1/π³) ∫_{[0,π]³} dx / (2 Σᵢ (1 − cos xᵢ)) = W_S/2`, where `W_S = 0.505462…` is Watson's
simple-cubic integral.  The Debye mass is `m_D(τ) = (8π²τ)^{1/2} e^{−π² v_Cb(0) τ}`.

We prove that the integrand is integrable (the singularity at `x = 0` is `≍ |x|⁻²`) and that
`v_Cb(0) ≥ 1/12 > 0`; hence `m_D(τ) → 0` as `τ → ∞`.  This finiteness and positivity is all that the
qualitative chain of Section 8 uses.  Sharp numerical bounds are in `U1/Numerics/`.
-/

namespace U1

open MeasureTheory Real Set Filter Topology

/-- The cube `[0, π]³`. -/
noncomputable def cubeZeroPi : Set (Fin 3 → ℝ) := Set.pi univ fun _ => Icc 0 π

/-- `v_Cb(0) = (−Δ_{ℤ³})⁻¹(0,0) = (1/π³) ∫_{[0,π]³} dx / (2 Σᵢ (1 − cos xᵢ))` (paper §S1.1.1
(label `ssec:D.1`) item 0; numerically `0.2527310…`, half of Watson's integral). -/
noncomputable def vCb0 : ℝ :=
  1 / π ^ 3 * ∫ x in cubeZeroPi, 1 / (2 * ∑ i : Fin 3, (1 - Real.cos (x i)))

/-- The Debye mass `m_D(τ) = (8π²τ)^{1/2} e^{−π² v_Cb(0) τ}` (Section 6; Section 8, (8.1)
(label `eq:8.sigma`)). -/
noncomputable def mD (τ : ℝ) : ℝ := Real.sqrt (8 * π ^ 2 * τ) * Real.exp (-(π ^ 2 * vCb0 * τ))

/-- The symbol of `−Δ_{ℤ³}` on the torus, `2 Σᵢ (1 − cos xᵢ)`. -/
noncomputable def lapSymbol (x : Fin 3 → ℝ) : ℝ := 2 * ∑ i : Fin 3, (1 - Real.cos (x i))

/-- `v_Cb(0)` in terms of `lapSymbol`. -/
theorem vCb0_eq : vCb0 = 1 / π ^ 3 * ∫ x in cubeZeroPi, 1 / lapSymbol x := rfl

/-- The symbol of `−Δ_{ℤ³}` is nonnegative. -/
theorem lapSymbol_nonneg (x : Fin 3 → ℝ) : 0 ≤ lapSymbol x :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (x i)])

/-- The symbol of `−Δ_{ℤ³}` is at most `12`. -/
theorem lapSymbol_le_twelve (x : Fin 3 → ℝ) : lapSymbol x ≤ 12 := by
  have h : ∀ i, 1 - Real.cos (x i) ≤ 2 := fun i => by linarith [Real.neg_one_le_cos (x i)]
  calc lapSymbol x ≤ 2 * ∑ _i : Fin 3, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) zero_le_two
    _ = 12 := by norm_num

/-- The symbol of `−Δ_{ℤ³}` is continuous. -/
theorem continuous_lapSymbol : Continuous lapSymbol := by
  unfold lapSymbol; fun_prop

/-- The sup norm is at most the Euclidean norm: `‖x‖² ≤ Σᵢ xᵢ²`. -/
theorem norm_sq_le_sum_sq (x : Fin 3 → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  have hs : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ i, x i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    _ = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- On `[0, π]³`, `2 Σᵢ (1 − cos xᵢ) ≥ (4/π²) ‖x‖²` (from `cos x ≤ 1 − 2x²/π²` on `[−π, π]`). -/
theorem lapSymbol_ge {x : Fin 3 → ℝ} (hx : x ∈ cubeZeroPi) : 4 / π ^ 2 * ‖x‖ ^ 2 ≤ lapSymbol x := by
  have hi : ∀ i, 2 / π ^ 2 * x i ^ 2 ≤ 1 - Real.cos (x i) := fun i => by
    have h0 := (hx i (mem_univ i)).1
    have h1 : |x i| ≤ π := abs_le.2 ⟨by linarith [Real.pi_pos], (hx i (mem_univ i)).2⟩
    linarith [Real.cos_le_one_sub_mul_cos_sq h1]
  calc 4 / π ^ 2 * ‖x‖ ^ 2 ≤ 4 / π ^ 2 * ∑ i, x i ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq x) (by positivity)
    _ = 2 * ∑ i, 2 / π ^ 2 * x i ^ 2 := by rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
    _ ≤ lapSymbol x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) zero_le_two

/-- `[0, π]³` lies in the sup-norm ball of radius `5`. -/
theorem cubeZeroPi_subset_ball : cubeZeroPi ⊆ Metric.ball (0 : Fin 3 → ℝ) 5 := by
  intro x hx
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun i => ?_)
    (by linarith [Real.pi_le_four])
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [(hx i (mem_univ i)).1, Real.pi_pos], (hx i (mem_univ i)).2⟩

/-- `‖x‖⁻²` is integrable near the origin of `ℝ³`. -/
theorem integrableOn_inv_norm_sq :
    IntegrableOn (fun x : Fin 3 → ℝ => (‖x‖ ^ 2)⁻¹) (Metric.ball 0 5) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure (Fin 3 → ℝ)) (f := fun y : ℝ => (y ^ 2)⁻¹)]
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  rw [hdim]
  refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : y ≠ 0 := (ne_of_lt hy.1).symm
  simp [smul_eq_mul, hy0]

/-- The integrand of `v_Cb(0)` is integrable on `[0, π]³` (§S1.1.1 item 0: `v_Cb(0)` is finite). -/
theorem integrableOn_vCb0_integrand :
    IntegrableOn (fun x => 1 / lapSymbol x) cubeZeroPi := by
  have hdom : IntegrableOn (fun x : Fin 3 → ℝ => π ^ 2 / 4 * (‖x‖ ^ 2)⁻¹) cubeZeroPi :=
    (integrableOn_inv_norm_sq.mono_set cubeZeroPi_subset_ball).const_mul _
  refine hdom.mono' ((measurable_const.div continuous_lapSymbol.measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).2
    (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.2 (lapSymbol_nonneg x)), one_div]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [lapSymbol]
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hpos : 0 < 4 / π ^ 2 * ‖x‖ ^ 2 := by positivity
  calc (lapSymbol x)⁻¹ ≤ (4 / π ^ 2 * ‖x‖ ^ 2)⁻¹ := inv_anti₀ hpos (lapSymbol_ge hx)
    _ = π ^ 2 / 4 * (‖x‖ ^ 2)⁻¹ := by field_simp

/-- The volume of `[0, π]³` is `π³`. -/
theorem volume_cubeZeroPi : volume cubeZeroPi = ENNReal.ofReal (π ^ 3) := by
  rw [cubeZeroPi, volume_pi_pi]
  simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow Real.pi_pos.le]

/-- `v_Cb(0) ≥ 1/12`: the integrand is at least `1/12` off the origin. -/
theorem one_twelfth_le_vCb0 : 1 / 12 ≤ vCb0 := by
  have hmeas : MeasurableSet cubeZeroPi := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hnull : ∀ᵐ x ∂(volume.restrict cubeZeroPi), x ≠ (0 : Fin 3 → ℝ) :=
    ae_restrict_of_ae (Measure.ae_ne _ 0)
  have hmono : ∫ _x in cubeZeroPi, (1 / 12 : ℝ) ≤ ∫ x in cubeZeroPi, 1 / lapSymbol x := by
    refine integral_mono_ae (integrableOn_const (by simp [volume_cubeZeroPi]))
      integrableOn_vCb0_integrand ?_
    filter_upwards [hnull, ae_restrict_mem hmeas] with x hx0 hx
    have hpos : 0 < lapSymbol x :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 hx0; positivity) (lapSymbol_ge hx)
    rw [one_div, one_div]
    exact inv_anti₀ hpos (lapSymbol_le_twelve x)
  have hvol : volume.real cubeZeroPi = π ^ 3 := by
    rw [Measure.real, volume_cubeZeroPi, ENNReal.toReal_ofReal (by positivity)]
  rw [setIntegral_const, smul_eq_mul, hvol] at hmono
  have hπ : 0 < π ^ 3 := by positivity
  rw [vCb0_eq]
  calc (1 : ℝ) / 12 = 1 / π ^ 3 * (π ^ 3 * (1 / 12)) := by field_simp
    _ ≤ 1 / π ^ 3 * ∫ x in cubeZeroPi, 1 / lapSymbol x :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- `v_Cb(0) > 0` (§S1.1.1 item 0). -/
theorem vCb0_pos : 0 < vCb0 := lt_of_lt_of_le (by norm_num) one_twelfth_le_vCb0

/-- `m_D(τ) > 0` for `τ > 0` (Section 6). -/
theorem mD_pos {τ : ℝ} (hτ : 0 < τ) : 0 < mD τ := by
  unfold mD; positivity

/-- `m_D(τ) → 0` as `τ → ∞` (uses only `0 < v_Cb(0) < ∞`). -/
theorem tendsto_mD : Tendsto mD atTop (𝓝 0) := by
  have hb : 0 < π ^ 2 * vCb0 := by have := vCb0_pos; positivity
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) _ hb).const_mul
    (Real.sqrt (8 * π ^ 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with τ hτ
  rw [mD, Real.sqrt_mul' _ hτ, Real.sqrt_eq_rpow τ, neg_mul, mul_assoc, mul_assoc]

end U1
end


section
/- Upstream module U1.Numerics.Watson.Bridge. -/
/-!
# `v_Cb(0) = ∫_0^∞ g(t)³ dt` (the heat-kernel representation of Watson's integral)

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 and §S1.5: `v_Cb(0) = (−Δ_{ℤ³})⁻¹(0,0) = W_S/2`.

With `U1.vCb0 = (1/π³) ∫_{[0,π]³} dx/L(x)`, `L(x) = 2Σᵢ(1 − cos xᵢ)` (`U1/Model/WatsonIntegral`),
we write `1/L = ∫_0^∞ e^{−tL} dt` and use Tonelli and the product structure of the cube:
`∫_{[0,π]³} e^{−tL(x)} dx = (π g(t))³`, `g(t) = (1/π)∫_0^π e^{−2t(1−cos θ)} dθ` (the heat kernel of
`−Δ_ℤ` at the origin, `g(t) = e^{−2t} I₀(2t)`).  Main result: `vCb0_eq_integral_heat`.
-/

namespace U1.Numerics

open MeasureTheory Real Set Filter

/-- The heat kernel of `−Δ_ℤ` at the origin, `g(t) = (1/π) ∫_0^π e^{−2t(1−cos θ)} dθ`. -/
noncomputable def heat0 (t : ℝ) : ℝ := 1 / π * ∫ θ in (0 : ℝ)..π, exp (-(2 * t * (1 - cos θ)))

lemma continuous_heat0 : Continuous heat0 := by
  unfold heat0
  refine continuous_const.mul ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 π

lemma heat0_nonneg (t : ℝ) : 0 ≤ heat0 t := by
  unfold heat0
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg pi_pos.le fun θ _ => (exp_pos _).le

lemma heat0_le_one {t : ℝ} (ht : 0 ≤ t) : heat0 t ≤ 1 := by
  unfold heat0
  have h : ∫ θ in (0 : ℝ)..π, exp (-(2 * t * (1 - cos θ))) ≤ ∫ _ in (0 : ℝ)..π, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on pi_pos.le ((by fun_prop : Continuous fun θ =>
      exp (-(2 * t * (1 - cos θ)))).intervalIntegrable 0 π) intervalIntegrable_const
      fun θ _ => ?_
    rw [exp_le_one_iff]
    have := cos_le_one θ
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  calc 1 / π * ∫ θ in (0 : ℝ)..π, exp (-(2 * t * (1 - cos θ))) ≤ 1 / π * π :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := by field_simp

lemma measurableSet_cubeZeroPi : MeasurableSet U1.cubeZeroPi :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- `∫_{[0,π]³} e^{−t L(x)} dx = (π g(t))³` (product structure of the cube). -/
lemma integral_cube_exp (t : ℝ) :
    ∫ x in U1.cubeZeroPi, exp (-(t * U1.lapSymbol x)) = (π * heat0 t) ^ 3 := by
  have hprod : ∀ x : Fin 3 → ℝ, exp (-(t * U1.lapSymbol x)) =
      ∏ i : Fin 3, exp (-(2 * t * (1 - cos (x i)))) := by
    intro x
    rw [← exp_sum]; congr 1
    unfold U1.lapSymbol; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; ext i; ring
  simp_rw [hprod]
  rw [U1.cubeZeroPi, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_pow (fun s : ℝ => exp (-(2 * t * (1 - cos s)))), Fintype.card_fin]
  congr 1
  unfold heat0
  rw [← mul_assoc, mul_one_div_cancel pi_pos.ne', one_mul,
    intervalIntegral.integral_of_le pi_pos.le, integral_Icc_eq_integral_Ioc]

lemma lapSymbol_pos_of_mem {x : Fin 3 → ℝ} (hx : x ∈ U1.cubeZeroPi) (hx0 : x ≠ 0) :
    0 < U1.lapSymbol x :=
  lt_of_lt_of_le (by have := norm_pos_iff.2 hx0; positivity) (U1.lapSymbol_ge hx)

/-- `∫_0^∞ e^{−tL} dt = 1/L` for `L > 0`. -/
lemma integral_Ioi_exp_neg_mul {L : ℝ} (hL : 0 < L) :
    ∫ t in Ioi (0 : ℝ), exp (-(t * L)) = 1 / L := by
  have h := integral_exp_mul_Ioi (a := -L) (by linarith) 0
  simp only [mul_zero, exp_zero] at h
  rw [show (fun t : ℝ => exp (-(t * L))) = fun t => exp (-L * t) by ext t; ring_nf, h]
  field_simp

lemma integrableOn_Ioi_exp_neg_mul {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun t : ℝ => exp (-(t * L))) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -L) (by linarith) 0
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  ring_nf

/-- **The heat-kernel representation of Watson's integral**:
`v_Cb(0) = ∫_0^∞ g(t)³ dt`, with `g(t) = (1/π) ∫_0^π e^{−2t(1−cos θ)} dθ` (and `g³` integrable on
`(0, ∞)`). -/
theorem vCb0_eq_integral_heat :
    IntegrableOn (fun t => heat0 t ^ 3) (Ioi 0) ∧ U1.vCb0 = ∫ t in Ioi 0, heat0 t ^ 3 := by
  set F : (Fin 3 → ℝ) → ℝ → ENNReal := fun x t => ENNReal.ofReal (exp (-(t * U1.lapSymbol x)))
    with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (by
      have : Continuous fun p : (Fin 3 → ℝ) × ℝ => exp (-(p.2 * U1.lapSymbol p.1)) :=
        (Real.continuous_exp.comp ((continuous_snd.mul (U1.continuous_lapSymbol.comp
          continuous_fst)).neg))
      exact this.measurable)
  -- the inner `t`-integral
  have hinner : ∀ᵐ x ∂(volume.restrict U1.cubeZeroPi),
      ∫⁻ t in Ioi (0 : ℝ), F x t = ENNReal.ofReal (1 / U1.lapSymbol x) := by
    have hnull : ∀ᵐ x ∂(volume.restrict U1.cubeZeroPi), x ≠ (0 : Fin 3 → ℝ) :=
      ae_restrict_of_ae (Measure.ae_ne _ 0)
    filter_upwards [hnull, ae_restrict_mem measurableSet_cubeZeroPi] with x hx0 hx
    have hL := lapSymbol_pos_of_mem hx hx0
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_exp_neg_mul hL)
      (Eventually.of_forall fun t => (exp_pos _).le), integral_Ioi_exp_neg_mul hL]
  -- the inner `x`-integral
  have hcube : ∀ t : ℝ, 0 ≤ t →
      ∫⁻ x in U1.cubeZeroPi, F x t = ENNReal.ofReal ((π * heat0 t) ^ 3) := by
    intro t ht
    have hint : IntegrableOn (fun x => exp (-(t * U1.lapSymbol x))) U1.cubeZeroPi := by
      refine Measure.integrableOn_of_bounded (M := 1) ?_ ?_ ?_
      · rw [U1.volume_cubeZeroPi]; exact ENNReal.ofReal_ne_top
      · exact (Real.continuous_exp.comp ((continuous_const.mul
          U1.continuous_lapSymbol).neg)).aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
        have := U1.lapSymbol_nonneg x
        nlinarith
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => (exp_pos _).le), integral_cube_exp]
  -- Tonelli
  have hswap : ∫⁻ x in U1.cubeZeroPi, ∫⁻ t in Ioi (0 : ℝ), F x t =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in U1.cubeZeroPi, F x t :=
    lintegral_lintegral_swap hFm.aemeasurable
  have hlhs : ∫⁻ x in U1.cubeZeroPi, ∫⁻ t in Ioi (0 : ℝ), F x t =
      ENNReal.ofReal (π ^ 3 * U1.vCb0) := by
    rw [lintegral_congr_ae hinner, U1.vCb0_eq, ← ofReal_integral_eq_lintegral_ofReal
      U1.integrableOn_vCb0_integrand
      (Eventually.of_forall fun x => one_div_nonneg.2 (U1.lapSymbol_nonneg x))]
    congr 1
    field_simp
  have hrhs : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in U1.cubeZeroPi, F x t =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((π * heat0 t) ^ 3) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hcube t (le_of_lt ht))
  have key : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((π * heat0 t) ^ 3) =
      ENNReal.ofReal (π ^ 3 * U1.vCb0) := by rw [← hrhs, ← hswap, hlhs]
  -- integrability and the value
  have hmeas : AEStronglyMeasurable (fun t => (π * heat0 t) ^ 3) (volume.restrict (Ioi 0)) :=
    ((continuous_const.mul continuous_heat0).pow 3).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => (π * heat0 t) ^ 3 :=
    Eventually.of_forall fun t => by have := heat0_nonneg t; positivity
  have hint3 : IntegrableOn (fun t => (π * heat0 t) ^ 3) (Ioi 0) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, key]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ t in Ioi 0, (π * heat0 t) ^ 3 = π ^ 3 * U1.vCb0 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, key, ENNReal.toReal_ofReal]
    have := U1.vCb0_pos; positivity
  have hπ3 : 0 < π ^ 3 := by positivity
  have e : (fun t => heat0 t ^ 3) = fun t => (π * heat0 t) ^ 3 / π ^ 3 := by
    ext t; field_simp
  refine ⟨by rw [e]; exact hint3.div_const _, ?_⟩
  rw [e, integral_div, hval]
  field_simp

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Basic. -/
/-!
# Elementary certified bounds on `exp`, `log`, `π` and `√`

Helper lemmas for the numerical constants of "Area law for three-dimensional U(1) lattice gauge
theory with the Wilson action at every coupling" (§8.2, supplement S1).  Each bound reduces a
statement about `exp`, `log`, `π` or `√` to rational arithmetic, which `norm_num` then checks:

* `exp_le_of_taylor`, `le_exp_of_taylor`: `exp t` for `t = k + x`, `0 ≤ x ≤ 1`, from Mathlib's
  `exp 1 ∈ (2.7182818283, 2.7182818286)` and the Taylor polynomial of `exp x` with remainder
  (`Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`);
* `log_le_of_le_exp`, `le_log_of_exp_le`: bounds on `log` from bounds on `exp`;
* `sqrt_le_of_le_sq` (with Mathlib's `Real.le_sqrt_of_sq_le`): bounds on `√` by squaring.
-/

namespace U1.Numerics

open Real Finset

/-- Upper bound on `exp t` with `t = k + x`, `0 ≤ x ≤ 1`: the Taylor polynomial of degree
`n − 1` of `exp x` plus the remainder `xⁿ (n+1)/(n! n)`, times `2.7182818286ᵏ ≥ eᵏ`. -/
theorem exp_le_of_taylor (t : ℝ) (k n : ℕ) (hx0 : 0 ≤ t - k) (hx1 : t - k ≤ 1) (hn : 0 < n) :
    exp t ≤ 2.7182818286 ^ k * ((∑ m ∈ range n, (t - k) ^ m / m.factorial) +
      (t - k) ^ n * (n + 1) / (n.factorial * n)) := by
  have h1 : exp t = exp 1 ^ k * exp (t - k) := by
    rw [← exp_nat_mul, ← exp_add]; ring_nf
  rw [h1]
  have h2 := exp_bound' hx0 hx1 hn
  have h3 : exp 1 ^ k ≤ 2.7182818286 ^ k :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le k
  have h4 : 0 ≤ exp (t - k) := (exp_pos _).le
  have h5 : (0 : ℝ) ≤ 2.7182818286 ^ k := by positivity
  calc exp 1 ^ k * exp (t - k) ≤ 2.7182818286 ^ k * exp (t - k) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5

/-- Lower bound on `exp t` with `t = k + x`, `x ≥ 0`: the Taylor polynomial of degree `n − 1`
of `exp x` times `2.7182818283ᵏ ≤ eᵏ`. -/
theorem le_exp_of_taylor (t : ℝ) (k n : ℕ) (hx0 : 0 ≤ t - k) :
    2.7182818283 ^ k * (∑ m ∈ range n, (t - k) ^ m / m.factorial) ≤ exp t := by
  have h1 : exp t = exp 1 ^ k * exp (t - k) := by
    rw [← exp_nat_mul, ← exp_add]; ring_nf
  rw [h1]
  have h2 := sum_le_exp_of_nonneg hx0 n
  have h3 : 2.7182818283 ^ k ≤ exp 1 ^ k :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le k
  have h4 : 0 ≤ ∑ m ∈ range n, (t - k) ^ m / m.factorial :=
    sum_nonneg fun m _ => by positivity
  calc 2.7182818283 ^ k * (∑ m ∈ range n, (t - k) ^ m / m.factorial)
      ≤ exp 1 ^ k * (∑ m ∈ range n, (t - k) ^ m / m.factorial) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ exp 1 ^ k * exp (t - k) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `log x ≤ y` from `x ≤ exp y` (for `x > 0`). -/
theorem log_le_of_le_exp {x y : ℝ} (hx : 0 < x) (h : x ≤ exp y) : log x ≤ y := by
  rw [← log_exp y]; exact log_le_log hx h

/-- `y ≤ log x` from `exp y ≤ x`. -/
theorem le_log_of_exp_le {x y : ℝ} (h : exp y ≤ x) : y ≤ log x := by
  rw [← log_exp y]; exact log_le_log (exp_pos y) h

/-- `√x ≤ y` from `x ≤ y²` (for `y ≥ 0`). -/
theorem sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y :=
  (sqrt_le_left hy).mpr h

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Saddle. -/
/-!
# The saddle point `a*(K)` and the function `c_δ^sp(K)/(2K)` (paper §2.3, §S1.1.2 (label
`ssec:D.3`))

Paper: "Area law for three-dimensional U(1) lattice gauge theory with the Wilson action at every
coupling", Lemma 2.6 and supplement §S1.1.2 (label `ssec:D.3`) (`ssec:D.3`).

For `K > e/2` the paper lets `a* = a*(K) > e/2` be the solution of `a* = K log(2a*)` and puts
`c_δ^sp(K) := a*(½ log 2a* − 1) + 1`.  We parametrize by `t = log(2a*) > 1`:
`a* = eᵗ/2` and `K = Kof t := eᵗ/(2t)`, a strictly increasing bijection `(1, ∞) → (e/2, ∞)`
(`Kof_strictMonoOn`, `exists_Kof_eq`).  Then `c_δ^sp(K)/(2K) = Fsp t := t(t−2)/4 + t e^{−t}`
(`csp_div_eq`), and `Fsp' = (t−1)(½ − e^{−t}) > 0` for `t > 1`.  This proves the monotonicity of
`c_δ^sp(K)/(2K)` (Lemma 2.6, §S1.1.2 (label `ssec:D.3`)) without implicit differentiation.

Main results:
* `aStar_spec`, `aStar_unique`: `a*` is the unique solution of `a = K log(2a)` on `(e/2, ∞)`;
* `csp_div_strictMonoOn`: `K ↦ c_δ^sp(K)/(2K)` is strictly increasing on `(e/2, ∞)`;
* `cspCorr_div_strictMonoOn`: so is `(c_δ^sp(K) − 1/(4a*))/(2K)` (the function `γ_T + 14.9662`
  of supplement §S1.4, Lemma 5.12 (label `lem:5.16`));
* `csp_div_ge_log`: `c_δ^sp(K)/(2K) ≥ L(L−2)/4` with `L = log(2K)`, hence
  `tendsto_csp_div_atTop` (the qualitative "take `K` large" path, scoping §3.2).
-/

namespace U1.Numerics

open Real Set Filter Topology

/-- `Kof t = eᵗ/(2t)`: the value of `K` for which `log(2a*(K)) = t` (paper §S1.1.2 (label
`ssec:D.3`)). -/
noncomputable def Kof (t : ℝ) : ℝ := exp t / (2 * t)

/-- `Fsp t = t(t−2)/4 + t e^{−t}`, which equals `c_δ^sp(K)/(2K)` at `t = log(2a*(K))`
(paper §S1.1.2 (label `ssec:D.3`); see `csp_div_eq`). -/
noncomputable def Fsp (t : ℝ) : ℝ := t * (t - 2) / 4 + t * exp (-t)

/-- `Gsp t = Fsp t − t/(2e^{2t})`, which equals `(c_δ^sp(K) − 1/(4a*))/(2K)` at
`t = log(2a*(K))` (paper Lemma 2.6, supplement §S1.4 Lemma 5.12 (label `lem:5.16`); see
`cspCorr_div_eq`). -/
noncomputable def Gsp (t : ℝ) : ℝ := Fsp t - t / (2 * exp (2 * t))

lemma hasDerivAt_Kof {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt Kof (exp t * (t - 1) / (2 * t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h : HasDerivAt (fun t => exp t / (2 * t))
      ((exp t * (2 * t) - exp t * 2) / (2 * t) ^ 2) t :=
    (hasDerivAt_exp t).div h1 (by positivity)
  refine h.congr_deriv ?_
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma hasDerivAt_Fsp (t : ℝ) :
    HasDerivAt Fsp ((t - 1) * (1 / 2 - exp (-t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * (t - 2) / 4) ((1 * (t - 2) + t * 1) / 4) t :=
    ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub_const 2)).div_const 4
  have h3 : HasDerivAt (fun t : ℝ => exp (-t)) (exp (-t) * (-1)) t :=
    (hasDerivAt_neg' t).exp
  have h2 : HasDerivAt (fun t : ℝ => t * exp (-t)) (1 * exp (-t) + t * (exp (-t) * (-1))) t :=
    (hasDerivAt_id' t).mul h3
  exact (h1.add h2).congr_deriv (by ring)

lemma exp_neg_lt_half {t : ℝ} (ht : 1 < t) : exp (-t) < 1 / 2 := by
  have : exp (-t) < exp (-1) := exp_lt_exp.mpr (by linarith)
  exact this.trans exp_neg_one_lt_half

/-- `Kof` is strictly increasing on `[1, ∞)` (its derivative is `eᵗ(t−1)/(2t²)`). -/
theorem Kof_strictMonoOn : StrictMonoOn Kof (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t ht
    exact (hasDerivAt_Kof (by simp at ht; linarith)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hasDerivAt_Kof (by linarith)).deriv]
    have : 0 < t - 1 := by linarith
    positivity

/-- `Fsp` is strictly increasing on `[1, ∞)` (its derivative is `(t−1)(½ − e^{−t})`). -/
theorem Fsp_strictMonoOn : StrictMonoOn Fsp (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t _
    exact (hasDerivAt_Fsp t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hasDerivAt_Fsp t).deriv]
    have h1 : 0 < t - 1 := by linarith
    have h2 : 0 < 1 / 2 - exp (-t) := by linarith [exp_neg_lt_half ht']
    positivity

lemma hasDerivAt_Gsp (t : ℝ) :
    HasDerivAt Gsp ((t - 1) * (1 / 2 - exp (-t)) + (2 * t - 1) / (2 * exp (2 * t))) t := by
  have he1 : HasDerivAt (fun t : ℝ => exp (2 * t)) (exp (2 * t) * (2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).exp
  have he : HasDerivAt (fun t : ℝ => 2 * exp (2 * t)) (2 * (exp (2 * t) * (2 * 1))) t :=
    he1.const_mul 2
  have hq : HasDerivAt (fun t : ℝ => t / (2 * exp (2 * t)))
      ((1 * (2 * exp (2 * t)) - t * (2 * (exp (2 * t) * (2 * 1)))) / (2 * exp (2 * t)) ^ 2) t :=
    (hasDerivAt_id' t).div he (by positivity)
  refine ((hasDerivAt_Fsp t).sub hq).congr_deriv ?_
  have h0 : exp (2 * t) ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

/-- `Gsp` is strictly increasing on `[1, ∞)`. -/
theorem Gsp_strictMonoOn : StrictMonoOn Gsp (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t _
    exact (hasDerivAt_Gsp t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hasDerivAt_Gsp t).deriv]
    have h1 : 0 < t - 1 := by linarith
    have h2 : 0 < 1 / 2 - exp (-t) := by linarith [exp_neg_lt_half ht']
    have h3 : 0 < 2 * t - 1 := by linarith
    positivity

/-! ### `Kof` is a bijection `(1, ∞) → (e/2, ∞)`; the inverse `tStar` -/

lemma Kof_one : Kof 1 = exp 1 / 2 := by simp [Kof]

lemma continuousOn_Kof : ContinuousOn Kof (Ioi 0) := fun _ ht =>
  (hasDerivAt_Kof (ne_of_gt ht)).continuousAt.continuousWithinAt

lemma Kof_pos {t : ℝ} (ht : 0 < t) : 0 < Kof t := by unfold Kof; positivity

/-- `Kof t ≥ t/4` for `t > 0`, from `eᵗ ≥ t²/2`. -/
lemma Kof_ge_quarter {t : ℝ} (ht : 0 < t) : t / 4 ≤ Kof t := by
  unfold Kof
  rw [le_div_iff₀ (by positivity)]
  nlinarith [quadratic_le_exp_of_nonneg ht.le]

/-- Every `K > e/2` is `Kof t` for some `t > 1` (intermediate value theorem). -/
theorem exists_Kof_eq {K : ℝ} (hK : exp 1 / 2 < K) : ∃ t ∈ Ioi (1 : ℝ), Kof t = K := by
  have hK0 : 0 < K := lt_trans (by positivity) hK
  set T := max (4 * K) 2 with hT
  have hT1 : 1 ≤ T := le_trans (by norm_num) (le_max_right _ _)
  have hKT : K ≤ Kof T := by
    have := Kof_ge_quarter (show 0 < T by linarith)
    have : 4 * K ≤ T := le_max_left _ _
    linarith
  have hcont : ContinuousOn Kof (Icc 1 T) :=
    continuousOn_Kof.mono (fun x hx => lt_of_lt_of_le one_pos hx.1)
  obtain ⟨t, ht, htK⟩ := intermediate_value_Icc hT1 hcont ⟨by rw [Kof_one]; exact hK.le, hKT⟩
  refine ⟨t, ?_, htK⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; rw [Kof_one] at htK; linarith
  · exact h

/-- `tStar K` is the unique `t > 1` with `Kof t = K` (for `K > e/2`); it equals `log(2a*(K))`. -/
noncomputable def tStar (K : ℝ) : ℝ := Function.invFunOn Kof (Ioi 1) K

lemma tStar_spec {K : ℝ} (hK : exp 1 / 2 < K) : 1 < tStar K ∧ Kof (tStar K) = K :=
  Function.invFunOn_pos (exists_Kof_eq hK)

lemma one_lt_tStar {K : ℝ} (hK : exp 1 / 2 < K) : 1 < tStar K := (tStar_spec hK).1

lemma Kof_tStar {K : ℝ} (hK : exp 1 / 2 < K) : Kof (tStar K) = K := (tStar_spec hK).2

lemma exp_div_two_lt_Kof {t : ℝ} (ht : 1 < t) : exp 1 / 2 < Kof t := by
  rw [← Kof_one]; exact Kof_strictMonoOn (le_refl (1 : ℝ)) (le_of_lt ht) ht

lemma tStar_Kof {t : ℝ} (ht : 1 < t) : tStar (Kof t) = t := by
  have h := tStar_spec (exp_div_two_lt_Kof ht)
  exact Kof_strictMonoOn.injOn (le_of_lt h.1) (le_of_lt ht) h.2

/-- For `t ≥ 1` and `K > e/2`: `t ≤ tStar K ↔ Kof t ≤ K`. -/
theorem le_tStar_iff {t K : ℝ} (ht : 1 ≤ t) (hK : exp 1 / 2 < K) :
    t ≤ tStar K ↔ Kof t ≤ K := by
  have h := tStar_spec hK
  constructor
  · intro h'
    rw [← h.2]; exact Kof_strictMonoOn.monotoneOn ht (le_of_lt h.1) h'
  · intro h'
    by_contra hc
    push Not at hc
    have := Kof_strictMonoOn (le_of_lt h.1) ht hc
    rw [h.2] at this; linarith

/-- For `t ≥ 1` and `K > e/2`: `tStar K ≤ t ↔ K ≤ Kof t`. -/
theorem tStar_le_iff {t K : ℝ} (ht : 1 ≤ t) (hK : exp 1 / 2 < K) :
    tStar K ≤ t ↔ K ≤ Kof t := by
  have h := tStar_spec hK
  constructor
  · intro h'
    rw [← h.2]; exact Kof_strictMonoOn.monotoneOn (le_of_lt h.1) ht h'
  · intro h'
    by_contra hc
    push Not at hc
    have := Kof_strictMonoOn ht (le_of_lt h.1) hc
    rw [h.2] at this; linarith

theorem tStar_strictMonoOn : StrictMonoOn tStar (Ioi (exp 1 / 2)) := by
  intro K₁ hK₁ K₂ hK₂ h
  by_contra hc
  push Not at hc
  have := (tStar_le_iff (le_of_lt (one_lt_tStar hK₁)) hK₂).mp hc
  rw [Kof_tStar hK₁] at this; linarith

/-! ### The saddle point `a*` and `c_δ^sp` -/

/-- The saddle point `a*(K)` of paper §2.3: the solution of `a* = K log(2a*)` on `(e/2, ∞)`
(for `K > e/2`; see `aStar_spec`, `aStar_unique`). -/
noncomputable def aStar (K : ℝ) : ℝ := exp (tStar K) / 2

lemma log_two_aStar (K : ℝ) : log (2 * aStar K) = tStar K := by
  simp [aStar, mul_div_cancel₀]

/-- Paper §2.3: `a* > e/2` and `a* = K log(2a*)`. -/
theorem aStar_spec {K : ℝ} (hK : exp 1 / 2 < K) :
    exp 1 / 2 < aStar K ∧ aStar K = K * log (2 * aStar K) := by
  have h := tStar_spec hK
  refine ⟨?_, ?_⟩
  · unfold aStar
    have := exp_lt_exp.mpr h.1
    linarith
  · rw [log_two_aStar]
    unfold aStar
    obtain ⟨ht1, hKt⟩ := h
    set t := tStar K with htdef
    clear_value t
    have ht0 : 0 < t := by linarith
    rw [← hKt]
    unfold Kof
    field_simp

/-- Paper §2.3: the solution of `a = K log(2a)` is unique on `(e/2, ∞)`. -/
theorem aStar_unique {K a : ℝ} (ha : exp 1 / 2 < a) (h : a = K * log (2 * a)) :
    a = aStar K := by
  have ha0 : 0 < a := lt_trans (by positivity) ha
  set t := log (2 * a) with ht
  have ht1 : 1 < t := by
    rw [ht, ← log_exp 1]
    exact log_lt_log (by positivity) (by linarith)
  have hea : exp t = 2 * a := by rw [ht, exp_log (by positivity)]
  have hK : K = Kof t := by
    unfold Kof
    rw [hea]
    have : t ≠ 0 := by linarith
    field_simp
    linarith
  have := tStar_Kof ht1
  rw [← hK] at this
  unfold aStar
  rw [this, hea]
  ring

lemma one_lt_aStar {K : ℝ} (hK : exp 1 / 2 < K) : 1 < aStar K := by
  have := (aStar_spec hK).1
  have : (2 : ℝ) < exp 1 := exp_one_gt_two
  linarith

lemma lt_aStar {K : ℝ} (hK : exp 1 / 2 < K) : K < aStar K := by
  have h := aStar_spec hK
  have hK0 : 0 < K := lt_trans (by positivity) hK
  have : 1 < log (2 * aStar K) := by rw [log_two_aStar]; exact one_lt_tStar hK
  nlinarith

/-- `c_δ^sp(K) := a*(½ log 2a* − 1) + 1` (paper §2.3, (S1.1) (label `eq:D.csp`)). -/
noncomputable def csp (K : ℝ) : ℝ := aStar K * (log (2 * aStar K) / 2 - 1) + 1

/-- `c_δ^sp(K)/(2K) = Fsp (log 2a*)`. -/
theorem csp_div_eq {K : ℝ} (hK : exp 1 / 2 < K) : csp K / (2 * K) = Fsp (tStar K) := by
  obtain ⟨ht1, hKt⟩ := tStar_spec hK
  unfold csp Fsp aStar
  rw [show log (2 * (exp (tStar K) / 2)) = tStar K by simp [mul_div_cancel₀]]
  set t := tStar K with htdef
  clear_value t
  have ht0 : 0 < t := by linarith
  rw [← hKt]
  unfold Kof
  rw [exp_neg]
  field_simp
  ring

/-- Paper Lemma 2.6 / §S1.1.2 (label `ssec:D.3`): `K ↦ c_δ^sp(K)/(2K)` is strictly increasing on
`(e/2, ∞)`. -/
theorem csp_div_strictMonoOn : StrictMonoOn (fun K => csp K / (2 * K)) (Ioi (exp 1 / 2)) := by
  intro K₁ hK₁ K₂ hK₂ h
  simp only
  rw [csp_div_eq hK₁, csp_div_eq hK₂]
  exact Fsp_strictMonoOn (le_of_lt (one_lt_tStar hK₁)) (le_of_lt (one_lt_tStar hK₂))
    (tStar_strictMonoOn hK₁ hK₂ h)

/-- `c_δ^sp(K) − 1/(4a*)`, the exponent rate of (2.4) (label `eq:2.cdelta`) (paper Lemma 2.6). -/
noncomputable def cspCorr (K : ℝ) : ℝ := csp K - 1 / (4 * aStar K)

/-- `(c_δ^sp(K) − 1/(4a*))/(2K) = Gsp (log 2a*)`. -/
theorem cspCorr_div_eq {K : ℝ} (hK : exp 1 / 2 < K) :
    cspCorr K / (2 * K) = Gsp (tStar K) := by
  unfold cspCorr Gsp
  rw [sub_div, csp_div_eq hK]
  congr 1
  obtain ⟨ht1, hKt⟩ := tStar_spec hK
  unfold aStar
  set t := tStar K with htdef
  clear_value t
  have ht0 : 0 < t := by linarith
  rw [← hKt]
  unfold Kof
  rw [show exp (2 * t) = exp t * exp t by rw [← exp_add]; ring_nf]
  field_simp
  norm_num

/-- Supplement §S1.4 (Lemma 5.12 (label `lem:5.16`)):
`γ_T(K) + 14.9662 = (c_δ^sp(K) − 1/(4a*))/(2K)` is strictly
increasing in `K` on `(e/2, ∞)`. -/
theorem cspCorr_div_strictMonoOn :
    StrictMonoOn (fun K => cspCorr K / (2 * K)) (Ioi (exp 1 / 2)) := by
  intro K₁ hK₁ K₂ hK₂ h
  simp only
  rw [cspCorr_div_eq hK₁, cspCorr_div_eq hK₂]
  exact Gsp_strictMonoOn (le_of_lt (one_lt_tStar hK₁)) (le_of_lt (one_lt_tStar hK₂))
    (tStar_strictMonoOn hK₁ hK₂ h)

/-! ### Growth: the qualitative path -/

lemma Fsp_ge (t : ℝ) (ht : 0 ≤ t) : t * (t - 2) / 4 ≤ Fsp t := by
  unfold Fsp; have := exp_pos (-t); nlinarith

lemma Gsp_ge (t : ℝ) (ht : 0 ≤ t) : t * (t - 2) / 4 ≤ Gsp t := by
  unfold Gsp Fsp
  have h1 : exp (-t) * exp (2 * t) = exp t := by rw [← exp_add]; ring_nf
  have h2 : 1 ≤ exp t := one_le_exp ht
  have h3 : 0 < exp (2 * t) := exp_pos _
  have : t / (2 * exp (2 * t)) ≤ t * exp (-t) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

lemma log_two_mul_le_tStar {K : ℝ} (hK : exp 1 / 2 < K) : log (2 * K) ≤ tStar K := by
  have hK0 : 0 < K := lt_trans (by positivity) hK
  have hL1 : 1 ≤ log (2 * K) := by
    rw [← log_exp 1]; exact log_le_log (by positivity) (by linarith)
  rw [le_tStar_iff hL1 hK]
  unfold Kof
  rw [exp_log (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- `c_δ^sp(K)/(2K) ≥ L(L−2)/4` with `L = log(2K)` (for `K > e/2`). -/
theorem csp_div_ge_log {K : ℝ} (hK : exp 1 / 2 < K) :
    log (2 * K) * (log (2 * K) - 2) / 4 ≤ csp K / (2 * K) := by
  rw [csp_div_eq hK]
  have h1 := log_two_mul_le_tStar hK
  have hK0 : 0 < K := lt_trans (by positivity) hK
  have hL1 : 1 ≤ log (2 * K) := by
    rw [← log_exp 1]; exact log_le_log (by positivity) (by linarith)
  have h2 := Fsp_ge (tStar K) (by linarith)
  nlinarith

/-- `(c_δ^sp(K) − 1/(4a*))/(2K) ≥ L(L−2)/4` with `L = log(2K)` (for `K > e/2`). -/
theorem cspCorr_div_ge_log {K : ℝ} (hK : exp 1 / 2 < K) :
    log (2 * K) * (log (2 * K) - 2) / 4 ≤ cspCorr K / (2 * K) := by
  rw [cspCorr_div_eq hK]
  have h1 := log_two_mul_le_tStar hK
  have hK0 : 0 < K := lt_trans (by positivity) hK
  have hL1 : 1 ≤ log (2 * K) := by
    rw [← log_exp 1]; exact log_le_log (by positivity) (by linarith)
  have h2 := Gsp_ge (tStar K) (by linarith)
  nlinarith

/-- For every `M` there is an explicit `K₀ > e/2` beyond which `(c_δ^sp(K) − 1/(4a*))/(2K) ≥ M`.
This is the "take `K` large" path of the qualitative theorem (scoping §3.2). -/
theorem exists_cspCorr_div_ge (M : ℝ) :
    ∃ K₀, exp 1 / 2 < K₀ ∧ ∀ K, K₀ ≤ K → M ≤ cspCorr K / (2 * K) := by
  set L := 2 + 2 * Real.sqrt (max M 0) with hL
  refine ⟨exp L / 2, ?_, ?_⟩
  · have : 1 < L := by have := Real.sqrt_nonneg (max M 0); linarith
    have := exp_lt_exp.mpr this
    linarith
  · intro K hK
    have hL2 : 2 ≤ L := by have := Real.sqrt_nonneg (max M 0); linarith
    have hK' : exp 1 / 2 < K := by
      have := exp_lt_exp.mpr (show (1 : ℝ) < L by linarith)
      linarith
    have hK0 : 0 < K := lt_trans (by positivity) hK'
    have h := cspCorr_div_ge_log hK'
    have hlog : L ≤ log (2 * K) := by
      rw [← log_exp L]; exact log_le_log (exp_pos L) (by linarith)
    have hs := Real.sq_sqrt (le_max_right M 0)
    have hsn := Real.sqrt_nonneg (max M 0)
    have hM : M ≤ max M 0 := le_max_left _ _
    nlinarith

theorem tendsto_cspCorr_div_atTop : Tendsto (fun K => cspCorr K / (2 * K)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨K₀, -, h⟩ := exists_cspCorr_div_ge M
  exact ⟨K₀, h⟩

end U1.Numerics
end


section
/- Upstream module U1.Numerics.KStar. -/
/-!
# The threshold `K* = 377.38` (paper Lemma 2.6, supplement §S1.1.2 (label `ssec:D.3`))

All values of `c_δ^sp(K)/(2K)` quoted in Lemma 2.6 and §S1.1.2 (label `ssec:D.3`) are certified here
from the
parametrization `c_δ^sp(K)/(2K) = Fsp(t*(K))`, `K = eᵗ/(2t)` of `U1.Numerics.Saddle`:
`t*(K)` is bracketed by two rationals `t₁ ≤ t*(K) ≤ t₂` (via `Kof t₁ ≤ K ≤ Kof t₂`, i.e. by
bounds on `exp tᵢ`), and `Fsp` is increasing.  Every bound on `exp` comes from
`U1.Numerics.exp_le_of_taylor` / `le_exp_of_taylor` and is checked by `norm_num`.

Main results:
* `csp_div_ge_of_Kstar_le`, `cspCorr_div_ge_of_Kstar_le`: for `K ≥ 377.38`,
  `c_δ^sp(K)/(2K) ≥ 14.9663` and even `(c_δ^sp(K) − 1/(4a*))/(2K) ≥ 14.9663` (Lemma 2.6);
* `csp_div_root_unique`, `csp_div_eq_root_mem`: `c_δ^sp(K)/(2K) = 14.9662` has a unique root
  `K ∈ (e/2, ∞)`, and it lies in `[377.36345, 377.36355]` ("`377.3635`", Lemma 2.6);
* `cspCorr_div_eq_root_mem`: the same for `γ_T(K) = 0` (supplement §S1.4, Lemma 5.12 (label
`lem:5.16`));
* `csp_div_Kstar`, `aStar_Kstar`, `inv_eight_K_aStar_lt`: the values at `K*` in §S1.1.2 (label
`ssec:D.3`);
* `csp_div_at_1000`, `csp_div_at_3000`, `csp_div_at_10000`: the table of margins in §S1.1.2 (label
`ssec:D.3`);
* `csp_div_Kstar_lt_rounded`, `csp_div_eq_rounded_root_mem`: rounding the Debye exponent up to
  `2.4944` would give the threshold `14.9664`, whose root `≈ 377.3807` exceeds `K*` (§S1.1.2 (label
`ssec:D.3`)).
-/

namespace U1.Numerics

open Real Set

lemma half_exp_one_lt {K : ℝ} (hK : 2 ≤ K) : exp 1 / 2 < K := by
  have := exp_one_lt_d9; linarith

/-- `t ≤ t*(K)` from `eᵗ ≤ 2Kt`. -/
lemma le_tStar_of_exp_le {K t : ℝ} (ht : 1 ≤ t) (hK : exp 1 / 2 < K) (h : exp t ≤ 2 * K * t) :
    t ≤ tStar K := by
  rw [le_tStar_iff ht hK]
  unfold Kof
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `t*(K) ≤ t` from `2Kt ≤ eᵗ`. -/
lemma tStar_le_of_le_exp {K t : ℝ} (ht : 1 ≤ t) (hK : exp 1 / 2 < K) (h : 2 * K * t ≤ exp t) :
    tStar K ≤ t := by
  rw [tStar_le_iff ht hK]
  unfold Kof
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma Fsp_ge_of {t E c : ℝ} (ht : 0 ≤ t) (hE : exp t ≤ E) (h : c ≤ t * (t - 2) / 4 + t / E) :
    c ≤ Fsp t := by
  unfold Fsp
  rw [exp_neg]
  have : t / E ≤ t * (exp t)⁻¹ := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left ht (exp_pos t) hE
  linarith

lemma Fsp_le_of {t E c : ℝ} (ht : 0 ≤ t) (hE0 : 0 < E) (hE : E ≤ exp t)
    (h : t * (t - 2) / 4 + t / E ≤ c) : Fsp t ≤ c := by
  unfold Fsp
  rw [exp_neg]
  have : t * (exp t)⁻¹ ≤ t / E := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left ht hE0 hE
  linarith

lemma Gsp_ge_of {t E E' c : ℝ} (ht : 0 ≤ t) (hE'0 : 0 < E') (hE' : E' ≤ exp t)
    (hE : exp t ≤ E) (h : c ≤ t * (t - 2) / 4 + t / E - t / (2 * E' ^ 2)) : c ≤ Gsp t := by
  unfold Gsp
  have h1 := Fsp_ge_of ht hE (le_refl (t * (t - 2) / 4 + t / E))
  have h2 : exp (2 * t) = exp t ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have h3 : t / (2 * exp (2 * t)) ≤ t / (2 * E' ^ 2) := by
    rw [h2]
    apply div_le_div_of_nonneg_left ht (by positivity)
    have := pow_le_pow_left₀ hE'0.le hE' 2
    linarith
  linarith

lemma Gsp_le_of {t E E' c : ℝ} (ht : 0 ≤ t) (hE'0 : 0 < E') (hE' : E' ≤ exp t)
    (hE : exp t ≤ E) (h : t * (t - 2) / 4 + t / E' - t / (2 * E ^ 2) ≤ c) : Gsp t ≤ c := by
  unfold Gsp
  have h1 := Fsp_le_of ht hE'0 hE' (le_refl (t * (t - 2) / 4 + t / E'))
  have h2 : exp (2 * t) = exp t ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have h3 : t / (2 * E ^ 2) ≤ t / (2 * exp (2 * t)) := by
    rw [h2]
    apply div_le_div_of_nonneg_left ht (by positivity)
    have := pow_le_pow_left₀ (exp_pos t).le hE 2
    linarith
  linarith

/-! ### Certified values of `exp` at the bracketing points -/

-- t0: exp 8.80128 = 6642.7412756981893597
lemma exp_le_t0 : exp 8.80128 ≤ 6642.7413 := by
  refine (exp_le_of_taylor 8.80128 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_t0 : 6642.74125 ≤ exp 8.80128 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80128 8 18 (by norm_num))

-- r1: exp 8.80124983 = 6642.5408672170786844
lemma exp_le_r1 : exp 8.80124983 ≤ 6642.54089 := by
  refine (exp_le_of_taylor 8.80124983 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_r1 : 6642.54084 ≤ exp 8.80124983 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80124983 8 18 (by norm_num))

-- r2: exp 8.80124995 = 6642.5416643220305767
lemma exp_le_r2 : exp 8.80124995 ≤ 6642.54169 := by
  refine (exp_le_of_taylor 8.80124995 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_r2 : 6642.54164 ≤ exp 8.80124995 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80124995 8 18 (by norm_num))

-- g1: exp 8.80124987 = 6642.5411329187186871
lemma exp_le_g1 : exp 8.80124987 ≤ 6642.54116 := by
  refine (exp_le_of_taylor 8.80124987 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_g1 : 6642.54111 ≤ exp 8.80124987 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80124987 8 18 (by norm_num))

-- kl: exp 8.801299 = 6642.8674889814500194
lemma exp_le_kl : exp 8.801299 ≤ 6642.86751 := by
  refine (exp_le_of_taylor 8.801299 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_kl : 6642.86746 ≤ exp 8.801299 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.801299 8 18 (by norm_num))

-- ku: exp 8.8013 = 6642.8741318522604357
lemma exp_le_ku : exp 8.8013 ≤ 6642.87416 := by
  refine (exp_le_of_taylor 8.8013 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_ku : 6642.87411 ≤ exp 8.8013 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.8013 8 18 (by norm_num))

-- q1: exp 8.80130114 = 6642.8817047330872885
lemma exp_le_q1 : exp 8.80130114 ≤ 6642.88173 := by
  refine (exp_le_of_taylor 8.80130114 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_q1 : 6642.88168 ≤ exp 8.80130114 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80130114 8 18 (by norm_num))

-- q2: exp 8.80130129 = 6642.8827011654177309
lemma exp_le_q2 : exp 8.80130129 ≤ 6642.88273 := by
  refine (exp_le_of_taylor 8.80130129 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_q2 : 6642.88268 ≤ exp 8.80130129 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80130129 8 18 (by norm_num))

-- k1l: exp 9.892698523 = 19785.379265870800861
lemma exp_le_k1l : exp 9.892698523 ≤ 19785.37933 := by
  refine (exp_le_of_taylor 9.892698523 9 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_k1l : 19785.3792 ≤ exp 9.892698523 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 9.892698523 9 18 (by norm_num))

-- k1u: exp 9.892700523 = 19785.418836668903387
lemma exp_le_k1u : exp 9.892700523 ≤ 19785.4189 := by
  refine (exp_le_of_taylor 9.892700523 9 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_k1u : 19785.41877 ≤ exp 9.892700523 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 9.892700523 9 18 (by norm_num))

-- k3l: exp 11.10709822 = 66642.528580104987936
lemma exp_le_k3l : exp 11.10709822 ≤ 66642.52879 := by
  refine (exp_le_of_taylor 11.10709822 11 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_k3l : 66642.52838 ≤ exp 11.10709822 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 11.10709822 11 18 (by norm_num))

-- k3u: exp 11.10710022 = 66642.661865295433292
lemma exp_le_k3u : exp 11.10710022 ≤ 66642.66207 := by
  refine (exp_le_of_taylor 11.10710022 11 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_k3u : 66642.66166 ≤ exp 11.10710022 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 11.10710022 11 18 (by norm_num))

-- k4l: exp 12.4230394 = 248460.56008719650683
lemma exp_le_k4l : exp 12.4230394 ≤ 248460.56084 := by
  refine (exp_le_of_taylor 12.4230394 12 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_k4l : 248460.55934 ≤ exp 12.4230394 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 12.4230394 12 18 (by norm_num))

-- k4u: exp 12.4230414 = 248461.05700881360267
lemma exp_le_k4u : exp 12.4230414 ≤ 248461.05776 := by
  refine (exp_le_of_taylor 12.4230414 12 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_ge_k4u : 248461.05626 ≤ exp 12.4230414 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 12.4230414 12 18 (by norm_num))


/-! ### `K ≥ K*` gives `c_δ^sp(K)/(2K) ≥ 14.9663` -/

lemma continuousOn_Fsp (s : Set ℝ) : ContinuousOn Fsp s := fun t _ =>
  (hasDerivAt_Fsp t).continuousAt.continuousWithinAt

lemma continuousOn_Gsp (s : Set ℝ) : ContinuousOn Gsp s := fun t _ =>
  (hasDerivAt_Gsp t).continuousAt.continuousWithinAt

lemma tStar_ge_t0 {K : ℝ} (hK : 377.38 ≤ K) : (8.80128 : ℝ) ≤ tStar K :=
  le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by linarith))
    (by have := exp_le_t0; linarith)

/-- Paper Lemma 2.6 (§S1.1.1 (label `ssec:D.1`) item 15, §S1.1.2 (label `ssec:D.3`)): for
`K ≥ K* = 377.38`,
`c_δ^sp(K)/(2K) ≥ 14.9663`. -/
theorem csp_div_ge_of_Kstar_le {K : ℝ} (hK : 377.38 ≤ K) : 14.9663 ≤ csp K / (2 * K) := by
  rw [csp_div_eq (half_exp_one_lt (by linarith))]
  calc (14.9663 : ℝ) ≤ Fsp 8.80128 := Fsp_ge_of (by norm_num) exp_le_t0 (by norm_num)
    _ ≤ Fsp (tStar K) :=
      Fsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith [tStar_ge_t0 hK])
        (tStar_ge_t0 hK)

/-- Supplement §S1.4 (Lemma 5.12 (label `lem:5.16`)) and Lemma 2.6: for `K ≥ K* = 377.38` even the
corrected rate
satisfies `(c_δ^sp(K) − 1/(4a*))/(2K) ≥ 14.9663`, i.e. `γ_T(K) ≥ 10⁻⁴`. -/
theorem cspCorr_div_ge_of_Kstar_le {K : ℝ} (hK : 377.38 ≤ K) :
    14.9663 ≤ cspCorr K / (2 * K) := by
  rw [cspCorr_div_eq (half_exp_one_lt (by linarith))]
  calc (14.9663 : ℝ) ≤ Gsp 8.80128 :=
        Gsp_ge_of (by norm_num) (by norm_num) exp_ge_t0 exp_le_t0 (by norm_num)
    _ ≤ Gsp (tStar K) :=
      Gsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith [tStar_ge_t0 hK])
        (tStar_ge_t0 hK)

/-! ### The root `377.3635` of `c_δ^sp(K)/(2K) = 14.9662` -/

/-- Paper Lemma 2.6: if `c_δ^sp(K)/(2K) = 14.9662` (with `K > e/2`), then
`K ∈ [377.36345, 377.36355]`, i.e. `K = 377.3635` to the digits shown. -/
theorem csp_div_eq_root_mem {K : ℝ} (hK : exp 1 / 2 < K) (h : csp K / (2 * K) = 14.9662) :
    377.36345 ≤ K ∧ K ≤ 377.36355 := by
  rw [csp_div_eq hK] at h
  have h1 := one_lt_tStar hK
  constructor
  · by_contra hc
    push Not at hc
    have ht : tStar K < 8.80124983 := by
      by_contra hc2
      push Not at hc2
      have h3 := (le_tStar_iff (by norm_num) hK).mp hc2
      have h4 : (377.36345 : ℝ) ≤ Kof 8.80124983 := by
        unfold Kof; rw [le_div_iff₀ (by norm_num)]; linarith [exp_ge_r1]
      linarith
    have h2 := Fsp_strictMonoOn (le_of_lt h1) (by norm_num) ht
    have h3 : Fsp 8.80124983 ≤ 14.9662 :=
      Fsp_le_of (by norm_num) (by norm_num) exp_ge_r1 (by norm_num)
    linarith
  · by_contra hc
    push Not at hc
    have ht : 8.80124995 < tStar K := by
      by_contra hc2
      push Not at hc2
      have h3 := (tStar_le_iff (by norm_num) hK).mp hc2
      have h4 : Kof 8.80124995 ≤ 377.36355 := by
        unfold Kof; rw [div_le_iff₀ (by norm_num)]; linarith [exp_le_r2]
      linarith
    have h2 := Fsp_strictMonoOn (by norm_num) (le_of_lt h1) ht
    have h3 : 14.9662 ≤ Fsp 8.80124995 := Fsp_ge_of (by norm_num) exp_le_r2 (by norm_num)
    linarith

/-- Paper Lemma 2.6: `c_δ^sp(K)/(2K) = 14.9662` has exactly one root `K ∈ (e/2, ∞)`. -/
theorem csp_div_root_unique : ∃! K, exp 1 / 2 < K ∧ csp K / (2 * K) = 14.9662 := by
  have hmem : (14.9662 : ℝ) ∈ Icc (Fsp 8.80124983) (Fsp 8.80124995) :=
    ⟨Fsp_le_of (by norm_num) (by norm_num) exp_ge_r1 (by norm_num),
     Fsp_ge_of (by norm_num) exp_le_r2 (by norm_num)⟩
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc (show (8.80124983 : ℝ) ≤ 8.80124995 by norm_num)
    (continuousOn_Fsp _) hmem
  have ht1 : 1 < t := by linarith [ht.1]
  refine ⟨Kof t, ⟨exp_div_two_lt_Kof ht1, ?_⟩, ?_⟩
  · rw [csp_div_eq (exp_div_two_lt_Kof ht1), tStar_Kof ht1]; exact hFt
  · rintro K' ⟨hK', hK'eq⟩
    have hKt : exp 1 / 2 < Kof t := exp_div_two_lt_Kof ht1
    refine csp_div_strictMonoOn.injOn hK' hKt ?_
    show csp K' / (2 * K') = csp (Kof t) / (2 * Kof t)
    rw [hK'eq, csp_div_eq hKt, tStar_Kof ht1, hFt]

/-- Supplement §S1.4 (Lemma 5.12 (label `lem:5.16`)):
`γ_T(K) := (c_δ^sp(K) − 1/(4a*))/(2K) − 14.9662` vanishes only
at `K ∈ [377.36345, 377.36355]` ("`377.3635` to the digits shown"; §S1.1.2 (label `ssec:D.3`) gives
`377.363533`). -/
theorem cspCorr_div_eq_root_mem {K : ℝ} (hK : exp 1 / 2 < K)
    (h : cspCorr K / (2 * K) = 14.9662) : 377.36345 ≤ K ∧ K ≤ 377.36355 := by
  rw [cspCorr_div_eq hK] at h
  have h1 := one_lt_tStar hK
  constructor
  · by_contra hc
    push Not at hc
    have ht : tStar K < 8.80124987 := by
      by_contra hc2
      push Not at hc2
      have h3 := (le_tStar_iff (by norm_num) hK).mp hc2
      have h4 : (377.36345 : ℝ) ≤ Kof 8.80124987 := by
        unfold Kof; rw [le_div_iff₀ (by norm_num)]; linarith [exp_ge_g1]
      linarith
    have h2 := Gsp_strictMonoOn (le_of_lt h1) (by norm_num) ht
    have h3 : Gsp 8.80124987 ≤ 14.9662 :=
      Gsp_le_of (by norm_num) (by norm_num) exp_ge_g1 exp_le_g1 (by norm_num)
    linarith
  · by_contra hc
    push Not at hc
    have ht : 8.80124995 < tStar K := by
      by_contra hc2
      push Not at hc2
      have h3 := (tStar_le_iff (by norm_num) hK).mp hc2
      have h4 : Kof 8.80124995 ≤ 377.36355 := by
        unfold Kof; rw [div_le_iff₀ (by norm_num)]; linarith [exp_le_r2]
      linarith
    have h2 := Gsp_strictMonoOn (by norm_num) (le_of_lt h1) ht
    have h3 : 14.9662 ≤ Gsp 8.80124995 :=
      Gsp_ge_of (by norm_num) (by norm_num) exp_ge_r2 exp_le_r2 (by norm_num)
    linarith

/-! ### Values at `K* = 377.38` (§S1.1.2 (label `ssec:D.3`)) -/

/-- `log(2a*(K*)) ∈ [8.801299, 8.8013]`. -/
theorem tStar_Kstar : 8.801299 ≤ tStar 377.38 ∧ tStar 377.38 ≤ 8.8013 :=
  ⟨le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by norm_num))
      (by have := exp_le_kl; linarith),
   tStar_le_of_le_exp (by norm_num) (half_exp_one_lt (by norm_num))
      (by have := exp_ge_ku; linarith)⟩

/-- Supplement §S1.1.2 (label `ssec:D.3`): `c_δ^sp(K*)/(2K*) = 14.96639…` (we prove
`∈ [14.96639, 14.9664)`; the
table of §S1.1.2 (label `ssec:D.3`) shows `14.9664`, and the margin `1.9·10⁻⁴` over `14.9662`). -/
theorem csp_div_Kstar :
    14.96639 ≤ csp 377.38 / (2 * 377.38) ∧ csp 377.38 / (2 * 377.38) < 14.9664 := by
  have hK : exp 1 / 2 < (377.38 : ℝ) := half_exp_one_lt (by norm_num)
  rw [csp_div_eq hK]
  obtain ⟨h1, h2⟩ := tStar_Kstar
  have hm := Fsp_strictMonoOn.monotoneOn (s := Ici 1)
  constructor
  · calc (14.96639 : ℝ) ≤ Fsp 8.801299 := Fsp_ge_of (by norm_num) exp_le_kl (by norm_num)
      _ ≤ Fsp (tStar 377.38) := hm (by norm_num) (by simp; linarith) h1
  · calc Fsp (tStar 377.38) ≤ Fsp 8.8013 := hm (by simp; linarith) (by norm_num) h2
      _ < 14.9664 := by
        have : Fsp 8.8013 ≤ 14.96639535 :=
          Fsp_le_of (by norm_num) (by norm_num) exp_ge_ku (by norm_num)
        linarith

/-- Supplement §S1.1.2 (label `ssec:D.3`): `a*(K*) = 3321.43…` (we prove `∈ [3321.43, 3321.44]`). -/
theorem aStar_Kstar : 3321.43 ≤ aStar 377.38 ∧ aStar 377.38 ≤ 3321.44 := by
  obtain ⟨h1, h2⟩ := tStar_Kstar
  unfold aStar
  constructor
  · have := exp_le_exp.mpr h1; linarith [exp_ge_kl]
  · have := exp_le_exp.mpr h2; linarith [exp_le_ku]

/-- Supplement §S1.1.2 (label `ssec:D.3`): `1/(4a*) = 7.5·10⁻⁵` at `K*` (we prove
`∈ [7.52·10⁻⁵, 7.53·10⁻⁵]`). -/
theorem inv_four_aStar_Kstar :
    7.52e-5 ≤ 1 / (4 * aStar 377.38) ∧ 1 / (4 * aStar 377.38) ≤ 7.53e-5 := by
  obtain ⟨h1, h2⟩ := aStar_Kstar
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith
  · rw [div_le_iff₀ (by linarith)]; nlinarith

lemma aStar_monotoneOn {K₁ K₂ : ℝ} (h1 : exp 1 / 2 < K₁) (h : K₁ ≤ K₂) :
    aStar K₁ ≤ aStar K₂ := by
  unfold aStar
  have h2 : exp 1 / 2 < K₂ := lt_of_lt_of_le h1 h
  have : tStar K₁ ≤ tStar K₂ := tStar_strictMonoOn.monotoneOn h1 h2 h
  have := exp_le_exp.mpr this
  linarith

/-- Paper Lemma 2.6: `1/(8Ka*) < 10⁻⁷` for `K ≥ K*` (§S1.1.2 (label `ssec:D.3`): `9.97·10⁻⁸` at
`K*`). -/
theorem inv_eight_K_aStar_lt {K : ℝ} (hK : 377.38 ≤ K) : 1 / (8 * K * aStar K) < 1e-7 := by
  have h1 : (3321.43 : ℝ) ≤ aStar K :=
    aStar_Kstar.1.trans (aStar_monotoneOn (half_exp_one_lt (by norm_num)) hK)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Supplement §S1.1.2 (label `ssec:D.3`): `1/(8K*a*) = 9.97·10⁻⁸` (we prove
`∈ [9.97·10⁻⁸, 9.98·10⁻⁸]`). -/
theorem inv_eight_K_aStar_Kstar :
    9.97e-8 ≤ 1 / (8 * 377.38 * aStar 377.38) ∧ 1 / (8 * 377.38 * aStar 377.38) ≤ 9.98e-8 := by
  obtain ⟨h1, h2⟩ := aStar_Kstar
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Paper Lemma 2.6: for `K > K*`, `ε_K := ½(c_δ^sp(K)/(2K) − 14.9662) ≥ 9·10⁻⁵`. -/
theorem epsK_ge {K : ℝ} (hK : 377.38 < K) : 9e-5 ≤ (csp K / (2 * K) - 14.9662) / 2 := by
  have h := csp_div_strictMonoOn (show (377.38 : ℝ) ∈ Ioi (exp 1 / 2) from
    half_exp_one_lt (show (2:ℝ) ≤ 377.38 by norm_num)) (show K ∈ Ioi (exp 1 / 2) from
    half_exp_one_lt (by linarith)) hK
  simp only at h
  linarith [csp_div_Kstar.1]

/-- Paper Lemma 2.6: for `K ≥ K*`, `½(c_δ^sp(K)/(2K) − 14.9662) ≥ 5·10⁻⁵` (from the value
`14.9663` of the statement). -/
theorem epsK_ge' {K : ℝ} (hK : 377.38 ≤ K) : 5e-5 ≤ (csp K / (2 * K) - 14.9662) / 2 := by
  linarith [csp_div_ge_of_Kstar_le hK]

/-! ### The table of margins (§S1.1.2 (label `ssec:D.3`)) and the rounded threshold `14.9664` -/

/-- Supplement §S1.1.2 (label `ssec:D.3`) table: `c_δ^sp(10³)/(2·10³) = 19.521` (we prove
`∈ [19.5205, 19.5206]`,
margin `4.55` over `14.9662`). -/
theorem csp_div_at_1000 :
    19.5205 ≤ csp 1000 / (2 * 1000) ∧ csp 1000 / (2 * 1000) ≤ 19.5206 := by
  have hK : exp 1 / 2 < (1000 : ℝ) := half_exp_one_lt (by norm_num)
  rw [csp_div_eq hK]
  have h1 : (9.892698523 : ℝ) ≤ tStar 1000 :=
    le_tStar_of_exp_le (by norm_num) hK (by have := exp_le_k1l; linarith)
  have h2 : tStar 1000 ≤ 9.892700523 :=
    tStar_le_of_le_exp (by norm_num) hK (by have := exp_ge_k1u; linarith)
  have hm := Fsp_strictMonoOn.monotoneOn (s := Ici 1)
  constructor
  · calc (19.5205 : ℝ) ≤ Fsp 9.892698523 := Fsp_ge_of (by norm_num) exp_le_k1l (by norm_num)
      _ ≤ Fsp (tStar 1000) := hm (by norm_num) (by simp; linarith) h1
  · calc Fsp (tStar 1000) ≤ Fsp 9.892700523 := hm (by simp; linarith) (by norm_num) h2
      _ ≤ 19.5206 := Fsp_le_of (by norm_num) (by norm_num) exp_ge_k1u (by norm_num)

/-- Supplement §S1.1.2 (label `ssec:D.3`) table: `c_δ^sp(3·10³)/(6·10³) = 25.289` (we prove
`∈ [25.2885, 25.2886]`,
margin `10.32`). -/
theorem csp_div_at_3000 :
    25.2885 ≤ csp 3000 / (2 * 3000) ∧ csp 3000 / (2 * 3000) ≤ 25.2886 := by
  have hK : exp 1 / 2 < (3000 : ℝ) := half_exp_one_lt (by norm_num)
  rw [csp_div_eq hK]
  have h1 : (11.10709822 : ℝ) ≤ tStar 3000 :=
    le_tStar_of_exp_le (by norm_num) hK (by have := exp_le_k3l; linarith)
  have h2 : tStar 3000 ≤ 11.10710022 :=
    tStar_le_of_le_exp (by norm_num) hK (by have := exp_ge_k3u; linarith)
  have hm := Fsp_strictMonoOn.monotoneOn (s := Ici 1)
  constructor
  · calc (25.2885 : ℝ) ≤ Fsp 11.10709822 := Fsp_ge_of (by norm_num) exp_le_k3l (by norm_num)
      _ ≤ Fsp (tStar 3000) := hm (by norm_num) (by simp; linarith) h1
  · calc Fsp (tStar 3000) ≤ Fsp 11.10710022 := hm (by simp; linarith) (by norm_num) h2
      _ ≤ 25.2886 := Fsp_le_of (by norm_num) (by norm_num) exp_ge_k3u (by norm_num)

/-- Supplement §S1.1.2 (label `ssec:D.3`) table: `c_δ^sp(10⁴)/(2·10⁴) = 32.372` (we prove
`∈ [32.3715, 32.3716]`,
margin `17.41`). -/
theorem csp_div_at_10000 :
    32.3715 ≤ csp 10000 / (2 * 10000) ∧ csp 10000 / (2 * 10000) ≤ 32.3716 := by
  have hK : exp 1 / 2 < (10000 : ℝ) := half_exp_one_lt (by norm_num)
  rw [csp_div_eq hK]
  have h1 : (12.4230394 : ℝ) ≤ tStar 10000 :=
    le_tStar_of_exp_le (by norm_num) hK (by have := exp_le_k4l; linarith)
  have h2 : tStar 10000 ≤ 12.4230414 :=
    tStar_le_of_le_exp (by norm_num) hK (by have := exp_ge_k4u; linarith)
  have hm := Fsp_strictMonoOn.monotoneOn (s := Ici 1)
  constructor
  · calc (32.3715 : ℝ) ≤ Fsp 12.4230394 := Fsp_ge_of (by norm_num) exp_le_k4l (by norm_num)
      _ ≤ Fsp (tStar 10000) := hm (by norm_num) (by simp; linarith) h1
  · calc Fsp (tStar 10000) ≤ Fsp 12.4230414 := hm (by simp; linarith) (by norm_num) h2
      _ ≤ 32.3716 := Fsp_le_of (by norm_num) (by norm_num) exp_ge_k4u (by norm_num)

/-- Supplement §S1.1.2 (label `ssec:D.3`): rounding the Debye exponent up to `2.4944` would give the
threshold
`6·2.4944 = 14.9664`, which fails at `K*`: `c_δ^sp(K*)/(2K*) < 14.9664`. -/
theorem csp_div_Kstar_lt_rounded : csp 377.38 / (2 * 377.38) < 6 * 2.4944 := by
  have := csp_div_Kstar.2; norm_num at this ⊢; linarith

/-- Supplement §S1.1.2 (label `ssec:D.3`): the root of `c_δ^sp(K)/(2K) = 14.9664` lies in
`[377.38065, 377.38075]`
("`377.3807`"), above `K* = 377.38`. -/
theorem csp_div_eq_rounded_root_mem {K : ℝ} (hK : exp 1 / 2 < K)
    (h : csp K / (2 * K) = 14.9664) : 377.38065 ≤ K ∧ K ≤ 377.38075 := by
  rw [csp_div_eq hK] at h
  have h1 := one_lt_tStar hK
  constructor
  · by_contra hc
    push Not at hc
    have ht : tStar K < 8.80130114 := by
      by_contra hc2
      push Not at hc2
      have h3 := (le_tStar_iff (by norm_num) hK).mp hc2
      have h4 : (377.38065 : ℝ) ≤ Kof 8.80130114 := by
        unfold Kof; rw [le_div_iff₀ (by norm_num)]; linarith [exp_ge_q1]
      linarith
    have h2 := Fsp_strictMonoOn (le_of_lt h1) (by norm_num) ht
    have h3 : Fsp 8.80130114 ≤ 14.9664 :=
      Fsp_le_of (by norm_num) (by norm_num) exp_ge_q1 (by norm_num)
    linarith
  · by_contra hc
    push Not at hc
    have ht : 8.80130129 < tStar K := by
      by_contra hc2
      push Not at hc2
      have h3 := (tStar_le_iff (by norm_num) hK).mp hc2
      have h4 : Kof 8.80130129 ≤ 377.38075 := by
        unfold Kof; rw [div_le_iff₀ (by norm_num)]; linarith [exp_le_q2]
      linarith
    have h2 := Fsp_strictMonoOn (by norm_num) (le_of_lt h1) ht
    have h3 : 14.9664 ≤ Fsp 8.80130129 := Fsp_ge_of (by norm_num) exp_le_q2 (by norm_num)
    linarith

end U1.Numerics
end


section
/- Upstream module U1.Special.BesselI. -/
/-!
# The modified Bessel function `I_ν` of real order

Paper: Section 2 (Lemmas 2.2 and 2.6), Supplement Suppl. §S1.1.2 (label ssec:D.3) and Suppl. §S2.1
(label S:proofsA).  The paper uses the modified
Bessel function of the first kind `I_ν(β)` for real `ν ≥ 0` and `β > 0`, through its power series
`I_ν(x) = ∑_{k ≥ 0} (x/2)^{ν + 2k} / (k! Γ(ν + k + 1))`.

## Definitions

* `U1.besselCoeff ν k = 1 / (k! Γ(k + ν + 1))`.
* `U1.besselG ν y = ∑_k besselCoeff ν k * y^k`, an entire function of `y` (the regularized
  `₀F₁(; ν + 1; y)`).
* `U1.besselI ν x = (x/2)^ν * besselG ν ((x/2)^2)` (real power).  For `ν = n` a natural number this
  is the usual entire function of `x` (`U1.besselI_natCast`).

## Results

* Positivity and the elementary series bounds of Suppl. §S1.1.2 (label ssec:D.3): for `ν ≥ 0`,
  `x ≥ 0`,
  `(x/2)^ν / Γ(ν+1) ≤ I_ν(x) ≤ (x/2)^ν / Γ(ν+1) * exp ((x/2)^2 / (ν+1))`
  (`U1.le_besselI`, `U1.besselI_le`), from `Γ(ν+1) (ν+1)^k ≤ Γ(ν+k+1)`
  (`U1.Gamma_mul_pow_le_Gamma_add_nat`).
* `G_ν' = G_{ν+1}` (`U1.hasDerivAt_besselG`) and the three-term identity
  `G_ν(y) - y G_{ν+2}(y) = (ν+1) G_{ν+1}(y)` (`U1.besselG_sub_mul`).

The derivative and recurrence of `I_ν` itself are in `U1.Special.BesselDeriv`.
-/

noncomputable section

open Real Filter Topology
open scoped Nat

namespace U1

/-! ### Gamma function bounds -/

/-- `Γ(ν + 1) (ν + 1)^k ≤ Γ(ν + k + 1)` for `ν ≥ 0`: the inequality
`Γ(μ+k+1) = Γ(μ+1) ∏_{i=1}^k (μ+i) ≥ Γ(μ+1)(μ+1)^k` of Paper Suppl. §S1.1.2 (label ssec:D.3) (proof
of Lemma 2.6). -/
theorem Gamma_mul_pow_le_Gamma_add_nat {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Gamma (ν + 1) * (ν + 1) ^ k ≤ Gamma (k + ν + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (k : ℝ) + ν + 1 := by positivity
    have h : Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) = ((k : ℝ) + ν + 1) * Gamma (k + ν + 1) := by
      rw [← Gamma_add_one hpos.ne']
      push_cast
      ring_nf
    rw [h, pow_succ, ← mul_assoc, mul_comm _ (ν + 1)]
    have hΓ : 0 ≤ Gamma (ν + 1) * (ν + 1) ^ k := by
      have := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
      positivity
    calc (ν + 1) * (Gamma (ν + 1) * (ν + 1) ^ k)
        ≤ ((k : ℝ) + ν + 1) * (Gamma (ν + 1) * (ν + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ hΓ
          have : (0 : ℝ) ≤ k := by positivity
          linarith
      _ ≤ ((k : ℝ) + ν + 1) * Gamma (k + ν + 1) := by
          apply mul_le_mul_of_nonneg_left ih hpos.le

/-- `Γ(ν + 1) k! ≤ Γ(ν + k + 1)` for `ν ≥ 0`. -/
theorem Gamma_mul_factorial_le_Gamma_add_nat {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Gamma (ν + 1) * (k ! : ℝ) ≤ Gamma (k + ν + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (k : ℝ) + ν + 1 := by positivity
    have h : Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) = ((k : ℝ) + ν + 1) * Gamma (k + ν + 1) := by
      rw [← Gamma_add_one hpos.ne']
      push_cast
      ring_nf
    rw [h, Nat.factorial_succ]
    push_cast
    have hΓ : 0 ≤ Gamma (ν + 1) * (k ! : ℝ) := by
      have := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
      positivity
    calc Gamma (ν + 1) * (((k : ℝ) + 1) * (k ! : ℝ))
        = ((k : ℝ) + 1) * (Gamma (ν + 1) * (k ! : ℝ)) := by ring
      _ ≤ ((k : ℝ) + ν + 1) * (Gamma (ν + 1) * (k ! : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hΓ
          linarith
      _ ≤ ((k : ℝ) + ν + 1) * Gamma (k + ν + 1) := by
          apply mul_le_mul_of_nonneg_left ih hpos.le

/-- `Γ(k + ν + 2) = (k + ν + 1) Γ(k + ν + 1)` for `ν ≥ 0`, in the form used for the coefficients. -/
theorem Gamma_succ_add {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) = ((k : ℝ) + ν + 1) * Gamma (k + ν + 1) := by
  have hpos : 0 < (k : ℝ) + ν + 1 := by positivity
  rw [← Gamma_add_one hpos.ne']
  push_cast
  ring_nf

/-! ### The coefficients and the entire function `G_ν` -/

/-- The coefficient `1 / (k! Γ(k + ν + 1))` of the power series of `I_ν`. -/
def besselCoeff (ν : ℝ) (k : ℕ) : ℝ := ((k ! : ℝ) * Gamma (k + ν + 1))⁻¹

/-- The entire function `G_ν(y) = ∑_k y^k / (k! Γ(k + ν + 1))` (the regularized `₀F₁(; ν+1; y)`),
so that `I_ν(x) = (x/2)^ν G_ν((x/2)^2)`. -/
def besselG (ν y : ℝ) : ℝ := ∑' k : ℕ, besselCoeff ν k * y ^ k

/-- The modified Bessel function of the first kind of real order `ν`,
`I_ν(x) = (x/2)^ν ∑_{k≥0} (x/2)^{2k} / (k! Γ(k + ν + 1))` (Paper Suppl. §S1.1.2 (label ssec:D.3)).
It is meant for
`x ≥ 0` (real power `(x/2)^ν`); for natural `ν` it is the entire function of `x`. -/
def besselI (ν x : ℝ) : ℝ := (x / 2) ^ ν * besselG ν ((x / 2) ^ 2)

/-- `1/(k! Γ(k+ν+1)) > 0` for `ν ≥ 0` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselCoeff_pos {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) : 0 < besselCoeff ν k := by
  have := Gamma_pos_of_pos (show 0 < (k : ℝ) + ν + 1 by positivity)
  unfold besselCoeff
  positivity

/-- `besselCoeff ν k ≤ (Γ(ν+1) (ν+1)^k k!)⁻¹` for `ν ≥ 0`. -/
theorem besselCoeff_le {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselCoeff ν k ≤ (Gamma (ν + 1))⁻¹ * (((ν + 1) ^ k)⁻¹ * (k ! : ℝ)⁻¹) := by
  have hΓ := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have hk : (0 : ℝ) < k ! := by positivity
  have hp : (0 : ℝ) < (ν + 1) ^ k := by positivity
  unfold besselCoeff
  rw [← mul_inv, ← mul_inv]
  apply inv_anti₀ (by positivity)
  calc Gamma (ν + 1) * ((ν + 1) ^ k * (k ! : ℝ)) = (k ! : ℝ) * (Gamma (ν + 1) * (ν + 1) ^ k) := by
        ring
    _ ≤ (k ! : ℝ) * Gamma (k + ν + 1) :=
        mul_le_mul_of_nonneg_left (Gamma_mul_pow_le_Gamma_add_nat hν k) hk.le

/-- `besselCoeff ν k ≤ Γ(ν+1)⁻¹ / k!` for `ν ≥ 0`. -/
theorem besselCoeff_le' {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselCoeff ν k ≤ (Gamma (ν + 1))⁻¹ * (k ! : ℝ)⁻¹ := by
  refine (besselCoeff_le hν k).trans ?_
  have hΓ := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have h1 : ((ν + 1) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hk : (0 : ℝ) ≤ (k ! : ℝ)⁻¹ := by positivity
  calc (Gamma (ν + 1))⁻¹ * (((ν + 1) ^ k)⁻¹ * (k ! : ℝ)⁻¹)
      ≤ (Gamma (ν + 1))⁻¹ * (1 * (k ! : ℝ)⁻¹) := by gcongr
    _ = (Gamma (ν + 1))⁻¹ * (k ! : ℝ)⁻¹ := by rw [one_mul]

/-- The series of `G_ν` converges absolutely (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem summable_besselCoeff_mul {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) :
    Summable (fun k : ℕ => besselCoeff ν k * y ^ k) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |y|).mul_left
    (Gamma (ν + 1))⁻¹) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselCoeff_pos hν k), abs_pow]
  calc besselCoeff ν k * |y| ^ k ≤ ((Gamma (ν + 1))⁻¹ * (k ! : ℝ)⁻¹) * |y| ^ k :=
        mul_le_mul_of_nonneg_right (besselCoeff_le' hν k) (by positivity)
    _ = (Gamma (ν + 1))⁻¹ * (|y| ^ k / (k ! : ℝ)) := by ring

/-- The power series of `G_ν` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem hasSum_besselG {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) :
    HasSum (fun k : ℕ => besselCoeff ν k * y ^ k) (besselG ν y) :=
  (summable_besselCoeff_mul hν y).hasSum

/-- `G_ν(0) = 1/Γ(ν+1)` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselG_zero (ν : ℝ) : besselG ν 0 = (Gamma (ν + 1))⁻¹ := by
  rw [besselG, tsum_eq_single 0 (fun k hk => by simp [hk])]
  simp [besselCoeff]

/-- `besselCoeff ν 0 = 1/Γ(ν+1)` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselCoeff_zero (ν : ℝ) : besselCoeff ν 0 = (Gamma (ν + 1))⁻¹ := by
  simp [besselCoeff]

/-- `G_ν(y) ≥ 1 / Γ(ν+1)` for `y ≥ 0`: the first term of the series. -/
theorem inv_Gamma_le_besselG {ν : ℝ} (hν : 0 ≤ ν) {y : ℝ} (hy : 0 ≤ y) :
    (Gamma (ν + 1))⁻¹ ≤ besselG ν y := by
  have h := (summable_besselCoeff_mul hν y).le_tsum 0
    (fun k _ => mul_nonneg (besselCoeff_pos hν k).le (pow_nonneg hy k))
  rw [besselG]
  simpa [besselCoeff_zero] using h

/-- `G_ν(y) > 0` for `y ≥ 0` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselG_pos {ν : ℝ} (hν : 0 ≤ ν) {y : ℝ} (hy : 0 ≤ y) : 0 < besselG ν y :=
  (inv_pos.2 (Gamma_pos_of_pos (by linarith))).trans_le (inv_Gamma_le_besselG hν hy)

/-- `G_ν(y) ≤ Γ(ν+1)⁻¹ exp(y / (ν+1))` for `y ≥ 0` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselG_le {ν : ℝ} (hν : 0 ≤ ν) {y : ℝ} (hy : 0 ≤ y) :
    besselG ν y ≤ (Gamma (ν + 1))⁻¹ * exp (y / (ν + 1)) := by
  have hexp : HasSum (fun k : ℕ => (y / (ν + 1)) ^ k / (k ! : ℝ)) (exp (y / (ν + 1))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (y / (ν + 1))
  refine hasSum_le (fun k => ?_) (hasSum_besselG hν y) (hexp.mul_left (Gamma (ν + 1))⁻¹)
  calc besselCoeff ν k * y ^ k
      ≤ ((Gamma (ν + 1))⁻¹ * (((ν + 1) ^ k)⁻¹ * (k ! : ℝ)⁻¹)) * y ^ k :=
        mul_le_mul_of_nonneg_right (besselCoeff_le hν k) (pow_nonneg hy k)
    _ = (Gamma (ν + 1))⁻¹ * ((y / (ν + 1)) ^ k / (k ! : ℝ)) := by
        rw [div_pow]; ring

/-! ### Basic properties of `I_ν` -/

/-- `I_ν(x) ≥ 0` for `ν, x ≥ 0` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselI_nonneg {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI ν x :=
  mul_nonneg (rpow_nonneg (by linarith) ν) (besselG_pos hν (sq_nonneg _)).le

/-- `I_ν(x) > 0` for `ν ≥ 0`, `x > 0` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselI_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : 0 < besselI ν x :=
  mul_pos (rpow_pos_of_pos (by linarith) ν) (besselG_pos hν (sq_nonneg _))

/-- Lower bound by the first term: `(x/2)^ν / Γ(ν+1) ≤ I_ν(x)` for `x ≥ 0`. -/
theorem le_besselI {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ ν / Gamma (ν + 1) ≤ besselI ν x := by
  rw [div_eq_mul_inv, besselI]
  exact mul_le_mul_of_nonneg_left (inv_Gamma_le_besselG hν (sq_nonneg _))
    (rpow_nonneg (by linarith) ν)

/-- The series bound of Paper Suppl. §S1.1.2 (label ssec:D.3) (proof of Lemma 2.6):
`I_ν(x) ≤ h(ν) exp(x² / (4(ν+1)))` with `h(ν) = (x/2)^ν / Γ(ν+1)`, for `ν ≥ 0`, `x ≥ 0`. -/
theorem besselI_le {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 ≤ x) :
    besselI ν x ≤ (x / 2) ^ ν / Gamma (ν + 1) * exp ((x / 2) ^ 2 / (ν + 1)) := by
  rw [besselI, div_eq_mul_inv]
  calc (x / 2) ^ ν * besselG ν ((x / 2) ^ 2)
      ≤ (x / 2) ^ ν * ((Gamma (ν + 1))⁻¹ * exp ((x / 2) ^ 2 / (ν + 1))) :=
        mul_le_mul_of_nonneg_left (besselG_le hν (sq_nonneg _)) (rpow_nonneg (by linarith) ν)
    _ = (x / 2) ^ ν * (Gamma (ν + 1))⁻¹ * exp ((x / 2) ^ 2 / (ν + 1)) := by ring

/-- The cruder bound `I_ν(x) ≤ (x/2)^ν e^{x²/4} / Γ(ν+1)` used in Paper Lemma 2.2. -/
theorem besselI_le' {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 ≤ x) :
    besselI ν x ≤ (x / 2) ^ ν / Gamma (ν + 1) * exp (x ^ 2 / 4) := by
  refine (besselI_le hν hx).trans ?_
  have hΓ := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have h0 : 0 ≤ (x / 2) ^ ν / Gamma (ν + 1) := div_nonneg (rpow_nonneg (by linarith) ν) hΓ.le
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) h0
  calc (x / 2) ^ 2 / (ν + 1) ≤ (x / 2) ^ 2 / 1 :=
        div_le_div_of_nonneg_left (sq_nonneg _) one_pos (by linarith)
    _ = x ^ 2 / 4 := by ring

/-- `I_ν(0) = [ν = 0]` (Paper Lemma 2.2). -/
theorem besselI_zero_right (ν : ℝ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  rw [besselI]
  split_ifs with h
  · subst h; simp [besselG_zero]
  · simp [zero_rpow h]

/-- `I_0(0) = 1` (Paper Lemma 2.2). -/
theorem besselI_zero_left_zero : besselI 0 0 = 1 := by
  simp [besselI_zero_right]

/-- `I_ν(0) = 0` for `ν ≠ 0` (Paper Suppl. §S2.1 (label S:proofsA)). -/
theorem besselI_zero_of_ne {ν : ℝ} (hν : ν ≠ 0) : besselI ν 0 = 0 := by
  simp [besselI_zero_right, hν]

/-- For natural order, `I_n(x) = ∑_k (x/2)^{2k+n} / (k! (k+n)!)`. -/
theorem besselCoeff_natCast (n k : ℕ) : besselCoeff n k = ((k ! : ℝ) * ((k + n) ! : ℝ))⁻¹ := by
  rw [besselCoeff]
  congr 2
  rw [show (k : ℝ) + n + 1 = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]

/-- For natural order, `I_n(x) = ∑_k (x/2)^{2k+n}/(k!(k+n)!)` (Paper Suppl. §S2.1 (label S:proofsA),
Step 1). -/
theorem besselI_natCast (n : ℕ) (x : ℝ) :
    besselI n x = ∑' k : ℕ, (x / 2) ^ (2 * k + n) / ((k ! : ℝ) * ((k + n) ! : ℝ)) := by
  rw [besselI, besselG, rpow_natCast, ← tsum_mul_left]
  congr 1
  ext k
  rw [besselCoeff_natCast, pow_add, pow_mul]
  ring

/-- The power series of `I_n` for natural `n` (Paper Suppl. §S2.1 (label S:proofsA), Step 1). -/
theorem hasSum_besselI_natCast (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ => (x / 2) ^ (2 * k + n) / ((k ! : ℝ) * ((k + n) ! : ℝ))) (besselI n x) := by
  have h := ((hasSum_besselG (Nat.cast_nonneg n) ((x / 2) ^ 2)).mul_left ((x / 2) ^ n))
  rw [besselI, rpow_natCast]
  convert h using 1
  ext k
  rw [besselCoeff_natCast, pow_add, pow_mul]
  ring

/-! ### Derivative and three-term identity of `G_ν` -/

/-- `(k+1) c_{k+1}(ν) = c_k(ν+1)`: the coefficient form of `G_ν' = G_{ν+1}` (Paper Suppl. §S2.1
(label S:proofsA)). -/
theorem besselCoeff_succ_mul {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselCoeff ν (k + 1) * ((k : ℝ) + 1) = besselCoeff (ν + 1) k := by
  rw [besselCoeff, besselCoeff, Nat.factorial_succ,
    show (((k + 1 : ℕ) : ℝ) + ν + 1) = (k : ℝ) + (ν + 1) + 1 by push_cast; ring]
  push_cast
  have hk : (0 : ℝ) < k ! := by positivity
  have hG := Gamma_pos_of_pos (show (0 : ℝ) < k + (ν + 1) + 1 by positivity)
  field_simp

/-- `c_0(ν) = (ν+1) c_0(ν+1)` (Paper Suppl. §S2.1 (label S:proofsA), recurrence of `I_ν`). -/
theorem besselCoeff_zero_eq_mul {ν : ℝ} (hν : 0 ≤ ν) :
    besselCoeff ν 0 = (ν + 1) * besselCoeff (ν + 1) 0 := by
  rw [besselCoeff_zero, besselCoeff_zero, Gamma_add_one (by linarith : ν + 1 ≠ 0)]
  have hG := Gamma_pos_of_pos (show (0 : ℝ) < ν + 1 by linarith)
  field_simp

/-- `c_{k+1}(ν) - (ν+1) c_{k+1}(ν+1) = c_k(ν+2)` (Paper Suppl. §S2.1 (label S:proofsA), recurrence
of `I_ν`). -/
theorem besselCoeff_succ_sub {ν : ℝ} (hν : 0 ≤ ν) (k : ℕ) :
    besselCoeff ν (k + 1) - (ν + 1) * besselCoeff (ν + 1) (k + 1) = besselCoeff (ν + 2) k := by
  have h1 : Gamma (((k + 1 : ℕ) : ℝ) + ν + 1) = Gamma ((k : ℝ) + ν + 2) := by
    congr 1; push_cast; ring
  have h2 : Gamma (((k + 1 : ℕ) : ℝ) + (ν + 1) + 1) =
      ((k : ℝ) + ν + 2) * Gamma ((k : ℝ) + ν + 2) := by
    rw [← Gamma_add_one (by positivity)]; congr 1; push_cast; ring
  have h3 : Gamma ((k : ℝ) + (ν + 2) + 1) = ((k : ℝ) + ν + 2) * Gamma ((k : ℝ) + ν + 2) := by
    rw [← Gamma_add_one (by positivity)]; congr 1; ring
  rw [besselCoeff, besselCoeff, besselCoeff, h1, h2, h3, Nat.factorial_succ]
  push_cast
  have hk : (0 : ℝ) < k ! := by positivity
  have hG := Gamma_pos_of_pos (show (0 : ℝ) < k + ν + 2 by positivity)
  have hk2 : (0 : ℝ) < k + ν + 2 := by positivity
  field_simp
  ring

/-- `G_ν' = G_{ν+1}`. -/
theorem hasDerivAt_besselG {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) :
    HasDerivAt (besselG ν) (besselG (ν + 1) y) y := by
  set R := |y| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hu : Summable (fun k : ℕ => besselCoeff ν k * ((k : ℝ) * R ^ (k - 1))) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_besselCoeff_mul (by linarith : 0 ≤ ν + 1) R).congr (fun k => ?_)
    rw [← besselCoeff_succ_mul hν k]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have key : HasDerivAt (fun z => ∑' k : ℕ, besselCoeff ν k * z ^ k)
      (∑' k : ℕ, besselCoeff ν k * ((k : ℝ) * y ^ (k - 1))) y := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun (k : ℕ) (z : ℝ) => besselCoeff ν k * z ^ k)
      (g' := fun (k : ℕ) (z : ℝ) => besselCoeff ν k * ((k : ℝ) * z ^ (k - 1)))
      (t := Set.Ioo (-R) R) (y₀ := 0) hu isOpen_Ioo isPreconnected_Ioo
      (fun k z _ => (hasDerivAt_pow k z).const_mul _) (fun k z hz => ?_)
      (show (0 : ℝ) ∈ Set.Ioo (-R) R by constructor <;> linarith)
      (summable_besselCoeff_mul hν 0)
      (show y ∈ Set.Ioo (-R) R by constructor <;> cases abs_cases y <;> linarith)
    have hz' : |z| ≤ R := abs_le.2 ⟨hz.1.le, hz.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (besselCoeff_pos hν k), abs_mul, abs_pow,
      Nat.abs_cast]
    gcongr
    exact (besselCoeff_pos hν k).le
  have hval : ∑' k : ℕ, besselCoeff ν k * ((k : ℝ) * y ^ (k - 1)) = besselG (ν + 1) y := by
    have hs : Summable (fun k : ℕ => besselCoeff ν k * ((k : ℝ) * y ^ (k - 1))) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_besselCoeff_mul (by linarith : 0 ≤ ν + 1) y).congr (fun k => ?_)
      rw [← besselCoeff_succ_mul hν k]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs.tsum_eq_zero_add, besselG]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    congr 1
    ext k
    rw [← besselCoeff_succ_mul hν k]
    ring
  rw [← hval]
  exact key

/-- `G_ν` is differentiable (Paper Suppl. §S2.1 (label S:proofsA)). -/
theorem differentiable_besselG {ν : ℝ} (hν : 0 ≤ ν) : Differentiable ℝ (besselG ν) :=
  fun y => (hasDerivAt_besselG hν y).differentiableAt

/-- `G_ν` is continuous (Paper Suppl. §S2.1 (label S:proofsA)). -/
theorem continuous_besselG {ν : ℝ} (hν : 0 ≤ ν) : Continuous (besselG ν) :=
  (differentiable_besselG hν).continuous

/-- The three-term identity `G_ν(y) - y G_{ν+2}(y) = (ν+1) G_{ν+1}(y)`, the coefficient form of
`I_ν - I_{ν+2} = (2(ν+1)/x) I_{ν+1}`. -/
theorem besselG_sub_mul {ν : ℝ} (hν : 0 ≤ ν) (y : ℝ) :
    besselG ν y - y * besselG (ν + 2) y = (ν + 1) * besselG (ν + 1) y := by
  have hA := (hasSum_besselG hν y).sub
    ((hasSum_besselG (by linarith : 0 ≤ ν + 1) y).mul_left (ν + 1))
  have hB := (hasSum_nat_add_iff' 1).mpr hA
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    besselCoeff_zero_eq_mul hν, sub_self, sub_zero] at hB
  have hC : HasSum (fun k : ℕ => y * (besselCoeff (ν + 2) k * y ^ k)) (y * besselG (ν + 2) y) :=
    (hasSum_besselG (by linarith : 0 ≤ ν + 2) y).mul_left y
  have hB' : HasSum (fun k : ℕ => y * (besselCoeff (ν + 2) k * y ^ k))
      (besselG ν y - (ν + 1) * besselG (ν + 1) y) := by
    refine hB.congr_fun (fun k => ?_)
    rw [← besselCoeff_succ_sub hν k, pow_succ]
    ring
  have := hB'.unique hC
  linarith

end U1
end


section
/- Upstream module U1.Special.GammaBounds. -/
/-!
# Two bounds on the Gamma function

Paper: Suppl. §S1.1.2 (label ssec:D.3) (the computation behind (2.4) (label eq:2.cdelta), proof of
Lemma 2.6) and Lemma 2.2.

* Stirling's inequality `Γ(x+1) ≥ (x/e)^x` for real `x ≥ 0` (`U1.rpow_div_exp_le_Gamma_add_one`).
  Proof: `Γ(x+1) = ∫_0^∞ t^x e^{-t} dt ≥ ∫_x^∞ x^x e^{-t} dt = x^x e^{-x}`.
* The log-convexity step: for `0 < ν ≤ μ`,
  `log Γ(μ+1) - log Γ(ν+1) ≥ (μ - ν) log ν` (`U1.sub_mul_log_le_log_Gamma_sub`), since the
  difference quotients of the convex function `log Γ` increase and
  `log Γ(ν+1) - log Γ(ν) = log ν`.
-/

noncomputable section

open Real Set MeasureTheory

namespace U1

/-- Stirling's inequality `Γ(x+1) ≥ (x/e)^x` for real `x ≥ 0` (Paper Suppl. §S1.1.2 (label
ssec:D.3)). -/
theorem rpow_div_exp_le_Gamma_add_one {x : ℝ} (hx : 0 ≤ x) : (x / exp 1) ^ x ≤ Gamma (x + 1) := by
  rw [Gamma_eq_integral (by linarith), div_rpow hx (exp_pos 1).le, exp_one_rpow,
    show x + 1 - 1 = x by ring]
  have hint : IntegrableOn (fun t : ℝ => exp (-t) * t ^ x) (Ioi 0) := by
    have := GammaIntegral_convergent (show 0 < x + 1 by linarith)
    simpa using this
  calc x ^ x / exp x = ∫ t in Ioi x, exp (-t) * x ^ x := by
        rw [integral_mul_const, integral_exp_neg_Ioi, exp_neg]; field_simp
    _ ≤ ∫ t in Ioi x, exp (-t) * t ^ x := by
        refine setIntegral_mono_on ?_ (hint.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi
          (fun t ht => ?_)
        · exact (integrableOn_exp_neg_Ioi x).mul_const (x ^ x)
        · exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx (le_of_lt ht) hx) (exp_pos _).le
    _ ≤ ∫ t in Ioi 0, exp (-t) * t ^ x :=
        setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi
          (fun t (ht : t ∈ Ioi (0 : ℝ)) => by
            have : 0 < t := ht
            simp only [Pi.zero_apply]
            positivity)) (Ioi_subset_Ioi hx).eventuallySubset

/-- The log-convexity step of Paper Suppl. §S1.1.2 (label ssec:D.3): for `0 < ν ≤ μ`,
`(μ - ν) log ν ≤ log Γ(μ+1) - log Γ(ν+1)`. -/
theorem sub_mul_log_le_log_Gamma_sub {ν μ : ℝ} (hν : 0 < ν) (hμ : ν ≤ μ) :
    (μ - ν) * log ν ≤ log (Gamma (μ + 1)) - log (Gamma (ν + 1)) := by
  rcases hμ.eq_or_lt with rfl | hlt
  · simp
  have h := convexOn_log_Gamma.slope_mono_adjacent (show ν ∈ Ioi (0 : ℝ) from hν)
    (show μ + 1 ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith)
    (show ν < ν + 1 by linarith) (show ν + 1 < μ + 1 by linarith)
  simp only [Function.comp] at h
  have hΓ : log (Gamma (ν + 1)) - log (Gamma ν) = log ν := by
    rw [Gamma_add_one hν.ne', log_mul hν.ne' (Gamma_pos_of_pos hν).ne']; ring
  rw [hΓ, show ν + 1 - ν = 1 by ring, div_one, show μ + 1 - (ν + 1) = μ - ν by ring,
    le_div_iff₀ (by linarith)] at h
  linarith

end U1
end


section
/- Upstream module U1.Special.BesselSum. -/
/-!
# Bounds on `I_ν` for large order

Paper: Lemma 2.2 (`I_ν(β) → 0` as `ν → ∞`, so that `ω_β` has no atom at `0`) and Suppl. §S1.1.2
(label ssec:D.3) (the
computation behind (2.4) (label eq:2.cdelta) in the proof of Lemma 2.6).  With
`h(μ) = (β/2)^μ / Γ(μ+1)`:

* `U1.tendsto_besselI_atTop`: `I_ν(x) → 0` as `ν → ∞`, for `x ≥ 0`;
* `U1.besselHalf_le`: `h(μ) ≤ h(ν) (β/(2ν))^{μ-ν}` for `0 < ν ≤ μ` (log-convexity of `Γ`);
* `U1.tsum_besselI_sqrt_le`: for `0 < β ≤ ν`, with `μ_n = √(n² + ν²)`,
  `∑_{n ∈ ℤ} I_{μ_n}(β) ≤ (2ν + 5) e^{β²/(4(ν+1))} h(ν)`.  (The paper states it with
  `e^{β/(4a_*)} = e^{β²/(4ν)}` for `ν = a_* β`, which is larger.)
-/

noncomputable section

open Real Filter Topology Set

namespace U1

/-- `I_ν(x) → 0` as `ν → ∞` for `x ≥ 0` (Paper Lemma 2.2). -/
theorem tendsto_besselI_atTop {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun ν => besselI ν x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun ν : ℝ => exp (x ^ 2 / 4) * (1 / 2 : ℝ) ^ ν) atTop (𝓝 0) := by
    have : Tendsto (fun ν : ℝ => (1 / 2 : ℝ) ^ ν) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one _ (by norm_num) (by norm_num)
    simpa using this.const_mul (exp (x ^ 2 / 4))
  refine squeeze_zero' ((eventually_ge_atTop 0).mono (fun ν hν => besselI_nonneg hν hx)) ?_ hlim
  filter_upwards [eventually_ge_atTop (max 1 (x * exp 1))] with ν hν
  have hν1 : 1 ≤ ν := le_of_max_le_left hν
  have hν0 : 0 < ν := by linarith
  have hνx : x * exp 1 ≤ ν := le_of_max_le_right hν
  have hΓ := rpow_div_exp_le_Gamma_add_one hν0.le
  have hΓpos : 0 < (ν / exp 1) ^ ν := rpow_pos_of_pos (by positivity) ν
  calc besselI ν x ≤ (x / 2) ^ ν / Gamma (ν + 1) * exp (x ^ 2 / 4) := besselI_le' hν0.le hx
    _ ≤ (x / 2) ^ ν / (ν / exp 1) ^ ν * exp (x ^ 2 / 4) := by
        gcongr
    _ = (x * exp 1 / (2 * ν)) ^ ν * exp (x ^ 2 / 4) := by
        rw [← div_rpow (by linarith) (by positivity)]
        congr 2
        field_simp
    _ ≤ (1 / 2 : ℝ) ^ ν * exp (x ^ 2 / 4) := by
        have h : x * exp 1 / (2 * ν) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h hν0.le) (exp_pos _).le
    _ = exp (x ^ 2 / 4) * (1 / 2 : ℝ) ^ ν := by ring

/-- `Γ(ν+1) ν^{μ-ν} ≤ Γ(μ+1)` for `0 < ν ≤ μ` (log-convexity of `Γ`). -/
theorem Gamma_mul_rpow_le_Gamma {ν μ : ℝ} (hν : 0 < ν) (hμ : ν ≤ μ) :
    Gamma (ν + 1) * ν ^ (μ - ν) ≤ Gamma (μ + 1) := by
  have h := sub_mul_log_le_log_Gamma_sub hν hμ
  have hΓν := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have hΓμ := Gamma_pos_of_pos (show 0 < μ + 1 by linarith)
  rw [← log_rpow hν, le_sub_iff_add_le, ← log_mul (rpow_pos_of_pos hν _).ne' hΓν.ne'] at h
  rw [mul_comm]
  exact (log_le_log_iff (by positivity) hΓμ).1 h

/-- `h(μ) ≤ h(ν) (β/(2ν))^{μ-ν}` for `0 < ν ≤ μ`, `β ≥ 0`, with `h(μ) = (β/2)^μ/Γ(μ+1)`
(Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem besselHalf_le {β ν μ : ℝ} (hβ : 0 ≤ β) (hν : 0 < ν) (hμ : ν ≤ μ) :
    (β / 2) ^ μ / Gamma (μ + 1) ≤ (β / 2) ^ ν / Gamma (ν + 1) * (β / (2 * ν)) ^ (μ - ν) := by
  have hΓν := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
  have hpow : 0 < ν ^ (μ - ν) := rpow_pos_of_pos hν _
  calc (β / 2) ^ μ / Gamma (μ + 1) ≤ (β / 2) ^ μ / (Gamma (ν + 1) * ν ^ (μ - ν)) :=
        div_le_div_of_nonneg_left (rpow_nonneg (by linarith) _) (by positivity)
          (Gamma_mul_rpow_le_Gamma hν hμ)
    _ = (β / 2) ^ ν / Gamma (ν + 1) * (β / (2 * ν)) ^ (μ - ν) := by
        rcases hβ.eq_or_lt with rfl | hβ'
        · simp [zero_rpow hν.ne', zero_rpow (show μ ≠ 0 by linarith)]
        · have e : (β / 2) ^ μ = (β / 2) ^ ν * (β / 2) ^ (μ - ν) := by
            rw [← rpow_add (by positivity)]; ring_nf
          rw [show β / (2 * ν) = (β / 2) / ν by ring, div_rpow (by linarith) hν.le, e]
          field_simp

/-- The majorant `min 1 (2^{ν-k})` of the terms of `∑_n I_{μ_n}(β)`. -/
def sqrtSumMajorant (ν : ℝ) (k : ℕ) : ℝ := min 1 ((2 : ℝ) ^ (ν - k))

/-- The majorant is nonnegative (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem sqrtSumMajorant_nonneg (ν : ℝ) (k : ℕ) : 0 ≤ sqrtSumMajorant ν k :=
  le_min zero_le_one (rpow_nonneg (by norm_num) _)

/-- The majorant is dominated by `2^ν 2^{-k}` (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem sqrtSumMajorant_le_geom (ν : ℝ) (k : ℕ) :
    sqrtSumMajorant ν k ≤ (2 : ℝ) ^ ν * (1 / 2 : ℝ) ^ k := by
  refine (min_le_right _ _).trans_eq ?_
  rw [rpow_sub (by norm_num), rpow_natCast, div_eq_mul_inv, one_div, inv_pow]

/-- The majorant is summable (Paper Suppl. §S1.1.2 (label ssec:D.3)). -/
theorem summable_sqrtSumMajorant (ν : ℝ) : Summable (sqrtSumMajorant ν) :=
  Summable.of_nonneg_of_le (sqrtSumMajorant_nonneg ν) (sqrtSumMajorant_le_geom ν)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- `∑_{k ≥ 0} min 1 (2^{ν-k}) ≤ ν + 3` for `ν ≥ 0`. -/
theorem tsum_sqrtSumMajorant_le {ν : ℝ} (hν : 0 ≤ ν) : ∑' k, sqrtSumMajorant ν k ≤ ν + 3 := by
  set N := ⌈ν⌉₊ with hN
  have hNν : (N : ℝ) < ν + 1 := Nat.ceil_lt_add_one hν
  have hνN : ν ≤ N := Nat.le_ceil ν
  rw [← (summable_sqrtSumMajorant ν).sum_add_tsum_nat_add N]
  have h1 : ∑ i ∈ Finset.range N, sqrtSumMajorant ν i ≤ N := by
    calc ∑ i ∈ Finset.range N, sqrtSumMajorant ν i ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => min_le_left _ _)
      _ = N := by simp
  have h2 : ∑' i, sqrtSumMajorant ν (i + N) ≤ 2 := by
    have hle : ∀ i : ℕ, sqrtSumMajorant ν (i + N) ≤ (1 / 2 : ℝ) ^ i := by
      intro i
      refine (min_le_right _ _).trans ?_
      rw [show ν - ((i + N : ℕ) : ℝ) = (ν - N) + (-(i : ℝ)) by push_cast; ring,
        rpow_add (by norm_num)]
      have hA : (2 : ℝ) ^ (ν - N) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hB : (2 : ℝ) ^ (-(i : ℝ)) = (1 / 2 : ℝ) ^ i := by
        rw [rpow_neg (by norm_num), rpow_natCast, one_div, inv_pow]
      rw [hB]
      calc (2 : ℝ) ^ (ν - N) * (1 / 2 : ℝ) ^ i ≤ 1 * (1 / 2 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_right hA (by positivity)
        _ = (1 / 2 : ℝ) ^ i := one_mul _
    calc ∑' i, sqrtSumMajorant ν (i + N) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff N).2 (summable_sqrtSumMajorant ν))
            (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      _ = 2 := tsum_geometric_two
  linarith

/-- Paper Suppl. §S1.1.2 (label ssec:D.3) (proof of Lemma 2.6): for `0 < β ≤ ν`, with
`μ_n = √(n² + ν²)`,
`∑_{n ∈ ℤ} I_{μ_n}(β) ≤ (2ν + 5) e^{β²/(4(ν+1))} (β/2)^ν / Γ(ν+1)`; the series converges. -/
theorem tsum_besselI_sqrt_le {β ν : ℝ} (hβ : 0 < β) (hν : β ≤ ν) :
    Summable (fun n : ℤ => besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β) ∧
      ∑' n : ℤ, besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β ≤
        (2 * ν + 5) * exp ((β / 2) ^ 2 / (ν + 1)) * ((β / 2) ^ ν / Gamma (ν + 1)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le hβ hν
  set C := exp ((β / 2) ^ 2 / (ν + 1)) * ((β / 2) ^ ν / Gamma (ν + 1)) with hC
  have hC0 : 0 ≤ C := by
    have := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    have := rpow_nonneg (show 0 ≤ β / 2 by linarith) ν
    positivity
  -- termwise bound
  have hterm : ∀ n : ℤ, besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β ≤ C * sqrtSumMajorant ν n.natAbs := by
    intro n
    set μ := √((n : ℝ) ^ 2 + ν ^ 2) with hμ
    have hμν : ν ≤ μ := by
      rw [hμ]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (n : ℝ)])
    have hμn : (n.natAbs : ℝ) ≤ μ := by
      rw [hμ, Nat.cast_natAbs, Int.cast_abs]
      exact le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ν])
    have h1 := besselI_le (hν0.le.trans hμν) hβ.le
    have h2 := besselHalf_le hβ.le hν0 hμν
    have h3 : exp ((β / 2) ^ 2 / (μ + 1)) ≤ exp ((β / 2) ^ 2 / (ν + 1)) :=
      exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith))
    have h4 : (β / (2 * ν)) ^ (μ - ν) ≤ sqrtSumMajorant ν n.natAbs := by
      have hb : β / (2 * ν) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hb0 : 0 ≤ β / (2 * ν) := by positivity
      have h5 : (β / (2 * ν)) ^ (μ - ν) ≤ (1 / 2 : ℝ) ^ (μ - ν) :=
        rpow_le_rpow hb0 hb (by linarith)
      refine h5.trans (le_min (rpow_le_one (by norm_num) (by norm_num) (by linarith)) ?_)
      rw [show (2 : ℝ) ^ (ν - (n.natAbs : ℝ)) = (1 / 2 : ℝ) ^ ((n.natAbs : ℝ) - ν) by
        rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num)]; ring_nf]
      exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hΓμ := Gamma_pos_of_pos (show 0 < μ + 1 by linarith)
    have hh0 : 0 ≤ (β / 2) ^ μ / Gamma (μ + 1) :=
      div_nonneg (rpow_nonneg (by linarith) _) hΓμ.le
    have hhν : 0 ≤ (β / 2) ^ ν / Gamma (ν + 1) :=
      div_nonneg (rpow_nonneg (by linarith) _) (Gamma_pos_of_pos (by linarith)).le
    calc besselI μ β ≤ (β / 2) ^ μ / Gamma (μ + 1) * exp ((β / 2) ^ 2 / (μ + 1)) := h1
      _ ≤ ((β / 2) ^ ν / Gamma (ν + 1) * (β / (2 * ν)) ^ (μ - ν)) *
            exp ((β / 2) ^ 2 / (ν + 1)) :=
          mul_le_mul h2 h3 (exp_pos _).le (by positivity)
      _ ≤ ((β / 2) ^ ν / Gamma (ν + 1) * sqrtSumMajorant ν n.natAbs) *
            exp ((β / 2) ^ 2 / (ν + 1)) := by
          gcongr
      _ = C * sqrtSumMajorant ν n.natAbs := by rw [hC]; ring
  -- the majorant summed over `ℤ`
  have hF : HasSum (fun n : ℤ => sqrtSumMajorant ν n.natAbs)
      (∑' k, sqrtSumMajorant ν k + ∑' k, sqrtSumMajorant ν (k + 1)) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · simpa using (summable_sqrtSumMajorant ν).hasSum
    · have := ((summable_nat_add_iff 1).2 (summable_sqrtSumMajorant ν)).hasSum
      refine this.congr_fun (fun k => ?_)
      congr 1
  have hF2 : ∑' k, sqrtSumMajorant ν (k + 1) = ∑' k, sqrtSumMajorant ν k - 1 := by
    rw [(summable_sqrtSumMajorant ν).tsum_eq_zero_add]
    have : sqrtSumMajorant ν 0 = 1 := by
      simp [sqrtSumMajorant, one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hν0.le]
    rw [this]; ring
  have hsum := tsum_sqrtSumMajorant_le hν0.le
  have hnn : ∀ n : ℤ, 0 ≤ besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β :=
    fun n => besselI_nonneg (sqrt_nonneg _) hβ.le
  have hS : Summable (fun n : ℤ => besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β) :=
    Summable.of_nonneg_of_le hnn hterm (hF.summable.mul_left C)
  refine ⟨hS, ?_⟩
  calc ∑' n : ℤ, besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β
      ≤ ∑' n : ℤ, C * sqrtSumMajorant ν n.natAbs :=
        Summable.tsum_le_tsum hterm hS (hF.summable.mul_left C)
    _ = C * (∑' k, sqrtSumMajorant ν k + ∑' k, sqrtSumMajorant ν (k + 1)) := by
        rw [tsum_mul_left, hF.tsum_eq]
    _ ≤ C * (2 * ν + 5) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [hF2]; linarith
    _ = (2 * ν + 5) * exp ((β / 2) ^ 2 / (ν + 1)) * ((β / 2) ^ ν / Gamma (ν + 1)) := by
        rw [hC]; ring

/-- The bound of Paper Suppl. §S1.1.2 (label ssec:D.3) exactly as stated there: for `0 < β ≤ ν`
(`ν = a_* β`),
`∑_{n ∈ ℤ} I_{√(n²+ν²)}(β) ≤ (2ν + 5) e^{β²/(4ν)} (β/2)^ν/Γ(ν+1)`
(`e^{β²/(4ν)} = e^{β/(4a_*)}`). -/
theorem tsum_besselI_sqrt_le_paper {β ν : ℝ} (hβ : 0 < β) (hν : β ≤ ν) :
    ∑' n : ℤ, besselI (√((n : ℝ) ^ 2 + ν ^ 2)) β ≤
      (2 * ν + 5) * exp (β ^ 2 / (4 * ν)) * ((β / 2) ^ ν / Gamma (ν + 1)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le hβ hν
  refine (tsum_besselI_sqrt_le hβ hν).2.trans ?_
  have hh : 0 ≤ (β / 2) ^ ν / Gamma (ν + 1) :=
    div_nonneg (rpow_nonneg (by linarith) _) (Gamma_pos_of_pos (by linarith)).le
  have he : exp ((β / 2) ^ 2 / (ν + 1)) ≤ exp (β ^ 2 / (4 * ν)) := by
    apply exp_le_exp.2
    rw [div_pow, div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg β) (by positivity)
    nlinarith
  have h5 : 0 ≤ 2 * ν + 5 := by linarith
  calc (2 * ν + 5) * exp ((β / 2) ^ 2 / (ν + 1)) * ((β / 2) ^ ν / Gamma (ν + 1))
      ≤ (2 * ν + 5) * exp (β ^ 2 / (4 * ν)) * ((β / 2) ^ ν / Gamma (ν + 1)) := by
        gcongr

end U1
end


section
/- Upstream module U1.Special.BesselGen. -/
/-!
# The generating function of `I_n` and the Fourier expansion of `e^{x cos θ}`

Paper: Section 2 (Lemma 2.2: `∑_n I_{|n|}(β) = e^β` and the Fourier expansion of
`e^{β cos θ}/I_0(β)`), Suppl. §S2.1 (label S:proofsA) Step 1 (the Fourier coefficients `c_n(b)` of
`w_b`), and Suppl. §S1.1.2 (label ssec:D.3)
(`I_0(β) ≥ e^{β - 1/2}/(π √β)` for `β ≥ π^{-2}`).

* `U1.hasSum_besselI_laurent`: for `z ≠ 0`, `exp((x/2)(z + z⁻¹)) = ∑_{n ∈ ℤ} I_{|n|}(x) z^n`.
* `U1.hasSum_besselI_fourier`: `exp(x cos θ) = ∑_{n ∈ ℤ} I_{|n|}(x) e^{inθ}`, and the real form
  `U1.hasSum_besselI_cos`.
* `U1.hasSum_besselI_int`: `∑_{n ∈ ℤ} I_{|n|}(x) = e^x`.
* `U1.integral_exp_cos_mul_cexp`: `(1/2π) ∫_{-π}^{π} e^{x cos θ} e^{-ikθ} dθ = I_{|k|}(x)`.
* `U1.exp_sub_half_div_le_besselI_zero`: `e^{β-1/2}/(π√β) ≤ I_0(β)` for `β ≥ π^{-2}`.
-/

noncomputable section

open Real Filter Topology
open scoped Nat

namespace U1

/-- The bijection `ℤ × ℕ ≃ ℕ × ℕ`, `(n, m) ↦ (m + n⁺, m + n⁻)`, which groups the terms of the
product of two exponential series by the difference of their indices. -/
def laurentEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.2 + p.1.toNat, p.2 + (-p.1).toNat)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv p := by
    rcases p with ⟨n, m⟩
    simp only [Prod.mk.injEq]
    omega
  right_inv q := by
    rcases q with ⟨j, k⟩
    simp only [Prod.mk.injEq]
    omega

/-- Absolute convergence of the exponential series (Paper Lemma 2.2, generating function). -/
theorem summable_norm_exp_series (a : ℂ) : Summable (fun j : ℕ => ‖a ^ j / (j ! : ℂ)‖) := by
  refine (Real.summable_pow_div_factorial ‖a‖).congr (fun j => ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]

/-- The exponential series (Paper Lemma 2.2, generating function). -/
theorem hasSum_cexp_series (a : ℂ) : HasSum (fun j : ℕ => a ^ j / (j ! : ℂ)) (Complex.exp a) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp a

/-- The product of two exponential series over `ℕ × ℕ` (Paper Lemma 2.2, generating function). -/
theorem hasSum_prod_cexp_series (a b : ℂ) :
    HasSum (fun p : ℕ × ℕ => a ^ p.1 / (p.1 ! : ℂ) * (b ^ p.2 / (p.2 ! : ℂ)))
      (Complex.exp a * Complex.exp b) :=
  HasSum.mul (f := fun j : ℕ => a ^ j / (j ! : ℂ)) (g := fun j : ℕ => b ^ j / (j ! : ℂ))
    (hasSum_cexp_series a) (hasSum_cexp_series b)
    (summable_mul_of_summable_norm (f := fun j : ℕ => a ^ j / (j ! : ℂ))
      (g := fun j : ℕ => b ^ j / (j ! : ℂ)) (summable_norm_exp_series a)
      (summable_norm_exp_series b))

/-- The generating function (Laurent expansion): for `z ≠ 0` and real `x`,
`exp((x/2)(z + z⁻¹)) = ∑_{n ∈ ℤ} I_{|n|}(x) z^n`. -/
theorem hasSum_besselI_laurent (x : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => (besselI (n.natAbs : ℝ) x : ℂ) * z ^ n)
      (Complex.exp ((x / 2 : ℂ) * (z + z⁻¹))) := by
  have hF := hasSum_prod_cexp_series ((x / 2 : ℂ) * z) ((x / 2 : ℂ) * z⁻¹)
  have hab : Complex.exp ((x / 2 : ℂ) * z) * Complex.exp ((x / 2 : ℂ) * z⁻¹) =
      Complex.exp ((x / 2 : ℂ) * (z + z⁻¹)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [hab] at hF
  have hG := laurentEquiv.hasSum_iff.2 hF
  refine hG.prod_fiberwise (fun n => ?_)
  -- the fiber over `n`
  have hI := (Complex.hasSum_ofReal.2 (hasSum_besselI_natCast n.natAbs x)).mul_right (z ^ n)
  refine hI.congr_fun (fun m => ?_)
  simp only [Function.comp, laurentEquiv, Equiv.coe_fn_mk]
  rcases n with k | k
  · -- `n = k ≥ 0`
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast, Int.natAbs_natCast, zpow_natCast]
    rw [show (-(k : ℤ)).toNat = 0 by omega, add_zero]
    push_cast
    rw [mul_pow, mul_pow, inv_pow, pow_add, add_comm m k]
    field_simp
    ring
  · -- `n = -(k+1)`
    simp only [Int.toNat_negSucc, add_zero, Int.natAbs_negSucc, zpow_negSucc]
    rw [show (-(Int.negSucc k)).toNat = k + 1 by omega]
    push_cast
    rw [mul_pow, mul_pow, Nat.succ_eq_add_one, inv_pow, pow_add z m (k + 1),
      show 2 * m + (k + 1) = m + (m + (k + 1)) by ring, pow_add (x / 2 : ℂ) m (m + (k + 1))]
    field_simp

/-- The Fourier expansion `exp(x cos θ) = ∑_{n ∈ ℤ} I_{|n|}(x) e^{inθ}` (Paper Lemma 2.2 and
Suppl. §S2.1 (label S:proofsA), Step 1). -/
theorem hasSum_besselI_fourier (x θ : ℝ) :
    HasSum (fun n : ℤ => (besselI (n.natAbs : ℝ) x : ℂ) * Complex.exp (n * θ * Complex.I))
      (Real.exp (x * Real.cos θ) : ℂ) := by
  have h := hasSum_besselI_laurent x (Complex.exp_ne_zero (θ * Complex.I))
  have e1 : ∀ n : ℤ, Complex.exp (θ * Complex.I) ^ n = Complex.exp (n * θ * Complex.I) := by
    intro n; rw [← Complex.exp_int_mul]; ring_nf
  have e2 : Complex.exp ((x / 2 : ℂ) * (Complex.exp (θ * Complex.I) +
      (Complex.exp (θ * Complex.I))⁻¹)) = (Real.exp (x * Real.cos θ) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Complex.cos, show -(↑θ * Complex.I) = -↑θ * Complex.I by ring]
    ring
  simp only [e1, e2] at h
  exact h

/-- The real Fourier expansion `exp(x cos θ) = ∑_{n ∈ ℤ} I_{|n|}(x) cos(nθ)`. -/
theorem hasSum_besselI_cos (x θ : ℝ) :
    HasSum (fun n : ℤ => besselI (n.natAbs : ℝ) x * Real.cos (n * θ))
      (Real.exp (x * Real.cos θ)) := by
  have h := (hasSum_besselI_fourier x θ).mapL Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  refine h.congr_fun (fun n => ?_)
  rw [show (n : ℂ) * θ * Complex.I = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `∑_{n ∈ ℤ} I_{|n|}(x) = e^x` (Paper Lemma 2.2). -/
theorem hasSum_besselI_int (x : ℝ) :
    HasSum (fun n : ℤ => besselI (n.natAbs : ℝ) x) (Real.exp x) := by
  simpa using hasSum_besselI_cos x 0

/-- For natural order, `I_n(-x) = (-1)^n I_n(x)`. -/
theorem besselI_natCast_neg (n : ℕ) (x : ℝ) : besselI n (-x) = (-1) ^ n * besselI n x := by
  rw [besselI_natCast, besselI_natCast, ← tsum_mul_left]
  congr 1
  ext k
  rw [neg_div, neg_pow, pow_add, pow_mul, pow_add, pow_mul]
  simp
  ring

/-- `|I_n(x)| = I_n(|x|)` for natural `n` (Paper Suppl. §S2.1 (label S:proofsA), Step 1). -/
theorem abs_besselI_natCast (n : ℕ) (x : ℝ) : |besselI n x| = besselI n |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (besselI_nonneg (Nat.cast_nonneg n) hx)]
  · rw [abs_of_nonpos hx]
    have h := besselI_natCast_neg n (-x)
    rw [neg_neg] at h
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (besselI_nonneg (Nat.cast_nonneg n) (by linarith))]

/-- `∑_{n∈ℤ} |I_{|n|}(x)| < ∞` (Paper Lemma 2.2: `∑_n I_{|n|}(β) = e^β`). -/
theorem summable_abs_besselI_int (x : ℝ) :
    Summable (fun n : ℤ => |besselI (n.natAbs : ℝ) x|) := by
  simp only [abs_besselI_natCast]
  exact (hasSum_besselI_int |x|).summable

/-! ### The integral representation -/

/-- `∫_{-π}^{π} e^{imθ} dθ = 2π` if `m = 0` and `0` otherwise. -/
theorem integral_cexp_int_mul_I (m : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (m * θ * Complex.I) = if m = 0 then 2 * π else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have e : (fun θ : ℝ => Complex.exp (m * θ * Complex.I)) =
        fun θ : ℝ => Complex.exp ((m * Complex.I) * θ) := by
      funext θ; ring_nf
    rw [e, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((m : ℂ) * Complex.I * π) =
        Complex.exp ((m : ℂ) * Complex.I * ↑(-π)) := by
      have h1 := Complex.exp_int_mul_two_pi_mul_I m
      rw [show (m : ℂ) * Complex.I * π = (m : ℂ) * Complex.I * ↑(-π) + m * (2 * π * Complex.I) by
        push_cast; ring, Complex.exp_add, h1, mul_one]
    rw [h2, sub_self, zero_div]
    simp

/-- The integral representation (Paper Suppl. §S2.1 (label S:proofsA), Step 1):
`∫_{-π}^{π} e^{x cos θ} e^{-ikθ} dθ = 2π I_{|k|}(x)`. -/
theorem integral_exp_cos_mul_cexp (x : ℝ) (k : ℤ) :
    ∫ θ in (-π)..π, (Real.exp (x * Real.cos θ) : ℂ) * Complex.exp (-(k * θ * Complex.I)) =
      2 * (π : ℂ) * (besselI (k.natAbs : ℝ) x : ℂ) := by
  have hnorm : ∀ (n : ℤ) (θ : ℝ), ‖Complex.exp (n * θ * Complex.I)‖ = 1 := by
    intro n θ
    rw [show (n : ℂ) * θ * Complex.I = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm' : ∀ θ : ℝ, ‖Complex.exp (-(k * θ * Complex.I))‖ = 1 := by
    intro θ
    rw [show -((k : ℂ) * θ * Complex.I) = ((-k : ℤ) : ℂ) * θ * Complex.I by push_cast; ring]
    exact hnorm (-k) θ
  have hS : HasSum (fun n : ℤ => ∫ θ in (-π)..π, (besselI (n.natAbs : ℝ) x : ℂ) *
      Complex.exp (n * θ * Complex.I) * Complex.exp (-(k * θ * Complex.I)))
      (∫ θ in (-π)..π, (Real.exp (x * Real.cos θ) : ℂ) * Complex.exp (-(k * θ * Complex.I))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |besselI (n.natAbs : ℝ) x|)
    · intro n
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · intro n
      refine MeasureTheory.ae_of_all _ (fun θ _ => ?_)
      rw [norm_mul, norm_mul, hnorm, hnorm', Complex.norm_real, Real.norm_eq_abs, mul_one,
        mul_one]
    · exact MeasureTheory.ae_of_all _ (fun θ _ => summable_abs_besselI_int x)
    · exact intervalIntegrable_const
    · exact MeasureTheory.ae_of_all _ (fun θ _ => (hasSum_besselI_fourier x θ).mul_right _)
  have hval : ∀ n : ℤ, (∫ θ in (-π)..π, (besselI (n.natAbs : ℝ) x : ℂ) *
      Complex.exp (n * θ * Complex.I) * Complex.exp (-(k * θ * Complex.I))) =
      if n = k then 2 * (π : ℂ) * (besselI (k.natAbs : ℝ) x : ℂ) else 0 := by
    intro n
    have e : (fun θ : ℝ => (besselI (n.natAbs : ℝ) x : ℂ) * Complex.exp (n * θ * Complex.I) *
        Complex.exp (-(k * θ * Complex.I))) =
        fun θ : ℝ => (besselI (n.natAbs : ℝ) x : ℂ) *
          Complex.exp (((n - k : ℤ) : ℂ) * θ * Complex.I) := by
      funext θ
      rw [mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [e, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases hnk : n = k
    · subst hnk; simp; ring
    · simp [hnk, sub_eq_zero]
  have hS' : HasSum (fun n : ℤ => if n = k then 2 * (π : ℂ) * (besselI (k.natAbs : ℝ) x : ℂ) else 0)
      (∫ θ in (-π)..π, (Real.exp (x * Real.cos θ) : ℂ) * Complex.exp (-(k * θ * Complex.I))) :=
    hS.congr_fun (fun n => (hval n).symm)
  exact hS'.unique (hasSum_ite_eq k _)

/-- The real integral representation `(1/2π) ∫_{-π}^{π} e^{x cos θ} cos(kθ) dθ = I_{|k|}(x)`. -/
theorem integral_exp_cos_mul_cos (x : ℝ) (k : ℤ) :
    ∫ θ in (-π)..π, Real.exp (x * Real.cos θ) * Real.cos (k * θ) =
      2 * π * besselI (k.natAbs : ℝ) x := by
  have h := congrArg Complex.re (integral_exp_cos_mul_cexp x k)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (by
    apply Continuous.intervalIntegrable; fun_prop)] at h
  simp only [Complex.reCLM_apply] at h
  convert h using 1
  · congr 1
    funext θ
    rw [show -((k : ℂ) * θ * Complex.I) = ((-(k * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · norm_cast

/-- `I_0(x) = (1/2π) ∫_{-π}^{π} e^{x cos θ} dθ`. -/
theorem integral_exp_cos (x : ℝ) :
    ∫ θ in (-π)..π, Real.exp (x * Real.cos θ) = 2 * π * besselI 0 x := by
  simpa using integral_exp_cos_mul_cos x 0

/-- Paper Suppl. §S1.1.2 (label ssec:D.3) (proof of Lemma 2.6): `I_0(β) ≥ e^{β - 1/2}/(π √β)` for
`β ≥ π^{-2}`. -/
theorem exp_sub_half_div_le_besselI_zero {β : ℝ} (hβ : π⁻¹ ^ 2 ≤ β) :
    Real.exp (β - 1 / 2) / (π * √β) ≤ besselI 0 β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hsβ : 0 < √β := sqrt_pos.2 hβ0
  set a := 1 / √β with ha
  have ha0 : 0 < a := by positivity
  have hapi : a ≤ π := by
    rw [ha, div_le_iff₀ hsβ]
    have : π⁻¹ ≤ √β := by
      rw [show π⁻¹ = √(π⁻¹ ^ 2) by rw [sqrt_sq (by positivity)]]
      exact sqrt_le_sqrt hβ
    have := mul_le_mul_of_nonneg_left this pi_pos.le
    rwa [mul_inv_cancel₀ pi_pos.ne'] at this
  have ha2 : β * a ^ 2 = 1 := by
    rw [ha, div_pow, sq_sqrt hβ0.le]; field_simp
  have hcont : Continuous (fun θ : ℝ => Real.exp (β * Real.cos θ)) := by fun_prop
  have h1 : ∫ θ in (-a)..a, Real.exp (β * Real.cos θ) ≤ ∫ θ in (-π)..π, Real.exp (β * Real.cos θ) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hapi
      (MeasureTheory.ae_of_all _ (fun θ => (Real.exp_pos _).le)) (hcont.intervalIntegrable _ _)
  have h2 : ∫ θ in (-a)..a, Real.exp (β - 1 / 2) ≤ ∫ θ in (-a)..a, Real.exp (β * Real.cos θ) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) (fun θ hθ => Real.exp_le_exp.2 ?_)
    have hθ2 : θ ^ 2 ≤ a ^ 2 := sq_le_sq' hθ.1 hθ.2
    have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  rw [intervalIntegral.integral_const, integral_exp_cos, smul_eq_mul] at *
  have h3 : (a - -a) * Real.exp (β - 1 / 2) ≤ 2 * π * besselI 0 β := h2.trans h1
  rw [div_le_iff₀ (by positivity)]
  have : Real.exp (β - 1 / 2) = a * √β * Real.exp (β - 1 / 2) := by
    rw [ha]; field_simp
  nlinarith [Real.exp_pos (β - 1 / 2)]

end U1
end


section
/- Upstream module U1.Numerics.Lemma26. -/
/-!
# The Chernoff bound at the saddle point (paper Lemma 2.6, §S1.1.2 (label `ssec:D.3`))

Paper: "Area law for three-dimensional U(1) lattice gauge theory with the Wilson action at every
coupling", proof of Lemma 2.6 (supplement §S1.1.2 (label `ssec:D.3`), "The computation behind (2.4)
(label `eq:2.cdelta`)").

With `ν := a*β` in Lemma 2.4(iv), the paper bounds
`e^{ν²ε/2} Σ_{n∈ℤ} I_{√(n²+ν²)}(β) / I_0(β)`, `ε = 1/(Kβ)`, using
* the sum over `n ∈ ℤ`: BESSEL's `U1.tsum_besselI_sqrt_le` (from the series of `I_μ`,
  `Γ(μ+k+1) ≥ Γ(μ+1)(μ+1)^k` and the log-convexity of `Γ`);
* Stirling's inequality `Γ(x+1) ≥ (x/e)^x` (BESSEL's `U1.rpow_div_exp_le_Gamma_add_one`);
* `I_0(β) = (1/π)∫_0^π e^{β cos θ} dθ ≥ e^{β−1/2}/(π√β)` for `β ≥ π⁻²`
  (`besselI_zero_eq_integral`, from BESSEL's `U1.integral_exp_cos_mul_cos`; `besselI_zero_ge`).

The modified Bessel function is the model's `U1.besselI` (`U1/Special/BesselI.lean`).  Main result:
`chernoff_saddle_bound`, which with Lemma 2.4(iv) gives (2.4) (label `eq:2.cdelta`).
-/

namespace U1.Numerics

open Real Set Filter Topology MeasureTheory

/-! ### `I_0` as an integral -/

/-- Paper §S1.1.2 (label `ssec:D.3`): `I_0(β) = (1/π) ∫_0^π e^{β cos θ} dθ` (the case `k = 0` of
BESSEL's `U1.integral_exp_cos_mul_cos`, folded onto `[0, π]` by evenness). -/
theorem besselI_zero_eq_integral (β : ℝ) :
    besselI 0 β = (1 / π) * ∫ θ in (0 : ℝ)..π, exp (β * cos θ) := by
  have h := integral_exp_cos_mul_cos β 0
  simp only [Int.cast_zero, zero_mul, cos_zero, mul_one, Int.natAbs_zero, Nat.cast_zero] at h
  have hc : Continuous fun θ => exp (β * cos θ) := by fun_prop
  have hneg : ∫ θ in (-π)..0, exp (β * cos θ) = ∫ θ in (0 : ℝ)..π, exp (β * cos θ) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun θ => exp (β * cos θ))
    simp only [cos_neg, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), hneg] at h
  field_simp
  linarith

/-- Paper §S1.1.2 (label `ssec:D.3`): `I_0(β) ≥ e^{β−1/2}/(π√β)` for `β ≥ π⁻²`, from
`cos θ ≥ 1 − θ²/2` on
`[0, β^{−1/2}] ⊆ [0, π]`. -/
theorem besselI_zero_ge {β : ℝ} (hβ : π⁻¹ ^ 2 ≤ β) :
    exp (β - 1 / 2) / (π * √β) ≤ besselI 0 β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hsβ : 0 < √β := sqrt_pos.mpr hβ0
  set s := 1 / √β with hs
  have hs0 : 0 ≤ s := by positivity
  have hsπ : s ≤ π := by
    rw [hs, div_le_iff₀ hsβ]
    have : π⁻¹ ≤ √β := by
      rw [← sqrt_sq (inv_nonneg.mpr pi_pos.le)]; exact sqrt_le_sqrt hβ
    have := mul_le_mul_of_nonneg_left this pi_pos.le
    rwa [mul_inv_cancel₀ pi_pos.ne'] at this
  have hss : β * s ^ 2 = 1 := by
    rw [hs, div_pow, sq_sqrt hβ0.le]; field_simp
  rw [besselI_zero_eq_integral]
  have hcont : Continuous fun θ => exp (β * cos θ) := by fun_prop
  calc exp (β - 1 / 2) / (π * √β) = (1 / π) * ∫ _ in (0 : ℝ)..s, exp (β - 1 / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hs]; field_simp
    _ ≤ (1 / π) * ∫ θ in (0 : ℝ)..s, exp (β * cos θ) := by
        gcongr
        refine intervalIntegral.integral_mono_on hs0 intervalIntegrable_const
          (hcont.intervalIntegrable _ _) fun θ hθ => ?_
        apply exp_le_exp.mpr
        have h1 := one_sub_sq_div_two_le_cos (x := θ)
        have h2 : θ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
        nlinarith
    _ ≤ (1 / π) * ∫ θ in (0 : ℝ)..π, exp (β * cos θ) := by
        gcongr
        refine intervalIntegral.integral_mono_interval le_rfl hs0 hsπ ?_
          (hcont.intervalIntegrable _ _)
        exact Eventually.of_forall fun θ => (exp_pos _).le

/-! ### The bound at the saddle point -/

/-- Paper §S1.1.2 (label `ssec:D.3`) (Stirling step): `log h(ν) ≤ −a*β(log 2a* − 1)`, i.e.
`h(aβ) ≤ e^{−aβ(log 2a − 1)}`. -/
lemma rpow_div_Gamma_saddle_le {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    (β / 2) ^ (a * β) / Gamma (a * β + 1) ≤ exp (-(a * β) * (log (2 * a) - 1)) := by
  set ν := a * β with hνdef
  have hν : 0 < ν := by positivity
  have hS : ν ^ ν * exp (-ν) ≤ Gamma (ν + 1) := by
    have := rpow_div_exp_le_Gamma_add_one hν.le
    rwa [div_rpow hν.le (exp_pos 1).le, exp_one_rpow, div_eq_mul_inv, ← exp_neg] at this
  have hΓ : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  calc (β / 2) ^ ν / Gamma (ν + 1) ≤ (β / 2) ^ ν / (ν ^ ν * exp (-ν)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hS
    _ = exp (-ν * (log (2 * a) - 1)) := by
        rw [rpow_def_of_pos (by positivity), rpow_def_of_pos hν, ← exp_add, ← exp_sub]
        congr 1
        rw [hνdef, log_div hβ.ne' (by norm_num), log_mul ha.ne' hβ.ne',
          log_mul (by norm_num) ha.ne']
        ring

/-- **Paper Lemma 2.6, the computation behind (2.4) (label `eq:2.cdelta`)** (supplement §S1.1.2
(label `ssec:D.3`)).  Let `K > e/2`,
`β ≥ π⁻²`, `a = a*(K)`, `ν = aβ`, `ε = 1/(Kβ)`.  Then `Σ_{n∈ℤ} I_{√(n²+ν²)}(β)` converges,
`I_0(β) > 0`, and
`log(e^{ν²ε/2} Σ_n I_{√(n²+ν²)}(β)/I_0(β)) ≤ −β(c_δ^sp(K) − 1/(4a)) + log((2aβ+5)π√β) + ½`. -/
theorem chernoff_saddle_bound {K β : ℝ} (hK : exp 1 / 2 < K) (hβ : π⁻¹ ^ 2 ≤ β) :
    Summable (fun n : ℤ => besselI √((n : ℝ) ^ 2 + (aStar K * β) ^ 2) β) ∧
    0 < besselI 0 β ∧
    log (exp ((aStar K * β) ^ 2 * (1 / (K * β)) / 2) *
        (∑' n : ℤ, besselI √((n : ℝ) ^ 2 + (aStar K * β) ^ 2) β) / besselI 0 β) ≤
      -β * (csp K - 1 / (4 * aStar K)) + log ((2 * aStar K * β + 5) * π * √β) + 1 / 2 := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have hK0 : 0 < K := lt_trans (by positivity) hK
  set a := aStar K with hadef
  have ha1 : 1 < a := one_lt_aStar hK
  have haK : a = K * log (2 * a) := (aStar_spec hK).2
  set ν := a * β with hνdef
  have hν0 : 0 < ν := by positivity
  have hβν : β ≤ ν := by rw [hνdef]; nlinarith
  -- the sum over `n` (BESSEL's `tsum_besselI_sqrt_le`), with `e^{(β/2)²/(ν+1)} ≤ e^{β/(4a)}`
  obtain ⟨hsum, hS0⟩ := tsum_besselI_sqrt_le hβ0 hβν
  have hexp : exp ((β / 2) ^ 2 / (ν + 1)) ≤ exp (β / (4 * a)) := by
    apply exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by positivity), hνdef]
    nlinarith
  have hΓ : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hS : ∑' n : ℤ, besselI √((n : ℝ) ^ 2 + ν ^ 2) β ≤
      (2 * ν + 5) * exp (β / (4 * a)) * ((β / 2) ^ ν / Gamma (ν + 1)) := by
    refine hS0.trans ?_
    gcongr
  have hSpos : 0 < ∑' n : ℤ, besselI √((n : ℝ) ^ 2 + ν ^ 2) β :=
    hsum.tsum_pos (fun n => besselI_nonneg (sqrt_nonneg _) hβ0.le) 0
      (besselI_pos (sqrt_nonneg _) hβ0)
  have hI0 := besselI_zero_ge hβ
  have hI0pos : 0 < exp (β - 1 / 2) / (π * √β) := by positivity
  refine ⟨hsum, lt_of_lt_of_le hI0pos hI0, ?_⟩
  have hsqrt : 0 < √β := sqrt_pos.mpr hβ0
  have hh := rpow_div_Gamma_saddle_le hβ0 (by linarith : 0 < a)
  -- assemble
  set A := (a * β) ^ 2 * (1 / (K * β)) / 2 with hA
  set E := -β * (csp K - 1 / (4 * a)) + 1 / 2 with hE
  set P := (2 * a * β + 5) * π * √β with hP
  have hPpos : 0 < P := by positivity
  have hL : a / K = log (2 * a) := by rw [div_eq_iff hK0.ne']; linarith
  have hkey : A + β / (4 * a) - ν * (log (2 * a) - 1) - (β - 1 / 2) = E := by
    rw [hE, hνdef, hA]
    unfold csp
    rw [← hadef, ← hL]
    field_simp
    ring
  have e1 : exp E * exp (β - 1 / 2) =
      exp A * exp (β / (4 * a)) * exp (-ν * (log (2 * a) - 1)) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; linarith [hkey]
  have e2 : P / (π * √β) = 2 * ν + 5 := by
    rw [hP, hνdef]; field_simp
  have hX : exp A * (∑' n : ℤ, besselI √((n : ℝ) ^ 2 + ν ^ 2) β) / besselI 0 β ≤
      exp E * P := by
    rw [div_le_iff₀ (lt_of_lt_of_le hI0pos hI0)]
    calc exp A * ∑' n : ℤ, besselI √((n : ℝ) ^ 2 + ν ^ 2) β
        ≤ exp A * ((2 * ν + 5) * exp (β / (4 * a)) * ((β / 2) ^ ν / Gamma (ν + 1))) := by
          gcongr
      _ ≤ exp A * ((2 * ν + 5) * exp (β / (4 * a)) * exp (-ν * (log (2 * a) - 1))) := by
          gcongr
      _ = exp E * exp (β - 1 / 2) * (P / (π * √β)) := by rw [e1, e2]; ring
      _ = exp E * P * (exp (β - 1 / 2) / (π * √β)) := by ring
      _ ≤ exp E * P * besselI 0 β := by gcongr
  have hXpos : 0 < exp A * (∑' n : ℤ, besselI √((n : ℝ) ^ 2 + ν ^ 2) β) / besselI 0 β :=
    div_pos (mul_pos (exp_pos _) hSpos) (lt_of_lt_of_le hI0pos hI0)
  calc log (exp A * (∑' n : ℤ, besselI √((n : ℝ) ^ 2 + ν ^ 2) β) / besselI 0 β)
      ≤ log (exp E * P) := log_le_log hXpos hX
    _ = -β * (csp K - 1 / (4 * a)) + log P + 1 / 2 := by
        rw [log_mul (exp_pos _).ne' hPpos.ne', log_exp, hE]; ring

/-- **Paper Lemma 2.6, (2.4) (label `eq:2.cdelta`).**  If `δ > 0` is bounded by the Chernoff
quantity of
Lemma 2.4(iv) at `ν = a*β`, `ε = 1/(Kβ)`, then
`log δ ≤ −β(c_δ^sp(K) − 1/(4a*)) + log((2a*β+5)π√β) + ½`. -/
theorem log_delta_le {K β δ : ℝ} (hK : exp 1 / 2 < K) (hβ : π⁻¹ ^ 2 ≤ β) (hδ : 0 < δ)
    (h24 : δ ≤ exp ((aStar K * β) ^ 2 * (1 / (K * β)) / 2) *
      (∑' n : ℤ, besselI √((n : ℝ) ^ 2 + (aStar K * β) ^ 2) β) / besselI 0 β) :
    log δ ≤ -β * (csp K - 1 / (4 * aStar K)) + log ((2 * aStar K * β + 5) * π * √β) + 1 / 2 :=
  (log_le_log hδ h24).trans (chernoff_saddle_bound hK hβ).2.2

/-! ### From (2.4) (label `eq:2.cdelta`) to (2.5) (label `eq:2.threshold`) -/

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  linarith

/-- The correction term of (2.4) (label `eq:2.cdelta`) is `o(β)`: for `β ≥ 1`,
`log((2aβ+5)π√β) + ½ ≤ log((2a+5)π) + ½ + 4√β`. -/
lemma cdelta_correction_le {a β : ℝ} (ha : 0 < a) (hβ : 1 ≤ β) :
    log ((2 * a * β + 5) * π * √β) + 1 / 2 ≤ log ((2 * a + 5) * π) + 1 / 2 + 4 * √β := by
  have hβ0 : 0 < β := by linarith
  have hs : √β ≤ β := by
    rw [sqrt_le_left hβ0.le]; nlinarith
  have hs1 : 1 ≤ √β := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hβ
  have h1 : (2 * a * β + 5) * π * √β ≤ ((2 * a + 5) * π) * β ^ 2 := by
    have : 2 * a * β + 5 ≤ (2 * a + 5) * β := by nlinarith
    calc (2 * a * β + 5) * π * √β ≤ ((2 * a + 5) * β) * π * β := by
          gcongr
      _ = ((2 * a + 5) * π) * β ^ 2 := by ring
  have h2 : log ((2 * a * β + 5) * π * √β) ≤ log ((2 * a + 5) * π) + 2 * log β := by
    calc log ((2 * a * β + 5) * π * √β) ≤ log (((2 * a + 5) * π) * β ^ 2) :=
          log_le_log (by positivity) h1
      _ = log ((2 * a + 5) * π) + 2 * log β := by
          rw [log_mul (by positivity) (by positivity), log_pow]; push_cast; ring
  have h3 : log β ≤ 2 * √β := log_le_two_sqrt hβ0
  linarith

/-- Paper Lemma 2.6: (2.4) (label `eq:2.cdelta`) gives `c_δ(K)/(2K) ≥ θ` for all large `β`, for
every
`θ < (c_δ^sp(K) − 1/(4a*))/(2K)` (here `c_δ(K) = |log δ|/β`). -/
theorem eventually_cdelta_ge {K θ : ℝ} (hK : exp 1 / 2 < K)
    (hθ : θ < (csp K - 1 / (4 * aStar K)) / (2 * K)) :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β, β₁ ≤ β → ∀ δ, 0 < δ →
      log δ ≤ -β * (csp K - 1 / (4 * aStar K)) + log ((2 * aStar K * β + 5) * π * √β) + 1 / 2 →
      θ ≤ |log δ| / β / (2 * K) := by
  have hK0 : 0 < K := lt_trans (by positivity) hK
  set a := aStar K with hadef
  have ha : 0 < a := lt_trans one_pos (one_lt_aStar hK)
  set c := csp K - 1 / (4 * a) with hc
  set η := c / (2 * K) - θ with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set c₁ := log ((2 * a + 5) * π) + 1 / 2 with hc₁
  have hc₁0 : 0 ≤ c₁ := by
    have : 1 ≤ (2 * a + 5) * π := by nlinarith [pi_gt_three]
    have := log_nonneg this
    linarith
  refine ⟨max 1 (max (c₁ / (K * η)) ((4 / (K * η)) ^ 2)), le_max_left _ _, ?_⟩
  intro β hβ δ hδ hlog
  have hβ1 : 1 ≤ β := le_trans (le_max_left _ _) hβ
  have hβa : c₁ / (K * η) ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβb : (4 / (K * η)) ^ 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hβ0 : 0 < β := by linarith
  have hsβ : 0 < √β := sqrt_pos.mpr hβ0
  have hcorr := cdelta_correction_le ha hβ1
  -- `4/(Kη) ≤ √β`
  have hsq : 4 / (K * η) ≤ √β := by
    rw [show 4 / (K * η) = √((4 / (K * η)) ^ 2) by rw [sqrt_sq (by positivity)]]
    exact sqrt_le_sqrt hβb
  have hA : c₁ / (2 * K * β) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hβa
    nlinarith
  have hB : 4 * √β / (2 * K * β) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hββ : β = √β * √β := (mul_self_sqrt hβ0.le).symm
    rw [div_le_iff₀ (by positivity)] at hsq
    nlinarith
  have hneg : -log δ ≥ β * c - (c₁ + 4 * √β) := by linarith
  have habs : -log δ ≤ |log δ| := neg_le_abs _
  rw [div_div, le_div_iff₀ (by positivity)]
  have key : c / (2 * K) - (c₁ + 4 * √β) / (2 * K * β) ≤ |log δ| / (2 * K * β) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : (c * (2 * K * β) - 2 * K * (c₁ + 4 * √β)) * (2 * K * β) =
        (2 * K) * (2 * K * β) * (β * c - (c₁ + 4 * √β)) := by ring
    rw [this]
    have h2 : (2 * K) * (2 * K * β) * (β * c - (c₁ + 4 * √β)) ≤
        (2 * K) * (2 * K * β) * |log δ| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hsplit : (c₁ + 4 * √β) / (2 * K * β) = c₁ / (2 * K * β) + 4 * √β / (2 * K * β) := by
    ring
  have hfinal : θ ≤ |log δ| / (2 * K * β) := by linarith
  rw [le_div_iff₀ (by positivity)] at hfinal
  linarith

/-- **Paper Lemma 2.6, (2.5) (label `eq:2.threshold`).**  For `K > K* = 377.38` put
`ε_K := ½(c_δ^sp(K)/(2K) − 14.9662)`.  Then `ε_K ≥ 9·10⁻⁵`, and there is `β₁(K) ≥ 1` such that
for `β ≥ β₁(K)`, every `δ > 0` satisfying (2.4) (label `eq:2.cdelta`) has
`c_δ(K)/(2K) ≥ 14.9662 + ε_K`, where
`c_δ(K) = |log δ|/β`. -/
theorem threshold_of_cdelta_bound {K : ℝ} (hK : 377.38 < K) :
    9e-5 ≤ (csp K / (2 * K) - 14.9662) / 2 ∧
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β, β₁ ≤ β → ∀ δ, 0 < δ →
      log δ ≤ -β * (csp K - 1 / (4 * aStar K)) + log ((2 * aStar K * β + 5) * π * √β) + 1 / 2 →
      14.9662 + (csp K / (2 * K) - 14.9662) / 2 ≤ |log δ| / β / (2 * K) := by
  have hKe : exp 1 / 2 < K := lt_trans (by have := exp_one_lt_d9; linarith) hK
  have hε := epsK_ge hK
  refine ⟨hε, eventually_cdelta_ge hKe ?_⟩
  have h8 := inv_eight_K_aStar_lt hK.le
  have hK0 : 0 < K := by linarith
  have ha0 : 0 < aStar K := lt_trans one_pos (one_lt_aStar hKe)
  have e : (csp K - 1 / (4 * aStar K)) / (2 * K) = csp K / (2 * K) - 1 / (8 * K * aStar K) := by
    field_simp; ring
  rw [e]
  linarith

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Watson.Series. -/
/-!
# The power series of `g(t)³` and the head integral `∫_0^T g³`

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 (`v_Cb(0)`, Watson's integral).

`g(t) = (1/π)∫_0^π e^{−2t(1−cos θ)} dθ = e^{−2t} I₀(2t) = e^{−2t} Σ_k t^{2k}/(k!)²`
(`hasSum_heat0`, from `besselI_zero_eq_integral` and BESSEL's `U1.hasSum_besselI_natCast`), so
`g(t)³ = e^{−6t} Σ_n b_n t^{2n}` with `b_n = Σ_{i+j+l=n} 1/(i! j! l!)²` (two Cauchy products,
`hasSum_heat0_cube`), and
`∫_0^T g³ = Σ_n b_n J_n(T)`, `J_n(T) = ∫_0^T e^{−6t} t^{2n} dt` (`hasSum_head`).
`J_k` has the closed form `k!/a^{k+1} (1 − e^{−aT} Σ_{m≤k} (aT)^m/m!)` (`integral_exp_mul_pow`).
The coefficients satisfy `b_n ≤ 9ⁿ/(n!)²` (`wb_le`), which bounds the truncation.
-/

namespace U1.Numerics

open MeasureTheory Real Set Filter Finset

/-- `a_k = 1/(k!)²`, the coefficients of `I₀(2t) = Σ_k a_k t^{2k}`. -/
noncomputable def wa (k : ℕ) : ℝ := 1 / (k.factorial : ℝ) ^ 2

/-- `c_m = Σ_{i ≤ m} a_i a_{m−i}` (the coefficients of `I₀(2t)²`). -/
noncomputable def wc (m : ℕ) : ℝ := ∑ i ∈ range (m + 1), wa i * wa (m - i)

/-- `b_n = Σ_{m ≤ n} c_m a_{n−m} = Σ_{i+j+l=n} 1/(i! j! l!)²` (the coefficients of `I₀(2t)³`). -/
noncomputable def wb (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), wc m * wa (n - m)

lemma wa_nonneg (k : ℕ) : 0 ≤ wa k := by unfold wa; positivity
lemma wc_nonneg (m : ℕ) : 0 ≤ wc m := sum_nonneg fun _ _ => mul_nonneg (wa_nonneg _) (wa_nonneg _)
lemma wb_nonneg (n : ℕ) : 0 ≤ wb n := sum_nonneg fun _ _ => mul_nonneg (wc_nonneg _) (wa_nonneg _)

/-- `e^{2t} g(t) = I₀(2t) = Σ_k a_k (t²)^k`. -/
theorem hasSum_heat0 (t : ℝ) :
    HasSum (fun k => wa k * (t ^ 2) ^ k) (exp (2 * t) * heat0 t) := by
  have hg : exp (2 * t) * heat0 t = besselI ((0 : ℕ) : ℝ) (2 * t) := by
    rw [Nat.cast_zero, besselI_zero_eq_integral]; unfold heat0
    have e : ∀ θ, exp (-(2 * t * (1 - cos θ))) = exp (-(2 * t)) * exp (2 * t * cos θ) := by
      intro θ; rw [← exp_add]; ring_nf
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    have : exp (2 * t) * exp (-(2 * t)) = 1 := by rw [← exp_add]; simp
    calc exp (2 * t) * (1 / π * (exp (-(2 * t)) * ∫ θ in (0 : ℝ)..π, exp (2 * t * cos θ)))
        = (exp (2 * t) * exp (-(2 * t))) * (1 / π * ∫ θ in (0 : ℝ)..π, exp (2 * t * cos θ)) := by
          ring
      _ = 1 / π * ∫ θ in (0 : ℝ)..π, exp (2 * t * cos θ) := by rw [this, one_mul]
  rw [hg]
  convert hasSum_besselI_natCast 0 (2 * t) using 1
  ext k
  simp only [add_zero]
  rw [wa, show 2 * t / 2 = t by ring, pow_mul]
  field_simp

lemma summable_norm_wa_mul {x : ℝ} (hx : 0 ≤ x) : Summable fun k => ‖wa k * x ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (Real.summable_pow_div_factorial x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wa_nonneg k) (pow_nonneg hx k)), wa]
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have hx' : 0 ≤ x ^ k := pow_nonneg hx k
  have hff : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hff hx']

/-- `g(t)³ = e^{−6t} Σ_n b_n (t²)^n` (two Cauchy products). -/
theorem hasSum_heat0_cube (t : ℝ) :
    HasSum (fun n => wb n * (t ^ 2) ^ n) (exp (6 * t) * heat0 t ^ 3) := by
  set x := t ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hA := hasSum_heat0 t
  have hnA := summable_norm_wa_mul hx0
  -- square
  have h2 := hasSum_sum_range_mul_of_summable_norm hnA hnA
  rw [hA.tsum_eq] at h2
  have hc : ∀ m, ∑ k ∈ range (m + 1), wa k * x ^ k * (wa (m - k) * x ^ (m - k)) = wc m * x ^ m := by
    intro m; rw [wc, sum_mul]; refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show x ^ m = x ^ k * x ^ (m - k) by rw [← pow_add]; congr 1; omega]; ring
  simp_rw [hc] at h2
  have hnC : Summable fun m => ‖wc m * x ^ m‖ := by
    refine (h2.summable).congr fun m => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wc_nonneg m) (pow_nonneg hx0 m))]
  -- cube
  have h3 := hasSum_sum_range_mul_of_summable_norm hnC hnA
  rw [h2.tsum_eq, hA.tsum_eq] at h3
  have hb : ∀ n, ∑ k ∈ range (n + 1), wc k * x ^ k * (wa (n - k) * x ^ (n - k)) = wb n * x ^ n := by
    intro n; rw [wb, sum_mul]; refine sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add]; congr 1; omega]; ring
  simp_rw [hb] at h3
  convert h3 using 1
  have e6 : exp (6 * t) = exp (2 * t) * exp (2 * t) * exp (2 * t) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [e6]; ring

/-! ### The integrals `J_k(T) = ∫_0^T e^{−at} t^k dt` -/

lemma hasDerivAt_neg_exp_div {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -(exp (-(a * t)) / a)) (exp (-(a * x))) x := by
  have e : (fun t : ℝ => -(exp (-(a * t)) / a)) = fun t => -(exp (-a * t) / a) := by
    ext t; ring_nf
  rw [e]
  have h := (((hasDerivAt_id' x).const_mul (-a)).exp.div_const a).neg
  refine h.congr_deriv ?_
  field_simp

/-- Integration by parts: `J_{k+1} = −T^{k+1} e^{−aT}/a + ((k+1)/a) J_k`. -/
lemma integral_exp_mul_pow_succ {a T : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ t in (0 : ℝ)..T, exp (-(a * t)) * t ^ (k + 1) =
      -(T ^ (k + 1) * exp (-(a * T)) / a) +
        (k + 1) / a * ∫ t in (0 : ℝ)..T, exp (-(a * t)) * t ^ k := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ => t ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => by
    simpa using hasDerivAt_pow (k + 1) x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ => -(exp (-(a * t)) / a))
      (exp (-(a * x))) x := fun x _ => hasDerivAt_neg_exp_div ha x
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k).intervalIntegrable 0 T)
    ((by fun_prop : Continuous fun x : ℝ => exp (-(a * x))).intervalIntegrable 0 T)
  have e1 : (fun t => exp (-(a * t)) * t ^ (k + 1)) = fun t => t ^ (k + 1) * exp (-(a * t)) := by
    ext t; ring
  rw [e1, h]
  have e2 : ∫ x in (0 : ℝ)..T, ((k + 1 : ℕ) : ℝ) * x ^ k * -(exp (-(a * x)) / a) =
      -((k + 1) / a * ∫ t in (0 : ℝ)..T, exp (-(a * t)) * t ^ k) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext x; push_cast; field_simp
  rw [e2]
  simp only [ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, neg_zero, exp_zero, sub_zero]
  ring

/-- `∫_0^T e^{−at} t^k dt = k!/a^{k+1} (1 − e^{−aT} Σ_{m ≤ k} (aT)^m/m!)` for `a > 0`. -/
theorem integral_exp_mul_pow {a T : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ t in (0 : ℝ)..T, exp (-(a * t)) * t ^ k =
      k.factorial / a ^ (k + 1) *
        (1 - exp (-(a * T)) * ∑ m ∈ range (k + 1), (a * T) ^ m / m.factorial) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      range_one, sum_singleton, div_one]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ => -(exp (-(a * t)) / a))
        (exp (-(a * x))) x := fun x _ => hasDerivAt_neg_exp_div ha x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ => exp (-(a * x))).intervalIntegrable 0 T)]
    simp only [mul_zero, neg_zero, exp_zero]
    field_simp
    ring
  | succ k ih =>
    rw [integral_exp_mul_pow_succ ha, ih, sum_range_succ (n := k + 1)]
    generalize (∑ m ∈ range (k + 1), (a * T) ^ m / (m.factorial : ℝ)) = S
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ### The head integral `∫_0^T g³ = Σ_n b_n J_{2n}(T)` -/

/-- `∫_0^T g(t)³ dt = Σ_n b_n ∫_0^T e^{−6t} t^{2n} dt` for `T ≥ 0`. -/
theorem hasSum_head {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun n => wb n * ∫ t in (0 : ℝ)..T, exp (-(6 * t)) * t ^ (2 * n))
      (∫ t in (0 : ℝ)..T, heat0 t ^ 3) := by
  have hcube := hasSum_heat0_cube T
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => wb n * (T ^ 2) ^ n) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ => wb n * (exp (-(6 * t)) * t ^ (2 * n)))
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hT] at ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wb_nonneg n) (by positivity)), pow_mul]
    have h1 : exp (-(6 * t)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have h2 : (t ^ 2) ^ n ≤ (T ^ 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ ht0 ht.2 2) n
    have h3 := wb_nonneg n
    have h4 : 0 ≤ (t ^ 2) ^ n := by positivity
    calc wb n * (exp (-(6 * t)) * (t ^ 2) ^ n) ≤ wb n * (1 * (t ^ 2) ^ n) := by gcongr
      _ ≤ wb n * (T ^ 2) ^ n := by rw [one_mul]; gcongr
  · exact Eventually.of_forall fun t _ => hcube.summable
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hT] at ht
    have h := (hasSum_heat0_cube t).mul_left (exp (-(6 * t)))
    have e : exp (-(6 * t)) * (exp (6 * t) * heat0 t ^ 3) = heat0 t ^ 3 := by
      rw [← mul_assoc, ← exp_add]; simp
    rw [e] at h
    convert h using 1
    ext n; rw [pow_mul]; ring

/-! ### The bound `b_n ≤ 9ⁿ/(n!)²` -/

lemma sum_inv_factorial_mul (m : ℕ) :
    ∑ i ∈ range (m + 1), 1 / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) =
      2 ^ m / m.factorial := by
  have h := Nat.sum_range_choose m
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [eq_div_iff hm.ne', sum_mul]
  have : ∀ i ∈ range (m + 1), 1 / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) * m.factorial =
      (m.choose i : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.cast_choose ℝ (by omega)]; field_simp
  rw [sum_congr rfl this]
  exact_mod_cast h

lemma sum_two_pow_div (n : ℕ) :
    ∑ m ∈ range (n + 1), 2 ^ m / (m.factorial : ℝ) * (1 / ((n - m).factorial : ℝ)) =
      3 ^ n / n.factorial := by
  have h := add_pow (2 : ℝ) 1 n
  simp only [one_pow, mul_one] at h
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [eq_div_iff hn.ne', sum_mul, show (3 : ℝ) = 2 + 1 by norm_num, h]
  refine sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [Nat.cast_choose ℝ (by omega)]; field_simp

/-- `c_m ≤ (2^m/m!)²` and `b_n ≤ (3ⁿ/n!)² = 9ⁿ/(n!)²` (sum of squares ≤ square of the sum). -/
theorem wb_le (n : ℕ) : wb n ≤ 9 ^ n / (n.factorial : ℝ) ^ 2 := by
  have hc : ∀ m, wc m ≤ (2 ^ m / (m.factorial : ℝ)) ^ 2 := by
    intro m
    rw [← sum_inv_factorial_mul m, wc]
    refine le_trans (le_of_eq ?_) (sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity)
    refine sum_congr rfl fun i _ => ?_
    unfold wa; field_simp
  calc wb n = ∑ m ∈ range (n + 1), wc m * wa (n - m) := rfl
    _ ≤ ∑ m ∈ range (n + 1), (2 ^ m / (m.factorial : ℝ) * (1 / ((n - m).factorial : ℝ))) ^ 2 := by
        refine sum_le_sum fun m _ => ?_
        rw [mul_pow, wa, one_div_pow]
        exact mul_le_mul_of_nonneg_right (hc m) (by positivity)
    _ ≤ (∑ m ∈ range (n + 1), 2 ^ m / (m.factorial : ℝ) * (1 / ((n - m).factorial : ℝ))) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg fun m _ => by positivity
    _ = 9 ^ n / (n.factorial : ℝ) ^ 2 := by
        rw [sum_two_pow_div, div_pow, ← pow_mul, show (3 : ℝ) ^ (n * 2) = 9 ^ n by
          rw [pow_mul']; norm_num]

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Watson.Tail. -/
/-!
# Two-sided bounds on the heat kernel `g(t)` for large `t` (the tail `∫_T^∞ g³`)

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 (`v_Cb(0)`).

`g(t) = (2/π) ∫_0^{π/2} e^{−4t sin²φ} dφ`.  With `s = sin²φ`, `cos φ = (1 − s)^{1/2}` and the
truncated binomial series `P(s) = Σ_{k ≤ 10} C(2k,k) 4^{−k} s^k` of `(1 − s)^{−1/2}`, the exact
polynomial identity `1 − (1 − s) P(s)² = s^{11} Q(s)` (`Q` with nonnegative coefficients and
`Q(1) = 1`) gives `1 − s^{11} ≤ cos φ · P(s) ≤ 1` on `[0, π/2]`.  Substituting `u = sin φ`,
`g(t)` lies between `(2/π) ∫_0^1 e^{−4tu²} P(u²) du` and that plus
`(2/π) ∫_0^{π/2} e^{−4t sin²φ} sin²²φ dφ`; the Gaussian moments then give explicit bounds.
-/

namespace U1.Numerics

open MeasureTheory Real Set Filter

/-- The truncated binomial series `P(s) = Σ_{k ≤ 10} C(2k,k)/4^k s^k` of `(1 − s)^{−1/2}`. -/
noncomputable def binP (s : ℝ) : ℝ :=
  1 + s / 2 + 3 / 8 * s ^ 2 + 5 / 16 * s ^ 3 + 35 / 128 * s ^ 4 + 63 / 256 * s ^ 5 +
    231 / 1024 * s ^ 6 + 429 / 2048 * s ^ 7 + 6435 / 32768 * s ^ 8 + 12155 / 65536 * s ^ 9 +
    46189 / 262144 * s ^ 10

/-- The polynomial `Q` with `1 − (1 − s) P(s)² = s^{11} Q(s)`. -/
noncomputable def binQ (s : ℝ) : ℝ :=
  88179 / 262144 + 323323 / 2097152 * s + 223839 / 2097152 * s ^ 2 + 692835 / 8388608 * s ^ 3 +
    2263261 / 33554432 * s ^ 4 + 61108047 / 1073741824 * s ^ 5 + 13180167 / 268435456 * s ^ 6 +
    46235189 / 1073741824 * s ^ 7 + 328513185 / 8589934592 * s ^ 8 +
    2357994639 / 68719476736 * s ^ 9 + 2133423721 / 68719476736 * s ^ 10

theorem binP_identity (s : ℝ) : 1 - (1 - s) * binP s ^ 2 = s ^ 11 * binQ s := by
  unfold binP binQ; ring

lemma binQ_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ binQ s := by unfold binQ; positivity

lemma binQ_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : binQ s ≤ 1 := by
  have h : ∀ n : ℕ, s ^ n ≤ 1 := fun n => pow_le_one₀ hs0 hs1
  unfold binQ
  have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7; have := h 8
  have := h 9; have := h 10
  linarith

lemma binP_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ binP s := by unfold binP; positivity

/-- `(1 − s) P(s)² ≤ 1` on `[0, 1]`. -/
lemma one_sub_mul_binP_sq_le {s : ℝ} (hs0 : 0 ≤ s) : (1 - s) * binP s ^ 2 ≤ 1 := by
  have := binP_identity s
  have : 0 ≤ s ^ 11 * binQ s := mul_nonneg (pow_nonneg hs0 _) (binQ_nonneg hs0)
  linarith

/-- `(1 − s^{11})² ≤ (1 − s) P(s)²` on `[0, 1]`. -/
lemma sq_le_one_sub_mul_binP_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s ^ 11) ^ 2 ≤ (1 - s) * binP s ^ 2 := by
  have h := binP_identity s
  have hq := binQ_le_one hs0 hs1
  have h11 : s ^ 11 ≤ 1 := pow_le_one₀ hs0 hs1
  have h0 : 0 ≤ s ^ 11 := pow_nonneg hs0 _
  nlinarith

/-- For `φ ∈ [0, π/2]`, with `s = sin²φ`: `1 − s^{11} ≤ cos φ · P(s) ≤ 1`. -/
theorem cos_mul_binP_bounds {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) :
    1 - (sin φ ^ 2) ^ 11 ≤ cos φ * binP (sin φ ^ 2) ∧ cos φ * binP (sin φ ^ 2) ≤ 1 := by
  have hc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hs0 : 0 ≤ sin φ ^ 2 := sq_nonneg _
  have hs1 : sin φ ^ 2 ≤ 1 := sin_sq_le_one φ
  have hcs : cos φ ^ 2 = 1 - sin φ ^ 2 := cos_sq' φ
  have hP := binP_nonneg hs0
  have hprod : (cos φ * binP (sin φ ^ 2)) ^ 2 = (1 - sin φ ^ 2) * binP (sin φ ^ 2) ^ 2 := by
    rw [mul_pow, hcs]
  have hnn : 0 ≤ cos φ * binP (sin φ ^ 2) := mul_nonneg hc hP
  constructor
  · have h := sq_le_one_sub_mul_binP_sq hs0 hs1
    rw [← hprod] at h
    have h11 : 0 ≤ 1 - (sin φ ^ 2) ^ 11 := by
      have := pow_le_one₀ hs0 hs1 (n := 11); linarith
    exact (sq_le_sq₀ h11 hnn).mp h
  · have h := one_sub_mul_binP_sq_le hs0
    rw [← hprod] at h
    nlinarith

/-- `g(t) = (2/π) ∫_0^{π/2} e^{−4t sin²φ} dφ` (from `1 − cos θ = 2 sin²(θ/2)`, `θ = 2φ`). -/
theorem heat0_eq_half (t : ℝ) :
    heat0 t = 2 / π * ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) := by
  unfold heat0
  have h1 : ∀ θ : ℝ, 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
    intro θ
    have h := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have h2 := cos_sq' (θ / 2)
    linarith
  have h2 : ∫ θ in (0 : ℝ)..π, exp (-(2 * t * (1 - cos θ))) =
      2 * ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun θ => exp (-(2 * t * (1 - cos θ)))) (c := 2) (a := 0) (b := π / 2) two_ne_zero
    simp only [mul_zero, show 2 * (π / 2) = π by ring, smul_eq_mul] at hc
    have e : ∀ φ : ℝ, exp (-(2 * t * (1 - cos (2 * φ)))) = exp (-(4 * t * sin φ ^ 2)) := by
      intro φ; rw [h1, show 2 * φ / 2 = φ by ring]; ring_nf
    simp_rw [e] at hc
    rw [hc]; field_simp
  rw [h2]; ring

/-- Substitution `u = sin φ`: `∫_0^{π/2} f(sin φ) cos φ dφ = ∫_0^1 f(u) du` for continuous `f`. -/
lemma integral_sin_subst {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ φ in (0 : ℝ)..π / 2, f (sin φ) * cos φ = ∫ u in (0 : ℝ)..1, f u := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 2) (f := sin) (f' := cos)
    (g := f) (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn hf
  simpa [Function.comp] using h

/-- The two-sided bound on `∫_0^{π/2} e^{−4t sin²φ} dφ` from `cos_mul_binP_bounds`. -/
theorem halfIntegral_bounds (t : ℝ) :
    ∫ u in (0 : ℝ)..1, exp (-(4 * t * u ^ 2)) * binP (u ^ 2) ≤
        ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) ∧
      ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) ≤
        (∫ u in (0 : ℝ)..1, exp (-(4 * t * u ^ 2)) * binP (u ^ 2)) +
          ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) * sin φ ^ 22 := by
  have hcont : Continuous fun u : ℝ => exp (-(4 * t * u ^ 2)) * binP (u ^ 2) := by
    unfold binP; fun_prop
  have hsub := integral_sin_subst hcont
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hcA : Continuous fun φ : ℝ => exp (-(4 * t * sin φ ^ 2)) := by fun_prop
  have hcB : Continuous fun φ : ℝ => exp (-(4 * t * sin φ ^ 2)) * binP (sin φ ^ 2) * cos φ := by
    unfold binP; fun_prop
  have hcC : Continuous fun φ : ℝ => exp (-(4 * t * sin φ ^ 2)) * sin φ ^ 22 := by fun_prop
  constructor
  · rw [← hsub]
    refine intervalIntegral.integral_mono_on hpi (hcB.intervalIntegrable _ _)
      (hcA.intervalIntegrable _ _) fun φ hφ => ?_
    have h := (cos_mul_binP_bounds hφ.1 hφ.2).2
    have he := (exp_pos (-(4 * t * sin φ ^ 2))).le
    calc exp (-(4 * t * sin φ ^ 2)) * binP (sin φ ^ 2) * cos φ
        = exp (-(4 * t * sin φ ^ 2)) * (cos φ * binP (sin φ ^ 2)) := by ring
      _ ≤ exp (-(4 * t * sin φ ^ 2)) * 1 := mul_le_mul_of_nonneg_left h he
      _ = exp (-(4 * t * sin φ ^ 2)) := mul_one _
  · rw [← hsub, ← intervalIntegral.integral_add (hcB.intervalIntegrable _ _)
      (hcC.intervalIntegrable _ _)]
    refine intervalIntegral.integral_mono_on hpi (hcA.intervalIntegrable _ _)
      ((hcB.add hcC).intervalIntegrable _ _) fun φ hφ => ?_
    have h := (cos_mul_binP_bounds hφ.1 hφ.2).1
    have he := (exp_pos (-(4 * t * sin φ ^ 2))).le
    have e22 : (sin φ ^ 2) ^ 11 = sin φ ^ 22 := by rw [← pow_mul]
    rw [e22] at h
    nlinarith

/-! ### Gaussian moments -/

/-- `Γ(k + 1/2) = (2k)!/(4^k k!) √π`. -/
theorem Gamma_nat_add_half (k : ℕ) :
    Gamma (k + 1 / 2) = ((2 * k).factorial : ℝ) / (4 ^ k * k.factorial) * √π := by
  induction k with
  | zero => simpa [one_div] using Real.Gamma_one_half_eq
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k + 1 / 2) + 1 by push_cast; ring,
      Gamma_add_one (by positivity), ih]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `M_k(b) = ∫_0^∞ e^{−bu²} u^{2k} du = (2k)! √π/(4^k k! · 2 b^k √b)`. -/
noncomputable def gaussM (k : ℕ) (b : ℝ) : ℝ :=
  ((2 * k).factorial : ℝ) * √π / (4 ^ k * k.factorial * 2 * b ^ k * √b)

lemma gaussM_nonneg (k : ℕ) {b : ℝ} (hb : 0 < b) : 0 ≤ gaussM k b := by
  unfold gaussM; positivity

lemma integrableOn_gauss (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => exp (-(b * u ^ 2)) * u ^ (2 * k)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (s := ((2 * k : ℕ) : ℝ))
    (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast]; ring_nf

/-- `∫_0^∞ e^{−bu²} u^{2k} du = M_k(b)` for `b > 0`. -/
theorem integral_gauss (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), exp (-(b * u ^ 2)) * u ^ (2 * k) = gaussM k b := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := b)
    two_pos (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hb
  have e1 : ∫ u in Ioi (0 : ℝ), exp (-(b * u ^ 2)) * u ^ (2 * k) =
      ∫ u in Ioi (0 : ℝ), u ^ ((2 * k : ℕ) : ℝ) * exp (-b * u ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [rpow_natCast, rpow_two]; ring_nf
  rw [e1, h]
  push_cast
  rw [show (2 * (k : ℝ) + 1) / 2 = k + 1 / 2 by ring, Gamma_nat_add_half,
    show -(2 * (k : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) by ring, rpow_neg hb.le,
    rpow_add hb, rpow_natCast, ← sqrt_eq_rpow]
  unfold gaussM
  have hs : 0 < √b := sqrt_pos.mpr hb
  field_simp

/-- `∫_0^1 e^{−bu²} u^{2k} du ≤ M_k(b)`. -/
theorem integral_unit_gauss_le (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1, exp (-(b * u ^ 2)) * u ^ (2 * k) ≤ gaussM k b := by
  rw [← integral_gauss k hb, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_set (integrableOn_gauss k hb) ?_
    (Eventually.of_forall Ioc_subset_Ioi_self)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have : 0 < u := hu
  show 0 ≤ exp (-(b * u ^ 2)) * u ^ (2 * k)
  positivity

/-- `∫_0^1 e^{−bu²} u^{2k} du ≥ M_k(b) − e^{−b/2} M_k(b/2)`. -/
theorem le_integral_unit_gauss (k : ℕ) {b : ℝ} (hb : 0 < b) :
    gaussM k b - exp (-(b / 2)) * gaussM k (b / 2) ≤
      ∫ u in (0 : ℝ)..1, exp (-(b * u ^ 2)) * u ^ (2 * k) := by
  have hb2 : 0 < b / 2 := by positivity
  have hI := integrableOn_gauss k hb
  have hsplit : ∫ u in Ioi (0 : ℝ), exp (-(b * u ^ 2)) * u ^ (2 * k) =
      (∫ u in (0 : ℝ)..1, exp (-(b * u ^ 2)) * u ^ (2 * k)) +
        ∫ u in Ioi (1 : ℝ), exp (-(b * u ^ 2)) * u ^ (2 * k) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
      (hI.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have htail : ∫ u in Ioi (1 : ℝ), exp (-(b * u ^ 2)) * u ^ (2 * k) ≤
      exp (-(b / 2)) * gaussM k (b / 2) := by
    rw [← integral_gauss k hb2, ← integral_const_mul]
    have hI2 : IntegrableOn (fun u : ℝ => exp (-(b / 2)) * (exp (-(b / 2 * u ^ 2)) * u ^ (2 * k)))
        (Ioi 0) := (integrableOn_gauss k hb2).const_mul (exp (-(b / 2)))
    calc ∫ u in Ioi (1 : ℝ), exp (-(b * u ^ 2)) * u ^ (2 * k)
        ≤ ∫ u in Ioi (1 : ℝ), exp (-(b / 2)) * (exp (-(b / 2 * u ^ 2)) * u ^ (2 * k)) := by
          refine setIntegral_mono_on (hI.mono_set (Ioi_subset_Ioi zero_le_one))
            (hI2.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun u hu => ?_
          have hu1 : 1 < u := hu
          have hp : 0 ≤ u ^ (2 * k) := by positivity
          rw [← mul_assoc, ← exp_add]
          gcongr
          have h1 : 1 ≤ u ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
      _ ≤ ∫ u in Ioi (0 : ℝ), exp (-(b / 2)) * (exp (-(b / 2 * u ^ 2)) * u ^ (2 * k)) := by
          refine setIntegral_mono_set hI2 ?_ (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
          refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
          have : 0 < u := hu
          show 0 ≤ exp (-(b / 2)) * (exp (-(b / 2 * u ^ 2)) * u ^ (2 * k))
          positivity
  rw [integral_gauss k hb] at hsplit
  linarith

/-! ### Pointwise bounds on `g(t)` -/

/-- `C(2k,k)/4^k = (2k)!/(4^k (k!)²)`, the coefficients of `binP`. -/
noncomputable def binC (k : ℕ) : ℝ := ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)

lemma binC_nonneg (k : ℕ) : 0 ≤ binC k := by unfold binC; positivity

theorem binP_eq_sum (s : ℝ) : binP s = ∑ k ∈ Finset.range 11, binC k * s ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, binC, binP]
  norm_num [Nat.factorial]
  ring

/-- `∫_0^1 e^{−4tu²} P(u²) du = Σ_k C_k ∫_0^1 e^{−4tu²} u^{2k} du`. -/
lemma integral_binP_eq (t : ℝ) :
    ∫ u in (0 : ℝ)..1, exp (-(4 * t * u ^ 2)) * binP (u ^ 2) =
      ∑ k ∈ Finset.range 11, binC k * ∫ u in (0 : ℝ)..1, exp (-(4 * t * u ^ 2)) * u ^ (2 * k) := by
  simp_rw [binP_eq_sum, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; rw [pow_mul]; ring
  · intro k _
    exact (by fun_prop : Continuous fun u : ℝ =>
      exp (-(4 * t * u ^ 2)) * (binC k * (u ^ 2) ^ k)).intervalIntegrable _ _

/-- `∫_0^{π/2} e^{−4t sin²φ} sin²²φ dφ ≤ M_{11}(16t/π²)` (Jordan's inequality `sin φ ≥ 2φ/π`). -/
theorem integral_sin22_le {t : ℝ} (ht : 0 < t) :
    ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) * sin φ ^ 22 ≤
      gaussM 11 (16 * t / π ^ 2) := by
  have hb : 0 < 16 * t / π ^ 2 := by positivity
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  calc ∫ φ in (0 : ℝ)..π / 2, exp (-(4 * t * sin φ ^ 2)) * sin φ ^ 22
      ≤ ∫ φ in (0 : ℝ)..π / 2, exp (-(16 * t / π ^ 2 * φ ^ 2)) * φ ^ (2 * 11) := by
        refine intervalIntegral.integral_mono_on hpi
          ((by fun_prop : Continuous fun φ : ℝ =>
            exp (-(4 * t * sin φ ^ 2)) * sin φ ^ 22).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun φ : ℝ =>
            exp (-(16 * t / π ^ 2 * φ ^ 2)) * φ ^ (2 * 11)).intervalIntegrable _ _)
          fun φ hφ => ?_
        have hs1 := mul_le_sin hφ.1 hφ.2
        have hs2 := sin_le hφ.1
        have hs0 : 0 ≤ 2 / π * φ := by have := hφ.1; positivity
        have hsq : (2 / π * φ) ^ 2 ≤ sin φ ^ 2 := pow_le_pow_left₀ hs0 hs1 2
        have he : exp (-(4 * t * sin φ ^ 2)) ≤ exp (-(16 * t / π ^ 2 * φ ^ 2)) := by
          apply exp_le_exp.mpr
          have : 16 * t / π ^ 2 * φ ^ 2 = 4 * t * (2 / π * φ) ^ 2 := by field_simp; ring
          rw [this]; nlinarith
        have hp : sin φ ^ 22 ≤ φ ^ (2 * 11) := by
          rw [show 2 * 11 = 22 by norm_num]
          exact pow_le_pow_left₀ (le_trans hs0 hs1) hs2 22
        have h0 : 0 ≤ sin φ ^ 22 := by
          have : 0 ≤ sin φ := le_trans hs0 hs1
          positivity
        exact mul_le_mul he hp h0 (exp_pos _).le
    _ ≤ gaussM 11 (16 * t / π ^ 2) := by
        rw [← integral_gauss 11 hb, intervalIntegral.integral_of_le hpi]
        refine setIntegral_mono_set (integrableOn_gauss 11 hb) ?_
          (Eventually.of_forall Ioc_subset_Ioi_self)
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
        have : 0 < u := hu
        show 0 ≤ exp (-(16 * t / π ^ 2 * u ^ 2)) * u ^ (2 * 11)
        positivity

/-- **Two-sided bound on `g(t)`** for `t > 0`:
`(2/π) Σ_k C_k (M_k(4t) − e^{−2t} M_k(2t)) ≤ g(t) ≤ (2/π)(Σ_k C_k M_k(4t) + M_{11}(16t/π²))`. -/
theorem heat0_bounds {t : ℝ} (ht : 0 < t) :
    2 / π * ∑ k ∈ Finset.range 11, binC k * (gaussM k (4 * t) - exp (-(2 * t)) * gaussM k (2 * t))
        ≤ heat0 t ∧
      heat0 t ≤ 2 / π * (∑ k ∈ Finset.range 11, binC k * gaussM k (4 * t) +
        gaussM 11 (16 * t / π ^ 2)) := by
  obtain ⟨hlo, hhi⟩ := halfIntegral_bounds t
  rw [integral_binP_eq] at hlo hhi
  have h4 : 0 < 4 * t := by positivity
  have hpi : 0 < 2 / π := by positivity
  rw [heat0_eq_half]
  constructor
  · refine mul_le_mul_of_nonneg_left (le_trans ?_ hlo) hpi.le
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (binC_nonneg k)
    have h := le_integral_unit_gauss k h4
    rw [show 4 * t / 2 = 2 * t by ring] at h
    exact h
  · refine mul_le_mul_of_nonneg_left (le_trans hhi ?_) hpi.le
    refine add_le_add (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (integral_unit_gauss_le k h4) (binC_nonneg k)) (integral_sin22_le ht)

/-! ### The asymptotic form `g(t) ≈ (πt)^{−1/2} Σ_k α_k t^{−k}` -/

/-- `α_k = C_k (2k)!/(2·16^k k!)` (so that `(2/π) C_k M_k(4t) = (πt)^{−1/2} α_k t^{−k}`). -/
noncomputable def alphaC (k : ℕ) : ℝ :=
  binC k * ((2 * k).factorial : ℝ) / (2 * 16 ^ k * (k.factorial : ℝ))

lemma alphaC_nonneg (k : ℕ) : 0 ≤ alphaC k := by
  unfold alphaC; have := binC_nonneg k; positivity

/-- `ρ = 22! π^{23}/(4^{34} 11!)` (so that `(2/π) M_{11}(16t/π²) = (πt)^{−1/2} ρ t^{−11}`). -/
noncomputable def rhoC : ℝ := ((22).factorial : ℝ) * π ^ 23 / (4 ^ 34 * ((11).factorial : ℝ))

lemma sqrt_pi_mul (t : ℝ) : √(π * t) = √π * √t := sqrt_mul pi_pos.le t

lemma two_div_pi_binC_gaussM {t : ℝ} (ht : 0 < t) (k : ℕ) :
    2 / π * (binC k * gaussM k (4 * t)) = 1 / √(π * t) * (alphaC k * (1 / t) ^ k) := by
  have hst : 0 < √t := sqrt_pos.mpr ht
  have h4 : √(4 * t) = 2 * √t := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  obtain ⟨s, hs, hsπ⟩ : ∃ s, 0 < s ∧ √π = s := ⟨√π, sqrt_pos.mpr pi_pos, rfl⟩
  have hπ : π = s ^ 2 := by rw [← hsπ, sq_sqrt pi_pos.le]
  unfold gaussM alphaC
  rw [h4, sqrt_pi_mul t, show (16 : ℝ) ^ k = 4 ^ k * 4 ^ k by rw [← mul_pow]; norm_num, hsπ, hπ,
    one_div_pow]
  field_simp
  ring

lemma two_div_pi_gaussM_11 {t : ℝ} (ht : 0 < t) :
    2 / π * gaussM 11 (16 * t / π ^ 2) = 1 / √(π * t) * (rhoC * (1 / t) ^ 11) := by
  have hst : 0 < √t := sqrt_pos.mpr ht
  have hb : √(16 * t / π ^ 2) = 4 * √t / π := by
    rw [sqrt_div (by positivity), sqrt_sq pi_pos.le, sqrt_mul (by norm_num),
      show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  obtain ⟨s, hs, hsπ⟩ : ∃ s, 0 < s ∧ √π = s := ⟨√π, sqrt_pos.mpr pi_pos, rfl⟩
  have hπ : π = s ^ 2 := by rw [← hsπ, sq_sqrt pi_pos.le]
  unfold gaussM rhoC
  rw [hb, sqrt_pi_mul t, hsπ, hπ, one_div_pow]
  field_simp
  ring

/-- The main asymptotic part `A(t) = (πt)^{−1/2} Σ_{k ≤ 10} α_k t^{−k}`. -/
noncomputable def gAs (t : ℝ) : ℝ :=
  1 / √(π * t) * ∑ k ∈ Finset.range 11, alphaC k * (1 / t) ^ k

/-- The exponentially small correction `E(t) = (2/π) Σ_k C_k e^{−2t} M_k(2t)`. -/
noncomputable def gEx (t : ℝ) : ℝ :=
  2 / π * ∑ k ∈ Finset.range 11, binC k * (exp (-(2 * t)) * gaussM k (2 * t))

/-- `g(t) ≤ A(t) + (πt)^{−1/2} ρ t^{−11}` for `t > 0`. -/
theorem heat0_le_gAs {t : ℝ} (ht : 0 < t) :
    heat0 t ≤ gAs t + 1 / √(π * t) * (rhoC * (1 / t) ^ 11) := by
  have h := (heat0_bounds ht).2
  rw [mul_add, Finset.mul_sum, two_div_pi_gaussM_11 ht] at h
  simp_rw [two_div_pi_binC_gaussM ht] at h
  unfold gAs; rw [Finset.mul_sum]; exact h

/-- `g(t) ≥ A(t) − E(t)` for `t > 0`. -/
theorem gAs_sub_le_heat0 {t : ℝ} (ht : 0 < t) : gAs t - gEx t ≤ heat0 t := by
  have h := (heat0_bounds ht).1
  have e : 2 / π * ∑ k ∈ Finset.range 11,
      binC k * (gaussM k (4 * t) - exp (-(2 * t)) * gaussM k (2 * t)) = gAs t - gEx t := by
    unfold gAs gEx
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← two_div_pi_binC_gaussM ht]; ring
  rw [e] at h; exact h

lemma gaussM_anti (k : ℕ) {b b' : ℝ} (hb : 0 < b) (h : b ≤ b') : gaussM k b' ≤ gaussM k b := by
  unfold gaussM
  have hb' : 0 < b' := lt_of_lt_of_le hb h
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h1 : b ^ k ≤ b' ^ k := pow_le_pow_left₀ hb.le h k
  have h2 : √b ≤ √b' := sqrt_le_sqrt h
  have : 0 < 4 ^ k * (k.factorial : ℝ) * 2 := by positivity
  have : 0 ≤ b ^ k := by positivity
  have : 0 ≤ √b := sqrt_nonneg b
  calc 4 ^ k * (k.factorial : ℝ) * 2 * b ^ k * √b
        ≤ 4 ^ k * (k.factorial : ℝ) * 2 * b' ^ k * √b := by
        gcongr
    _ ≤ 4 ^ k * (k.factorial : ℝ) * 2 * b' ^ k * √b' := by gcongr

/-- `C_E = (2/π) Σ_k C_k M_k(32)`, so that `E(t) ≤ e^{−2t} C_E` for `t ≥ 16`. -/
noncomputable def CEx : ℝ := 2 / π * ∑ k ∈ Finset.range 11, binC k * gaussM k 32

lemma gEx_le {t : ℝ} (ht : 16 ≤ t) : gEx t ≤ exp (-(2 * t)) * CEx := by
  unfold gEx CEx
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := gaussM_anti k (show (0 : ℝ) < 32 by norm_num) (show (32 : ℝ) ≤ 2 * t by linarith)
  have h0 := binC_nonneg k
  have he := (exp_pos (-(2 * t))).le
  have : 0 < 2 / π := by positivity
  calc 2 / π * (binC k * (exp (-(2 * t)) * gaussM k (2 * t)))
      = exp (-(2 * t)) * (2 / π * (binC k * gaussM k (2 * t))) := by ring
    _ ≤ exp (-(2 * t)) * (2 / π * (binC k * gaussM k 32)) := by gcongr

lemma gEx_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gEx t := by
  unfold gEx
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (binC_nonneg k) (mul_nonneg (exp_pos _).le (gaussM_nonneg k (by positivity)))

/-! ### Integrals of cubes of the asymptotic series -/

lemma rpow_neg_add_three_halves {t : ℝ} (ht : 0 < t) (m : ℕ) :
    t ^ (-((m : ℝ) + 3 / 2)) = 1 / (t ^ m * (t * √t)) := by
  rw [rpow_neg ht.le, rpow_add ht, rpow_natCast, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    rpow_add ht, rpow_one, ← sqrt_eq_rpow, one_div]

lemma sum_pow_three (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, f i * (f j * f l) := by
  rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

lemma cube_series_eq {t : ℝ} (ht : 0 < t) (n : ℕ) (w : ℕ → ℝ) :
    (1 / √(π * t) * ∑ k ∈ Finset.range n, w k * (1 / t) ^ k) ^ 3 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        1 / (π * √π) * (w i * w j * w l) * t ^ (-(((i + j + l : ℕ) : ℝ) + 3 / 2)) := by
  have hst : 0 < √t := sqrt_pos.mpr ht
  have hsp : 0 < √π := sqrt_pos.mpr pi_pos
  rw [mul_pow, sum_pow_three, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rpow_neg_add_three_halves ht, sqrt_pi_mul t]
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ t = u ^ 2 := ⟨√t, hst, (sq_sqrt ht.le).symm⟩
  rw [sqrt_sq hu.le]
  obtain ⟨s, hs, hsπ⟩ : ∃ s, 0 < s ∧ √π = s := ⟨√π, hsp, rfl⟩
  have hπ : π = s ^ 2 := by rw [← hsπ, sq_sqrt pi_pos.le]
  rw [hsπ, hπ, pow_add, pow_add, one_div_pow, one_div_pow, one_div_pow]
  field_simp
  simp only [mul_assoc, ← mul_pow, one_div_mul_cancel (pow_ne_zero 2 hu.ne'), one_pow, mul_one]

/--
`∫_c^∞ ((πt)^{−1/2} Σ_{k<n} w_k t^{−k})³ dt = (π√π)⁻¹ Σ_{i,j,l} w_i w_j w_l c^{−(m+1/2)}/(m+1/2)`,
`m = i + j + l`, for `c > 0` (and the integrand is integrable on `(c, ∞)`). -/
theorem integral_cube_series {c : ℝ} (hc : 0 < c) (n : ℕ) (w : ℕ → ℝ) :
    IntegrableOn (fun t => (1 / √(π * t) * ∑ k ∈ Finset.range n, w k * (1 / t) ^ k) ^ 3)
        (Ioi c) ∧
      ∫ t in Ioi c, (1 / √(π * t) * ∑ k ∈ Finset.range n, w k * (1 / t) ^ k) ^ 3 =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
          1 / (π * √π) * (w i * w j * w l) *
            (c ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) := by
  have hcongr : EqOn (fun t => (1 / √(π * t) * ∑ k ∈ Finset.range n, w k * (1 / t) ^ k) ^ 3)
      (fun t => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range n,
        1 / (π * √π) * (w i * w j * w l) * t ^ (-(((i + j + l : ℕ) : ℝ) + 3 / 2))) (Ioi c) :=
    fun t ht => cube_series_eq (lt_trans hc ht) n w
  have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ => t ^ (-((m : ℝ) + 3 / 2))) (Ioi c) := fun m =>
    integrableOn_Ioi_rpow_of_lt (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith) hc
  have hint3 : IntegrableOn (fun t => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ∑ l ∈ Finset.range n, 1 / (π * √π) * (w i * w j * w l) *
        t ^ (-(((i + j + l : ℕ) : ℝ) + 3 / 2))) (Ioi c) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (hint (i + j + l)).const_mul _
  refine ⟨hint3.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (hint (i + j + l)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (hint (i + j + l)).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint (i + j + l)).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by
    have : (0 : ℝ) ≤ ((i + j + l : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) hc]
  congr 1
  rw [show -(((i + j + l : ℕ) : ℝ) + 3 / 2) + 1 = -(((i + j + l : ℕ) : ℝ) + 1 / 2) by ring]
  rw [neg_div, div_neg, neg_neg]

/-! ### Bounds on the tail `∫_{16}^∞ g³` -/

/-- The coefficients of the upper bound: `α_k` for `k ≤ 10` and `ρ` for `k = 11`. -/
noncomputable def wU (k : ℕ) : ℝ := if k < 11 then alphaC k else rhoC

lemma heat0_le_series {t : ℝ} (ht : 0 < t) :
    heat0 t ≤ 1 / √(π * t) * ∑ k ∈ Finset.range 12, wU k * (1 / t) ^ k := by
  have h := heat0_le_gAs ht
  rw [Finset.sum_range_succ, mul_add]
  unfold gAs at h
  have e : ∑ k ∈ Finset.range 11, wU k * (1 / t) ^ k =
      ∑ k ∈ Finset.range 11, alphaC k * (1 / t) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [wU, hk]
  rw [e, show wU 11 = rhoC by simp [wU]]
  exact h

/-- **Upper bound on the tail**:
`∫_{16}^∞ g³ ≤ (π√π)⁻¹ Σ_{i,j,l<12} w_i w_j w_l 16^{−(m+1/2)}/(m+1/2)`. -/
theorem tail_le :
    ∫ t in Ioi (16 : ℝ), heat0 t ^ 3 ≤
      ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
        1 / (π * √π) * (wU i * wU j * wU l) *
          ((16 : ℝ) ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) := by
  obtain ⟨hint, hval⟩ := integral_cube_series (show (0 : ℝ) < 16 by norm_num) 12 wU
  rw [← hval]
  have hg := (vCb0_eq_integral_heat).1.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 16 by norm_num))
  refine setIntegral_mono_on hg hint measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := lt_trans (by norm_num : (0:ℝ) < 16) ht
  exact pow_le_pow_left₀ (heat0_nonneg t) (heat0_le_series ht0) 3

lemma CEx_le : CEx ≤ 1 / 5 := by
  have hsp : 1.7 ≤ √π := Real.le_sqrt_of_sq_le (by nlinarith [pi_gt_three])
  have h32 : 5.6 ≤ √(32 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hprod : 9.5 ≤ √π * √(32 : ℝ) := by nlinarith
  have hterm : ∀ k : ℕ, 2 / π * (binC k * gaussM k 32) ≤
      binC k * ((2 * k).factorial : ℝ) / (4 ^ k * k.factorial * 32 ^ k) / 9.5 := by
    intro k
    have hb := binC_nonneg k
    obtain ⟨s, hs, hsπ⟩ : ∃ s, 0 < s ∧ √π = s := ⟨√π, sqrt_pos.mpr pi_pos, rfl⟩
    have hπ : π = s ^ 2 := by rw [← hsπ, sq_sqrt pi_pos.le]
    unfold gaussM
    have h0 : 0 < (4 : ℝ) ^ k * k.factorial * 32 ^ k := by positivity
    have e : 2 / π * (binC k * (((2 * k).factorial : ℝ) * √π /
        (4 ^ k * k.factorial * 2 * 32 ^ k * √32))) =
        binC k * ((2 * k).factorial : ℝ) / (4 ^ k * k.factorial * 32 ^ k) / (√π * √32) := by
      rw [hsπ, hπ]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod
  unfold CEx
  rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range 11, 2 / π * (binC k * gaussM k 32)
      ≤ ∑ k ∈ Finset.range 11,
          binC k * ((2 * k).factorial : ℝ) / (4 ^ k * k.factorial * 32 ^ k) / 9.5 :=
        Finset.sum_le_sum fun k _ => hterm k
    _ ≤ 1 / 5 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, binC]
        norm_num [Nat.factorial]

lemma gAs_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gAs t := by
  unfold gAs
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (alphaC_nonneg k) (by positivity)

/-- Pointwise: `A(t)³ − 7e^{−2t} C_E ≤ g(t)³` for `t ≥ 16`. -/
lemma gAs_cube_sub_le {t : ℝ} (ht : 16 ≤ t) :
    gAs t ^ 3 - 7 * (exp (-(2 * t)) * CEx) ≤ heat0 t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hA0 := gAs_nonneg ht0
  have hE0 := gEx_nonneg ht0
  have hEle := gEx_le ht
  have hC := CEx_le
  have hexp : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hCnn : 0 ≤ CEx := le_trans hE0 (by
    have := exp_pos (-(2 * t))
    by_contra hneg; push Not at hneg; nlinarith)
  have hE1 : gEx t ≤ 1 := by nlinarith [exp_pos (-(2 * t))]
  have hg0 := heat0_nonneg t
  have hg1 := heat0_le_one ht0.le
  have hlow := gAs_sub_le_heat0 ht0
  have h1 : gAs t ^ 3 ≤ (heat0 t + gEx t) ^ 3 := pow_le_pow_left₀ hA0 (by linarith) 3
  have h2 : (heat0 t + gEx t) ^ 3 ≤ heat0 t ^ 3 + 7 * gEx t := by
    have : (heat0 t + gEx t) ^ 3 = heat0 t ^ 3 +
        gEx t * (3 * heat0 t ^ 2 + 3 * heat0 t * gEx t + gEx t ^ 2) := by ring
    rw [this]
    have : 3 * heat0 t ^ 2 + 3 * heat0 t * gEx t + gEx t ^ 2 ≤ 7 := by nlinarith
    nlinarith
  nlinarith

/-- **Lower bound on the tail**: `∫_{16}^∞ g³ ≥ ∫_{16}^∞ A³ − 7 C_E e^{−32}/2`. -/
theorem le_tail :
    ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, ∑ l ∈ Finset.range 11,
        1 / (π * √π) * (alphaC i * alphaC j * alphaC l) *
          ((16 : ℝ) ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) -
      7 * CEx * (exp (-32) / 2) ≤ ∫ t in Ioi (16 : ℝ), heat0 t ^ 3 := by
  obtain ⟨hint, hval⟩ := integral_cube_series (show (0 : ℝ) < 16 by norm_num) 11 alphaC
  have hexpint : IntegrableOn (fun t : ℝ => exp (-(2 * t))) (Ioi 16) := by
    have h := integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 16
    refine h.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi
  have hexpval : ∫ t in Ioi (16 : ℝ), exp (-(2 * t)) = exp (-32) / 2 := by
    have h := integral_exp_mul_Ioi (a := -2) (by norm_num) 16
    rw [show (fun t : ℝ => exp (-(2 * t))) = fun t => exp (-2 * t) by ext t; ring_nf, h]
    norm_num
  have hg := (vCb0_eq_integral_heat).1.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 16 by norm_num))
  have hA : ∫ t in Ioi (16 : ℝ), gAs t ^ 3 = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
      ∑ l ∈ Finset.range 11, 1 / (π * √π) * (alphaC i * alphaC j * alphaC l) *
        ((16 : ℝ) ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) := hval
  have hAint : IntegrableOn (fun t => gAs t ^ 3) (Ioi (16 : ℝ)) := hint
  have hEint : IntegrableOn (fun t : ℝ => 7 * (exp (-(2 * t)) * CEx)) (Ioi (16 : ℝ)) :=
    (hexpint.mul_const CEx).const_mul 7
  have hE : ∫ t in Ioi (16 : ℝ), 7 * (exp (-(2 * t)) * CEx) = 7 * CEx * (exp (-32) / 2) := by
    rw [integral_const_mul, integral_mul_const, hexpval]; ring
  have hlowint : IntegrableOn (fun t => gAs t ^ 3 - 7 * (exp (-(2 * t)) * CEx)) (Ioi (16 : ℝ)) :=
    hAint.sub hEint
  calc ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11, ∑ l ∈ Finset.range 11,
        1 / (π * √π) * (alphaC i * alphaC j * alphaC l) *
          ((16 : ℝ) ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) -
        7 * CEx * (exp (-32) / 2)
      = (∫ t in Ioi (16 : ℝ), gAs t ^ 3) - ∫ t in Ioi (16 : ℝ), 7 * (exp (-(2 * t)) * CEx) := by
        rw [hA, hE]
    _ = ∫ t in Ioi (16 : ℝ), (gAs t ^ 3 - 7 * (exp (-(2 * t)) * CEx)) :=
        (integral_sub hAint hEint).symm
    _ ≤ ∫ t in Ioi (16 : ℝ), heat0 t ^ 3 :=
        setIntegral_mono_on hlowint hg measurableSet_Ioi fun t ht => gAs_cube_sub_le (le_of_lt ht)

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Watson.Rat. -/
/-!
# Rational certificates for `v_Cb(0)`: the finite sums and their real counterparts

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 (`v_Cb(0) = 0.25273101…`).

The certified bounds on `v_Cb(0) = ∫_0^{16} g³ + ∫_{16}^∞ g³` reduce to finitely many rational
numbers: the head `∫_0^{16} g³ = Σ_n b_n J_n` (`hasSum_head`), truncated at `n ≤ 90` with the
remainder bound `b_n ≤ 9ⁿ/(n!)²`, `J_n ≤ 16 e^{−96} 256ⁿ` (`n ≥ 48`); and the tail bounds
`tail_le`, `le_tail`.  This file defines the rational sums (`headLo`, `headHi`, `tailSum`) and
proves that they bound the real quantities, given rational bounds on `e^{−96}` (`exp_neg96_mem`)
and `π√π`.  Their numerical values are checked by the kernel in `U1.Numerics.Watson.Check`.
-/

namespace U1.Numerics

open MeasureTheory Real Set Filter Finset

namespace WatsonQ

/-- `1/(k!)²` over `ℚ`. -/
def qa (k : ℕ) : ℚ := 1 / (k.factorial : ℚ) ^ 2

/-- `c_m = Σ_{i ≤ m} a_i a_{m−i} = (2m)!/(m!)⁴` over `ℚ` (closed form by Vandermonde,
`qc_cast`; this makes the kernel evaluation of `b_n` quadratic instead of cubic in `n`). -/
def qc (m : ℕ) : ℚ := ((2 * m).factorial : ℚ) / (m.factorial : ℚ) ^ 4

/-- `b_n = Σ_{m ≤ n} c_m a_{n−m}` over `ℚ`. -/
def qb (n : ℕ) : ℚ := ∑ m ∈ range (n + 1), qc m * qa (n - m)

/-- `b_n (2n)!/6^{2n+1}`. -/
def hq (n : ℕ) : ℚ := qb n * ((2 * n).factorial : ℚ) / 6 ^ (2 * n + 1)

/-- `S_k = Σ_{m ≤ k} 96^m/m!`. -/
def qS (k : ℕ) : ℚ := ∑ m ∈ range (k + 1), (96 : ℚ) ^ m / (m.factorial : ℚ)

/-- Lower bound for the head: `Σ_{n ≤ M} b_n (2n)!/6^{2n+1} (1 − E S_{2n})`, `E ≥ e^{−96}`. -/
def headLo (M : ℕ) (E : ℚ) : ℚ := ∑ n ∈ range (M + 1), hq n * (1 - E * qS (2 * n))

/-- Upper bound for the head:
`Σ_{n ≤ M} b_n (2n)!/6^{2n+1} (1 − E' S_{2n}) + 32 E 2304^{M+1}/((M+1)!)²`,
`E' ≤ e^{−96} ≤ E`. -/
def headHi (M : ℕ) (E' E : ℚ) : ℚ :=
  ∑ n ∈ range (M + 1), hq n * (1 - E' * qS (2 * n)) +
    32 * E * 2304 ^ (M + 1) / ((M + 1).factorial : ℚ) ^ 2

/-- `C(2k,k)/4^k` over `ℚ`. -/
def binCq (k : ℕ) : ℚ := ((2 * k).factorial : ℚ) / (4 ^ k * (k.factorial : ℚ) ^ 2)

/-- `α_k` over `ℚ`. -/
def alphaCq (k : ℕ) : ℚ := binCq k * ((2 * k).factorial : ℚ) / (2 * 16 ^ k * (k.factorial : ℚ))

/-- `π < 3.14159265358979323847` (Mathlib's `Real.pi_lt_d20`). -/
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

/-- An upper bound for `ρ = 22! π^{23}/(4^{34} 11!)`. -/
def rhoHi : ℚ := ((22).factorial : ℚ) * piHi ^ 23 / (4 ^ 34 * ((11).factorial : ℚ))

/-- The coefficients of the upper tail bound, `α_k` (`k ≤ 10`) and `ρ`'s bound (`k = 11`). -/
def wq (k : ℕ) : ℚ := if k < 11 then alphaCq k else rhoHi

/-- `Σ_{i,j,l < n} w_i w_j w_l /(4·16^m (m + 1/2))`, `m = i+j+l`. -/
def tailSum (n : ℕ) : ℚ :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ l ∈ range n,
    wq i * wq j * wq l / (4 * 16 ^ (i + j + l) * (((i + j + l : ℕ) : ℚ) + 1 / 2))

/-- Rational bounds for `e^{−96}`. -/
def Ehi : ℚ := 2031092662734810926727336640048618 / 10 ^ 75
def Elo : ℚ := 2031092662734810925292717951278763 / 10 ^ 75

end WatsonQ

open WatsonQ

/-! ### Transfer to `ℝ` -/

/-- `c_m = Σ_i 1/(i!(m−i)!)² = C(2m,m)/(m!)² = (2m)!/(m!)⁴` (Vandermonde). -/
lemma qc_cast (m : ℕ) : (qc m : ℝ) = wc m := by
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hV := Nat.sum_range_choose_sq m
  have hterm : ∀ i ∈ range (m + 1),
      wa i * wa (m - i) = ((m.choose i : ℕ) : ℝ) ^ 2 / (m.factorial : ℝ) ^ 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    unfold wa
    rw [Nat.cast_choose ℝ (by omega)]
    field_simp
  unfold wc qc
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hc : (∑ i ∈ range (m + 1), ((m.choose i : ℕ) : ℝ) ^ 2) = ((2 * m).choose m : ℝ) := by
    exact_mod_cast hV
  rw [hc, Nat.cast_choose ℝ (by omega), show 2 * m - m = m by omega]
  push_cast
  field_simp

lemma qb_cast (n : ℕ) : (qb n : ℝ) = wb n := by
  unfold qb wb qa wa
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [qc_cast]

lemma alphaCq_cast (k : ℕ) : (alphaCq k : ℝ) = alphaC k := by
  unfold alphaCq alphaC binCq binC; push_cast; rfl

lemma rhoC_le_rhoHi : rhoC ≤ (rhoHi : ℝ) := by
  unfold rhoC rhoHi piHi
  push_cast
  have h := pi_lt_d20
  have h0 : 0 ≤ π := pi_pos.le
  have h23 : π ^ 23 ≤ ((314159265358979323847 : ℝ) / 10 ^ 20) ^ 23 :=
    pow_le_pow_left₀ h0 (by norm_num at h ⊢; linarith) 23
  gcongr

/-- `e^{−96} ∈ [Elo, Ehi]`, from Mathlib's `|e − 363916618873/133877442384| ≤ 10⁻²⁰`. -/
theorem exp_neg96_mem : (Elo : ℝ) ≤ exp (-96) ∧ exp (-96) ≤ (Ehi : ℝ) := by
  have h := exp_one_near_20
  rw [abs_le] at h
  set r : ℝ := 363916618873 / 133877442384
  have h1 : r - 1 / 10 ^ 20 ≤ exp 1 := by linarith [h.1]
  have h2 : exp 1 ≤ r + 1 / 10 ^ 20 := by linarith [h.2]
  have e96 : exp (-96) = (exp 1 ^ 96)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; norm_num
  have hp1 : (r - 1 / 10 ^ 20) ^ 96 ≤ exp 1 ^ 96 := pow_le_pow_left₀ (by norm_num [r]) h1 96
  have hp2 : exp 1 ^ 96 ≤ (r + 1 / 10 ^ 20) ^ 96 := pow_le_pow_left₀ (exp_pos 1).le h2 96
  rw [e96]
  constructor
  · calc (Elo : ℝ) ≤ ((r + 1 / 10 ^ 20) ^ 96)⁻¹ := by unfold Elo; norm_num [r]
      _ ≤ (exp 1 ^ 96)⁻¹ := inv_anti₀ (by positivity) hp2
  · calc (exp 1 ^ 96)⁻¹ ≤ ((r - 1 / 10 ^ 20) ^ 96)⁻¹ := inv_anti₀ (by norm_num [r]) hp1
      _ ≤ (Ehi : ℝ) := by unfold Ehi; norm_num [r]

/-! ### The head `∫_0^{16} g³` -/

/-- `J_n = ∫_0^{16} e^{−6t} t^{2n} dt = (2n)!/6^{2n+1} (1 − e^{−96} S_{2n})`. -/
lemma Jn_eq (n : ℕ) :
    ∫ t in (0 : ℝ)..16, exp (-(6 * t)) * t ^ (2 * n) =
      ((2 * n).factorial : ℝ) / 6 ^ (2 * n + 1) * (1 - exp (-96) * (qS (2 * n) : ℝ)) := by
  rw [integral_exp_mul_pow (by norm_num : (0 : ℝ) < 6) (2 * n)]
  unfold qS; push_cast
  norm_num

lemma head_term_eq (n : ℕ) (E : ℝ) :
    ((hq n : ℚ) : ℝ) * (1 - E * (qS (2 * n) : ℝ)) =
      wb n * (((2 * n).factorial : ℝ) / 6 ^ (2 * n + 1) * (1 - E * (qS (2 * n) : ℝ))) := by
  unfold hq; push_cast; rw [qb_cast]; ring

/-- `J_n ≤ 16 e^{−96} 256ⁿ` for `n ≥ 48` (the integrand increases on `[0, 16]`). -/
lemma Jn_le {n : ℕ} (hn : 48 ≤ n) :
    ∫ t in (0 : ℝ)..16, exp (-(6 * t)) * t ^ (2 * n) ≤ 16 * (exp (-96) * 256 ^ n) := by
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 16, exp (-(6 * t)) * t ^ (2 * n) ≤ exp (-96) * 256 ^ n := by
    intro t ht
    obtain ⟨h0, h16⟩ := ht
    set x := t / 16 with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [hx, div_le_one (by norm_num)]; exact h16
    have ht' : t = 16 * x := by rw [hx]; ring
    have hxe : x ≤ exp (x - 1) := by linarith [add_one_le_exp (x - 1)]
    have hpow : x ^ (2 * n) ≤ exp (-(2 * n * (1 - x))) := by
      calc x ^ (2 * n) ≤ exp (x - 1) ^ (2 * n) := pow_le_pow_left₀ hx0 hxe _
        _ = exp (-(2 * n * (1 - x))) := by rw [← exp_nat_mul]; push_cast; ring_nf
    have hnn : (96 : ℝ) ≤ 2 * n := by have : (48 : ℝ) ≤ n := by exact_mod_cast hn
                                      linarith
    rw [ht', mul_pow, show (16 : ℝ) ^ (2 * n) = 256 ^ n by rw [pow_mul]; norm_num]
    have he : exp (-(6 * (16 * x))) * exp (-(2 * n * (1 - x))) ≤ exp (-96) := by
      rw [← exp_add]; apply exp_le_exp.mpr; nlinarith
    have h256 : (0 : ℝ) ≤ 256 ^ n := by positivity
    calc exp (-(6 * (16 * x))) * (256 ^ n * x ^ (2 * n))
        ≤ exp (-(6 * (16 * x))) * (256 ^ n * exp (-(2 * n * (1 - x)))) := by gcongr
      _ = (exp (-(6 * (16 * x))) * exp (-(2 * n * (1 - x)))) * 256 ^ n := by ring
      _ ≤ exp (-96) * 256 ^ n := by gcongr
  calc ∫ t in (0 : ℝ)..16, exp (-(6 * t)) * t ^ (2 * n)
      ≤ ∫ _ in (0 : ℝ)..16, exp (-96) * (256 : ℝ) ^ n := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous fun t : ℝ => exp (-(6 * t)) * t ^ (2 * n)).intervalIntegrable
            _ _) intervalIntegrable_const hb
    _ = 16 * (exp (-96) * 256 ^ n) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- **The head bounds**: `headLo ≤ ∫_0^{16} g³ ≤ headHi` (truncation at `n ≤ 90`). -/
theorem head_mem :
    ((headLo 90 Ehi : ℚ) : ℝ) ≤ ∫ t in (0 : ℝ)..16, heat0 t ^ 3 ∧
      ∫ t in (0 : ℝ)..16, heat0 t ^ 3 ≤ ((headHi 90 Elo Ehi : ℚ) : ℝ) := by
  have hS := hasSum_head (show (0 : ℝ) ≤ 16 by norm_num)
  set f : ℕ → ℝ := fun n => wb n * ∫ t in (0 : ℝ)..16, exp (-(6 * t)) * t ^ (2 * n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => mul_nonneg (wb_nonneg n)
    (intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
      have : 0 ≤ t := ht.1; positivity)
  obtain ⟨hElo, hEhi⟩ := exp_neg96_mem
  have hSnn : ∀ n, (0 : ℝ) ≤ (qS (2 * n) : ℝ) := fun n => by
    unfold qS; push_cast; exact Finset.sum_nonneg fun m _ => by positivity
  have hfact : ∀ n, (0 : ℝ) ≤ ((2 * n).factorial : ℝ) / 6 ^ (2 * n + 1) := fun n => by positivity
  -- termwise bounds
  have hlo : ∀ n, ((hq n : ℚ) : ℝ) * (1 - (Ehi : ℝ) * (qS (2 * n) : ℝ)) ≤ f n := by
    intro n
    rw [head_term_eq, hf]; simp only; rw [Jn_eq]
    apply mul_le_mul_of_nonneg_left _ (wb_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (hfact n)
    nlinarith [hSnn n]
  have hhi : ∀ n, f n ≤ ((hq n : ℚ) : ℝ) * (1 - (Elo : ℝ) * (qS (2 * n) : ℝ)) := by
    intro n
    rw [head_term_eq, hf]; simp only; rw [Jn_eq]
    apply mul_le_mul_of_nonneg_left _ (wb_nonneg n)
    apply mul_le_mul_of_nonneg_left _ (hfact n)
    nlinarith [hSnn n]
  constructor
  · -- lower: partial sums of a nonnegative series
    calc ((headLo 90 Ehi : ℚ) : ℝ)
        = ∑ n ∈ range 91, ((hq n : ℚ) : ℝ) * (1 - (Ehi : ℝ) * (qS (2 * n) : ℝ)) := by
          unfold headLo; push_cast; rfl
      _ ≤ ∑ n ∈ range 91, f n := Finset.sum_le_sum fun n _ => hlo n
      _ ≤ ∫ t in (0 : ℝ)..16, heat0 t ^ 3 := sum_le_hasSum (range 91) (fun n _ => hf0 n) hS
  · -- upper: partial sum plus the remainder
    rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add 91]
    set u : ℕ → ℝ := fun n => 16 * (Ehi : ℝ) * 2304 ^ n / (n.factorial : ℝ) ^ 2 with hu
    have hfu : ∀ n, 48 ≤ n → f n ≤ u n := by
      intro n hn
      have h1 := wb_le n
      have h2 := Jn_le hn
      have h3 : exp (-96) * (256 : ℝ) ^ n ≤ (Ehi : ℝ) * 256 ^ n := by gcongr
      have hJ0 : 0 ≤ ∫ t in (0 : ℝ)..16, exp (-(6 * t)) * t ^ (2 * n) :=
        intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
          have : 0 ≤ t := ht.1; positivity
      calc f n ≤ 9 ^ n / (n.factorial : ℝ) ^ 2 * (16 * ((Ehi : ℝ) * 256 ^ n)) := by
            rw [hf]; exact mul_le_mul h1 (h2.trans (by linarith)) hJ0 (by positivity)
        _ = u n := by
            rw [hu]; simp only
            rw [show (2304 : ℝ) ^ n = 9 ^ n * 256 ^ n by rw [← mul_pow]; norm_num]; ring
    have hu_geom : ∀ j, u (91 + j) ≤ u 91 / 2 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : u (91 + j + 1) ≤ u (91 + j) / 2 := by
          have hE : (0 : ℝ) ≤ Ehi := by unfold Ehi; norm_num
          have hfp : (0 : ℝ) < ((91 + j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hid : u (91 + j + 1) = u (91 + j) * (2304 / ((91 + j : ℕ) + 1 : ℝ) ^ 2) := by
            rw [hu]; simp only
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            field_simp
          have hu0 : 0 ≤ u (91 + j) := by rw [hu]; simp only; positivity
          have hj : (0 : ℝ) ≤ j := j.cast_nonneg
          have hq : 2304 / ((91 + j : ℕ) + 1 : ℝ) ^ 2 ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; nlinarith
          rw [hid]
          calc u (91 + j) * (2304 / ((91 + j : ℕ) + 1 : ℝ) ^ 2) ≤ u (91 + j) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hq hu0
            _ = u (91 + j) / 2 := by ring
        calc u (91 + (j + 1)) = u (91 + j + 1) := by ring_nf
          _ ≤ u (91 + j) / 2 := hstep
          _ ≤ u 91 / 2 ^ j / 2 := by gcongr
          _ = u 91 / 2 ^ (j + 1) := by rw [pow_succ]; ring
    have hgeo : HasSum (fun j : ℕ => u 91 / 2 ^ j) (2 * u 91) := by
      have := (hasSum_geometric_two).mul_left (u 91)
      convert this using 1
      · ext j; rw [one_div, inv_pow, div_eq_mul_inv]
      · ring
    have htail : ∑' j, f (j + 91) ≤ 2 * u 91 := by
      refine hasSum_le (fun j => ?_) (hS.summable.comp_injective (add_left_injective 91)).hasSum
        hgeo
      show f (j + 91) ≤ u 91 / 2 ^ j
      rw [show j + 91 = 91 + j by ring]
      exact (hfu (91 + j) (by omega)).trans (hu_geom j)
    calc ∑ n ∈ range 91, f n + ∑' j, f (j + 91)
        ≤ ∑ n ∈ range 91, ((hq n : ℚ) : ℝ) * (1 - (Elo : ℝ) * (qS (2 * n) : ℝ)) + 2 * u 91 :=
          add_le_add (Finset.sum_le_sum fun n _ => hhi n) htail
      _ = ((headHi 90 Elo Ehi : ℚ) : ℝ) := by
          unfold headHi; rw [hu]; push_cast; ring

/-! ### The tail `∫_{16}^∞ g³` -/

lemma rpow16 (m : ℕ) : (16 : ℝ) ^ (-((m : ℝ) + 1 / 2)) = 1 / (4 * 16 ^ m) := by
  rw [rpow_neg (by norm_num), rpow_add (by norm_num), rpow_natCast, ← sqrt_eq_rpow,
    show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [show ((4 : ℝ) ^ 2) ^ m * 4 = 4 * (4 ^ 2) ^ m by ring, one_div]

lemma tail_term (w : ℕ → ℝ) (i j l : ℕ) :
    1 / (π * √π) * (w i * w j * w l) *
        ((16 : ℝ) ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) =
      1 / (π * √π) *
        (w i * w j * w l / (4 * 16 ^ (i + j + l) * (((i + j + l : ℕ) : ℝ) + 1 / 2))) := by
  have h4 : (0 : ℝ) < 4 * 16 ^ (i + j + l) := by positivity
  have hm : (0 : ℝ) < ((i + j + l : ℕ) : ℝ) + 1 / 2 := by positivity
  rw [rpow16]; field_simp

lemma wU_le_wq (k : ℕ) : 0 ≤ wU k ∧ wU k ≤ (wq k : ℝ) := by
  unfold wU wq
  split_ifs with h
  · rw [alphaCq_cast]; exact ⟨alphaC_nonneg k, le_rfl⟩
  · exact ⟨by unfold rhoC; positivity, rhoC_le_rhoHi⟩

lemma wq_cast_lt (k : ℕ) (hk : k < 11) : (wq k : ℝ) = alphaC k := by
  unfold wq; rw [ite_eq_left_iff.mpr (fun h => absurd hk h), alphaCq_cast]

/-- **The tail bounds**:
`(π√π)⁻¹ tailSum 11 − (7/10) e^{−32} ≤ ∫_{16}^∞ g³ ≤ (π√π)⁻¹ tailSum 12`. -/
theorem tail_mem :
    1 / (π * √π) * ((tailSum 11 : ℚ) : ℝ) - 7 / 10 * exp (-32) ≤ ∫ t in Ioi (16 : ℝ), heat0 t ^ 3 ∧
      ∫ t in Ioi (16 : ℝ), heat0 t ^ 3 ≤ 1 / (π * √π) * ((tailSum 12 : ℚ) : ℝ) := by
  have hpp : 0 < 1 / (π * √π) := by have := sqrt_pos.mpr pi_pos; positivity
  have hq : ∀ i j l : ℕ, (0 : ℝ) < 4 * 16 ^ (i + j + l) * (((i + j + l : ℕ) : ℝ) + 1 / 2) :=
    fun i j l => by positivity
  constructor
  · have h := le_tail
    have hC := CEx_le
    have hE0 := (exp_pos (-32 : ℝ)).le
    simp_rw [tail_term alphaC] at h
    have e : 1 / (π * √π) * ((tailSum 11 : ℚ) : ℝ) = ∑ i ∈ range 11, ∑ j ∈ range 11,
        ∑ l ∈ range 11, 1 / (π * √π) * (alphaC i * alphaC j * alphaC l /
          (4 * 16 ^ (i + j + l) * (((i + j + l : ℕ) : ℝ) + 1 / 2))) := by
      unfold tailSum; push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hi hj hl
      rw [wq_cast_lt i hi, wq_cast_lt j hj, wq_cast_lt l hl]
    rw [e]
    have hCE : 7 * CEx * (exp (-32) / 2) ≤ 7 / 10 * exp (-32) := by nlinarith
    linarith
  · calc ∫ t in Ioi (16 : ℝ), heat0 t ^ 3
        ≤ ∑ i ∈ range 12, ∑ j ∈ range 12, ∑ l ∈ range 12,
            1 / (π * √π) * (wU i * wU j * wU l) *
              ((16 : ℝ) ^ (-(((i + j + l : ℕ) : ℝ) + 1 / 2)) / (((i + j + l : ℕ) : ℝ) + 1 / 2)) :=
          tail_le
      _ = ∑ i ∈ range 12, ∑ j ∈ range 12, ∑ l ∈ range 12, 1 / (π * √π) *
            (wU i * wU j * wU l / (4 * 16 ^ (i + j + l) * (((i + j + l : ℕ) : ℝ) + 1 / 2))) := by
          simp_rw [tail_term wU]
      _ ≤ 1 / (π * √π) * ((tailSum 12 : ℚ) : ℝ) := ?_
    unfold tailSum; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    apply mul_le_mul_of_nonneg_left _ hpp.le
    apply div_le_div_of_nonneg_right _ (by positivity)
    obtain ⟨hi0, hi1⟩ := wU_le_wq i
    obtain ⟨hj0, hj1⟩ := wU_le_wq j
    obtain ⟨hl0, hl1⟩ := wU_le_wq l
    have := mul_le_mul hi1 hj1 hj0 (le_trans hi0 hi1)
    exact mul_le_mul this hl1 hl0 (mul_nonneg (le_trans hi0 hi1) (le_trans hj0 hj1))

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Watson.Final. -/
/-!
# `v_Cb(0)` from the rational certificates

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 and §S1.5 (`v_Cb(0) = 0.2527310098…`).

`vCb0_bounds_of` turns two rational inequalities (about `headLo`, `headHi`, `tailSum` and the
rational bounds on `π√π`, `e^{−32}`) into bounds on `U1.vCb0`.  The inequalities themselves are
decided by the kernel in `U1.Numerics.Watson.Check`.
-/

namespace U1.Numerics

open MeasureTheory Real Set Filter Finset WatsonQ

namespace WatsonQ

/-- `π > 3.14159265358979323846` (Mathlib's `Real.pi_gt_d20`). -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20

/-- Rational bounds for `√π`. -/
def sqrtPiLo : ℚ := 177245385090551602729 / 10 ^ 20
def sqrtPiHi : ℚ := 177245385090551602731 / 10 ^ 20

/-- An upper bound for `e^{−32}`. -/
def E32hi : ℚ := 13 / 10 ^ 15

end WatsonQ

lemma pi_mul_sqrt_pi_mem :
    (piLo : ℝ) * (sqrtPiLo : ℝ) ≤ π * √π ∧ π * √π ≤ (piHi : ℝ) * (sqrtPiHi : ℝ) := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  have hs1 : ((sqrtPiLo : ℚ) : ℝ) ≤ √π := by
    apply Real.le_sqrt_of_sq_le; unfold sqrtPiLo; push_cast; norm_num at h1 ⊢; linarith
  have hs2 : √π ≤ ((sqrtPiHi : ℚ) : ℝ) := by
    apply U1.Numerics.sqrt_le_of_le_sq (by unfold sqrtPiHi; push_cast; norm_num)
    unfold sqrtPiHi; push_cast; norm_num at h2 ⊢; linarith
  have hs0 : (0 : ℝ) ≤ ((sqrtPiLo : ℚ) : ℝ) := by unfold sqrtPiLo; push_cast; norm_num
  have hpl : ((piLo : ℚ) : ℝ) ≤ π := by unfold piLo; push_cast; norm_num at h1 ⊢; linarith
  have hph : π ≤ ((piHi : ℚ) : ℝ) := by unfold piHi; push_cast; norm_num at h2 ⊢; linarith
  constructor
  · exact mul_le_mul hpl hs1 hs0 pi_pos.le
  · exact mul_le_mul hph hs2 (sqrt_nonneg _) (by unfold piHi; push_cast; norm_num)

lemma exp_neg32_le : exp (-32) ≤ ((E32hi : ℚ) : ℝ) := by
  have h : (10 : ℝ) ^ 15 / 13 ≤ exp 32 := by
    refine le_trans ?_ (U1.Numerics.le_exp_of_taylor 32 32 1 (by norm_num))
    norm_num [Finset.sum_range_succ]
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by unfold E32hi; push_cast; norm_num)]
  unfold E32hi; push_cast
  calc ((13 : ℝ) / 10 ^ 15)⁻¹ = 10 ^ 15 / 13 := by norm_num
    _ ≤ exp 32 := h

lemma tailSum_nonneg (n : ℕ) : 0 ≤ tailSum n := by
  have hw : ∀ k, 0 ≤ wq k := fun k => by
    have h := (wU_le_wq k).1
    have h2 := (wU_le_wq k).2
    exact_mod_cast le_trans h h2
  unfold tailSum
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => ?_
  have := hw i; have := hw j; have := hw l
  positivity

/-- `v_Cb(0) = ∫_0^{16} g³ + ∫_{16}^∞ g³`. -/
lemma vCb0_split :
    U1.vCb0 = (∫ t in (0 : ℝ)..16, heat0 t ^ 3) + ∫ t in Ioi (16 : ℝ), heat0 t ^ 3 := by
  obtain ⟨hint, hval⟩ := vCb0_eq_integral_heat
  rw [hval, intervalIntegral.integral_of_le (by norm_num),
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (by norm_num))),
    Ioc_union_Ioi_eq_Ioi (by norm_num)]

/-- **Certified bounds on `v_Cb(0)` from two rational inequalities.** -/
theorem vCb0_bounds_of {lo hi : ℚ}
    (hlo : lo ≤ headLo 90 Ehi + tailSum 11 / (piHi * sqrtPiHi) - 7 / 10 * E32hi)
    (hhi : headHi 90 Elo Ehi + tailSum 12 / (piLo * sqrtPiLo) ≤ hi) :
    (lo : ℝ) ≤ U1.vCb0 ∧ U1.vCb0 ≤ hi := by
  obtain ⟨hH1, hH2⟩ := head_mem
  obtain ⟨hT1, hT2⟩ := tail_mem
  obtain ⟨hP1, hP2⟩ := pi_mul_sqrt_pi_mem
  have hE := exp_neg32_le
  have hpp : 0 < π * √π := by have := sqrt_pos.mpr pi_pos; positivity
  have hT11 : (0 : ℝ) ≤ ((tailSum 11 : ℚ) : ℝ) := by exact_mod_cast tailSum_nonneg 11
  have hT12 : (0 : ℝ) ≤ ((tailSum 12 : ℚ) : ℝ) := by exact_mod_cast tailSum_nonneg 12
  have hPl : (0 : ℝ) < (piLo : ℝ) * (sqrtPiLo : ℝ) := by
    unfold piLo sqrtPiLo; push_cast; norm_num
  have hlo' : (lo : ℝ) ≤ (headLo 90 Ehi : ℝ) + (tailSum 11 : ℝ) / ((piHi : ℝ) * (sqrtPiHi : ℝ)) -
      7 / 10 * (E32hi : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hlo; push_cast at this; exact this
  have hhi' : (headHi 90 Elo Ehi : ℝ) + (tailSum 12 : ℝ) / ((piLo : ℝ) * (sqrtPiLo : ℝ)) ≤
      (hi : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hhi; push_cast at this; exact this
  rw [vCb0_split]
  constructor
  · have h1 : (tailSum 11 : ℝ) / ((piHi : ℝ) * (sqrtPiHi : ℝ)) ≤
        1 / (π * √π) * (tailSum 11 : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left hT11 hpp hP2
    linarith
  · have h1 : 1 / (π * √π) * (tailSum 12 : ℝ) ≤
        (tailSum 12 : ℝ) / ((piLo : ℝ) * (sqrtPiLo : ℝ)) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left hT12 hPl hP1
    linarith

end U1.Numerics
end


section
/- Upstream module U1.Numerics.ListConv. -/
/-!
# Cauchy products of coefficient lists, and regrouping double sums by the index sum

Generic tools for fast kernel evaluation of finite sums (used by the kernel-only certificate of
Watson's integral, paper §S1.1.1 (label `ssec:D.1`) item 0; `U1/Numerics/Watson/RatFast.lean`).

* `polyAdd`, `polyMul`: sum and product of coefficient lists (lowest degree first), by structural
  recursion, so that `decide +kernel` evaluates a product of two lists of lengths `n`, `m` with
  `O(nm)` ring operations;
* `conv a b s = Σ_{i ≤ s} a i b (s − i)`, the Cauchy product of two sequences;
* `polyMul_getD`: `(polyMul as bs).getD s 0 = conv (as.getD · 0) (bs.getD · 0) s`;
* `sum_sum_mul_eq_sum_conv`: if `a` vanishes from `n` on and `b` from `m` on, then
  `Σ_{i<n} Σ_{j<m} a i b j G(i+j) = Σ_{s<n+m} conv a b s · G s` (regrouping by `s = i + j`);
* `conv_comm`, `conv_eq_zero`, `getD_map_range`.
-/

namespace U1.Numerics

open Finset

variable {R : Type*} [CommSemiring R]

/-- Coefficientwise sum of two coefficient lists (lowest degree first). -/
def polyAdd : List R → List R → List R
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

/-- The product (Cauchy product) of two coefficient lists (lowest degree first). -/
def polyMul : List R → List R → List R
  | [], _ => []
  | a :: as, bs => polyAdd (bs.map (a * ·)) (0 :: polyMul as bs)

/-- The Cauchy product of two sequences: `conv a b s = Σ_{i ≤ s} a i b (s − i)`. -/
def conv (a b : ℕ → R) (s : ℕ) : R := ∑ i ∈ range (s + 1), a i * b (s - i)

theorem polyAdd_getD (xs ys : List R) (s : ℕ) :
    (polyAdd xs ys).getD s 0 = xs.getD s 0 + ys.getD s 0 := by
  induction xs generalizing ys s with
  | nil => simp [polyAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [polyAdd]
    | cons y ys =>
      cases s with
      | zero => simp [polyAdd]
      | succ s => simp only [polyAdd, List.getD_cons_succ]; exact ih ys s

theorem map_mul_getD (a : R) (bs : List R) (s : ℕ) :
    (bs.map (a * ·)).getD s 0 = a * bs.getD s 0 := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    cases s with
    | zero => simp
    | succ s => simp only [List.map_cons, List.getD_cons_succ]; exact ih s

/-- **The list product computes the Cauchy product.** -/
theorem polyMul_getD (as bs : List R) (s : ℕ) :
    (polyMul as bs).getD s 0 = conv (fun i => as.getD i 0) (fun j => bs.getD j 0) s := by
  induction as generalizing s with
  | nil => simp [polyMul, conv]
  | cons a as ih =>
    rw [polyMul, polyAdd_getD, map_mul_getD, conv, sum_range_succ']
    cases s with
    | zero => simp
    | succ s =>
      have h := ih s
      rw [conv] at h
      simp only [List.getD_cons_succ, h, List.getD_cons_zero, Nat.sub_zero,
        Nat.succ_sub_succ]
      ring

theorem conv_comm (a b : ℕ → R) (s : ℕ) : conv a b s = conv b a s := by
  unfold conv
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < s + 1 := mem_range.mp hi
  rw [show s + 1 - 1 - i = s - i by omega, show s - (s - i) = i by omega, mul_comm]

/-- `conv a b s = 0` if `a` vanishes from `n` on, `b` from `m` on, and `n + m ≤ s + 1`. -/
theorem conv_eq_zero {a b : ℕ → R} {n m s : ℕ} (ha : ∀ i, n ≤ i → a i = 0)
    (hb : ∀ j, m ≤ j → b j = 0) (hs : n + m ≤ s + 1) : conv a b s = 0 := by
  unfold conv
  refine sum_eq_zero fun i hi => ?_
  by_cases h : n ≤ i
  · rw [ha i h, zero_mul]
  · rw [hb (s - i) (by omega), mul_zero]

theorem getD_map_range (f : ℕ → R) (n k : ℕ) :
    ((List.range n).map f).getD k 0 = if k < n then f k else 0 := by
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **Regrouping a double sum by the index sum.** If `a i = 0` for `i ≥ n` and `b j = 0` for
`j ≥ m`, then `Σ_{i<n} Σ_{j<m} a i b j G(i+j) = Σ_{s<n+m} conv a b s · G s`. -/
theorem sum_sum_mul_eq_sum_conv {a b : ℕ → R} {n m : ℕ} (ha : ∀ i, n ≤ i → a i = 0)
    (hb : ∀ j, m ≤ j → b j = 0) (G : ℕ → R) :
    ∑ i ∈ range n, ∑ j ∈ range m, a i * b j * G (i + j) =
      ∑ s ∈ range (n + m), conv a b s * G s := by
  set N := n + m with hN
  -- the right side as `Σ_{i<N} Σ_{j<N-i} a i b j G(i+j)`
  have hR : ∑ s ∈ range N, conv a b s * G s =
      ∑ i ∈ range N, ∑ j ∈ range (N - i), a i * b j * G (i + j) := by
    simp only [conv, sum_mul]
    rw [sum_comm' (t' := range N) (s' := fun i => Ico i N)]
    · refine sum_congr rfl fun i _ => ?_
      rw [sum_Ico_eq_sum_range]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_cancel_left]
    · intro s i
      simp only [mem_range, mem_Ico]
      omega
  rw [hR]
  -- the left side: enlarge the inner range to `N - i`, then the outer range to `N`
  have hinner : ∀ i ∈ range n, ∑ j ∈ range m, a i * b j * G (i + j) =
      ∑ j ∈ range (N - i), a i * b j * G (i + j) := by
    intro i hi
    have hi' : i < n := mem_range.mp hi
    refine sum_subset (fun j hj => mem_range.mpr (by simp only [mem_range] at hj; omega)) ?_
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    rw [hb j hj, mul_zero, zero_mul]
  rw [sum_congr rfl hinner]
  refine sum_subset (fun i hi => mem_range.mpr (by simp only [mem_range] at hi; omega)) ?_
  intro i _ hi
  simp only [mem_range, not_lt] at hi
  refine sum_eq_zero fun j _ => ?_
  rw [ha i hi, zero_mul, zero_mul]

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Watson.RatFast. -/
/-!
# Fast kernel evaluation of the rational quantities of the Watson certificate

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 (`v_Cb(0)`, Watson's integral).

Equal reformulations of `headLo`, `headHi` and `tailSum` (`U1/Numerics/Watson/Rat.lean`) that the
kernel evaluates about four times faster (`watson_check`: 9.0 s → 2.8 s on the build VM):
* the partial sums `qS k = Σ_{m≤k} 96^m/m!` are computed once, as the list `QS (2M)`, by
  `qS (k+1) = qS k + 96^{k+1}/(k+1)!` (`QS_getD`), instead of once per head term;
* the coefficients `b_n = qb n` are computed once, as a list Cauchy product (`QB_getD`);
* the tail triple sum `Σ_{i,j,l<n}` is regrouped by `s = i + j + l` into
  `Σ_{s<3n} c_s/(4·16^s(s + 1/2))`, `c = w*w*w` computed by two list Cauchy products
  (`tailSum_eq_fast`, from `U1.Numerics.sum_sum_mul_eq_sum_conv`).
-/

namespace U1.Numerics

namespace WatsonQ

open Finset

/-- `[qS k, qS (k+1), …]` (`fuel` entries) from `S = qS k`, `t = 96^k/k!`, by
`qS (k+1) = qS k + 96^{k+1}/(k+1)!`. -/
def qSAux : ℕ → ℕ → ℚ → ℚ → List ℚ
  | 0, _, _, _ => []
  | fuel + 1, k, S, t => S :: qSAux fuel (k + 1) (S + t * 96 / (k + 1)) (t * 96 / (k + 1))

/-- The list `[qS 0, …, qS K]`. -/
def QS (K : ℕ) : List ℚ := qSAux (K + 1) 0 1 1

/-- The list of `b_n = qb n` (exact for `n ≤ M`): the Cauchy product of `[c_0, …, c_M]` and
`[a_0, …, a_M]`. -/
def QB (M : ℕ) : List ℚ := polyMul ((List.range (M + 1)).map qc) ((List.range (M + 1)).map qa)

/-- `headLo M E` evaluated with the lists `QB M` and `QS (2M)` (`headLo_eq_fast`). -/
def headLoF (M : ℕ) (E : ℚ) : ℚ :=
  ∑ n ∈ range (M + 1), (QB M).getD n 0 * ((2 * n).factorial : ℚ) / 6 ^ (2 * n + 1) *
    (1 - E * (QS (2 * M)).getD (2 * n) 0)

/-- `headHi M E' E` evaluated with the lists `QB M` and `QS (2M)` (`headHi_eq_fast`). -/
def headHiF (M : ℕ) (E' E : ℚ) : ℚ :=
  ∑ n ∈ range (M + 1), (QB M).getD n 0 * ((2 * n).factorial : ℚ) / 6 ^ (2 * n + 1) *
    (1 - E' * (QS (2 * M)).getD (2 * n) 0) +
    32 * E * 2304 ^ (M + 1) / ((M + 1).factorial : ℚ) ^ 2

/-- The coefficients `c_s = Σ_{i+j+l=s, i,j,l<n} w_i w_j w_l` as a list (two list Cauchy
products). -/
def TT (n : ℕ) : List ℚ :=
  polyMul (polyMul ((List.range n).map wq) ((List.range n).map wq)) ((List.range n).map wq)

/-- `tailSum n` regrouped by `s = i + j + l` (`tailSum_eq_fast`). -/
def tailF (n : ℕ) : ℚ :=
  ∑ s ∈ range (3 * n), (TT n).getD s 0 / (4 * 16 ^ s * ((s : ℚ) + 1 / 2))

/-! ### Correctness -/

theorem qS_succ (k : ℕ) :
    qS (k + 1) = qS k + (96 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) := by
  unfold qS; rw [sum_range_succ]

theorem qSAux_eq (fuel k : ℕ) :
    qSAux fuel k (qS k) ((96 : ℚ) ^ k / (k.factorial : ℚ)) =
      (List.range fuel).map (fun i => qS (k + i)) := by
  induction fuel generalizing k with
  | zero => simp [qSAux]
  | succ fuel ih =>
    rw [qSAux]
    have hk : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have h1 : (96 : ℚ) ^ k / (k.factorial : ℚ) * 96 / ((k : ℚ) + 1) =
        (96 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    rw [h1, ← qS_succ, ih (k + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    congr 1; omega

/-- `(QS K).getD j 0 = qS j` for `j ≤ K`. -/
theorem QS_getD {K j : ℕ} (hj : j ≤ K) : (QS K).getD j 0 = qS j := by
  have h0 : qSAux (K + 1) 0 1 1 =
      qSAux (K + 1) 0 (qS 0) ((96 : ℚ) ^ 0 / ((0 : ℕ).factorial : ℚ)) := by
    simp [qS]
  rw [QS, h0, qSAux_eq, getD_map_range, ite_eq_left (by omega), Nat.zero_add]

/-- `(QB M).getD n 0 = qb n` for `n ≤ M`. -/
theorem QB_getD {M n : ℕ} (hn : n ≤ M) : (QB M).getD n 0 = qb n := by
  rw [QB, polyMul_getD]
  unfold conv qb
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < n + 1 := mem_range.mp hi
  dsimp only
  rw [getD_map_range, getD_map_range, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem headLo_eq_fast (M : ℕ) (E : ℚ) : headLo M E = headLoF M E := by
  unfold headLo headLoF hq
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ M := by have := mem_range.mp hn; omega
  rw [QB_getD hn', QS_getD (by omega)]

theorem headHi_eq_fast (M : ℕ) (E' E : ℚ) : headHi M E' E = headHiF M E' E := by
  unfold headHi headHiF hq
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ M := by have := mem_range.mp hn; omega
  rw [QB_getD hn', QS_getD (by omega)]

theorem tailSum_eq_fast (n : ℕ) : tailSum n = tailF n := by
  set w : ℕ → ℚ := fun k => ((List.range n).map wq).getD k 0 with hw
  set G : ℕ → ℚ := fun s => 1 / (4 * 16 ^ s * ((s : ℚ) + 1 / 2)) with hG
  have hw0 : ∀ k, n ≤ k → w k = 0 := fun k hk => by
    rw [hw]; simp only [getD_map_range, ite_eq_right (show ¬ k < n by omega)]
  have hwl : ∀ k, k < n → w k = wq k := fun k hk => by
    rw [hw]; simp only [getD_map_range, ite_eq_left hk]
  have hd0 : ∀ u, n + n ≤ u → conv w w u = 0 := fun u hu => conv_eq_zero hw0 hw0 (by omega)
  -- the left side as `Σ_i w i Σ_{u<2n} conv w w u · G(i+u)`
  have hL : tailSum n = ∑ i ∈ range n, ∑ u ∈ range (n + n), w i * conv w w u * G (i + u) := by
    unfold tailSum
    refine sum_congr rfl fun i hi => ?_
    have hi' : i < n := mem_range.mp hi
    have hin : ∑ j ∈ range n, ∑ l ∈ range n,
        wq i * wq j * wq l / (4 * 16 ^ (i + j + l) * (((i + j + l : ℕ) : ℚ) + 1 / 2)) =
        w i * ∑ j ∈ range n, ∑ l ∈ range n, w j * w l * G (i + (j + l)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [hwl i hi', hwl j (mem_range.mp hj), hwl l (mem_range.mp hl), hG]
      simp only [← Nat.add_assoc]
      ring
    rw [hin, sum_sum_mul_eq_sum_conv hw0 hw0 (fun u => G (i + u)), mul_sum]
    refine sum_congr rfl fun u _ => ?_
    ring
  -- regroup once more
  rw [hL, sum_sum_mul_eq_sum_conv hw0 hd0 G]
  unfold tailF TT
  rw [show n + (n + n) = 3 * n by ring]
  refine sum_congr rfl fun s _ => ?_
  rw [polyMul_getD]
  have hinner : (fun i => (polyMul ((List.range n).map wq) ((List.range n).map wq)).getD i 0) =
      conv w w := by
    funext i; rw [polyMul_getD]
  rw [hinner, conv_comm]
  simp only [hG, hw, mul_one_div]

end WatsonQ

end U1.Numerics
end


section
/- Upstream module U1.Numerics.Watson.Check. -/
/-!
# Kernel certificate for `v_Cb(0)`

Paper: supplement §S1.1.1 (label `ssec:D.1`) item 0 and §S1.5:
`v_Cb(0) = (−Δ_{ℤ³})⁻¹(0,0) = 0.2527310098…`.

The two rational inequalities of `vCb0_bounds_of` are decided by the kernel (`decide +kernel`),
after rewriting `headLo`, `headHi` and `tailSum` to their fast forms
(`U1/Numerics/Watson/RatFast.lean`: partial sums and Cauchy products computed once, the tail
regrouped by the index sum; about 2.8 s and 3.8 GB on the build VM, against 9.0 s for the direct
sums), which
gives `vCb0_bounds`:
`0.2527310098586 ≤ v_Cb(0) ≤ 0.2527310098631` (11 significant digits), with the standard axioms
only.
-/

namespace U1.Numerics

open WatsonQ

set_option maxRecDepth 1000000 in
/-- The two rational inequalities of `vCb0_bounds_of`, decided by the kernel in one declaration
(so that the shared head terms are evaluated once). -/
theorem watson_check :
    (2527310098586 / 10 ^ 13 : ℚ) ≤
        headLo 90 Ehi + tailSum 11 / (piHi * sqrtPiHi) - 7 / 10 * E32hi ∧
      headHi 90 Elo Ehi + tailSum 12 / (piLo * sqrtPiLo) ≤ (2527310098631 / 10 ^ 13 : ℚ) := by
  rw [headLo_eq_fast, headHi_eq_fast, tailSum_eq_fast, tailSum_eq_fast]
  decide +kernel

/-- **Certified value of Watson's integral**: `v_Cb(0) ∈ [0.2527310098586, 0.2527310098631]`
(paper §S1.1.1 (label `ssec:D.1`) item 0: `v_Cb(0) = 0.25273101…`; §S1.5: `0.2527310098…`). -/
theorem vCb0_bounds : (0.2527310098586 : ℝ) ≤ U1.vCb0 ∧ U1.vCb0 ≤ 0.2527310098631 := by
  have h := vCb0_bounds_of watson_check.1 watson_check.2
  push_cast at h
  norm_num at h ⊢
  exact h

end U1.Numerics
end




namespace SharpBounds

/-- Certified lower bound on Pólya's 3D random walk return probability `0.340537 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let I3 : ℝ := (1 / (2 * Real.pi) ^ 3) *
    ∫ x in Set.Icc (0 : ℝ) (2 * Real.pi),
      ∫ y in Set.Icc (0 : ℝ) (2 * Real.pi),
        ∫ z in Set.Icc (0 : ℝ) (2 * Real.pi),
          1 / (1 - (Real.cos x + Real.cos y + Real.cos z) / 3)
  C ≤ 1 - 1 / I3

end SharpBounds

namespace SharpBounds

open MeasureTheory Set
open scoped ENNReal

private theorem cos_reflect (x : ℝ) : Real.cos (2*Real.pi-x) = Real.cos x := by
  simp [Real.cos_sub]

private theorem fold_period (f : ℝ → ℝ) (hf : ∀ x, f (2*Real.pi-x) = f x) :
    (∫ x in Icc 0 (2*Real.pi), f x) = 2*∫ x in Icc 0 Real.pi, f x := by
  let p := Real.pi
  have hp : 0 ≤ p := Real.pi_pos.le
  have h0 : (0:ℝ) ≤ 2*p := by positivity
  have hπ : p ≤ 2*p := by linarith only [hp]
  change (∫ x in Icc 0 (2*p), f x) = 2*∫ x in Icc 0 p, f x
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h0, ← intervalIntegral.integral_of_le hp]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := p) f (2*p)
  rw [show 2*p-p=p by ring,sub_zero] at he
  simp_rw [show ∀ x, f (2*p-x) = f x from hf] at he
  by_cases hi : IntervalIntegrable f volume 0 p
  · have hi' := hi.comp_sub_left (2*p)
    rw [show 2*p-p=p by ring,sub_zero] at hi'
    simp_rw [show ∀ x, f (2*p-x) = f x from hf] at hi'
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi'.symm, ← he]
    ring
  · have hF : ¬IntervalIntegrable f volume 0 (2*p) := fun h => hi
      (h.mono_set (by rw [uIcc_of_le hp,uIcc_of_le h0]; exact Icc_subset_Icc_right hπ))
    rw [intervalIntegral.integral_undef hF,intervalIntegral.integral_undef hi,mul_zero]

private noncomputable def kernel (x y z : ℝ) : ℝ :=
  1 / (2 * ((1-Real.cos x)+(1-Real.cos y)+(1-Real.cos z)))

private theorem half_fubini :
    (∫ x in U1.cubeZeroPi, 1/U1.lapSymbol x) =
      ∫ x in Icc 0 Real.pi, ∫ y in Icc 0 Real.pi, ∫ z in Icc 0 Real.pi, kernel x y z := by
  let μ : Measure ℝ := volume.restrict (Icc 0 Real.pi)
  let u := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  let v := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let e := u.trans ((MeasurableEquiv.refl ℝ).prodCongr v)
  have hμ : (volume : Measure (Fin 3 → ℝ)).restrict U1.cubeZeroPi =
      Measure.pi (fun _ : Fin 3 => μ) := by
    unfold U1.cubeZeroPi
    exact Measure.restrict_pi_pi _ _
  have hm : MeasurePreserving e (Measure.pi (fun _ : Fin 3 => μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) (0 : Fin 3)).trans
      ((MeasurePreserving.id μ).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)))
  have he (q : ℝ × ℝ × ℝ) : e.symm q = ![q.1,q.2.1,q.2.2] := by
    funext i
    fin_cases i <;> rfl
  have hk (q : ℝ × ℝ × ℝ) : 1/U1.lapSymbol (e.symm q) = kernel q.1 q.2.1 q.2.2 := by
    rw [he,U1.lapSymbol,Fin.sum_univ_three]
    rfl
  have hI := U1.integrableOn_vCb0_integrand
  change Integrable (fun x => 1/U1.lapSymbol x) (volume.restrict U1.cubeZeroPi) at hI
  rw [hμ] at hI
  have hJ : Integrable (fun q : ℝ × ℝ × ℝ => kernel q.1 q.2.1 q.2.2) (μ.prod (μ.prod μ)) := by
    have ht := (hm.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hI
    simpa only [Function.comp_def,hk] using ht
  calc
    _ = ∫ q : ℝ×ℝ×ℝ, kernel q.1 q.2.1 q.2.2 ∂(μ.prod (μ.prod μ)) := by
      rw [hμ,← hm.symm.integral_comp']
      simp only [Function.comp_def,hk]
    _ = _ := by
      rw [integral_prod _ hJ]
      apply integral_congr_ae
      filter_upwards [hJ.prod_right_ae] with x hx
      exact integral_prod _ hx

private theorem full_fubini :
    (∫ x in Icc 0 (2*Real.pi), ∫ y in Icc 0 (2*Real.pi), ∫ z in Icc 0 (2*Real.pi), kernel x y z) =
      8*∫ x in U1.cubeZeroPi, 1/U1.lapSymbol x := by
  rw [half_fubini]
  have hz (x y : ℝ) := fold_period (kernel x y) (by intro z; simp only [kernel,cos_reflect])
  have hy (x : ℝ) := fold_period (fun y => ∫ z in Icc 0 Real.pi, kernel x y z)
    (by intro y; simp only [kernel,cos_reflect])
  have hx := fold_period (fun x => ∫ y in Icc 0 Real.pi, ∫ z in Icc 0 Real.pi, kernel x y z)
    (by intro x; simp only [kernel,cos_reflect])
  simp_rw [hz, integral_const_mul, hy, integral_const_mul,hx]
  ring

private theorem polya_normalization :
    (1/(2*Real.pi)^3) * (∫ x in Icc (0:ℝ) (2*Real.pi),
      ∫ y in Icc (0:ℝ) (2*Real.pi), ∫ z in Icc (0:ℝ) (2*Real.pi),
        1 / (1-(Real.cos x+Real.cos y+Real.cos z)/3)) = 6*U1.vCb0 := by
  have hg (x y z : ℝ) : 1 / (1-(Real.cos x+Real.cos y+Real.cos z)/3) = 6*kernel x y z := by
    unfold kernel
    rw [show 1-(Real.cos x+Real.cos y+Real.cos z)/3 =
      (2*((1-Real.cos x)+(1-Real.cos y)+(1-Real.cos z)))/6 by ring,
      div_div_eq_mul_div]
    ring
  simp_rw [hg,integral_const_mul]
  rw [full_fubini,U1.vCb0_eq]
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

theorem target_bound : target_pred (1290965147879/3790965147879) := by
  unfold target_pred
  dsimp only
  rw [polya_normalization]
  have hL : (3790965147879/2500000000000:ℝ) ≤ 6*U1.vCb0 := by
    linarith only [U1.Numerics.vCb0_bounds.1]
  calc
    _ = 1 - 1 / (3790965147879/2500000000000:ℝ) := by norm_num
    _ ≤ _ := sub_le_sub_left
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3790965147879/2500000000000) hL) 1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
