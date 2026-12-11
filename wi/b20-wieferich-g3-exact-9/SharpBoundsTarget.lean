import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
The three-squares theorem is adapted from the Apache-2.0 proof by Jacopo Traverso
and Francesco Gianini at:
https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5
The port inlines the five dependency files and scopes the declaration settings.
The Waring reduction follows the proof in Melvyn B. Nathanson's Additive Number
Theory, as documented by Jamie Chen at https://isa-afp.org/entries/Wieferich_Kempner.html.
-/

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
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A small value of a positive definite ternary form

`exists_qf_lt_two`: a positive definite integral ternary quadratic form of determinant at most `2`
takes a value smaller than `2` at a nonzero integer vector. The ellipsoid `{q < 2}` is the preimage
of a Euclidean ball under the linear map of the `LDLᵀ` decomposition of the form, so its volume is
`(4/3) π 2^{3/2} / √det ≥ 8π/3 > 8`, and Minkowski's convex body theorem applies to `ℤ³`.
-/


namespace ThreeSquares

open MeasureTheory Matrix Real

/-- The quadratic form `xᵀ A x` of an integer matrix. -/
def qf (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ x)

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qf A x = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The real quadratic form with the coefficients of `A`. -/
def qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
  (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
    2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

theorem qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    qr A (fun i => (x i : ℝ)) = (qf A x : ℝ) := by
  rw [qf_expand hA]
  simp only [qr]
  push_cast
  ring

theorem qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
  simp only [qr, Pi.neg_apply]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 3200000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ qf A x < 2 := by
  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares
end

section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Positive definite unimodular ternary forms

`exists_eq_transpose_mul`: a positive definite integral ternary quadratic form of determinant `1` is
equivalent to `x² + y² + z²`, i.e. its matrix is `Pᵀ P` for an integer matrix `P`. A vector `v₁`
with `q(v₁) = 1` exists by `exists_qf_lt_two`; applied to the form `q(x) + B(v₁, x)²` (determinant
`2`) it gives `v₂` with `q(v₂) = 1` and `B(v₁, v₂) = 0`; the vector `w = adj(A) (v₁ × v₂)` completes
an orthonormal basis.
-/


namespace ThreeSquares

open Matrix

/-- The bilinear form `xᵀ A y`. -/
def bf (A : Matrix (Fin 3) (Fin 3) ℤ) (x y : Fin 3 → ℤ) : ℤ := x ⬝ᵥ (A *ᵥ y)

/-- The cross product. -/
def cr (u v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    bf A x y = bf A y x := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [bf, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem bf_self (A : Matrix (Fin 3) (Fin 3) ℤ) (x : Fin 3 → ℤ) : bf A x x = qf A x := rfl

theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ cr u v = 0 := by
  simp [cr, dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    cr v₁ v₂ ⬝ᵥ (adjugate A *ᵥ cr v₁ v₂) = qf A v₁ * qf A v₂ - bf A v₁ v₂ ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [cr, qf, bf, adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 3200000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : qf A v₁ = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = bf A v₁ x := by
    intro x
    rw [hc, bf_symm hA, bf, dotProduct_comm]
  have hqA' : ∀ x, qf A' x = qf A x + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [qf, hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A' x := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, ← qf, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : qf A v₂ = 1 := by omega
  have hb₁₂ : bf A v₁ v₂ = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := cr v₁ v₂ with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, bf A v w = v ⬝ᵥ u := by
    intro v; rw [bf, hAw]
  have hw₁ : bf A v₁ w = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : bf A v₂ w = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : qf A w = 1 := by
    rw [← bf_self, hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = bf A (cols j) (cols k) := by
    intro j k
    simp only [V, bf, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, bf_self, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares
end

section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# A unimodular form representing `n`

`sum_three_sq_of_dvd`: if `a ≥ 1`, `d = a n − 1 > 0` and `d ∣ 1 + n b²`, then with
`c = (1 + n b²) / d` the matrix `[[a, b, 1], [b, c, 0], [1, 0, n]]` is positive definite of
determinant `1` (`a d q(x, y, z) = d (a x + b y + z)² + a y² + (b y − d z)²`), so its diagonal entry
`n` is a sum of three squares (`sum_three_sq_of_unimodular`).
-/


namespace ThreeSquares

open Matrix

set_option maxHeartbeats 3200000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qf A x := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares
end

section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The parameters of the unimodular form

`exists_param`: for `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)` there are `a ≥ 1` and `b` with
`a n − 1 > 0` and `a n − 1 ∣ 1 + n b²`. Take a prime `p` in a suitable residue class modulo `4n`
(Dirichlet's theorem, `Nat.forall_exists_prime_gt_and_zmodEq`) so that `n ∣ p + 1` (respectively
`n ∣ 2p + 1`) and `−n` is a square modulo `p` (quadratic reciprocity for the Jacobi symbol); then
`a n − 1 = p` (respectively `2p`).
-/


namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares
end

section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# The three squares theorem

**Gauss–Legendre.** A natural number is a sum of three squares if and only if it is not of the form
`4^a (8 b + 7)` (`sum_three_sq_iff`). Necessity: squares are `0, 1, 4 (mod 8)`, and a sum of three
squares divisible by `4` has all three terms even. Sufficiency: remove factors `4`, then use the
unimodular form of `ThreeSquaresLib.Construct` with the parameters of `ThreeSquaresLib.Arith`.
-/


namespace ThreeSquares

theorem sum_three_sq_emod_eight_ne_seven (x y z : ℤ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  intro h
  apply key x y z
  have h' : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 8) = ((7 : ℤ) : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff']
    simpa using h
  push_cast at h'
  exact h'

theorem even_of_sum_three_sq_four_dvd {x y z : ℤ} (h : 4 ∣ x ^ 2 + y ^ 2 + z ^ 2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have key : ∀ a b c : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) ∧ (c = 0 ∨ c = 2) := by decide
  have h0 : ((x ^ 2 + y ^ 2 + z ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast h)
  push_cast at h0
  have even_of : ∀ w : ℤ, ((w : ZMod 4) = 0 ∨ (w : ZMod 4) = 2) → 2 ∣ w := by
    intro w hw
    rcases hw with hw | hw
    · have : (4 : ℤ) ∣ w := (ZMod.intCast_zmod_eq_zero_iff_dvd w 4).mp hw
      exact dvd_trans (by norm_num) this
    · have hw' : ((w - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [hw]; ring
      have : (4 : ℤ) ∣ w - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hw'
      have : (2 : ℤ) ∣ w - 2 := dvd_trans (by norm_num) this
      have := dvd_add this (dvd_refl (2 : ℤ))
      simpa using this
  obtain ⟨hx, hy, hz⟩ := key _ _ _ h0
  exact ⟨even_of x hx, even_of y hy, even_of z hz⟩

/-- **Necessity.** No number of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem not_sum_three_sq (a b : ℕ) :
    ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7) := by
  induction a with
  | zero =>
    intro x y z h
    apply sum_three_sq_emod_eight_ne_seven x y z
    rw [h]
    omega
  | succ a ih =>
    intro x y z h
    have h4 : (4 : ℤ) ∣ x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [h]; exact ⟨4 ^ a * (8 * b + 7), by ring⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩ := even_of_sum_three_sq_four_dvd h4
    apply ih x' y' z'
    have : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) = 4 * (4 ^ a * (8 * b + 7)) := by
      rw [← mul_assoc, ← pow_succ']
      linarith [h]
    linarith

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

/-- **The three squares theorem (Gauss–Legendre).** -/
theorem sum_three_sq_iff (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  constructor
  · rintro ⟨x, y, z, hxyz⟩ ⟨a, b, rfl⟩
    exact not_sum_three_sq a b x y z (by exact_mod_cast hxyz)
  · intro h
    obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n h
    refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
    have : ((x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = n := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hxyz
    exact_mod_cast this

/-- Every `n ≡ 3 (mod 8)` is a sum of three integer squares. -/
theorem exists_sum_sq_of_mod_eight_eq_three (n : ℕ) (hn : n % 8 = 3) :
    ∃ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = n := by
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_not n (by
    rintro ⟨a, b, rfl⟩
    rcases a with _ | a
    · simp at hn
    · have h4 : 4 ∣ 4 ^ (a + 1) * (8 * b + 7) := ⟨4 ^ a * (8 * b + 7), by ring⟩
      omega)
  exact ⟨![x, y, z], by simp [Fin.sum_univ_three, hxyz]⟩

end ThreeSquares
end


namespace CrowdSharpCubeCertificate

def budget (n : ℕ) : ℕ := if 10000 ≤ n then 6 else 9

def digitsSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | (count+1), w => (w%32)^3 + digitsSum count (w/32)

def rootAt (w i : ℕ) : ℕ := w / 32^i % 32

theorem digitsSum_eq (k w : ℕ) :
    (∑ i : Fin k, rootAt w i ^ 3) = digitsSum k w := by
  induction k generalizing w with
  | zero => simp [digitsSum]
  | succ k ih =>
    rw [Fin.sum_univ_succ, digitsSum]
    congr 1
    · simp [rootAt]
    · rw [← ih]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [rootAt, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

def validBlock : ℕ → List ℕ → Bool
  | _, [] => true
  | n, w :: ws => decide (digitsSum (budget n) w = n) && validBlock (n+1) ws

private theorem block_witness (start : ℕ) (ws : List ℕ) (ok : validBlock start ws = true)
    (i : ℕ) (hi : i < ws.length) : ∃ w, digitsSum (budget (start+i)) w = start+i := by
  induction ws generalizing start i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [validBlock, Bool.and_eq_true, decide_eq_true_eq] at ok
    cases i with
    | zero => exact ⟨w, by simpa only [Nat.add_zero] using ok.1⟩
    | succ i =>
      obtain ⟨v,hv⟩ := ih (start+1) ok.2 i (by simpa using hi)
      exact ⟨v, by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hv⟩


private theorem block0 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (0+i)) w = 0+i :=
  block_witness 0
    [0, 1, 33, 1057, 33825, 1082401, 34636833, 1108378657,
      2, 65, 2081, 66593, 2130977, 68191265, 2182120481, 69827855393,
      66, 2113, 67617, 2163745, 69239841, 2215674913, 70901597217, 2268851110945,
      2114, 67649, 2164769, 3, 97, 3105, 99361, 3179553,
      67650, 2164801, 69273633, 98, 3137, 100385, 3212321, 102794273,
      2164802, 69273665, 2216757281, 3138, 100417, 3213345, 102827041, 3290465313,
      69273666, 2216757313, 70936234017, 100418, 3213377, 102828065, 99, 3169,
      101409, 3245089, 103842849, 3213378, 102828097, 3290499105, 3170, 101441,
      4, 129, 4129, 132129, 4228129, 135300129, 101442, 3246145,
      130, 4161, 133153, 4260897, 136348705, 4363158561, 3246146, 103876673,
      4162, 3171, 101473, 3247137, 103908385, 3325068321, 103876674, 3324053569,
      133186, 101474, 3247169, 131, 4193, 134177, 4293665, 137397281,
      4261954, 3247170, 103909441, 4194, 134209, 4294689, 137430049, 4397761569,
      136382530, 103909442, 3325102145, 134210, 101475, 3247201, 103910433, 3325133857,
      4364240962, 3325102146, 106403268673, 4294722, 3247202, 103910465, 4195, 134241,
      4295713, 137462817, 4398810145, 137431106, 103910466, 5, 161, 5153]
    (by decide +kernel) i hi


private theorem block1 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (128+i)) w = 128+i :=
  block_witness 128
    [132, 4225, 135201, 4326433, 138445857, 162, 5185, 165921,
      4226, 135233, 4327457, 138478625, 4431316001, 5186, 165953, 5310497,
      135234, 134243, 4295777, 137464865, 4398875681, 165954, 5310529, 169936929,
      163, 5217, 166945, 4227, 135265, 4328481, 138511393, 4432364577,
      5218, 166977, 5343265, 135266, 4328513, 138512417, 4432397345, 141836715041,
      166978, 5343297, 170985505, 4328514, 4295779, 137464929, 4398877729, 140764087329,
      5343298, 170985537, 5471537185, 5219, 167009, 5344289, 135267, 4328545,
      138513441, 4432430113, 141837763617, 167010, 5344321, 164, 5249, 167969,
      4228, 135297, 4329505, 5344322, 171018305, 5250, 168001, 5376033,
      135298, 4329537, 138545185, 171018306, 5472585793, 168002, 167011, 5344353,
      4329538, 4328547, 138513505, 4432432161, 141837829153, 5376066, 5344354, 171019329,
      6, 193, 6177, 197665, 6325281, 202408993, 171019330, 5472618561,
      194, 6209, 198689, 6358049, 203457569, 6510642209, 5472618562, 175123793985,
      6210, 198721, 6359073, 203490337, 138513507, 4432432225, 141837831201, 4538810598433,
      198722, 6359105, 203491361, 195, 6241, 199713, 6390817, 204506145,
      6359106, 203491393, 165, 5281, 168993, 5252, 168065, 5378081]
    (by decide +kernel) i hi


private theorem block2 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (256+i)) w = 256+i :=
  block_witness 256
    [135300, 4329601, 5282, 169025, 5408801, 168066, 5378113, 172099617,
      4329602, 138547265, 169026, 5408833, 173082657, 5378114, 6243, 199777,
      6392865, 204571681, 5408834, 173082689, 5538646049, 5283, 169057, 5409825,
      196, 6273, 200737, 6423585, 205554721, 169058, 5409857, 173115425,
      6274, 200769, 6424609, 205587489, 6578799649, 5409858, 173115457, 5539694625,
      200770, 199779, 6392929, 204573729, 6546359329, 173115458, 5539694657, 177270229025,
      169059, 5409889, 173116449, 6275, 200801, 6425633, 205620257, 6579848225,
      5409890, 173116481, 5284, 169089, 5410849, 168068, 5378177, 172101665,
      4329604, 138547329, 169090, 5410881, 6392931, 5378178, 172101697, 5507254305,
      138547330, 4433514561, 5410882, 5409891, 173116513, 172101698, 200803, 6425697,
      205622305, 6579913761, 173148226, 173116514, 5539728449, 197, 6305, 7,
      225, 7201, 230433, 7373857, 235963425, 6306, 201793, 226,
      7233, 231457, 7406625, 237012001, 7584384033, 201794, 6457409, 7234,
      231489, 7407649, 237044769, 7585432609, 242733843489, 6457410, 206637121, 231490,
      6307, 201825, 227, 7265, 232481, 7439393, 238060577, 5285,
      169121, 5411873, 7266, 232513, 7440417, 5378180, 172101761, 169122]
    (by decide +kernel) i hi


private theorem block3 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (384+i)) w = 384+i :=
  block_witness 384
    [5411905, 173180961, 232514, 7440449, 238094369, 172101762, 5507256385, 5411906,
      173180993, 5541791777, 7440450, 201827, 6458465, 7267, 232545, 7441441,
      238126113, 7620035617, 169123, 5411937, 173181985, 6308, 201857, 228,
      7297, 233505, 7472161, 239109153, 7651492897, 201858, 6459457, 7298,
      233537, 7473185, 239141921, 7652541473, 244881327137, 6459458, 6458467, 233538,
      232547, 7441505, 238128161, 7620101153, 243843236897, 5411939, 173182049, 7473218,
      198, 6337, 7299, 233569, 7474209, 239174689, 7653590049, 169124,
      6338, 202817, 233570, 7474241, 239175713, 172101764, 5507256449, 5411970,
      202818, 6490177, 7474242, 7441507, 238128225, 7620103201, 243843302433, 173183042,
      6490178, 207685697, 239175746, 6339, 202849, 233571, 7474273, 239176737,
      207685698, 6645942337, 6309, 201889, 229, 7329, 234529, 7300,
      233601, 7475233, 201890, 6460481, 7330, 234561, 7505953, 233602,
      7475265, 239208481, 6460482, 206735425, 234562, 7505985, 202851, 6491233,
      7474275, 239176801, 206735426, 6615533633, 7505986, 201891, 6460513, 7331,
      6340, 202881, 233603, 7475297, 169125, 5412001, 173184033, 234594,
      202882, 6492225, 7475298, 239209537, 5412002, 173184065, 5541890081, 7507010]
    (by decide +kernel) i hi


private theorem block4 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (512+i)) w = 512+i :=
  block_witness 512
    [8, 257, 8225, 263201, 8422433, 269517857, 8624571425, 240224322,
      258, 8257, 264225, 202883, 6492257, 7475299, 239209569, 5412003,
      8258, 264257, 201892, 6460545, 7332, 234625, 7508001, 233604,
      264258, 8456257, 6460546, 259, 8289, 265249, 8487969, 7475330,
      8456258, 270600257, 206737474, 8290, 265281, 8488993, 6492259, 207752289,
      270600258, 8659208257, 173184099, 265282, 8489025, 6341, 202913, 230,
      7361, 235553, 7537697, 8489026, 5412004, 202914, 8291, 7362,
      235585, 7538721, 241239073, 271648834, 173184130, 6493250, 265314, 235586,
      260, 8321, 266273, 8520737, 272663585, 207784002, 8490050, 7538754,
      8322, 266305, 7363, 235617, 7539745, 241271841, 271681602, 201893,
      266306, 7333, 234657, 7509025, 234628, 7508097, 240259105, 6460578,
      8521794, 234658, 7509057, 8323, 266337, 8522785, 272729121, 206738498,
      272697410, 7509058, 240289857, 266338, 8522817, 235619, 7539809, 241273889,
      7720764449, 240289858, 6460579, 8522818, 234659, 202916, 6493313, 7364,
      235649, 7540769, 241304609, 272730178, 7509090, 6493314, 266339, 235650,
      7540801, 241305633, 7721780257, 8727365698, 240290882, 261, 8353, 267297]
    (by decide +kernel) i hi


private theorem block5 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (640+i)) w = 640+i :=
  block_witness 640
    [8324, 266369, 8523809, 272761889, 8728380449, 8354, 267329, 8554529,
      6342, 202945, 235651, 7540833, 241306657, 267330, 8554561, 6460580,
      202946, 234660, 7509121, 240291873, 7508100, 8554562, 273745985, 206738562,
      8355, 267361, 8555553, 266371, 8523873, 272763937, 8728445985, 6615633986,
      267362, 8555585, 273778721, 202947, 6494305, 7540835, 241306721, 7721815073,
      8555586, 273778753, 202917, 6493345, 7365, 235681, 231, 7393,
      236577, 7570465, 6493346, 267363, 235682, 7541825, 7394, 236609,
      7571489, 242287649, 207787074, 8555618, 7541826, 8356, 267393, 8556577,
      266372, 8523905, 272764961, 273779778, 241338434, 267394, 8556609, 235683,
      202948, 7395, 236641, 7572513, 6460581, 8556610, 234661, 7509153,
      6494338, 236642, 7572545, 242321441, 206738594, 273811522, 7509154, 240292929,
      262, 9, 289, 9249, 295969, 9471009, 303072289, 9698313249,
      8386, 290, 9281, 296993, 236643, 7572577, 242322465, 206738595,
      268354, 9282, 297025, 9504801, 235684, 7541889, 7396, 236673,
      7573537, 297026, 9504833, 8387, 291, 9313, 298017, 9536545,
      305169441, 9504834, 8357, 267425, 9314, 298049, 9537569, 7572579]
    (by decide +kernel) i hi


private theorem block6 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (768+i)) w = 768+i :=
  block_witness 768
    [8523908, 272765057, 267426, 8557633, 298050, 202949, 6494369, 7366,
      235713, 236675, 7573601, 242355233, 9537602, 6494370, 268387, 9315,
      298081, 9538593, 305234977, 9767519265, 305203266, 267427, 8557665, 298082,
      8388, 292, 9345, 299041, 9569313, 8557666, 273845313, 9538626,
      268418, 9346, 299073, 9570337, 7573603, 242355297, 7755369505, 6493349,
      8589378, 299074, 298083, 7397, 236705, 7574561, 236676, 7573633,
      8557667, 9570370, 9538658, 236706, 9347, 299105, 9571361, 306283553,
      273845346, 306251842, 267428, 8557697, 299106, 9571393, 306284577, 242355299,
      272765060, 8728481921, 8557698, 273846337, 9571394, 9538659, 236707, 235716,
      7542913, 7573635, 242356321, 7509157, 240293025, 305237090, 7574626, 299107,
      9571425, 306285601, 9801139233, 240293026, 7689376833, 8389, 293, 263,
      8417, 9348, 299137, 9572385, 306316321, 268450, 9378, 8418,
      269377, 299138, 9572417, 306317345, 242356323, 8590402, 300098, 269378,
      8620097, 9572418, 9571427, 236708, 7574657, 242389025, 9603138, 8620098,
      268451, 9379, 8419, 269409, 299139, 9572449, 306318369, 267429,
      8557729, 300130, 269410, 8621121, 9572450, 306318401, 9802188833, 8557730]
    (by decide +kernel) i hi


private theorem block7 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (896+i)) w = 896+i :=
  block_witness 896
    [273847361, 9604162, 8621122, 275875905, 235717, 7542945, 7398, 236737,
      7575585, 242418721, 275875906, 8590435, 300131, 269411, 236738, 7575617,
      242419745, 7757431841, 8557731, 273847393, 9604194, 268452, 9380, 8420,
      269441, 299140, 9572481, 306319393, 307334210, 8590466, 300162, 269442,
      8622145, 236739, 7575649, 242420769, 207787173, 274894914, 9605186, 8622146,
      236709, 7574689, 242390049, 7574660, 242389121, 273847395, 307365954, 275908674,
      8390, 294, 9409, 301089, 9634849, 308315169, 9866085409, 8557732,
      268482, 9410, 301121, 9635873, 7575651, 242420833, 7757466657, 273847426,
      8591426, 301122, 9635905, 7574691, 7542948, 241374337, 236740, 7575681,
      242421793, 9635906, 308348993, 268483, 9411, 301153, 9636897, 308380705,
      9868182561, 308348994, 268453, 9381, 8421, 269473, 300164, 269444,
      8622209, 9572484, 8590498, 300194, 269474, 8623169, 9605250, 235718,
      7542977, 7575683, 242421857, 9606210, 8623170, 275941441, 8591459, 301155,
      10, 321, 10273, 328737, 10519585, 8590499, 300195, 269475,
      322, 10305, 329761, 10552353, 8557733, 273847457, 9606242, 8623202,
      10306, 329793, 10553377, 337708065, 273847458, 8763118657, 307399746, 275942466]
    (by decide +kernel) i hi


private theorem block8 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1024+i)) w = 1024+i :=
  block_witness 1024
    [264, 8449, 270369, 323, 10337, 7399, 236769, 7576609,
      8450, 270401, 8652833, 10338, 330817, 236770, 7576641, 242452513,
      270402, 8652865, 8590500, 330818, 269476, 8623233, 9605252, 8622212,
      8652866, 276891713, 274896002, 8451, 270433, 8653857, 10339, 330849,
      236771, 7576673, 242453537, 270434, 8653889, 7574693, 330850, 10587201,
      324, 10369, 331809, 10617889, 339772449, 268485, 9413, 8422,
      295, 9441, 302113, 9667617, 309363745, 8591522, 301218, 269506,
      9442, 302145, 9668641, 7576675, 242453601, 274928706, 9638978, 8624194,
      8452, 270465, 8654881, 10371, 331873, 236772, 7576705, 242454561,
      270466, 301219, 269507, 9443, 302177, 9669665, 309429281, 8590501,
      300197, 269477, 8623265, 302178, 9669697, 309430305, 242453603, 274896034,
      9606306, 8623266, 275944513, 270467, 8654945, 276958241, 331875, 10620001,
      7576707, 242454625, 7758548001, 8654946, 9639011, 325, 10401, 332833,
      10372, 331905, 10620961, 9606307, 8623267, 10402, 332865, 269508,
      9444, 302209, 9670689, 309462049, 275944546, 332866, 10651713, 8624258,
      302210, 9670721, 309463073, 242454627, 7758548065, 8453, 270497, 8655905]
    (by decide +kernel) i hi


private theorem block9 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1152+i)) w = 1152+i :=
  block_witness 1152
    [10403, 332897, 236773, 331907, 10621025, 270498, 8655937, 276989985,
      332898, 9414, 301249, 302211, 9670753, 8655938, 276990017, 274896036,
      10652738, 301250, 9640001, 9670754, 309464129, 276990018, 8863680577, 8796673154,
      270499, 8655969, 276991009, 332899, 10652769, 7576739, 10621027, 339872865,
      8655970, 276991041, 242390181, 10652770, 301251, 10404, 332929, 10653729,
      331908, 10621057, 8591525, 301221, 269509, 9445, 8423, 269537,
      302212, 9670785, 309465121, 9639074, 8624290, 302242, 269538, 8625217,
      9670786, 309465153, 9902884897, 308450370, 275977282, 270500, 8656001, 9640035,
      326, 10433, 333857, 10683425, 341869601, 8656002, 9639075, 8624291,
      10434, 333889, 10684449, 9670787, 309465185, 9606309, 8623269, 275944609,
      333890, 10684481, 341903393, 309465186, 9902885953, 307401890, 275944610, 8830227521,
      8454, 296, 9473, 10435, 333921, 236774, 7576769, 242456609,
      270530, 9474, 10405, 332961, 10654753, 332932, 10653825, 340922401,
      8656962, 303170, 332962, 10654785, 8624292, 302244, 269540, 8625281,
      9670788, 9701442, 10654786, 270531, 9475, 303201, 333923, 10685537,
      7576771, 242456673, 270501, 8656033, 303202, 332963, 10654817, 7576741]
    (by decide +kernel) i hi


private theorem block10 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1280+i)) w = 1280+i :=
  block_witness 1280
    [10436, 333953, 10686497, 341967905, 9702466, 10654818, 301253, 269510,
      9446, 302273, 9672737, 309527585, 310478914, 340954178, 9640098, 303203,
      302274, 9672769, 309528609, 242456675, 7758613601, 8656035, 276993121, 9702498,
      270532, 9476, 303233, 333955, 10686561, 7576772, 242456705, 310479938,
      8657026, 303234, 332964, 302275, 9672801, 10653828, 340922497, 274928805,
      9639077, 9703490, 302245, 269541, 8625313, 9671812, 8625284, 276009089,
      308450466, 310511682, 9671842, 11, 353, 11297, 361505, 11568161,
      370181153, 11845796897, 8656036, 354, 11329, 10437, 333985, 327,
      10465, 334881, 10716193, 11330, 362561, 333986, 10687553, 10466,
      334913, 10717217, 342950945, 362562, 11601985, 10687554, 355, 11361,
      363553, 11633697, 372278305, 11601986, 371263553, 270533, 11362, 8455,
      270561, 303236, 10467, 334945, 236775, 7576801, 363586, 270562,
      8657985, 301254, 334946, 10718273, 7576802, 242457665, 11634754, 8657986,
      277055553, 11363, 363617, 11635745, 372343841, 309497988, 372312130, 277055554,
      8657059, 363618, 270563, 356, 11393, 364577, 11666465, 7576803,
      242457697, 11635778, 8658018, 11394, 364609, 333988, 10687617, 10468]
    (by decide +kernel) i hi


private theorem block11 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1408+i)) w = 1408+i :=
  block_witness 1408
    [334977, 10719265, 343016481, 364610, 363619, 302277, 269542, 9447,
      302305, 9673761, 309560353, 11667522, 11635810, 9672866, 11395, 364641,
      11668513, 373392417, 242457699, 373360706, 372345922, 8657060, 364642, 270564,
      10438, 334017, 334979, 10719329, 7576804, 242457729, 11668546, 8658050,
      334018, 10688577, 302307, 9673825, 309562401, 308450469, 373393474, 9671845,
      10688578, 364643, 11668577, 373394465, 11948622881, 9870415010, 11948591170, 309499042,
      357, 11425, 297, 9505, 304161, 9733153, 311460897, 242457731,
      11426, 365633, 9506, 304193, 10469, 335009, 10720289, 334980,
      365634, 11700289, 304194, 9734209, 335010, 10720321, 8625348, 302308,
      9673857, 309563425, 9734210, 11427, 365665, 9507, 304225, 9735201,
      311526433, 9968845857, 8657061, 365666, 270565, 304226, 9735233, 335011,
      334020, 10688641, 10719363, 11701314, 8658082, 9735234, 9640133, 10720354,
      302278, 9672897, 9673859, 309563489, 277058626, 311527490, 365667, 11701345,
      328, 10497, 335905, 10748961, 343966753, 277025955, 11701346, 8658083,
      10498, 335937, 9508, 304257, 9736225, 311559201, 374443074, 277058658,
      335938, 10750017, 304258, 9736257, 335012, 10720385, 343052321, 10719364]
    (by decide +kernel) i hi


private theorem block12 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1536+i)) w = 1536+i :=
  block_witness 1536
    [8456, 270593, 8658977, 10499, 335969, 269543, 8625377, 9673860,
      270594, 8659009, 277088289, 358, 11457, 366625, 11732001, 375424033,
      8659010, 277088321, 277025956, 11458, 366657, 334021, 10688673, 10470,
      335041, 10721313, 343082017, 366658, 11733057, 10688674, 335971, 335042,
      10721345, 343083041, 309563523, 11733058, 375457857, 342037570, 11459, 366689,
      10500, 336001, 10752033, 344065057, 11010081825, 11429, 365729, 9509,
      9479, 303329, 335043, 10721377, 7576806, 365730, 11703361, 304290,
      303330, 335013, 10720417, 343053345, 10720388, 11703362, 374507585, 9737282,
      270596, 366691, 11734113, 336003, 10752097, 8625380, 276012161, 311593026,
      365731, 11703393, 304291, 11460, 366721, 11735073, 375522337, 242457795,
      11703394, 8658085, 9737314, 366722, 11735105, 10688676, 342037633, 335044,
      10721409, 343085089, 311594050, 11735106, 11734115, 9672901, 10752099, 302310,
      9673921, 309565473, 9906095137, 11703395, 374508641, 10501, 336033, 10753057,
      336004, 10752129, 344068129, 374508642, 277058723, 336034, 10753089, 304292,
      303332, 9706625, 10721411, 343085153, 242457796, 10753090, 344098881, 9737346,
      9706626, 10720420, 9673923, 309565537, 343052420, 270597, 8659105, 277091361]
    (by decide +kernel) i hi


private theorem block13 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1664+i)) w = 1664+i :=
  block_witness 1664
    [336035, 10753121, 8625381, 10752131, 344068193, 8659106, 277091393, 8866924577,
      11461, 366753, 359, 11489, 367649, 11764769, 376472609, 12047123489,
      366754, 11736129, 11490, 367681, 335045, 10721441, 10471, 335073,
      10722337, 343114785, 367682, 11765825, 10721442, 343086145, 335074, 10722369,
      343115809, 10979705889, 11765826, 366755, 11736161, 11491, 367713, 11766817,
      10752132, 344068225, 365733, 11703457, 304293, 367714, 270567, 8658145,
      9706628, 335075, 10722401, 7576807, 9737378, 11766850, 8658146, 277060673,
      9672902, 10722402, 343116865, 242457826, 311596098, 8659108, 11736163, 375557217,
      12, 385, 12321, 394273, 12616737, 11703459, 374510689, 9737379,
      386, 12353, 11492, 367745, 11767841, 376570913, 242457827, 311596130,
      12354, 395329, 367746, 11767873, 10721444, 343086209, 335076, 10722433,
      395330, 9480, 303361, 387, 12385, 396321, 302311, 9673953,
      12650562, 303362, 336037, 12386, 396353, 367747, 11767905, 376572961,
      404817986, 9707586, 10753186, 396354, 12683329, 11767906, 8658148, 335046,
      10721473, 10722435, 343117921, 12683330, 303363, 9707617, 12387, 396385,
      12684321, 9673955, 8659109, 277091489, 9707618, 10753187, 396386, 12684353]
    (by decide +kernel) i hi


private theorem block14 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1792+i)) w = 1792+i :=
  block_witness 1792
    [388, 12417, 397345, 12715041, 406881313, 366757, 11736225, 11493,
      12418, 9511, 304353, 9739297, 311657505, 11736226, 375559233, 367778,
      397378, 304354, 9739329, 335077, 10722465, 343118881, 10722436, 11768898,
      12716098, 303364, 9707649, 12419, 397409, 12717089, 9673956, 309566593,
      11736227, 9707650, 367779, 397410, 304355, 9739361, 311659553, 11703461,
      374510753, 9737381, 11768930, 12717122, 9739362, 311659585, 10722467, 10721476,
      343087233, 311596194, 376605762, 360, 11521, 368673, 397411, 12717153,
      406948897, 309566595, 277091492, 11522, 368705, 389, 12449, 10503,
      12420, 397441, 12718113, 368706, 11798593, 12450, 398401, 336098,
      397442, 304356, 9739393, 11798594, 377555009, 398402, 11523, 368737,
      11799585, 9739394, 311660609, 10722468, 343118977, 12748866, 368738, 270599,
      12451, 398433, 336099, 397443, 12718177, 406981665, 11799618, 8659170,
      398434, 12749889, 11494, 367809, 11769889, 376636449, 377587778, 277093442,
      12749890, 368739, 367810, 11769921, 10721477, 343087265, 335078, 10722497,
      343119905, 11799650, 11769922, 11524, 368769, 11800609, 10722498, 343119937,
      10979837985, 377588802, 376637506, 368770, 11800641, 12452, 398465, 336100]
    (by decide +kernel) i hi


private theorem block15 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (1920+i)) w = 1920+i :=
  block_witness 1920
    [397444, 12718209, 11736229, 11800642, 367781, 398466, 304357, 303335,
      9706721, 10722499, 343119969, 377620546, 11768994, 12750914, 368771, 11800673,
      10722469, 343119009, 10979808289, 343118980, 376607810, 408029250, 11800674, 8659172,
      390, 12481, 399393, 12780577, 408978465, 375559331, 377621570, 11768995,
      12482, 399425, 367812, 11769985, 376639521, 12052464673, 311596197, 376607842,
      399426, 12781633, 11769986, 376639553, 343087268, 10978792577, 10722500, 343120001,
      11525, 368801, 9512, 12483, 399457, 12782625, 9673958, 309566657,
      368802, 11801665, 12453, 398497, 336101, 398468, 12750977, 10755204,
      11801666, 377653313, 398498, 12751937, 10755234, 12750978, 9739428, 9706724,
      310615169, 343120003, 12751938, 368803, 11801697, 304387, 399459, 12782689,
      330, 10561, 337953, 10814497, 8659173, 398499, 12751969, 10755235,
      10562, 337985, 10815521, 346096673, 277093538, 12751970, 408063041, 367813,
      337986, 11495, 367841, 11770913, 376669217, 408063042, 11801699, 11770018,
      10504, 336129, 10756129, 10563, 338017, 335079, 10722529, 343120929,
      336130, 10756161, 304388, 338018, 10816577, 10722530, 343120961, 10979870753,
      10756162, 344197185, 398500, 12752001, 367843, 11770977, 376671265, 344166532]
    (by decide +kernel) i hi


private theorem block16 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2048+i)) w = 2048+i :=
  block_witness 2048
    [270600, 8659201, 12752002, 336131, 10756193, 8658151, 338019, 10816609,
      8659202, 277094465, 408064066, 11526, 361, 11553, 369697, 11830305,
      10564, 338049, 10817569, 368834, 11554, 12485, 399521, 391,
      12513, 400417, 12813345, 11802690, 369730, 399522, 12784705, 12514,
      400449, 367844, 11771009, 376672289, 11831362, 12784706, 368835, 11555,
      369761, 11832353, 378635297, 338051, 10817633, 368805, 11801761, 369762,
      399523, 12784737, 12515, 400481, 12815393, 11801762, 377656385, 398501,
      12752033, 10755237, 400482, 12815425, 11771011, 376672353, 12053515297, 12752034,
      8659204, 11802723, 369763, 11832417, 378637345, 277060836, 10817635, 346164321,
      11801763, 377656417, 11832418, 368836, 11556, 10565, 338081, 10818593,
      338052, 10817665, 12752035, 11802754, 369794, 338082, 10818625, 12516,
      400513, 12816417, 410125345, 377688130, 11833410, 10818626, 367845, 400514,
      304359, 9739489, 311663649, 377656419, 378669122, 336133, 10756257, 369795,
      338083, 10818657, 10722533, 10817667, 346165345, 10756258, 344200257, 11833442,
      12486, 399553, 400515, 12816481, 410127393, 344200258, 11014408257, 12752036,
      399554, 12785729, 12816482, 9739491, 311663713, 8659205, 277094561, 408065154]
    (by decide +kernel) i hi


private theorem block17 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2176+i)) w = 2176+i :=
  block_witness 2176
    [12785730, 409143361, 11833443, 10818659, 346197089, 277094562, 346165347, 11077291105,
      368837, 11557, 11527, 9513, 304417, 338084, 10818689, 346198049,
      11802786, 369826, 368866, 304418, 12517, 13, 417, 13345,
      427041, 13665313, 11803714, 9741378, 400546, 418, 13377, 428065,
      13698081, 438338593, 377718850, 11802787, 369827, 13378, 428097, 13699105,
      10566, 338113, 10819617, 346227745, 11834466, 428098, 13699137, 400547,
      419, 13409, 429089, 13730849, 12752037, 13699138, 438372417, 12817506,
      13410, 429121, 13731873, 439419937, 408065186, 438372418, 377689187, 11834467,
      392, 12545, 401441, 338115, 10819681, 10722534, 343121089, 378702946,
      12546, 401473, 368868, 13411, 429153, 13732897, 439452705, 408065187,
      401474, 12847169, 11803778, 429154, 400548, 420, 13441, 430113,
      13763617, 303368, 9707777, 12547, 401505, 13442, 430145, 13764641,
      440468513, 9707778, 10756261, 401506, 11558, 369857, 429155, 13732961,
      338116, 10819713, 346230817, 12848194, 369858, 399557, 12785825, 12518,
      13443, 430177, 13765665, 440501281, 11835458, 12785826, 401507, 400578,
      430178, 13765697, 440502305, 14096073761, 378734658, 409146434, 12848226, 369859]
    (by decide +kernel) i hi


private theorem block18 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2304+i)) w = 2304+i :=
  block_witness 2304
    [12548, 401537, 12849185, 10819715, 346230881, 11802789, 369829, 368869,
      401538, 304391, 400579, 430179, 13765729, 440503329, 11834530, 11803810,
      12849218, 400549, 421, 13473, 431137, 13444, 430209, 13766689,
      440534049, 12817570, 13474, 362, 11585, 370721, 11863073, 379618337,
      377689251, 11834531, 431170, 11586, 370753, 338117, 10819745, 10567,
      338145, 10820641, 13797442, 370754, 11864129, 13475, 431201, 338146,
      430211, 13766753, 440536097, 11528, 368897, 431202, 11587, 370785,
      367847, 11771105, 376675361, 368898, 11804737, 12549, 401569, 336135,
      401540, 12849281, 338147, 10820705, 10722535, 401570, 12850241, 10756322,
      431203, 13798497, 10820706, 13766755, 440536161, 12850242, 368899, 11804769,
      13798498, 370787, 13476, 431233, 13799457, 430212, 13766785, 8659207,
      401571, 12850273, 431234, 11588, 370817, 11866145, 379716641, 277094626,
      12850274, 369861, 368870, 11559, 369889, 11836449, 378766369, 338148,
      10820737, 11835554, 11803842, 369890, 400581, 422, 13505, 432161,
      13829153, 442532897, 377722946, 368900, 11804801, 13506, 432193, 13830177,
      11771108, 376675457, 12053614625, 11804802, 11835555, 432194, 369891, 11836513]
    (by decide +kernel) i hi


private theorem block19 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2432+i)) w = 2432+i :=
  block_witness 2432
    [338118, 10819777, 10820739, 11834533, 11803813, 13830210, 11836514, 12818595,
      13507, 432225, 13831201, 442598433, 377722018, 442566722, 11804803, 13477,
      431265, 13800481, 431236, 13799553, 441585697, 13766788, 440537217, 431266,
      11589, 393, 12577, 402465, 12878881, 412124193, 378705059, 13800514,
      370850, 12578, 402497, 432227, 338149, 10820769, 346264609, 10820740,
      11867202, 402498, 431267, 13800545, 10820770, 13508, 432257, 13832225,
      368901, 11804833, 304392, 370851, 12579, 402529, 12880929, 9739495,
      11804834, 377754689, 401573, 12850337, 402530, 12880961, 13831267, 10820771,
      10819780, 346232961, 12850338, 411210817, 12880962, 13800547, 441617505, 400582,
      432259, 13832289, 442633249, 11804835, 377754721, 9740547, 11867235, 402531,
      10568, 338177, 10821665, 346293281, 277094629, 12850339, 411210849, 12880994,
      338178, 12580, 402561, 12881953, 412222497, 411210850, 11835557, 11803845,
      369893, 402562, 304423, 9741537, 10820772, 346264705, 378737826, 377723042,
      336136, 10756353, 13509, 432289, 423, 13537, 433185, 13861921,
      10756354, 344203329, 432290, 11590, 13538, 433217, 13862945, 443614241,
      344203330, 378737827, 13833282, 370882, 433218, 13862977, 443615265, 338150]
    (by decide +kernel) i hi


private theorem block20 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2560+i)) w = 2560+i :=
  block_witness 2560
    [10820801, 346265633, 442665026, 11868226, 13862978, 432291, 13833313, 13539,
      433249, 13863969, 443647009, 368902, 11560, 369921, 370883, 433250,
      338180, 10821761, 346296353, 11804866, 369922, 370853, 12581, 12551,
      401633, 402564, 12882049, 412225569, 11837506, 11867298, 402594, 401634,
      12852289, 12882050, 433251, 13864033, 443649057, 379753538, 12883010, 369923,
      11837537, 11868259, 432292, 13833345, 13540, 433281, 13864993, 11837538,
      11867299, 402595, 401635, 370884, 433282, 13865025, 443680801, 12850341,
      411210913, 12883042, 12852322, 369894, 11836609, 13864035, 443649121, 10820804,
      346265729, 412257346, 11837539, 11836610, 12818629, 13510, 432321, 433283,
      13865057, 443681825, 378801250, 11804868, 369924, 432322, 13834305, 13865058,
      10821764, 346296449, 411210915, 377755778, 11837570, 13834306, 402596, 401636,
      12852353, 12882052, 412225665, 378737829, 378802242, 11836581, 12883074, 12852354,
      432323, 13834337, 13865059, 443681889, 14197820449, 10756357, 363, 11617,
      371745, 13541, 433313, 13866017, 433284, 13865089, 11618, 371777,
      370885, 12582, 11591, 370913, 11869217, 379814945, 371778, 11896897,
      11868322, 402626, 370914, 11869249, 10820805, 346265761, 338151, 10820833]
    (by decide +kernel) i hi


private theorem block21 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2688+i)) w = 2688+i :=
  block_witness 2688
    [346266657, 11619, 371809, 11897889, 433315, 432324, 13834369, 13865091,
      11804869, 371810, 368903, 304424, 402627, 370915, 11869281, 11771111,
      376675553, 11897922, 11804898, 402597, 401637, 424, 13569, 434209,
      13894689, 10820835, 346266721, 12883106, 371811, 13570, 434241, 13895713,
      13834371, 442699873, 443682915, 412259394, 11897954, 434242, 11620, 371841,
      394, 12609, 403489, 12911649, 13865092, 13895746, 371842, 11898945,
      12610, 403521, 370916, 11869313, 379818017, 444663874, 11898946, 11897955,
      14, 449, 14369, 459809, 14713889, 470844449, 10820836, 346266753,
      450, 14401, 460833, 12611, 13542, 433345, 13867041, 443745313,
      14402, 460865, 14747681, 403554, 433346, 13867073, 443746337, 376675556,
      460866, 14747713, 471926817, 451, 14433, 13572, 434305, 13897761,
      14747714, 9707784, 310649089, 14434, 461889, 434306, 403555, 433347,
      13867105, 443747361, 344203429, 11621, 371873, 11561, 369953, 11838497,
      12612, 403585, 12914721, 371874, 11899969, 369954, 14435, 461921,
      12583, 402657, 12885025, 11899970, 380799041, 11838530, 461922, 14781505,
      452, 14465, 462881, 14812193, 473990177, 378832962, 371875, 11900001]
    (by decide +kernel) i hi


private theorem block22 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2816+i)) w = 2816+i :=
  block_witness 2816
    [14466, 462913, 14813217, 403587, 433348, 13867137, 11900002, 11804901,
      462914, 461923, 14781537, 402659, 12885089, 412322849, 380800066, 377756834,
      14813250, 14781538, 13573, 14467, 462945, 434308, 13897857, 444731425,
      474024002, 11900003, 434338, 11592, 370945, 432326, 13834433, 13867139,
      443748449, 380800098, 13898818, 370946, 11870273, 12613, 403617, 338183,
      403588, 12914817, 413274145, 11870274, 379848769, 403618, 462947, 14814305,
      402660, 12885121, 412323873, 368904, 11804929, 453, 14497, 463905,
      14468, 462977, 14815265, 11804930, 377757761, 14498, 11622, 371905,
      462978, 433349, 13867169, 13543, 433377, 463938, 371906, 11900993,
      14815298, 402630, 370918, 433378, 13868097, 14846018, 11900994, 380831809,
      14499, 463969, 434340, 462979, 14815329, 13897860, 10820838, 346266817,
      463970, 371907, 11901025, 370948, 11870337, 13834436, 433379, 13868129,
      371877, 11900065, 369957, 369927, 304425, 403620, 12915841, 10821860,
      11900066, 380802113, 11838626, 463971, 14847073, 13574, 425, 13601,
      435233, 13927457, 445678625, 14847074, 11901027, 14500, 13602, 435265,
      462980, 14815361, 474091553, 11900067, 380802145, 464002, 435266, 13928513]
    (by decide +kernel) i hi


private theorem block23 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (2944+i)) w = 2944+i :=
  block_witness 2944
    [12614, 403649, 12916769, 433380, 13868161, 14848066, 13928514, 445712449,
      403650, 13603, 435297, 13929505, 445744161, 475138114, 445712450, 434341,
      454, 14529, 464929, 14877729, 476087329, 444731524, 380802147, 13898914,
      14530, 12584, 402689, 403651, 433350, 13867201, 13868163, 443781217,
      464962, 402690, 403621, 12915873, 435299, 13929569, 445746209, 346299524,
      14878786, 12886082, 12915874, 14531, 464993, 434372, 13604, 435329,
      13930529, 445776929, 14501, 464033, 402691, 464004, 435330, 13930561,
      10570, 338241, 464034, 371909, 11901089, 11623, 371937, 11901985,
      338242, 10823745, 14849090, 11901090, 380834881, 371938, 464995, 14879841,
      402662, 435331, 13930593, 445778977, 14264927265, 464035, 14849121, 12886115,
      14532, 465025, 14880801, 338243, 10823777, 14849122, 11901091, 380834913,
      465026, 402692, 12886145, 10823778, 13867204, 11900069, 380802209, 11838629,
      14880834, 12886146, 12915876, 12885187, 13930595, 445779041, 376675559, 378836130,
      14849123, 475171937, 434373, 13605, 13575, 434401, 435332, 13930625,
      445780001, 380834915, 464036, 395, 12641, 404513, 12944417, 414221345,
      338244, 10823809, 14849154, 12642, 404545, 371940, 11902081, 12615]
    (by decide +kernel) i hi


private theorem block24 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3072+i)) w = 3072+i :=
  block_witness 3072
    [403681, 12917793, 413369377, 404546, 12945473, 11902082, 435363, 403682,
      12917825, 13930627, 445780065, 12945474, 369928, 14533, 12643, 455,
      14561, 465953, 14910497, 10823811, 11837698, 465058, 404578, 14562,
      465985, 14911521, 403683, 433382, 13868225, 14881858, 12946498, 465986,
      14911553, 13931619, 12917858, 13868226, 443783233, 476219458, 414287938, 14911554,
      465059, 404579, 14563, 466017, 434404, 13900929, 13930628, 464037,
      14849185, 12946530, 466018, 12644, 404609, 338245, 10823841, 14849186,
      10823812, 346361985, 371941, 404610, 369959, 11838689, 378838049, 403684,
      12917889, 413372449, 11902114, 12947522, 11838690, 466019, 13606, 435393,
      13932577, 445842465, 14849187, 475173985, 11837700, 465060, 435394, 14564,
      466049, 14913569, 477234209, 346361987, 378806402, 14881922, 13932610, 466050,
      403654, 12916929, 12917891, 13868228, 443783297, 476221506, 445843522, 14913602,
      12916930, 435395, 13932641, 445844513, 14267024417, 475173987, 11624, 371969,
      14534, 465089, 466051, 14913633, 13900932, 444829825, 371970, 11903041,
      12645, 404641, 12585, 402721, 12887073, 10823844, 11903042, 380897345,
      404642, 12948545, 402722, 12887105, 403685, 426, 13633, 436257]
    (by decide +kernel) i hi


private theorem block25 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3200+i)) w = 3200+i :=
  block_witness 3200
    [13960225, 371971, 11903073, 465091, 14882913, 13634, 436289, 13961249,
      446759969, 11903074, 465061, 404643, 14565, 466081, 14914593, 466052,
      338246, 10823873, 14881954, 12948578, 466082, 13576, 434433, 13901857,
      13635, 436321, 433383, 13868257, 14914626, 434434, 13901889, 444860449,
      436322, 13962305, 13868258, 443784257, 477268034, 13901890, 371972, 466083,
      12616, 403713, 12918817, 10823875, 14849189, 475174049, 11903106, 14914658,
      403714, 12918849, 402724, 436323, 13962337, 13868259, 443784289, 11902117,
      456, 14593, 466977, 14943265, 12917924, 13636, 436353, 13963297,
      14594, 467009, 14944289, 403715, 434406, 13607, 435425, 13933601,
      467010, 14944321, 14881956, 12646, 404673, 435426, 13933633, 14913668,
      14944322, 478218305, 476222594, 14595, 467041, 434436, 13901953, 403686,
      436355, 13963361, 13868260, 467042, 14945345, 13901954, 12918883, 12917954,
      435427, 13933665, 445877281, 371973, 11903137, 465093, 404675, 14566,
      466113, 14915617, 477299745, 11903138, 380900417, 404645, 467043, 466114,
      402695, 12886241, 12917955, 13963363, 446827617, 12948642, 14945378, 14915650,
      14596, 467073, 13637, 436385, 13964321, 436356, 13963393, 446828577]
    (by decide +kernel) i hi


private theorem block26 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3328+i)) w = 3328+i :=
  block_witness 3328
    [467074, 14946369, 436386, 11594, 371009, 435428, 13933697, 14881957,
      14946370, 466085, 14914721, 371010, 11872321, 13933698, 445878337, 338247,
      10823905, 14914722, 434437, 467075, 371943, 436387, 13964385, 10823906,
      13963395, 446828641, 13901986, 370952, 11870465, 13964386, 371011, 11872353,
      13933699, 445878369, 444863554, 11870466, 14914723, 403717, 12918945, 466116,
      14915713, 477302817, 10823907, 346365025, 477271138, 12918946, 14946403, 15,
      481, 15393, 492577, 15762465, 504398881, 14597, 467105, 482,
      15425, 493601, 436388, 13964417, 446861345, 467106, 371974, 15426,
      493633, 15796257, 435429, 371012, 11872385, 14947394, 11903170, 493634,
      404677, 12949665, 483, 15457, 494625, 15828001, 506496033, 15796290,
      467107, 14947425, 15458, 494657, 15829025, 13638, 436417, 13965345,
      14947426, 11903171, 494658, 15829057, 506529825, 436418, 13965377, 446892065,
      11903141, 380900513, 15829058, 12949667, 466117, 15459, 14567, 466145,
      14916641, 477332513, 12948645, 14947427, 14915746, 494690, 13608, 484,
      15489, 495649, 15860769, 507544609, 477303874, 467108, 435458, 15490,
      495681, 15861793, 13964420, 446861441, 14299566113, 14947458, 13934658, 495682]
    (by decide +kernel) i hi


private theorem block27 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3456+i)) w = 3456+i :=
  block_witness 3456
    [396, 12673, 405537, 12977185, 415269921, 478318658, 14914725, 15861826,
      12674, 405569, 15491, 495713, 15862817, 507610145, 477271202, 13901989,
      14598, 457, 14625, 468001, 14976033, 436420, 13965441, 446894113,
      467138, 14626, 468033, 12675, 405601, 435430, 13933761, 445880353,
      14948418, 468034, 14977089, 405602, 12979265, 495715, 466148, 14916737,
      477335585, 14977090, 479266881, 467139, 485, 15521, 496673, 15492,
      495745, 15863841, 467109, 14947489, 15522, 496705, 405603, 495746,
      338248, 10823937, 14947490, 11903173, 496706, 371975, 369961, 466118,
      12676, 405633, 12980257, 415368225, 15894594, 11903202, 11838754, 15523,
      427, 13665, 437281, 13992993, 447775777, 14947491, 478319713, 496738,
      13666, 14628, 468097, 14979105, 13639, 436449, 13966369, 15895618,
      437314, 468098, 14979137, 405635, 436450, 13966401, 446924833, 508659778,
      13994050, 14979138, 496739, 13667, 437345, 13995041, 14916740, 10823910,
      346365121, 479332418, 15895650, 437346, 15524, 496769, 15896609, 436451,
      13966433, 13868263, 14947492, 12648, 404737, 12951585, 12980323, 13966434,
      10823940, 346366081, 478319746, 404738, 12951617, 12677, 405665, 403719]
    (by decide +kernel) i hi


private theorem block28 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3584+i)) w = 3584+i :=
  block_witness 3584
    [405636, 12980353, 415371297, 12951618, 414451777, 405666, 12981313, 486,
      15553, 497697, 15926305, 509641761, 11837704, 467141, 14629, 15554,
      497729, 468100, 14979201, 479334433, 436452, 13966465, 468130, 497730,
      405667, 12981345, 12919011, 12980355, 435431, 13933793, 14980162, 15927362,
      12981346, 415403073, 15555, 497761, 15928353, 509707297, 479365186, 509675586,
      14948515, 15525, 496801, 15897633, 496772, 436422, 13965505, 13966467,
      446926945, 496802, 15897665, 404740, 12951681, 13965506, 446896193, 13933795,
      445881441, 15897666, 11903205, 12951682, 14915781, 497763, 466150, 14916801,
      12980356, 415371393, 380902562, 414453826, 496803, 13669, 437409, 15556,
      497793, 15929377, 509740065, 16311682081, 15897698, 437410, 11626, 372033,
      11905057, 436453, 13966497, 446927905, 13966468, 13997122, 372034, 11905089,
      12678, 405697, 371015, 11872481, 13933796, 445881473, 11905090, 15897699,
      405698, 12982337, 497795, 15929441, 509742113, 16311747617, 371976, 11903233,
      467142, 14630, 468161, 14981153, 13966499, 13965508, 11903234, 380903489,
      404741, 468162, 402728, 405699, 12982369, 11872483, 379919457, 445881475,
      12951714, 14981186, 405669, 12981409, 12919013, 13640, 436481, 13967393]
    (by decide +kernel) i hi


private theorem block29 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3712+i)) w = 3712+i :=
  block_witness 3712
    [446956577, 11903235, 12981410, 14948547, 15557, 497825, 487, 15585,
      498721, 15959073, 14948517, 468133, 497826, 15930433, 15586, 498753,
      12618, 403777, 12920865, 14980258, 15930434, 434440, 498754, 15960129,
      403778, 12920897, 11872484, 379919489, 509773890, 13902082, 15960130, 497827,
      458, 14657, 469025, 15008801, 480281633, 444866626, 496805, 15897761,
      14658, 469057, 15009825, 403779, 436454, 13966529, 15897762, 508728385,
      469058, 15009857, 12887300, 12920930, 13966530, 446928961, 508728386, 380902565,
      14600, 467201, 14950433, 14659, 469089, 436484, 13967489, 446959649,
      467202, 14950465, 437413, 469090, 497828, 435463, 15588, 498817,
      15962145, 510788641, 13997218, 372037, 12649, 404769, 498818, 15962177,
      403780, 12920961, 413470753, 467203, 404770, 405701, 469091, 12679,
      405729, 12983329, 415466529, 14950498, 12952642, 12982434, 15010914, 15558,
      14660, 469121, 15011873, 11903237, 380903585, 14948549, 468165, 497858,
      14631, 468193, 14982177, 12920963, 13966532, 12951717, 14981282, 15931458,
      468194, 14982209, 405731, 12983393, 13933798, 445881537, 479401026, 12981413,
      467204, 14950529, 497859, 469123, 15011937, 13967492, 446959745, 415405218]
    (by decide +kernel) i hi


private theorem block30 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3840+i)) w = 3840+i :=
  block_witness 3840
    [14950530, 497829, 15930529, 15589, 498849, 15963169, 498820, 15962241,
      14980261, 15930530, 509776961, 498850, 404772, 403781, 12920993, 10823943,
      12920964, 413470849, 13902085, 15963202, 12952706, 12920994, 15011939, 405732,
      12983425, 415469601, 444866722, 11870472, 15930531, 14661, 469153, 13671,
      437473, 13999137, 447972385, 15897765, 508728481, 469154, 372038, 437474,
      468196, 14982273, 479432737, 436455, 13966561, 15012930, 11905218, 488,
      15617, 499745, 15991841, 13966562, 446929985, 467205, 14950561, 15618,
      499777, 15992865, 437475, 13999201, 447974433, 14950562, 11903238, 499778,
      15992897, 468166, 14981313, 498852, 15963265, 510824481, 13966563, 15992898,
      11905189, 404773, 15619, 499809, 15993889, 12920996, 413471873, 511772738,
      14950563, 12952738, 499810, 15993921, 405733, 428, 13697, 438305,
      14025761, 448824353, 15993922, 511805505, 497861, 13698, 15590, 498881,
      15964193, 510854177, 511805506, 14981285, 15931554, 438338, 498882, 15964225,
      403782, 12921025, 413472801, 13966564, 446930049, 14026818, 435464, 15620,
      13699, 438369, 14027809, 13933799, 445881569, 14950564, 13934850, 499842,
      14662, 469185, 15013921, 480445473, 15374255137, 478418050, 15930533, 15994946]
    (by decide +kernel) i hi


private theorem block31 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (3968+i)) w = 3968+i :=
  block_witness 3968
    [12680, 405761, 12984353, 12921027, 13966534, 446929089, 509777058, 511838274,
      405762, 12984385, 499843, 438371, 14027873, 448891937, 445881571, 444866725,
      467206, 14632, 468225, 469187, 15013985, 13700, 438401, 14028833,
      14950594, 11627, 372065, 405763, 437477, 438402, 498884, 15964289,
      338250, 372066, 11906113, 12984418, 404774, 372039, 11905249, 380967969,
      10824002, 11906114, 380995649, 14950595, 15621, 499873, 15995937, 499844,
      438403, 14028897, 14950565, 478418081, 499874, 15995969, 12984419, 497862,
      469188, 15014017, 480448545, 10824003, 15995970, 11903239, 14981317, 15931586,
      405764, 12984449, 415502369, 346368098, 511871042, 380903650, 12952741, 499875,
      13672, 437505, 14000161, 14028899, 448924769, 478418083, 414487714, 15996002,
      437506, 468228, 13701, 438433, 436487, 438404, 14028929, 448925729,
      14000194, 372068, 438434, 12650, 404801, 15591, 498913, 15965217,
      10824004, 11906178, 14029890, 404802, 12953665, 498914, 15965249, 403783,
      12921057, 413473825, 448956482, 459, 14689, 470049, 15041569, 12921058,
      14028931, 448925793, 478418084, 14690, 470081, 469189, 404803, 14663,
      469217, 15014945, 480478241, 470082, 15042625, 405765, 12984481, 469218]
    (by decide +kernel) i hi


private theorem block32 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4096+i)) w = 4096+i :=
  block_witness 4096
    [16, 513, 16417, 525345, 16811041, 12984482, 14691, 15622,
      514, 16449, 526369, 16843809, 539001889, 14950597, 470114, 499906,
      16450, 526401, 469219, 15015009, 13967588, 14028932, 372069, 11906209,
      526402, 16844865, 15015010, 515, 16481, 527393, 16876577, 540050465,
      16844866, 470115, 499907, 16482, 527425, 16877601, 540083233, 12921060,
      413473921, 499877, 15996065, 14692, 470145, 13702, 438465, 14030881,
      448988193, 15996066, 511874113, 470146, 15044673, 438466, 16483, 527457,
      16878625, 540116001, 380903653, 15044674, 15043683, 14030914, 527458, 468199,
      516, 16513, 528417, 16909345, 15996067, 437509, 470147, 499908,
      16514, 528449, 16910369, 541131809, 511874146, 14000290, 372040, 438437,
      528450, 527459, 16878689, 540118049, 446962820, 448009282, 11905282, 14029986,
      404805, 12681, 405793, 16515, 528481, 16911393, 541164577, 448959554,
      12953762, 405794, 12985409, 528482, 16911425, 13642, 436545, 13969441,
      14693, 470177, 14633, 468257, 14984225, 436546, 13969473, 447023137,
      470178, 372070, 468258, 14984257, 405795, 12985441, 528483, 16911457,
      15045698, 11906242, 14984258, 479496257, 12985442, 517, 16545, 529441]
    (by decide +kernel) i hi


private theorem block33 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4224+i)) w = 4224+i :=
  block_witness 4224
    [16516, 528513, 16912417, 470179, 499909, 16546, 15623, 499937,
      528514, 16912449, 541198369, 15045730, 15997090, 529474, 499938, 15998017,
      403784, 12921089, 413474849, 11906213, 380998817, 16943170, 15998018, 11838761,
      16547, 529505, 16944161, 528515, 16912481, 541199393, 15045731, 15997091,
      14664, 13673, 437537, 14001185, 448037921, 436548, 13969537, 447025185,
      469250, 437538, 468260, 14984321, 13703, 438497, 14031905, 449020961,
      15016002, 14001218, 14984322, 529507, 438498, 498918, 15965377, 510892065,
      467208, 14950657, 478421025, 469251, 437539, 16548, 529537, 16945185,
      528516, 16912513, 14000293, 14694, 470209, 529538, 499940, 438499,
      14031969, 449023009, 448009378, 470210, 404776, 12952833, 15998082, 469222,
      15015105, 480483361, 15375467553, 15046722, 12952834, 12953765, 405797, 405767,
      518, 16577, 530465, 16974881, 543196193, 414520482, 470211, 499910,
      16578, 530497, 436549, 13969569, 447026209, 470181, 15045793, 468261,
      530498, 16975937, 13969570, 371018, 438500, 14032001, 11906245, 14984354,
      372071, 11906273, 12984547, 16579, 530529, 16976929, 543261729, 10824007,
      11906274, 15046755, 16549, 529569, 16946209, 529540, 16945281, 542248993]
    (by decide +kernel) i hi


private theorem block34 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4352+i)) w = 4352+i :=
  block_witness 4352
    [15045795, 15997093, 529570, 470212, 15046785, 438470, 14031041, 14032003,
      449024097, 511906978, 16946242, 15046786, 12952836, 14031042, 530531, 16976993,
      543263777, 17384440865, 542279746, 481497154, 414490754, 529571, 16946273, 490,
      15681, 501793, 16057377, 513836065, 511906979, 469253, 437541, 15682,
      501825, 16058401, 13969572, 447026305, 14304841761, 15016098, 12651, 404833,
      12954657, 438501, 429, 13729, 439329, 14058529, 404834, 15624,
      499969, 405798, 13730, 439361, 498919, 15965409, 12954690, 499970,
      15999041, 12985538, 439362, 14059585, 15965410, 436550, 13969601, 15999042,
      470213, 404835, 14695, 470241, 15047713, 13731, 439393, 14060577,
      15046818, 12954722, 470242, 15047745, 12985539, 439394, 469223, 15015137,
      480484385, 414551106, 15047746, 12985509, 12984549, 16581, 530593, 519,
      16609, 531489, 17007649, 15046819, 12954723, 530594, 499942, 16610,
      531521, 17008673, 15045797, 481465505, 14984357, 16979010, 404836, 531522,
      12682, 405825, 13732, 439425, 14061601, 11906277, 12954754, 499972,
      405826, 12986433, 16611, 531553, 17009697, 544310305, 414552130, 529573,
      460, 14721, 471073, 15074337, 482378785, 13969604, 447027329, 16946338]
    (by decide +kernel) i hi


private theorem block35 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4480+i)) w = 4480+i :=
  block_witness 4480
    [14722, 471105, 470244, 405827, 438502, 439427, 14061665, 449973281,
      471106, 15075393, 15047810, 12986466, 14032066, 531555, 17009761, 544312353,
      15075394, 468232, 14983425, 14723, 15685, 501921, 16061473, 16612,
      531585, 372072, 11906305, 471138, 501922, 16061505, 12986467, 531586,
      17010753, 11906306, 381001793, 404837, 12954785, 404777, 12952865, 13733,
      439457, 14062625, 439428, 14061697, 499973, 15999137, 471139, 439458,
      16582, 530625, 531587, 17010785, 15999138, 511972417, 15076450, 14062658,
      14724, 471169, 15077409, 482477089, 436551, 13969633, 12954787, 470245,
      471170, 468263, 439459, 14062689, 13969634, 14061699, 449974369, 15047842,
      437512, 14000385, 14062690, 530627, 16980065, 17010787, 544345185, 481530946,
      14000386, 14983428, 530597, 471171, 16613, 531617, 17011745, 531588,
      17010817, 11906308, 16979106, 404808, 531618, 499943, 15998177, 17010818,
      544346177, 381001858, 543331394, 12953858, 17011778, 405829, 12986529, 439460,
      14062721, 450007073, 14061700, 14696, 470273, 15048737, 15077475, 15686,
      501953, 16062497, 17010819, 470274, 15048769, 14725, 471201, 501954,
      471172, 15077505, 482480161, 15048770, 13969636, 471202, 404838, 12954817]
    (by decide +kernel) i hi


private theorem block36 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4608+i)) w = 4608+i :=
  block_witness 4608
    [520, 16641, 13734, 439489, 14063649, 15078466, 470275, 499974,
      16642, 532545, 439490, 14063681, 15965414, 510893249, 15048802, 15999170,
      532546, 501925, 16061601, 15077507, 531620, 17011841, 11906309, 17010820,
      17041474, 16061602, 470246, 16643, 532577, 439491, 14063713, 450038817,
      12954789, 15048803, 15047874, 532578, 439461, 14062753, 15015142, 14062724,
      450007169, 15999141, 511972513, 470276, 15048833, 530629, 13705, 16614,
      531649, 17012769, 544408609, 15048834, 481562689, 471204, 438562, 531650,
      17012801, 13969637, 447028385, 481562690, 15047845, 15078530, 14033986, 17012802,
      16644, 532609, 439492, 14063745, 450039841, 14000389, 15048835, 15999172,
      532610, 438563, 531651, 17012833, 544410657, 448012450, 11905288, 16979109,
      14726, 471233, 15079457, 482542625, 17011844, 544379009, 380969218, 543331490,
      471234, 405800, 12985601, 532611, 17043553, 14063747, 450039905, 14401276961,
      15079490, 12985602, 491, 15713, 502817, 436552, 13969665, 447029281,
      470277, 15048865, 15714, 502849, 501957, 16062625, 15687, 501985,
      16063521, 11906310, 502850, 16091201, 16062626, 15078532, 501986, 16063553,
      403786, 12921153, 16091202, 12954821, 414554273, 15715, 502881, 439493]
    (by decide +kernel) i hi


private theorem block37 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4736+i)) w = 4736+i :=
  block_witness 4736
    [532612, 13735, 439521, 14064673, 15999173, 502882, 499975, 15999201,
      14666, 469313, 15018017, 15965415, 510893281, 16092226, 15999202, 511974465,
      469314, 15018049, 480577569, 12921155, 13969638, 447028417, 511974466, 15047877,
      502883, 470247, 15047905, 17043587, 439523, 14064737, 450071585, 481532066,
      469256, 437544, 15716, 502913, 16093217, 13969668, 447029377, 14304940065,
      15016194, 14001410, 502914, 438565, 531653, 17012897, 16615, 531681,
      17013793, 544441377, 16093250, 12683, 405857, 12987425, 531682, 17013825,
      12921156, 413476993, 514984002, 405858, 12987457, 502915, 16093281, 405831,
      12986593, 439524, 14064769, 470278, 14697, 470305, 15049761, 501958,
      469316, 531683, 17013857, 15048898, 470306, 471237, 405859, 14727,
      471265, 15080481, 482575393, 481564738, 15049794, 15079586, 12987490, 471266,
      16646, 521, 16673, 533537, 17073185, 546341921, 15048899, 15717,
      502945, 16674, 533569, 17074209, 17013859, 15048869, 481563809, 502946,
      16094273, 533570, 471267, 501989, 16063649, 514036769, 531684, 17013889,
      11906311, 17074242, 15080546, 532675, 16675, 533601, 17075233, 546407457,
      381001954, 546375746, 502947, 13675, 437601, 14003233, 439525, 14064801]
    (by decide +kernel) i hi


private theorem block38 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4864+i)) w = 4864+i :=
  block_witness 4864
    [450073633, 14064772, 16094306, 437602, 470308, 469317, 438566, 531654,
      17012929, 17013891, 544444513, 14003266, 15049858, 15018146, 14034114, 533603,
      17075297, 546409505, 17485104161, 13969639, 447028449, 16094307, 437603, 15688,
      502017, 16676, 533633, 17076257, 546440225, 15016197, 14003298, 502018,
      16064577, 533634, 17076289, 546441249, 544444515, 480518306, 404840, 12954881,
      471238, 15079617, 13736, 439553, 14065697, 450102305, 12954882, 499976,
      405861, 17, 545, 17441, 558113, 17859617, 571507745, 15999234,
      12987554, 546, 17473, 559137, 17892385, 13706, 438593, 14034977,
      15048901, 17474, 559169, 468265, 14984481, 438594, 501990, 16063681,
      514037793, 559170, 17893441, 14984482, 547, 461, 14753, 472097,
      15107105, 17893442, 572590145, 479503426, 17506, 14754, 16677, 16647,
      532705, 533636, 17076353, 546443297, 560194, 472130, 533666, 532706,
      469318, 15018177, 480581665, 510893286, 17926210, 15108162, 17077314, 17507,
      14755, 472161, 439556, 14065793, 450105377, 483461186, 546474050, 560226,
      472162, 548, 17537, 561185, 17957921, 574653473, 18388911137, 17927234,
      14728, 17538, 561217, 17958945, 574686241, 438596, 14035073, 449122337]
    (by decide +kernel) i hi


private theorem block39 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (4992+i)) w = 4992+i :=
  block_witness 4992
    [471298, 561218, 560227, 472163, 15109217, 438567, 531686, 17013953,
      15081538, 17958978, 17927266, 405862, 17539, 14756, 472193, 15110177,
      483525665, 14983432, 479469825, 471299, 561250, 472194, 533668, 532708,
      17046657, 17076356, 546443393, 15081570, 470310, 15049921, 17077378, 17046658,
      14034147, 17013955, 544446561, 12954885, 15049922, 15079621, 12987587, 561251,
      472195, 15110241, 14065796, 450105473, 15999237, 12987557, 549, 17569,
      562209, 17540, 561281, 17960993, 574751777, 415601826, 17570, 562241,
      471300, 15719, 503009, 16096289, 13969671, 14035076, 562242, 17991745,
      15081602, 503010, 16096321, 404810, 12953921, 501991, 16063713, 514038817,
      14000392, 17571, 14757, 472225, 561283, 472196, 15110273, 12921159,
      413477089, 562274, 472226, 14698, 470337, 15050785, 17077380, 17046660,
      439527, 14064865, 15111234, 470338, 15050817, 15018181, 12953923, 469319,
      15018209, 480582689, 483559490, 15050818, 562275, 472227, 15111265, 15018210,
      522, 16705, 534561, 470280, 15048961, 15111266, 17572, 492,
      15745, 503841, 16122913, 15048962, 481566785, 471301, 562306, 15746,
      503873, 503012, 16096385, 515084321, 447029476, 15081634, 17993794, 503874]
    (by decide +kernel) i hi


private theorem block40 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5120+i)) w = 5120+i :=
  block_witness 5120
    [16648, 532737, 439558, 16707, 534625, 531687, 17013985, 16123970,
      532738, 550, 17601, 563233, 18023457, 17013986, 544447553, 515967042,
      17047618, 17602, 563265, 470340, 15050881, 438598, 14035137, 449124385,
      14064868, 563266, 18024513, 532739, 17047649, 14035138, 534627, 17108065,
      17013987, 18024514, 576784449, 17047650, 17603, 14758, 472257, 15112225,
      16708, 534657, 17109025, 17573, 562337, 472258, 562308, 15748,
      16679, 533729, 17079329, 562338, 17994817, 15112258, 503013, 503938,
      533730, 17079361, 546539553, 17994818, 575834177, 483592258, 16096418, 563299,
      12684, 405889, 12988449, 534659, 17109089, 17013988, 562339, 472229,
      405890, 17604, 563329, 533731, 17079393, 436554, 13969729, 15111330,
      470341, 14729, 471329, 15082529, 482640929, 13969730, 447031361, 483562562,
      15050914, 471330, 15082561, 405891, 12988513, 14034150, 17109091, 547490913,
      481629250, 15082562, 15720, 503041, 563331, 16709, 534689, 17110049,
      534660, 17109121, 503042, 562340, 15749, 503969, 502023, 503940,
      533732, 17079425, 16097346, 17994882, 503970, 16127041, 16064738, 16126082,
      17079426, 546541633, 515115074, 575836226, 16127042, 503043, 16097377, 18026595]
    (by decide +kernel) i hi


private theorem block41 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5248+i)) w = 5248+i :=
  block_witness 5248
    [534691, 439559, 14065889, 17109123, 547491937, 16097378, 17605, 563361,
      551, 17633, 564257, 18056225, 577799201, 13969732, 563362, 18027585,
      17634, 564289, 18057249, 577831969, 438599, 14035169, 18027586, 576882753,
      564290, 18057281, 14984487, 17110115, 14035170, 16063718, 514038977, 16449247265,
      18057282, 563363, 503044, 17635, 14759, 472289, 15113249, 483623969,
      562341, 17994913, 16097410, 564322, 472290, 533733, 532711, 17046753,
      17994914, 575837249, 515117122, 405864, 12987649, 17079458, 17046754, 15018214,
      480582849, 15378651169, 16483747906, 12987650, 18027619, 405893, 564323, 472291,
      16710, 534721, 17111073, 17994915, 470312, 15049985, 563364, 15750,
      17636, 564353, 18059297, 577897505, 372075, 11906401, 471333, 504002,
      564354, 18059329, 577898529, 11872586, 11906402, 381004865, 15082658, 16128066,
      532742, 16680, 533761, 534723, 17111137, 17013990, 544447681, 503045,
      16097441, 17606, 563393, 564355, 472292, 15113345, 483627041, 16097442,
      17994916, 563394, 18028609, 18059362, 15113346, 17079460, 17046756, 545496193,
      575837314, 18028610, 576915521, 17047747, 533763, 17080417, 17111139, 547556449,
      544447683, 576915522, 16097443, 437608, 563395, 472262, 15112385, 15690]
    (by decide +kernel) i hi


private theorem block42 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5376+i)) w = 5376+i :=
  block_witness 5376
    [502081, 16066593, 514130977, 563365, 18027681, 17637, 564385, 502082,
      564356, 18059393, 577900577, 18027682, 11906404, 564386, 404842, 12954945,
      503015, 16096481, 13738, 439617, 14067745, 18060354, 12954946, 502024,
      405894, 533764, 439618, 14067777, 16063719, 514039009, 14699, 470369,
      564387, 563396, 18028673, 18059395, 15113348, 17994917, 470370, 15051841,
      18060386, 471334, 470343, 15050977, 481631265, 439619, 14067809, 14064871,
      12987653, 552, 17665, 523, 16737, 535585, 17138721, 548439073,
      415604898, 17666, 565313, 16738, 535617, 534725, 17111201, 16711,
      534753, 565314, 18090049, 535618, 504005, 564388, 15751, 504033,
      16129057, 18090050, 578881601, 17139778, 17667, 14760, 16739, 535649,
      405834, 12986689, 439620, 14067841, 565346, 472322, 535650, 532743,
      17047777, 17080452, 534755, 17112161, 18091074, 15114306, 470372, 15051905,
      17638, 564417, 18061345, 577963041, 578914370, 483657794, 15051906, 565347,
      564418, 535651, 17140833, 12986691, 14035174, 14067843, 450170977, 18091106,
      462, 14785, 473121, 16740, 535681, 17141793, 548537377, 578915394,
      14786, 473153, 15140897, 535682, 502085, 16066721, 514135073, 534756]
    (by decide +kernel) i hi


private theorem block43 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5504+i)) w = 5504+i :=
  block_witness 5504
    [473154, 15140929, 564389, 18060449, 16066722, 18060420, 504036, 533735,
      17079521, 546544673, 18060450, 14787, 473185, 472324, 535683, 439621,
      14067873, 450171937, 14067844, 473186, 15141953, 15114370, 17141858, 405895,
      534726, 17111233, 17112195, 470373, 15051937, 470313, 15050017, 504006,
      564420, 18061441, 17079523, 15051938, 11906406, 15050018, 473187, 15141985,
      471335, 15082721, 14067875, 450172001, 381004994, 481600578, 17669, 565409,
      14788, 473217, 16681, 533793, 17081377, 546604065, 565410, 18093121,
      473218, 563398, 533794, 17081409, 534757, 17112225, 18093122, 17112196,
      15142978, 18028738, 17081410, 504037, 493, 15777, 504865, 16155681,
      516981793, 565411, 472325, 473219, 15778, 504897, 16156705, 14067876,
      450172033, 18093154, 15114402, 470344, 504898, 16156737, 517015585, 502086,
      16066753, 514136097, 483660866, 15051010, 16156738, 564421, 18061473, 15779,
      504929, 16157729, 517047329, 481632322, 18093155, 18061474, 15143011, 504930,
      16712, 534785, 439622, 14067905, 450172961, 14789, 473249, 15752,
      504065, 16130081, 533796, 17081473, 546607137, 473250, 470374, 504066,
      16130113, 18028740, 504931, 472295, 15113441, 15144002, 15051970, 16130114]
    (by decide +kernel) i hi


private theorem block44 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5632+i)) w = 5632+i :=
  block_witness 5632
    [532744, 17047809, 16157794, 534787, 15780, 504961, 16158753, 517080097,
      473251, 17670, 553, 17697, 566305, 18121761, 579896353, 450172036,
      15144034, 565442, 17698, 566337, 18122785, 13708, 438657, 534758,
      17112257, 18094146, 566338, 18122817, 16128197, 438658, 504038, 504963,
      16158817, 517082145, 18122818, 15144035, 565443, 17699, 14761, 472353,
      534788, 17113217, 14067908, 565413, 18093217, 566370, 472354, 504068,
      438659, 14037089, 17112259, 18093218, 578982977, 18123842, 15115330, 16130178,
      564422, 18061505, 16158819, 15113444, 483630209, 579962946, 483690562, 18094179,
      566371, 15781, 504993, 16159777, 504964, 16158849, 18093219, 15114405,
      14790, 473281, 17700, 566401, 18124833, 13969736, 447031553, 483660962,
      473282, 471336, 566402, 18124865, 16066757, 438660, 502087, 16066785,
      15145026, 404843, 12954977, 18123875, 504995, 13739, 439649, 14068769,
      12921162, 12954978, 503048, 473283, 15145057, 439650, 472356, 15115393,
      17113220, 439623, 473253, 15144097, 504069, 16130209, 15115394, 16130180,
      469322, 15018305, 15144098, 15051973, 16130210, 470375, 15052001, 16159843,
      439651, 14068833, 450202657, 481663138, 516166722, 15052002, 15145059, 484641889]
    (by decide +kernel) i hi


private theorem block45 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5760+i)) w = 5760+i :=
  block_witness 5760
    [14068834, 504996, 16159873, 517115937, 14067939, 15144099, 565445, 17701,
      17671, 565473, 16743, 535777, 17144865, 548635681, 18094242, 566434,
      565474, 18095169, 535778, 17144897, 17112261, 14037124, 534759, 17112289,
      18095170, 12954980, 17144898, 405866, 15782, 505025, 16160801, 517145633,
      579045442, 18094243, 566435, 565475, 505026, 535779, 17144929, 12986695,
      18093221, 14067940, 18125922, 14731, 471393, 15084577, 17047783, 16066758,
      15018308, 17112291, 547593313, 471394, 15084609, 15052004, 12987715, 505027,
      16160865, 517147681, 16548725793, 15084610, 482707521, 18125923, 504997, 16159905,
      524, 16769, 536609, 17171489, 15049992, 473285, 471395, 14791,
      18, 577, 18465, 590881, 18908193, 15145122, 15084642, 473314,
      578, 18497, 591905, 18940961, 606110753, 484643906, 17112292, 15146050,
      18498, 591937, 439653, 16771, 536673, 17173537, 17079527, 16097541,
      591938, 565446, 17702, 579, 18529, 592929, 18973729, 15144101,
      18942018, 18094274, 566466, 18530, 592961, 438662, 14037185, 17112262,
      547592385, 579016770, 18126914, 592962, 18974785, 14037186, 536675, 17173601,
      549555233, 546544867, 580061250, 18974786, 18094275, 566467, 18531, 592993]
    (by decide +kernel) i hi


private theorem block46 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (5888+i)) w = 5888+i :=
  block_witness 5888
    [16772, 536705, 17174561, 18094245, 566437, 565477, 592994, 473316,
      580, 18561, 593953, 19006497, 18125986, 18095266, 18975810, 15146114,
      18562, 593985, 439624, 14067969, 450175009, 579048514, 607225922, 16064776,
      593986, 554, 17729, 15783, 505057, 16161825, 470376, 15052033,
      473286, 17730, 567361, 18563, 594017, 438602, 14035265, 449128481,
      471397, 567362, 471337, 594018, 19008577, 14035266, 16066790, 514137281,
      15084706, 17672, 565505, 16744, 17731, 14762, 472385, 15116321,
      483722273, 565506, 18096193, 535810, 567394, 16773, 536737, 534791,
      536708, 17174657, 15145125, 17145922, 473317, 581, 18593, 594977,
      18564, 594049, 19009569, 608306209, 565507, 18594, 595009, 567395,
      594050, 19009601, 14067972, 450175105, 18096226, 595010, 19040321, 18156642,
      536739, 17732, 567425, 505060, 16161921, 19040322, 15052036, 566469,
      18595, 17703, 566497, 594051, 19009633, 14035268, 449128577, 18127010,
      595042, 566498, 18127937, 19009634, 438663, 14037217, 17112294, 547593409,
      14792, 473345, 15147041, 535812, 567427, 472388, 15116417, 483725345,
      473346, 15147073, 18127011, 595043, 566499, 536740, 17175681, 17113316]
    (by decide +kernel) i hi


private theorem block47 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6016+i)) w = 6016+i :=
  block_witness 6016
    [15147074, 18125989, 18095269, 471398, 15084737, 18596, 595073, 19042337,
      594052, 19009665, 608309281, 473347, 15147105, 595074, 19042369, 18157667,
      19009666, 608309313, 450175108, 15147106, 484707393, 15723, 17733, 567457,
      16774, 536769, 17176609, 16161924, 517181569, 503138, 567458, 473318,
      582, 18625, 596001, 19072033, 610305057, 16100418, 18158658, 15146178,
      18626, 596033, 19073057, 12953930, 14037220, 16066791, 565509, 18096289,
      596034, 567459, 472389, 536771, 439655, 14068961, 18096290, 579081281,
      19073090, 18158690, 536741, 18627, 596065, 19074081, 610370593, 547626116,
      14067943, 15146149, 18597, 595105, 15784, 505089, 16162849, 15018311,
      19009668, 18096291, 595106, 19043393, 505090, 16162881, 17176675, 14068963,
      16714, 534849, 17115169, 15051016, 16162882, 503140, 596067, 15754,
      504129, 16132129, 516228129, 481632514, 18127013, 595107, 566501, 504130,
      18628, 596097, 19075105, 610403361, 580064418, 19043426, 405867, 494,
      15809, 505889, 13740, 439681, 14069793, 473349, 15147169, 15810,
      505921, 17734, 567489, 505062, 16161985, 15147170, 15052038, 505922,
      16189505, 567490, 18159681, 596099, 19075169, 14035270, 449128641, 16189506]
    (by decide +kernel) i hi


private theorem block48 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6144+i)) w = 6144+i :=
  block_witness 6144
    [15084741, 18159682, 15811, 505953, 505092, 439683, 14069857, 450235425,
      15147171, 565510, 17704, 566529, 16745, 535841, 17146913, 548701217,
      534852, 17115265, 566530, 567461, 535842, 536773, 17176737, 16775,
      536801, 17177633, 18128962, 18158754, 17146946, 18629, 596129, 583,
      18657, 597025, 19104801, 611353633, 18096323, 596130, 472360, 18658,
      597057, 19105825, 439684, 14069889, 450236449, 19076162, 437611, 597058,
      19105857, 567492, 536803, 17177697, 549686305, 13969738, 14003554, 19105858,
      14732, 471425, 18659, 597089, 19106849, 611419169, 448113730, 595109,
      471426, 505093, 597090, 19106881, 16162948, 14069891, 450236513, 19043490,
      473350, 14793, 473377, 15148065, 535844, 534853, 17115297, 547689505,
      15147202, 473378, 15148097, 471427, 504133, 597091, 19106913, 536804,
      17177729, 15148098, 19043491, 15085666, 16132258, 596132, 19076225, 18660,
      597121, 19107873, 16097544, 15147203, 555, 17761, 568353, 597122,
      19107905, 14067975, 14069892, 450236545, 17762, 568385, 567493, 18159777,
      17735, 567521, 505063, 16162017, 568386, 18188353, 18159778, 15146182,
      18630, 596161, 597123, 19107937, 18188354, 582027329, 581112898, 17763]
    (by decide +kernel) i hi


private theorem block49 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6272+i)) w = 6272+i :=
  block_witness 6272
    [14763, 472417, 15117345, 483755041, 582027330, 450236547, 18096325, 568418,
      472418, 473380, 535815, 567523, 472391, 15116513, 483728417, 18189378,
      15117378, 15148162, 17146082, 596163, 536805, 525, 16801, 537633,
      17204257, 550536225, 568419, 472419, 18661, 16802, 537665, 597124,
      19107969, 611455009, 18189410, 15117410, 17764, 568449, 18190369, 19107970,
      534854, 17115329, 547690529, 471400, 568450, 18190401, 19077219, 504134,
      16803, 537697, 17206305, 15084802, 18190402, 471429, 15085729, 597155,
      537698, 17206337, 19107971, 611455073, 19043493, 15085730, 16162981, 15814,
      16776, 536833, 439686, 14069953, 450238497, 15147205, 473381, 506050,
      584, 18689, 598049, 537699, 17206369, 550603809, 15148194, 16193602,
      18690, 598081, 19138593, 17206370, 17177764, 16804, 537729, 17207329,
      598082, 19138625, 506051, 536835, 597156, 537730, 17207361, 19107972,
      19138626, 17765, 568481, 18691, 598113, 19139617, 17206371, 502090,
      16066881, 568482, 18191425, 598114, 503143, 567525, 438665, 536806,
      537731, 17207393, 550636577, 19139650, 16100578, 596165, 19077281, 18662,
      597185, 19109921, 439626, 14068033, 568483, 472421, 598115, 597186]
    (by decide +kernel) i hi


private theorem block50 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6400+i)) w = 6400+i :=
  block_witness 6400
    [536836, 17178753, 14068034, 450177089, 18191458, 15117474, 470378, 15052097,
      18692, 598145, 19140641, 17207395, 550636641, 483759170, 15052098, 481667137,
      598146, 19140673, 16805, 537761, 17208353, 537732, 17207425, 18191459,
      19140674, 17736, 567553, 16746, 535873, 17147937, 15052040, 481665281,
      15147206, 567554, 15755, 504161, 16133153, 17115333, 547690657, 534855,
      17115361, 18161730, 504162, 16133185, 16100580, 537763, 504135, 16132321,
      17207427, 565512, 18096385, 535816, 567555, 472392, 535875, 597188,
      19110017, 18096386, 14068036, 17146114, 17766, 568513, 15815, 506081,
      16194593, 439687, 14069985, 15148197, 568514, 18693, 598177, 19141665,
      598148, 19140737, 16162022, 517184705, 18192450, 598178, 19141697, 18161763,
      596166, 19077313, 537764, 17208449, 550670369, 19141698, 612534337, 568515,
      14794, 473409, 15149089, 535876, 17148033, 548737057, 568485, 18191521,
      473410, 566535, 504164, 535847, 17147105, 548707361, 18191522, 17115364,
      15149122, 18129122, 16133250, 17147106, 17177797, 16806, 537793, 17209377,
      473352, 15147265, 18192483, 473411, 597189, 537794, 18663, 597217,
      19110945, 18191523, 15117477, 15149154, 568516, 18192513, 597218, 19110977]
    (by decide +kernel) i hi


private theorem block51 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6528+i)) w = 6528+i :=
  block_witness 6528
    [17115334, 14069988, 450239617, 15052101, 471401, 598180, 19141761, 16132294,
      537795, 17209441, 550702113, 15147267, 15084834, 19141762, 15149155, 537765,
      17208481, 597219, 19111009, 611552289, 482714690, 503144, 567557, 506054,
      473412, 16777, 536865, 17179681, 549749793, 16100610, 18161826, 504165,
      18694, 585, 18721, 599073, 19170337, 613450785, 581178434, 16133282,
      598210, 18722, 599105, 19171361, 15786, 505153, 16164897, 517276705,
      19142722, 599106, 19171393, 15149187, 505154, 16164929, 597220, 19111041,
      611553313, 568517, 18192545, 17767, 18723, 599137, 19172385, 13741,
      439713, 14070817, 598181, 568546, 599138, 19172417, 14037286, 439714,
      14070849, 16162023, 19141794, 18193474, 19172418, 19077317, 610474145, 597190,
      534856, 17115393, 14068038, 450177217, 18192547, 473413, 568547, 599139,
      19172449, 536868, 439715, 14070881, 450268193, 15149218, 18193506, 19172450,
      598212, 18724, 599169, 19173409, 613549089, 484774978, 12987752, 15816,
      506113, 599170, 537797, 17209505, 16807, 537825, 17210401, 506114,
      16195649, 556, 17793, 569377, 537826, 17210433, 19111044, 16195650,
      518260801, 17794, 569409, 568548, 599171, 438666, 14037313, 439716]
    (by decide +kernel) i hi


private theorem block52 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6656+i)) w = 6656+i :=
  block_witness 6656
    [14070913, 569410, 506115, 16195681, 19173474, 14037314, 16132326, 537827,
      17210465, 18221122, 566536, 18129153, 17795, 14764, 472449, 15118369,
      17115396, 547692673, 18129154, 18161829, 569442, 472450, 536869, 536839,
      17178849, 17179780, 14070915, 450269281, 18222146, 598213, 18725, 18695,
      598241, 599172, 19173505, 613552161, 583108674, 19142818, 599202, 598242,
      472451, 505157, 16165025, 517280801, 537828, 17210497, 19174466, 19143746,
      473414, 17796, 569473, 18223137, 17210498, 550735937, 18192549, 582161569,
      568549, 569474, 598243, 19143777, 439717, 14070945, 16066887, 14070916,
      18193570, 18223170, 19143778, 15118435, 14070946, 537798, 17209537, 17210499,
      15147270, 473384, 15148289, 15149251, 569475, 472452, 597222, 19111105,
      611555361, 470379, 15052129, 18193571, 18223202, 15118466, 19111106, 14070947,
      15018314, 15052130, 481668161, 582194274, 15084838, 19142820, 495, 15841,
      506913, 16221217, 519078945, 484712643, 17768, 568577, 15842, 506945,
      16222241, 537829, 17210529, 550736929, 568578, 18194497, 17797, 569505,
      567559, 569476, 535879, 17148129, 18194498, 582223937, 569506, 18224193,
      598214, 15843, 506977, 16223265, 14070948, 450270337, 18224194, 568579]
    (by decide +kernel) i hi


private theorem block53 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6784+i)) w = 6784+i :=
  block_witness 6784
    [472424, 506978, 16223297, 12987722, 505158, 16165057, 517281825, 18194530,
      15117570, 569507, 472453, 15118497, 16165058, 17148131, 19111108, 611555457,
      483762242, 18224226, 15118498, 568550, 506979, 16808, 537857, 439718,
      14070977, 450271265, 18194531, 599205, 598245, 537858, 15844, 507009,
      16224289, 519177249, 582224994, 14795, 473441, 15150113, 507010, 16224321,
      16778, 536897, 17180705, 473442, 15150145, 15149253, 569508, 15756,
      586, 18753, 600097, 19203105, 614499361, 18193573, 18224258, 504194,
      526, 16833, 538657, 17237025, 551584801, 582194338, 473443, 506118,
      16834, 538689, 17238049, 536899, 537830, 17210561, 15150178, 16195778,
      18696, 17798, 569537, 19, 609, 19489, 623649, 19956769,
      598274, 569538, 18225217, 610, 19521, 624673, 19989537, 14070980,
      19144770, 18225218, 16195779, 19522, 624705, 19990561, 507012, 16224385,
      519180321, 568581, 18194593, 624706, 569539, 472454, 611, 19553,
      625697, 20022305, 640713761, 569509, 18224289, 15118530, 19554, 625729,
      18756, 600193, 19206177, 18224290, 583177281, 19142853, 625730, 15787,
      16836, 538753, 17240097, 551683105, 18194595, 15117573, 20023362, 505186]
    (by decide +kernel) i hi


private theorem block54 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (6912+i)) w = 6912+i :=
  block_witness 6912
    [538754, 19555, 625761, 505159, 16165089, 517282849, 18224291, 16165954,
      598276, 625762, 20024385, 612, 19585, 626721, 20055073, 641762337,
      19144834, 471433, 505187, 19586, 626753, 20056097, 439719, 14071009,
      19174565, 567560, 18161921, 626754, 625763, 472394, 15116609, 483731489,
      473445, 15150241, 504168, 16133377, 20024418, 536901, 19587, 626785,
      20057121, 15052134, 16133378, 18224292, 504197, 18757, 600225, 19207201,
      600196, 19206273, 614600737, 17146120, 16134306, 16837, 15846, 507073,
      538756, 17240193, 551686177, 15150243, 568582, 17769, 568609, 18195489,
      17240194, 626787, 20057185, 537831, 17210593, 568610, 569541, 18225313,
      613, 19617, 627745, 19588, 626817, 20058145, 18225314, 583210049,
      19618, 627777, 20088865, 626818, 20058177, 641861665, 14071012, 18194627,
      627778, 472425, 15117601, 20058178, 20057187, 15116612, 17210595, 550739041,
      20088898, 15117602, 16133380, 19619, 627809, 20089889, 626819, 20058209,
      18224293, 583177377, 516268162, 627810, 20089921, 600228, 16809, 537889,
      17212449, 550798369, 582228067, 20089922, 505189, 538788, 537890, 17212481,
      17240196, 551686273, 483762341, 473446, 15150273, 568612, 627811, 20089953]
    (by decide +kernel) i hi


private theorem block55 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7040+i)) w = 7040+i :=
  block_witness 7040
    [536902, 17180865, 549787681, 15150274, 15084840, 18195586, 20089954, 504198,
      19620, 627841, 20090913, 626820, 20058241, 641863713, 15085861, 16134338,
      16838, 538817, 17242145, 20058242, 641863745, 16100616, 15150275, 16195782,
      538818, 536872, 17179905, 17180867, 17210566, 15150245, 484807841, 16133381,
      598278, 18728, 599297, 614, 19649, 628769, 20120609, 643859489,
      19144898, 599298, 600229, 19650, 628801, 20121633, 537892, 17212545,
      550801441, 19177538, 538789, 628802, 20121665, 15847, 507105, 16227361,
      534858, 17115457, 568613, 568583, 599299, 507106, 19651, 628833,
      20122657, 643925025, 18195618, 18194658, 19177570, 19621, 557, 17825,
      570401, 18252833, 584090657, 20058244, 641863809, 627874, 17826, 15818,
      506177, 16197665, 439690, 14070081, 450242593, 20091970, 570434, 506178,
      16197697, 628835, 20122721, 16165094, 517283009, 642943042, 471403, 15084897,
      627875, 17827, 14765, 19652, 628865, 20123681, 15084898, 506120,
      16195841, 570466, 472482, 628866, 537863, 17211617, 17212548, 16195842,
      518266945, 17800, 569601, 16779, 536929, 507108, 16227457, 519278625,
      17115460, 569602, 473447, 587, 18785, 601121, 628867, 536903]
    (by decide +kernel) i hi


private theorem block56 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7168+i)) w = 7168+i :=
  block_witness 7168
    [17180897, 18227266, 15150306, 18786, 601153, 627876, 17828, 18759,
      600289, 19209249, 18129160, 601154, 569603, 538821, 570498, 16839,
      538849, 17243169, 14070084, 19236930, 18227298, 568614, 18787, 601185,
      19237921, 20123747, 17180899, 17210598, 550739137, 18195650, 601186, 598279,
      19653, 628897, 615, 19681, 629793, 20153377, 19237954, 19144930,
      628898, 20124737, 19682, 629825, 20154401, 644940833, 615614530, 17241253,
      14796, 473473, 629826, 536932, 17181825, 16227460, 519278721, 18195621,
      473474, 15151169, 20154434, 18788, 601217, 19683, 629857, 20155425,
      15151170, 484837441, 627877, 17829, 570529, 629858, 570500, 600292,
      19209345, 15148296, 20092066, 570530, 17770, 568641, 505191, 538852,
      17243265, 15052136, 481668353, 18256962, 568642, 18196545, 601219, 19239009,
      629859, 20155489, 16165095, 15084901, 18196546, 20092067, 15848, 507137,
      628900, 20124801, 19684, 629889, 568584, 18194689, 507138, 568643,
      538822, 17242305, 629890, 20156481, 18194690, 14071015, 569605, 18227361,
      473476, 15151233, 536873, 17179937, 15116615, 483731681, 18227362, 15150309,
      18789, 601249, 18729, 19654, 628929, 16810, 537921, 17213473]
    (by decide +kernel) i hi


private theorem block57 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7296+i)) w = 7296+i :=
  block_witness 7296
    [601250, 19240001, 599330, 628930, 15788, 505217, 16166945, 19209348,
      19240002, 18227363, 19178562, 20125762, 505218, 507110, 16227521, 17243268,
      17115462, 547694785, 18195653, 601251, 568615, 599331, 628931, 20125793,
      537923, 17213537, 17210599, 19240034, 18195682, 628901, 17830, 19685,
      629921, 20157473, 629892, 473448, 15150337, 20124834, 570562, 629922,
      536904, 17180929, 20156546, 15150338, 484810817, 473477, 15151265, 504200,
      18760, 600321, 19210273, 17213539, 550833249, 15151266, 15084902, 16134402,
      16840, 538881, 629923, 628932, 20125825, 537924, 17213569, 20092069,
      538882, 17244225, 20157538, 20125826, 505220, 537895, 17212641, 550804513,
      598280, 568645, 17801, 616, 19713, 630817, 20186145, 16066890,
      19144962, 18196642, 569634, 19714, 630849, 438668, 14037377, 17180902,
      17213571, 550834273, 18228290, 630850, 20187201, 14037378, 570564, 629924,
      20157569, 18194693, 20156548, 20187202, 18196643, 569635, 19715, 630881,
      20188193, 646022177, 645009538, 18227365, 583275681, 18228322, 630882, 20188225,
      600324, 19210369, 614731809, 583275682, 484809893, 601253, 19240097, 599333,
      538884, 17244289, 19686, 629953, 20158497, 19240098, 615683137, 19178658]
    (by decide +kernel) i hi


private theorem block58 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7424+i)) w = 7424+i :=
  block_witness 7424
    [17244290, 630883, 629954, 535882, 17148225, 17212644, 550804609, 613717058,
      473478, 15151297, 569636, 19716, 630913, 20189217, 646054945, 17115463,
      15151298, 18195685, 18228354, 630914, 20189249, 629955, 20158561, 645073953,
      484841538, 18161928, 15819, 506209, 629925, 17831, 570593, 18258977,
      15150341, 484810913, 506210, 16198721, 568646, 570594, 630915, 20189281,
      646056993, 14070087, 16198722, 518359105, 18196674, 600325, 19210401, 527,
      16865, 539681, 17269793, 552633377, 582293570, 506211, 507142, 16866,
      539713, 472487, 629956, 20158593, 18194694, 568616, 18195713, 539714,
      473418, 15149377, 20158594, 17148228, 548743297, 18195714, 18196645, 569637,
      19717, 630945, 16867, 539745, 17271841, 552698913, 582292642, 18228386,
      630946, 20190273, 18791, 601313, 19242017, 537926, 17213633, 550836257,
      20190274, 15117608, 601314, 19242049, 505222, 570596, 600295, 19209441,
      614702113, 14003563, 19242050, 630947, 20190305, 539747, 538855, 17243361,
      551787553, 448114018, 615745602, 471435, 15085921, 601315, 537896, 16868,
      539777, 17272865, 19240101, 15085922, 19178661, 19242082, 570566, 539778,
      17272897, 19687, 629985, 20159521, 473449, 15150369, 18258114, 17272898]
    (by decide +kernel) i hi


private theorem block59 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7552+i)) w = 7552+i :=
  block_witness 7552
    [16780, 536961, 17182753, 549848097, 15150370, 15151301, 15085923, 473479,
      588, 18817, 602145, 19268641, 616596513, 484841634, 482749538, 15151330,
      18818, 16841, 538913, 17245217, 629987, 20159585, 645106721, 17771,
      568673, 538914, 570597, 536963, 17182817, 18259076, 19209444, 568674,
      18197569, 599304, 569638, 18819, 617, 19745, 631841, 439722,
      14071105, 19177730, 18228418, 602210, 19746, 631873, 20219937, 539780,
      17272961, 552734753, 568675, 472427, 631874, 507143, 16228577, 17272962,
      17115464, 629988, 20159617, 15117666, 20219970, 16228578, 602211, 19747,
      631905, 20220961, 14071107, 450275425, 18228389, 630949, 17832, 570625,
      18820, 602241, 19271713, 616694817, 583308450, 20190370, 570626, 601317,
      602242, 538916, 629958, 20158657, 537927, 17213665, 18260034, 568676,
      18197633, 17802, 569665, 505223, 16167137, 517348385, 15084904, 18197634,
      20190371, 569666, 472488, 602243, 19748, 631937, 20221985, 14071108,
      15085925, 558, 17857, 571425, 631938, 20222017, 647104545, 17213667,
      550837345, 17858, 571457, 536936, 569667, 570598, 629989, 20159649,
      645108769, 571458, 18286657, 18792, 601345, 536965, 17182881, 631939]
    (by decide +kernel) i hi


private theorem block60 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7680+i)) w = 7680+i :=
  block_witness 7680
    [20222049, 18286658, 585173057, 601346, 17859, 18821, 602273, 16870,
      539841, 17274913, 552797217, 19243074, 571490, 602274, 538917, 539842,
      17274945, 20159651, 20158660, 645077121, 568677, 18197665, 601347, 19243105,
      17182883, 569668, 18229377, 16167140, 18197666, 582325313, 19243106, 571491,
      602275, 19749, 19719, 631009, 631940, 20222081, 647106593, 18287714,
      19272802, 17860, 571521, 18288673, 20222082, 17213638, 550836417, 18197667,
      473480, 571522, 18288705, 17181956, 18229379, 18259140, 20159652, 645108865,
      15151362, 18288706, 18287715, 601348, 631971, 631011, 20192353, 20222083,
      647106657, 585238594, 20190373, 570629, 571523, 602276, 15850, 507201,
      16230433, 519373857, 646091938, 18260130, 568648, 18196737, 507202, 16230465,
      519374881, 629990, 20159681, 645109793, 18196738, 504171, 569669, 18229409,
      536966, 15789, 505249, 16167969, 517375009, 16133474, 507144, 16228609,
      18822, 602305, 631012, 20192385, 20222084, 647106689, 17861, 571553,
      602306, 571524, 18288769, 585240609, 20159683, 645109857, 571554, 568678,
      18197697, 506215, 16198881, 17182915, 505251, 16168033, 18289730, 18197698,
      601349, 19243169, 599336, 602307, 19750, 632001, 20224033, 14071110]
    (by decide +kernel) i hi


private theorem block61 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7808+i)) w = 7808+i :=
  block_witness 7808
    [19243170, 571555, 602277, 19272865, 632002, 20224065, 16871, 539873,
      17275937, 18289762, 19272866, 473450, 15150401, 16228582, 539874, 17275969,
      536906, 17180993, 549791777, 15150402, 18195719, 19178755, 17275970, 632003,
      18762, 600385, 19212321, 614794273, 18289763, 19272867, 631973, 17833,
      16842, 538945, 17246241, 15150344, 484811009, 616731746, 571556, 15820,
      506241, 601319, 439692, 14070145, 17213670, 15151365, 18289794, 506242,
      600328, 569670, 18229441, 618, 19777, 632865, 20251681, 16199746,
      538888, 17244417, 570659, 19778, 632897, 20252705, 648086561, 518391874,
      17244418, 17862, 571585, 632898, 20252737, 14070147, 539876, 17276033,
      19144968, 571586, 569640, 19720, 631041, 20193313, 19779, 632929,
      629991, 20159713, 18228482, 631042, 18793, 601377, 632930, 536967,
      600388, 19212417, 614797345, 20193346, 601378, 602309, 19273889, 18823,
      602337, 19274785, 616793121, 571557, 18289825, 19273890, 631043, 602338,
      538919, 632931, 20253793, 18289826, 18197701, 582326433, 568679, 601379,
      19244129, 20253794, 439723, 19780, 632961, 20254753, 18197730, 19244130,
      471436, 632005, 602339, 19751, 632033, 20225057, 18289827, 19272869]
    (by decide +kernel) i hi


private theorem block62 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (7936+i)) w = 7936+i :=
  block_witness 7936
    [15085954, 571588, 18290817, 632034, 20225089, 15116618, 17276036, 552833153,
      15150405, 473481, 15151393, 631044, 20193409, 14071139, 632963, 20254817,
      20159716, 15151394, 484844609, 20193410, 601380, 600389, 632035, 20225121,
      19212420, 614797441, 506216, 16198913, 570661, 538949, 507206, 602340,
      19274881, 616796193, 16198914, 18289828, 17803, 569697, 18230305, 19274882,
      17245412, 20254819, 648154209, 17213671, 569698, 18230337, 18197732, 16872,
      19781, 632993, 20255777, 632964, 20254849, 16198915, 16228614, 539906,
      632994, 20255809, 19274883, 632036, 20225153, 18195720, 571589, 569699,
      20, 641, 20513, 656417, 21005345, 672171041, 18290850, 18230370,
      642, 20545, 657441, 632995, 20255841, 20159717, 20254851, 648155233,
      20546, 657473, 601351, 599337, 632006, 16812, 537985, 17215521,
      657474, 21039169, 19243234, 643, 20577, 589, 18849, 603169,
      19301409, 617645089, 615783490, 20578, 658497, 18850, 603201, 19302433,
      17180998, 549791937, 17593341985, 658498, 21071937, 603202, 19302465, 539908,
      537987, 17215585, 550898721, 21071938, 674302017, 19302466, 20579, 658529,
      18851, 603233, 19303457, 20225156, 15150376, 484812033, 658530, 506246]
    (by decide +kernel) i hi


private theorem block63 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8064+i)) w = 8064+i :=
  block_witness 8064
    [644, 20609, 659489, 21103649, 15052139, 481668449, 21072962, 16199874,
      20610, 659521, 21104673, 19782, 633025, 20256801, 648217633, 518395970,
      659522, 15851, 507233, 633026, 20256833, 537988, 17215617, 568680,
      18197761, 507234, 16231489, 20611, 659553, 18852, 603265, 19304481,
      17115466, 569701, 18230433, 659554, 19752, 632065, 633027, 20256865,
      20159718, 18230434, 583373889, 21105730, 632066, 632997, 17834, 570689,
      505255, 16168161, 18197763, 15117672, 20226114, 20255906, 570690, 602342,
      603267, 19304545, 14070090, 18290853, 18230435, 645, 20641, 660513,
      20612, 659585, 21106721, 675415073, 583373922, 20642, 660545, 21137441,
      659586, 570691, 472490, 633028, 20256897, 660546, 21137473, 19243237,
      21106754, 507236, 537989, 632038, 20225217, 21137474, 473451, 15150433,
      20643, 660577, 18853, 603297, 19305505, 603268, 19304577, 617746465,
      660578, 21138497, 603298, 18794, 601409, 19245089, 20256899, 17180999,
      21138498, 17864, 571649, 16843, 538977, 17247265, 570692, 600391,
      19212513, 571650, 18292801, 538978, 17247297, 603299, 570663, 538951,
      17246433, 18292802, 585369665, 601352, 569702, 20644, 619, 19809]
    (by decide +kernel) i hi


private theorem block64 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8192+i)) w = 8192+i :=
  block_witness 8192
    [528, 16897, 540705, 17302561, 571651, 660610, 19810, 633921,
      16898, 540737, 19783, 633057, 20257825, 21139522, 633922, 20285505,
      540738, 17303617, 633058, 20257857, 18197765, 582328481, 20285506, 18230467,
      646, 20673, 661537, 16899, 540769, 17304609, 18230437, 18292835,
      20674, 661569, 631047, 540770, 17304641, 633059, 20257889, 20159719,
      14798, 473537, 505195, 538980, 17247361, 537990, 17215681, 19212516,
      473538, 15153217, 16166242, 20675, 661601, 18854, 603329, 19306529,
      15153218, 484902977, 20645, 660641, 21140513, 603330, 19812, 633985,
      16900, 540801, 660642, 473539, 15153249, 19306562, 633986, 20287553,
      540802, 17305665, 633060, 20257921, 18196744, 582295809, 661603, 21171297,
      603331, 19306593, 632039, 20225249, 647207969, 660643, 21140577, 603301,
      20676, 661633, 21172257, 540803, 17305697, 21140578, 15153251, 19305634,
      559, 17889, 572449, 633030, 20256961, 537930, 571653, 18292897,
      17890, 572481, 538921, 17245473, 505226, 16167233, 18292898, 18197766,
      572482, 18319425, 17245474, 661635, 21172321, 603332, 19306625, 617812001,
      18319426, 18230469, 660644, 17891, 15821, 16901, 540833, 439724]
    (by decide +kernel) i hi


private theorem block65 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8320+i)) w = 8320+i :=
  block_witness 8320
    [540804, 17305729, 21140610, 572514, 506274, 540834, 570694, 633061,
      20257953, 648254497, 20257924, 18320450, 16200770, 17306690, 18262210, 20257954,
      19306627, 617812065, 20225252, 647208065, 518424642, 20677, 661665, 647,
      20705, 662561, 21201953, 17305731, 553783393, 661666, 21173313, 20706,
      17892, 572545, 18321441, 20256964, 648222849, 473541, 15153313, 662594,
      572546, 18321473, 17245476, 20225222, 537991, 17215713, 15150438, 21203010,
      661667, 17804, 20707, 19784, 18855, 603361, 19307553, 660645,
      21140641, 569730, 662626, 633090, 603362, 540836, 17306753, 21140642,
      15153315, 571654, 17865, 571681, 18293793, 17306754, 18262212, 17215715,
      550902881, 18292930, 571682, 631048, 569731, 662627, 633091, 603363,
      19307617, 617843745, 18293826, 20193538, 601384, 661668, 19814, 20708,
      16902, 540865, 17307681, 553845793, 19244290, 17893, 572577, 662658,
      540866, 17307713, 633062, 20257985, 648255521, 572578, 18322497, 21205058,
      507239, 16231649, 20257986, 17148234, 17215716, 18322498, 18197767, 19244291,
      20678, 661697, 662659, 540867, 603364, 19307649, 617844769, 21140644,
      661698, 17835, 570721, 632071, 20226273, 20257987, 648255585, 676500610]
    (by decide +kernel) i hi


private theorem block66 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8448+i)) w = 8448+i :=
  block_witness 8448
    [473542, 570722, 571684, 18293889, 20257957, 570695, 18262241, 16168167,
      15153346, 18263106, 18293890, 661699, 21174369, 603334, 19306689, 19307651,
      617844833, 15084907, 661669, 21173409, 20709, 662689, 634052, 16874,
      539969, 17279009, 21173410, 15153347, 662690, 572580, 15852, 507265,
      16232481, 15119687, 20257988, 648255617, 569704, 18230529, 507266, 16232513,
      19306691, 17215717, 16813, 538017, 17216545, 21173411, 18795, 601441,
      661700, 603365, 538018, 17216577, 19307652, 617844865, 601442, 19246145,
      17894, 572609, 601415, 19245281, 615848993, 17213766, 19246146, 571685,
      648, 20737, 663585, 21234721, 16167238, 538019, 17216609, 18293922,
      20738, 663617, 21235745, 21174403, 19307683, 17216610, 17246439, 551886049,
      663618, 21235777, 21173412, 572611, 662692, 19815, 634081, 16903,
      540897, 17308705, 572581, 20739, 663649, 18856, 603393, 540898,
      17308737, 633063, 20258017, 663650, 21236801, 603394, 19308609, 17308738,
      536970, 17183041, 538020, 17216641, 550932513, 661701, 601444, 20710,
      18826, 602433, 540899, 17308769, 553880609, 21174434, 663651, 662722,
      16844, 539009, 17248289, 551945249, 20258019, 15153349, 21236834, 473543]
    (by decide +kernel) i hi


private theorem block67 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8576+i)) w = 8576+i :=
  block_witness 8576
    [590, 18881, 604193, 19334177, 17215718, 17216643, 550932577, 15153378,
      18882, 604225, 662723, 620, 19841, 634913, 20317217, 21173413,
      604226, 662693, 21206177, 19842, 634945, 634084, 20290689, 540900,
      17308801, 21206178, 571686, 18883, 604257, 603396, 19308673, 17308802,
      553881665, 20258020, 18293954, 604258, 632072, 20226305, 19843, 634977,
      20319265, 20225255, 17216644, 601445, 19246241, 601385, 634978, 662724,
      602436, 19277953, 17308803, 19246242, 615879745, 572613, 604259, 17895,
      572641, 18324513, 20257990, 648255681, 18293925, 20741, 663713, 572642,
      18884, 604289, 19337249, 16167239, 517351649, 663714, 21238849, 18324546,
      604290, 19337281, 21207171, 19844, 635009, 20320289, 650249249, 586385474,
      19337282, 17866, 571713, 635010, 540901, 17308833, 14071175, 17308804,
      663715, 571714, 603397, 604291, 19337313, 19308676, 20258021, 648256673,
      21238882, 18294850, 19308706, 601416, 19245313, 17183045, 635011, 20320353,
      650251297, 571656, 18292993, 538984, 571715, 602437, 20711, 662753,
      21208097, 18292994, 585375809, 17247490, 18294882, 539013, 662754, 572644,
      18324609, 586387489, 648255684, 19243272, 15153381, 18885, 19816, 634113]
    (by decide +kernel) i hi


private theorem block68 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8704+i)) w = 8704+i :=
  block_witness 8704
    [16904, 540929, 538022, 17216705, 18292995, 604322, 634114, 20291649,
      19845, 635041, 633095, 635012, 20320385, 19338306, 20291650, 649332801,
      635042, 571716, 18294913, 20320386, 17308836, 553882753, 649332802, 18293957,
      20742, 649, 20769, 664609, 21267489, 17216707, 550934625, 585406626,
      663746, 20770, 664641, 635043, 20321377, 20259043, 20320387, 650252385,
      473544, 664642, 21268545, 20321378, 18294915, 634086, 662756, 540902,
      17308865, 21268546, 18323621, 663747, 20771, 664673, 18857, 603425,
      19309601, 20258022, 663717, 21238945, 664674, 604324, 603426, 19309633,
      540932, 505258, 16168257, 15153411, 21269570, 19338370, 19309634, 662726,
      635044, 20321409, 17308867, 20320388, 650252417, 506219, 571717, 664675,
      539014, 603427, 19309665, 617909281, 439725, 14071201, 18294946, 21269602,
      18886, 20772, 664705, 21270561, 14071202, 450278465, 585438274, 680627266,
      17896, 572673, 16875, 19846, 635073, 20322337, 18292997, 585375905,
      572674, 18325569, 540002, 635074, 20322369, 20290756, 539975, 17279201,
      18325570, 586418241, 17280066, 604355, 664707, 507271, 603428, 19309697,
      17181002, 549792065, 604325, 572675, 506280, 540003, 635075, 20322401]
    (by decide +kernel) i hi


private theorem block69 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8832+i)) w = 8832+i :=
  block_witness 8832
    [600394, 538023, 17216737, 18325602, 16200962, 635045, 17836, 570753,
      538954, 17246529, 551888929, 586419266, 518430786, 20321442, 570754, 572646,
      18324673, 19309699, 14070154, 450244929, 14071204, 663749, 20773, 20743,
      663777, 664708, 21270657, 19786, 633153, 20260897, 664738, 15822,
      506305, 570755, 540004, 633154, 20260929, 15153413, 21271618, 506306,
      16201793, 571718, 18294977, 20260930, 634087, 20290785, 540903, 17308897,
      21239971, 664739, 663779, 603429, 603399, 19308769, 633155, 20260961,
      20258023, 21271650, 506307, 18827, 602465, 19278881, 20260962, 17183047,
      19212612, 17216740, 571688, 602466, 538985, 17247521, 570756, 602439,
      19278049, 17308899, 568683, 18197857, 17247522, 21240931, 18264194, 539015,
      17248481, 20260963, 18197858, 582331457, 19244296, 604357, 602467, 18887,
      604385, 16905, 540961, 633156, 20260993, 572677, 18325665, 604386,
      635077, 540962, 19847, 635105, 20323361, 18325666, 15117675, 19340354,
      20322466, 17310786, 635106, 20323393, 20290788, 649305217, 17308900, 553884801,
      663750, 20774, 664769, 15853, 507297, 16233505, 20260995, 19338405,
      21240002, 664770, 21272641, 507298, 16233537, 635107, 20323425, 650349601]
    (by decide +kernel) i hi


private theorem block70 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (8960+i)) w = 8960+i :=
  block_witness 8960
    [15153414, 473545, 15153441, 570757, 18264225, 20323426, 18264196, 19278052,
      616897665, 15153442, 18197860, 18264226, 664771, 21272673, 507299, 16233569,
      519474209, 484910146, 21239973, 664741, 663781, 21240993, 16233570, 604388,
      633157, 540964, 17310849, 21271714, 17867, 571745, 507272, 16232705,
      20261026, 17310850, 635108, 20323457, 571746, 18295873, 16232706, 21272675,
      650, 20801, 665633, 21300257, 18295874, 585467969, 601448, 19246337,
      20802, 560, 17921, 573473, 18351137, 587236385, 19246338, 571747,
      665666, 17922, 573505, 635078, 20322497, 537994, 17215809, 18295906,
      20744, 663809, 21241889, 20803, 665697, 18858, 603457, 19310625,
      663810, 21241921, 679741473, 665698, 17923, 16845, 539041, 17249313,
      21241922, 679741505, 18295907, 21302338, 573538, 539042, 540965, 540935,
      17309921, 17310852, 18325669, 663811, 571748, 603400, 665699, 635109,
      621, 19873, 635937, 20349985, 18295938, 19308802, 21302370, 573539,
      19874, 635969, 20351009, 651232289, 585470018, 21240005, 664773, 663782,
      20775, 17924, 573569, 633158, 20261057, 648353825, 21272738, 506310,
      664802, 573570, 18354241, 19875, 636001, 20352033, 15153445, 16201922]
    (by decide +kernel) i hi


private theorem block71 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9088+i)) w = 9088+i :=
  block_witness 9088
    [18888, 604417, 19341345, 636002, 20352065, 603460, 19310721, 617943073,
      604418, 19341377, 569737, 19848, 635137, 539044, 17249409, 551981089,
      19341378, 21240997, 18231586, 635138, 20324417, 17249410, 636003, 20352097,
      16168263, 571749, 18295969, 604419, 19341409, 19308804, 20352098, 20323492,
      19876, 636033, 20353057, 19341410, 16199015, 20805, 665761, 21304353,
      636034, 20353089, 651298849, 19246341, 615882913, 665762, 17925, 573601,
      664804, 573572, 18354305, 20261060, 18295971, 21304386, 573602, 572679,
      18325729, 540007, 635110, 636035, 20353121, 663813, 21242017, 18325730,
      665763, 21304417, 603461, 19310753, 617944097, 21242018, 679744577, 586423362,
      21304418, 573603, 539045, 635140, 20324481, 17249412, 551981185, 585471075,
      681741378, 571720, 570729, 538986, 17247553, 20323523, 20353123, 19212615,
      21242019, 18295042, 506251, 16200033, 20323493, 19877, 636065, 20354081,
      636036, 20353153, 16200034, 19245320, 18355299, 636066, 19818, 634177,
      16906, 540993, 17311777, 21272741, 18295043, 664805, 634178, 16876,
      540033, 17281057, 633159, 20261089, 571750, 18296001, 506311, 591,
      18913, 605217, 19366945, 20353155, 18296002, 604421, 634120, 18914]
    (by decide +kernel) i hi


private theorem block72 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9216+i)) w = 9216+i :=
  block_witness 9216
    [20806, 665793, 21305377, 540995, 17311841, 19341474, 20291842, 605250,
      665794, 17926, 573633, 18356257, 587400225, 20261091, 648354913, 19368002,
      473546, 573634, 18915, 605281, 19368993, 17215814, 18295973, 585471137,
      663814, 20776, 664833, 665795, 21305441, 636068, 20354177, 651333665,
      21242050, 664834, 665765, 21304481, 573635, 539046, 634180, 20293761,
      540996, 17311873, 21304482, 573605, 18355361, 21, 673, 21537,
      689185, 22053921, 20261092, 18355362, 664835, 674, 21569, 18916,
      19878, 636097, 20355105, 651363361, 21274722, 21570, 690241, 605314,
      636098, 20355137, 651364385, 17311875, 553980001, 690242, 22087745, 19370050,
      675, 21601, 691233, 22119457, 707822625, 22087746, 18295045, 21274723,
      21602, 691265, 605315, 636099, 20355169, 651365409, 585441442, 569707,
      691266, 18889, 604449, 17837, 570785, 18265121, 584483873, 18230626,
      572680, 604450, 540008, 21603, 19849, 635169, 20325409, 14071178,
      18325762, 19342402, 17280258, 691298, 635170, 676, 21633, 692257,
      22152225, 18296005, 18230627, 651, 20833, 21634, 692289, 605316,
      636100, 20355201, 19341477, 20834, 666689, 692290, 691299, 20807]
    (by decide +kernel) i hi


private theorem block73 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9344+i)) w = 9344+i :=
  block_witness 9344
    [665825, 21306401, 681804833, 666690, 21334081, 22153282, 573637, 665826,
      21635, 692321, 22154273, 21334082, 682690625, 15153477, 20835, 666721,
      18859, 603489, 19311649, 20355203, 17215815, 21242053, 666722, 663815,
      603490, 604452, 665827, 570788, 603463, 19310817, 21335106, 506312,
      16201985, 19342466, 21306466, 692323, 635172, 20325505, 650416161, 16201986,
      18355365, 17868, 677, 21665, 693281, 21636, 692353, 22155297,
      708969505, 571778, 21666, 20836, 666753, 692354, 22155329, 19879,
      636129, 20356129, 693314, 666754, 21336129, 22155330, 634182, 636130,
      540998, 17311937, 22186050, 21336130, 571779, 21667, 693345, 540038,
      692355, 22155361, 20261094, 648355009, 18296930, 693346, 666755, 18918,
      605377, 19372065, 636131, 20356193, 18230629, 22187074, 604453, 605378,
      570789, 540968, 17310977, 17311939, 19310820, 18325765, 19342498, 19372098,
      693347, 635173, 635143, 20324577, 20325508, 650416257, 618959938, 619907138,
      22187106, 571780, 21668, 693377, 22188065, 692356, 22155393, 708972577,
      20837, 666785, 20777, 664865, 21275681, 22155394, 708972609, 636132,
      666786, 21337153, 664866, 21275713, 665829, 21306529, 20293828, 539978]
    (by decide +kernel) i hi


private theorem block74 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9472+i)) w = 9472+i :=
  block_witness 9472
    [17279297, 15153448, 21275714, 18356389, 21306530, 678, 21697, 694305,
      22217761, 15150443, 484814177, 666787, 21337185, 21698, 694337, 605380,
      636102, 20355265, 538026, 17216833, 21242085, 694338, 15854, 507329,
      16234529, 505260, 16168321, 517386273, 571752, 18296065, 507330, 16234561,
      21699, 694369, 22219809, 711033889, 18296066, 585474113, 571781, 21669,
      20808, 665857, 693380, 22188161, 710021153, 17216835, 18296994, 693410,
      665858, 17928, 573697, 16907, 541025, 17312801, 554009633, 22189122,
      21307458, 573698, 18358337, 541026, 635174, 634183, 20293857, 540999,
      663816, 21242113, 693411, 665859, 21307489, 21700, 694401, 22220833,
      21242114, 20261095, 22189154, 20838, 666817, 694402, 18919, 605409,
      19373089, 619938849, 17216836, 666818, 21338177, 22220866, 605410, 665830,
      602442, 19278145, 17311971, 473547, 15153505, 22189155, 19373122, 570761,
      19880, 636161, 20357153, 15153506, 484912193, 710052962, 666819, 693412,
      18890, 604481, 19343393, 618988577, 550906086, 666789, 21337249, 664869,
      16846, 539073, 17250337, 19850, 635201, 20326433, 15153507, 21275810,
      539074, 17250369, 18264355, 635202, 20326465, 20293860, 649403521, 17311972]
    (by decide +kernel) i hi


private theorem block75 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9600+i)) w = 9600+i :=
  block_witness 9600
    [604424, 571782, 21701, 622, 679, 21729, 695329, 22250529,
      19341570, 18297026, 694434, 19906, 21730, 695361, 635203, 636134,
      20356289, 651401249, 22221890, 17899, 572769, 18328609, 20326498, 20356290,
      19278148, 18296069, 585474209, 572770, 18328641, 694435, 19907, 21731,
      695393, 22252577, 712082465, 18328642, 693413, 665861, 637026, 695394,
      604484, 19343489, 20356291, 651401313, 22189218, 21307554, 572771, 506283,
      539076, 17250433, 570791, 635204, 20326529, 650448929, 18328674, 16201058,
      17250434, 637027, 695395, 635175, 20325601, 21242117, 679747745, 22189219,
      21307555, 20384866, 694436, 19908, 21732, 695425, 22253601, 712115233,
      666821, 21338273, 20839, 666849, 695426, 22253633, 20326531, 20356292,
      21338274, 18295048, 666850, 572772, 18328705, 22252643, 665831, 21306593,
      15153509, 484912289, 21339202, 18328706, 18264357, 21702, 694465, 695427,
      22253665, 712117281, 682854466, 21338275, 569739, 694466, 634184, 603495,
      541000, 17312001, 21337253, 682792097, 18231650, 539077, 507334, 540040,
      635205, 20326561, 18265316, 20326532, 18296070, 571753, 18296097, 18920,
      605441, 19374113, 22253667, 20325604, 650419329, 18296098, 18297029, 605442]
    (by decide +kernel) i hi


private theorem block76 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9728+i)) w = 9728+i :=
  block_witness 9728
    [652, 20865, 667681, 637060, 695428, 22253697, 712118305, 19374146,
      20866, 667713, 17929, 573729, 18359329, 587498529, 636135, 20356321,
      667714, 21366849, 573730, 18359361, 20325574, 537996, 17215873, 17311974,
      21366850, 664840, 21274881, 20867, 667745, 18860, 603521, 19312673,
      618005537, 21274882, 21307557, 667746, 21367873, 603522, 605414, 19373249,
      17312004, 20356323, 651402337, 21367874, 570731, 680, 21761, 696353,
      22283297, 713065505, 553983171, 15153510, 18263394, 21762, 696385, 605444,
      603523, 19881, 636193, 20358177, 14071210, 696386, 22284353, 19374210,
      20868, 667777, 21368865, 20385924, 22253700, 22284354, 713099329, 666853,
      21763, 696417, 573732, 635206, 20326593, 650450977, 20356324, 21339298,
      696418, 507275, 16232801, 20326594, 636195, 20358241, 17279303, 18230632,
      22285378, 604456, 694469, 19910, 21734, 695489, 22255649, 712180769,
      18325768, 601451, 561, 17953, 574497, 18383905, 20326595, 20356294,
      19212618, 19246434, 17954, 574529, 18384929, 21764, 696449, 22286369,
      16168327, 517386465, 574530, 20840, 666881, 696450, 637123, 695491,
      22255713, 636196, 20358273, 666882, 21340225, 17955, 17869, 571809]
    (by decide +kernel) i hi


private theorem block77 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9856+i)) w = 9856+i :=
  block_witness 9856
    [667780, 21368961, 683806753, 633162, 20261185, 574562, 571810, 573733,
      696451, 22286433, 541031, 17312993, 554015777, 18385986, 666883, 21340257,
      603496, 19311873, 17312994, 20325606, 20358275, 651464801, 21340258, 21242119,
      574563, 571811, 603525, 637124, 695492, 22255745, 20261187, 16201992,
      18386018, 18297954, 17956, 574593, 18386977, 605415, 19373281, 619944993,
      588352578, 571784, 21765, 696481, 22287393, 696452, 22286465, 19278151,
      616900833, 18297090, 696482, 18891, 604513, 694470, 636197, 636167,
      20357345, 20358276, 22287426, 604514, 19344449, 574595, 19851, 635233,
      16908, 541057, 17313825, 19344450, 18297091, 696483, 635234, 539079,
      592, 18945, 606241, 19399713, 620790817, 22287458, 604515, 605446,
      18946, 606273, 19400737, 620823585, 651464835, 713198658, 19344482, 19374274,
      20870, 667841, 19911, 21735, 695521, 22256673, 19246437, 17957,
      574625, 18388001, 637154, 18947, 606305, 19401761, 20356326, 574626,
      473548, 15153537, 696484, 606306, 19401793, 22286468, 505261, 16168353,
      666885, 21340321, 664872, 667843, 21370977, 637155, 695523, 22256737,
      21340322, 682890305, 574627, 571813, 18298017, 20388962, 606307, 19401825]
    (by decide +kernel) i hi


private theorem block78 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (9984+i)) w = 9984+i :=
  block_witness 9984
    [541060, 17313921, 18388066, 18298018, 571754, 21766, 681, 21793,
      18948, 606337, 19402785, 21340323, 18296130, 696514, 21794, 697409,
      20810, 665921, 21309473, 681903137, 585476162, 22288450, 697410, 22317121,
      665922, 17930, 573761, 695524, 22256769, 712216609, 22317122, 574628,
      17900, 21795, 697441, 606339, 19402849, 17215818, 18297093, 696485,
      572802, 697442, 22318145, 665923, 21309537, 603466, 19310913, 22287522,
      604517, 573704, 604457, 637126, 573763, 539050, 17249601, 551987233,
      19344546, 18358530, 17958, 574657, 697443, 541061, 17313953, 17312007,
      17313924, 554045569, 574658, 18389057, 22318178, 18949, 21796, 697473,
      19882, 636225, 20359201, 666886, 20841, 666913, 697474, 22319169,
      636226, 20359233, 651495457, 21340354, 666914, 574659, 571814, 20871,
      667873, 573764, 18360449, 22256772, 574629, 18388129, 18298050, 667874,
      606371, 697475, 22319201, 636227, 20359265, 15153541, 21340355, 666915,
      604488, 603497, 19311905, 20359266, 17215879, 19310916, 617949313, 21341282,
      539080, 569740, 667875, 635208, 603527, 19312865, 618011681, 18388131,
      17250562, 18231682, 574660, 18389121, 19312866, 17313956, 20359267, 651496545]
    (by decide +kernel) i hi


private theorem block79 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10112+i)) w = 10112+i :=
  block_witness 10112
    [19341576, 18296133, 696517, 21797, 21767, 696545, 697476, 22319233,
      636228, 20359297, 22288546, 697506, 696546, 15855, 507361, 16235553,
      636199, 20358369, 651467809, 572776, 18328833, 507362, 573765, 667876,
      541062, 17313985, 554047521, 18328834, 18388132, 572805, 697507, 696547,
      18950, 606401, 19404833, 20359299, 22287525, 18329762, 22320226, 22289506,
      606402, 19404865, 19310917, 20358371, 651467873, 19344549, 18328835, 19342629,
      667846, 21371073, 637158, 695526, 22256833, 712218657, 586522722, 574661,
      18389153, 17959, 574689, 606403, 19404897, 620956705, 651497571, 18389154,
      15153542, 574690, 606373, 697508, 696548, 636229, 20359329, 651498529,
      20359300, 666917, 666887, 664873, 21275937, 507364, 634186, 20293953,
      541002, 17312065, 506315, 16202081, 574691, 653, 20897, 668705,
      21398561, 18388133, 16202082, 518466625, 18390114, 20898, 21798, 18922,
      605505, 19376161, 620037153, 651497603, 21341347, 668738, 697538, 16878,
      540097, 17283105, 538028, 17216897, 550940705, 21399618, 602475, 540098,
      20899, 668769, 18861, 603553, 19313697, 18296104, 19279202, 605448,
      668770, 697539, 623, 19937, 637985, 20415521, 653296673, 19374338]
    (by decide +kernel) i hi


private theorem block80 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10240+i)) w = 10240+i :=
  block_witness 10240
    [20872, 667905, 19938, 638017, 20416545, 17216899, 550940769, 619978818,
      667906, 21372993, 638018, 668771, 541033, 603555, 19313761, 618040353,
      21372994, 683935809, 574662, 18389185, 17313058, 682, 21825, 698401,
      22348833, 21274888, 18389186, 667907, 21373025, 21826, 698433, 18951,
      606433, 19405857, 620987425, 21373026, 666918, 698434, 507307, 606434,
      19405889, 620988449, 17216900, 550940801, 21341378, 21768, 696577, 667878,
      21827, 698465, 603556, 19313793, 18389157, 696578, 574693, 18390177,
      698466, 636200, 19940, 638081, 20418593, 22290498, 18390178, 21341379,
      18892, 604545, 638082, 570794, 18265409, 16168359, 21341349, 21340389,
      604546, 539081, 17250593, 19852, 635265, 20328481, 650511393, 571755,
      18296161, 17250594, 20901, 668833, 21402657, 21828, 698497, 22351905,
      715260961, 19342600, 668834, 20842, 19913, 21799, 697569, 606436,
      19405953, 19246440, 17960, 574721, 17931, 573793, 635267, 665927,
      21309665, 681909281, 574722, 18391105, 573794, 668835, 21402721, 603557,
      698499, 22351969, 18391106, 666888, 21340417, 21402722, 666947, 19941,
      638113, 20419617, 638084, 20418689, 653398049, 574723, 571816, 638114]
    (by decide +kernel) i hi


private theorem block81 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10368+i)) w = 10368+i :=
  block_witness 10368
    [604548, 19345537, 20418690, 18265412, 19310919, 18391138, 18298114, 20419650,
      19345538, 17250596, 19313827, 635268, 20328577, 650514465, 21340419, 18296164,
      19311880, 574694, 21829, 19883, 636257, 16909, 541089, 17314849,
      18391139, 18390210, 698530, 636258, 637220, 541090, 17314881, 636231,
      20359393, 17870, 571841, 666919, 573796, 18361473, 20328579, 20359394,
      17312070, 571842, 696581, 22290593, 18361474, 20902, 668865, 21403681,
      541091, 17314913, 22290594, 604520, 19344641, 668866, 697542, 638116,
      20419713, 653430817, 20359395, 19344642, 571843, 604549, 635240, 540102,
      541064, 17314049, 17216902, 550940865, 18298978, 19345570, 20327682, 17283266,
      18952, 606465, 603558, 19313857, 18296165, 585477281, 19344643, 668837,
      606466, 19406913, 19942, 638145, 20420641, 541092, 17314945, 21402786,
      666949, 20873, 667937, 696551, 22289633, 17314946, 554078273, 574725,
      18391201, 667938, 21374017, 606467, 507367, 16235745, 519543841, 18391202,
      15153544, 21374018, 21402787, 19406946, 16235746, 21830, 698561, 22353953,
      17314947, 554078305, 21275912, 21342371, 667939, 17901, 572833, 606438,
      19406017, 620992545, 18391203, 18298117, 21374050, 572834, 507338, 16234817]
    (by decide +kernel) i hi


private theorem block82 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10496+i)) w = 10496+i :=
  block_witness 10496
    [17314052, 16168330, 517386561, 585539746, 18296136, 696582, 21800, 697601,
      698563, 22354017, 19313860, 618043521, 585476354, 22290626, 697602, 698533,
      572835, 506285, 638148, 20420737, 14071212, 17314948, 22323266, 22353058,
      604550, 667940, 21374081, 541034, 17313089, 554018849, 571845, 18299041,
      572808, 697603, 540043, 635270, 20328641, 20293959, 18299042, 22290597,
      18329858, 22323298, 18923, 605537, 20903, 668897, 21404705, 684950561,
      19344645, 18358536, 605538, 666950, 668898, 572836, 605511, 19376353,
      620043297, 18299043, 574726, 17961, 574753, 18392097, 540103, 17283297,
      19278154, 17216903, 18391234, 574754, 18392129, 605539, 697604, 668899,
      636232, 603559, 19313889, 18392130, 666920, 21341441, 22323330, 638149,
      604490, 19943, 638177, 20421665, 21341442, 18391235, 574755, 667911,
      539082, 638178, 20421697, 635210, 20326721, 650455073, 18392162, 506316,
      683, 21857, 699425, 22381601, 19313891, 618044513, 588549186, 16202114,
      21858, 699457, 605540, 19914, 21831, 698593, 22354977, 715359265,
      699458, 22382657, 572837, 637250, 698594, 22355009, 606439, 19406049,
      22382658, 571846, 18299073, 21859, 699489, 22383649, 19406050, 620993601]
    (by decide +kernel) i hi


private theorem block83 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10624+i)) w = 10624+i :=
  block_witness 10624
    [716245058, 18299074, 22290629, 699490, 696583, 668870, 637251, 698595,
      22355041, 19313892, 18230635, 22383682, 604521, 507368, 570795, 18265441,
      19343684, 638180, 20421761, 18328840, 19344674, 16235778, 699491, 604551,
      22, 705, 22561, 721953, 23102497, 18329861, 22383714, 19345634,
      706, 22593, 722977, 23135265, 740328481, 586555554, 20843, 666977,
      22594, 723009, 638150, 637252, 698596, 22355073, 666978, 21343297,
      723010, 667942, 666951, 707, 22625, 724001, 23168033, 18391237,
      574757, 574727, 18391265, 22626, 724033, 23169057, 21309671, 538029,
      17216929, 666979, 21343329, 724034, 23169089, 698566, 22354113, 17216930,
      550941761, 21343330, 21340423, 23169090, 21374147, 572838, 22627, 724065,
      23170081, 20421764, 16202088, 18392227, 18391267, 20904, 668929, 21405729,
      708, 22657, 725025, 23200801, 571787, 21861, 699553, 21801,
      22658, 725057, 23201825, 742458401, 18297186, 699554, 666980, 697634,
      20874, 667969, 636263, 20360417, 541095, 17315041, 21343362, 22324290,
      667970, 17932, 573825, 22659, 725089, 23202849, 18299077, 18297187,
      654, 593, 18977, 607265, 19432481, 17215882, 550908225, 17216932]
    (by decide +kernel) i hi


private theorem block84 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10752+i)) w = 10752+i :=
  block_witness 10752
    [20930, 18978, 607297, 667971, 668902, 603530, 19312961, 17315043,
      669762, 607298, 19433537, 21375074, 573827, 539052, 725091, 23202913,
      21432386, 19433538, 18391238, 20931, 18979, 709, 22689, 726049,
      22660, 725121, 23203873, 669794, 607330, 22690, 726081, 697636,
      19884, 636289, 20361249, 666981, 21343393, 726082, 23234625, 22324354,
      636290, 638182, 20421825, 21343394, 17315044, 696584, 669795, 607331,
      22691, 726113, 23235617, 725123, 23203937, 22290690, 21433442, 19434594,
      20932, 18980, 607361, 636291, 20361313, 651562017, 21343395, 682988641,
      669826, 607362, 19435585, 637254, 698598, 22355137, 715364385, 554081411,
      21434434, 507339, 17962, 574785, 572839, 18330849, 23203939, 18296168,
      585477377, 16234850, 574786, 669827, 607363, 22692, 726145, 23236641,
      725124, 23203969, 699557, 666952, 697637, 726146, 16879, 540129,
      636292, 20361345, 574728, 18391297, 573800, 574787, 540130, 17284161,
      20361346, 20421828, 18391298, 20261194, 18361602, 18393186, 573829, 18362529,
      710, 22721, 727073, 23266337, 744522785, 20933, 18981, 607393,
      22722, 727105, 23267361, 20361347, 651563105, 669858, 607394, 19436609]
    (by decide +kernel) i hi


private theorem block85 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (10880+i)) w = 10880+i :=
  block_witness 10880
    [727106, 605543, 19377377, 668903, 21404897, 21435458, 19436610, 621971521,
      23267394, 19377378, 574788, 22723, 727137, 23268385, 15153515, 484912481,
      669859, 607395, 22693, 726177, 23237665, 726148, 23236737, 17216934,
      21435490, 19436642, 726178, 604522, 19344705, 636293, 540132, 17284225,
      20361348, 571848, 18299137, 539083, 17250657, 20361378, 727139, 23268449,
      638183, 20421857, 22290693, 17250658, 19436643, 726179, 20905, 668961,
      22724, 727169, 23269409, 19344648, 18297190, 669860, 19915, 21863,
      16910, 541121, 17315873, 554107937, 18299139, 21435522, 637282, 699618,
      541122, 17315905, 637255, 698599, 22355169, 715365409, 572779, 574789,
      606472, 668963, 21406817, 624, 19969, 639009, 20448289, 18393250,
      20934, 18982, 607425, 19970, 639041, 20449313, 16168362, 22385829,
      669890, 607426, 19437633, 639042, 20449345, 20392163, 22355171, 18391301,
      473550, 15153601, 18393251, 20449346, 21406819, 17249670, 19971, 639073,
      20450337, 14071213, 450278817, 669891, 607427, 684, 21889, 711,
      22753, 728097, 669861, 607397, 19436705, 21890, 700481, 22754,
      728129, 23300129, 21435554, 19436706, 621974593, 700482, 22415425, 728130]
    (by decide +kernel) i hi


private theorem block86 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11008+i)) w = 11008+i :=
  block_witness 11008
    [23300161, 639075, 20450401, 22355172, 715365505, 22415426, 697608, 22323457,
      21891, 700513, 22755, 19972, 639105, 20451361, 22323458, 726181,
      700514, 607428, 728162, 639106, 20451393, 19310922, 17216935, 23237794,
      17902, 572865, 18331681, 570796, 18265473, 17249610, 18299141, 585572513,
      572866, 18331713, 574790, 700515, 635273, 728163, 639107, 20451425,
      18331714, 586614849, 605544, 668965, 668935, 21892, 700545, 22756,
      728193, 23302177, 19377410, 20875, 668001, 700546, 540134, 728194,
      23302209, 745670689, 18391302, 668002, 21376065, 573801, 18361633, 667975,
      21375201, 20451427, 654445665, 21376066, 18393253, 18361634, 21406883, 21375202,
      19973, 639137, 728195, 639108, 20451457, 669893, 668003, 20935,
      18983, 607457, 19438625, 20451458, 654446657, 21436578, 21376098, 669922,
      607458, 19438657, 21375203, 18265476, 19312967, 15153605, 484915361, 21437506,
      21864, 699649, 22388769, 639139, 20452449, 23302243, 20451459, 654446689,
      699650, 571788, 21893, 700577, 22757, 728225, 541097, 728196,
      23302273, 18297218, 700578, 668004, 728226, 507370, 16235841, 636295,
      20361441, 18299142, 571849, 699651, 22388833, 16235842, 20452451, 20361442]
    (by decide +kernel) i hi


private theorem block87 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11136+i)) w = 11136+i :=
  block_witness 11136
    [20421862, 653499585, 18299170, 22388834, 18297219, 700579, 668966, 728227,
      639140, 20452481, 23302275, 20451460, 23237797, 22418530, 637286, 669924,
      607460, 19438721, 20361443, 651566177, 19246443, 17963, 574817, 18394145,
      712, 22785, 729121, 23331873, 746619937, 574818, 18394177, 18393285,
      22786, 729153, 23332897, 19974, 639169, 20453409, 666984, 21343489,
      729154, 607430, 700580, 639170, 728228, 23303297, 21343490, 23302276,
      574819, 571819, 667945, 22787, 729185, 540135, 17284321, 20361444,
      18394210, 18298210, 21374242, 729186, 23333953, 20906, 668993, 21407777,
      685048865, 21343491, 682991713, 23333954, 19437763, 21894, 17933, 22758,
      728257, 23304225, 21436581, 18394211, 669925, 700610, 573858, 728258,
      23304257, 745736225, 17216906, 550940993, 21437602, 574820, 507340, 16234881,
      22788, 729217, 603562, 19313985, 18297192, 699653, 22388897, 697640,
      729218, 573859, 19946, 638273, 20424737, 22388898, 604523, 700581,
      667976, 728229, 638274, 20424769, 23303300, 745705601, 19344738, 22418594,
      572870, 573832, 18362625, 729219, 23335009, 19885, 636321, 20362273,
      20936, 18984, 607489, 18955, 606561, 21834, 698689, 22358049]
    (by decide +kernel) i hi


private theorem block88 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11264+i)) w = 11264+i :=
  block_witness 11264
    [669954, 607490, 19439681, 606562, 19409985, 698690, 573860, 728260,
      23304321, 19439682, 622069825, 668006, 21376193, 637287, 699623, 541127,
      636323, 20362337, 574821, 669955, 607491, 22789, 729249, 23335969,
      698691, 22358113, 18394274, 21438562, 19439714, 729250, 23336001, 22324484,
      639173, 20453537, 19975, 639201, 20454433, 23336002, 21376195, 669926,
      607462, 19438785, 639202, 20454465, 654542881, 18394275, 21438563, 21437634,
      729251, 23336033, 20454466, 635274, 20328769, 636324, 20362369, 15153607,
      18894, 21865, 699681, 606564, 19410049, 639203, 20454497, 654543905,
      604610, 699682, 700613, 19916, 21895, 700641, 22759, 728289,
      23305249, 22389826, 574792, 637314, 700642, 22420545, 728290, 23305281,
      20362371, 651595873, 18393346, 604611, 699683, 729252, 23336065, 19313989,
      20454499, 654543969, 22388901, 19347554, 22389858, 23336066, 637315, 700643,
      22420577, 728291, 639204, 20454529, 22418597, 18393347, 20394082, 22420578,
      19438788, 23305314, 20454530, 654544961, 717395106, 574822, 18394305, 655,
      20961, 713, 22817, 730145, 23364641, 669957, 607493, 20962,
      670785, 22818, 730177, 639174, 20453569, 541098, 17315137, 670786]
    (by decide +kernel) i hi


private theorem block89 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11392+i)) w = 11392+i :=
  block_witness 11392
    [21465153, 730178, 23365697, 637316, 700644, 22420609, 728292, 23305345,
      18394307, 571850, 20963, 670817, 22819, 730209, 23366689, 18394277,
      21438627, 18299202, 670818, 21466177, 730210, 668998, 21407937, 685053985,
      17315139, 554084449, 21466178, 19344712, 23366722, 700614, 573862, 639205,
      20454561, 23305347, 20454532, 17250664, 18299203, 670819, 669927, 730211,
      23366753, 747736097, 654545026, 552021250, 585574498, 21466210, 668968, 20964,
      670849, 22820, 730241, 23367713, 747766817, 604613, 699685, 670850,
      541128, 730242, 638278, 20424897, 653596705, 19347618, 22389922, 21467202,
      20876, 668033, 685, 21921, 701473, 22447137, 23305348, 18393349,
      668034, 21377089, 21922, 19976, 639233, 636326, 20362433, 651597857,
      669958, 20937, 18985, 607521, 19440673, 698694, 22358209, 715462689,
      21438658, 669986, 607522, 668035, 21377121, 21923, 701537, 22449185,
      15153608, 21439554, 19440706, 21377122, 684067905, 701538, 639235, 20455521,
      20362435, 651597921, 18394309, 21438659, 20965, 21896, 22821, 22791,
      729313, 730244, 23367809, 19439781, 670882, 700674, 730274, 729314,
      701539, 636297, 639206, 20454593, 21468226, 22421570, 23368770, 23338050]
    (by decide +kernel) i hi


private theorem block90 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11520+i)) w = 11520+i :=
  block_witness 11520
    [668036, 21377153, 21924, 701569, 22450209, 16202091, 18299205, 670883,
      20907, 669025, 701570, 639236, 20455553, 20362436, 651597953, 21468258,
      669026, 669988, 607524, 19440769, 668999, 21407969, 685055009, 686984258,
      572872, 18331905, 540107, 637318, 700646, 701571, 728294, 23305409,
      18331906, 19279211, 17964, 574849, 18395169, 603563, 19314017, 618048545,
      586620994, 616934754, 574850, 18395201, 670884, 19947, 638305, 16911,
      541153, 17316897, 18395202, 668008, 21376257, 638306, 20425793, 541154,
      17316929, 638279, 20424929, 21376258, 684040257, 574851, 571820, 21925,
      701601, 22451233, 701572, 22450305, 718409761, 18395234, 18298242, 20966,
      21866, 22822, 730305, 23369761, 636327, 20362465, 669989, 670914,
      699714, 730306, 606567, 637258, 698695, 22358241, 21439650, 506318,
      16202177, 23369794, 701603, 22451297, 22358242, 22450307, 23305412, 16202178,
      699656, 22388993, 670915, 699715, 730307, 23369825, 17316071, 20362467,
      22388994, 670885, 700677, 730277, 729317, 638308, 20425857, 541156,
      17316993, 21468322, 22421666, 604555, 19345761, 20425858, 20361509, 17316994,
      554143809, 639207, 20454625, 19345762, 17250665, 21469283, 635275, 701604]
    (by decide +kernel) i hi


private theorem block91 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11648+i)) w = 11648+i :=
  block_witness 11648
    [714, 22849, 731169, 23397409, 21468323, 669029, 21408929, 670916,
      22850, 731201, 23398433, 748749857, 20362468, 21408930, 666986, 17903,
      594, 19009, 608289, 19465249, 20454627, 574824, 18394369, 572898,
      19010, 608321, 21926, 22851, 731233, 728295, 23305441, 574853,
      608322, 19466305, 701634, 731234, 19977, 639265, 20456481, 18395298,
      19466306, 669990, 572899, 19011, 608353, 19467297, 16168364, 17316996,
      18394371, 21439682, 18332770, 608354, 19467329, 701635, 731235, 23399521,
      23305443, 20454628, 18395299, 19467330, 701605, 669000, 21408001, 639267,
      22852, 731265, 23400481, 748815393, 670917, 699717, 20967, 670945,
      22823, 730337, 23370785, 21439653, 21469346, 22390946, 670946, 572900,
      19012, 608385, 19468321, 622986273, 571851, 18299233, 21470274, 18332802,
      608386, 573834, 701636, 731267, 23400545, 23305444, 745774209, 21469347,
      20938, 18986, 607553, 730339, 639268, 20456577, 21468325, 22421669,
      670018, 17934, 573889, 608387, 19468385, 19312970, 618015041, 18299235,
      21440578, 573890, 18364481, 19468386, 18362691, 636328, 20362497, 651599905,
      669960, 607496, 574854, 670019, 625, 20001, 640033, 20481057]
    (by decide +kernel) i hi


private theorem block92 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11776+i)) w = 11776+i :=
  block_witness 11776
    [731268, 23400577, 18395330, 21440610, 20002, 640065, 670948, 541158,
      730340, 23370881, 747868193, 21343557, 640066, 19013, 608417, 19469345,
      608388, 19468417, 18394373, 21438723, 20482114, 608418, 19469377, 20003,
      19917, 21927, 701665, 22453281, 18395301, 19469378, 623020097, 640098,
      637346, 701666, 639239, 20455649, 20456580, 654610561, 21439685, 20483138,
      608419, 573892, 18364545, 19468419, 22358246, 715463873, 686069922, 16202182,
      19469410, 18364546, 640099, 637347, 701667, 22453345, 718507041, 518469826,
      604616, 699688, 22390017, 20395106, 20004, 640129, 20484129, 655492129,
      19347714, 22390018, 22390949, 670949, 640130, 730341, 729319, 23338209,
      23370884, 747868289, 18393352, 21470370, 20484162, 608420, 19469441, 22453347,
      19468420, 18299237, 585575585, 19347715, 22390019, 19469442, 18362693, 640131,
      22854, 731329, 23402529, 748880929, 716480610, 670021, 607557, 669031,
      731330, 23402561, 20455652, 654580865, 654610564, 21440674, 573893, 572902,
      19014, 608449, 19470369, 21407975, 685055201, 18394374, 574825, 20968,
      670977, 22824, 730369, 731331, 23402593, 21438725, 18394402, 670978,
      21471297, 20005, 640161, 20485153, 640132, 20484225, 655495201, 21471298]
    (by decide +kernel) i hi


private theorem block93 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (11904+i)) w = 11904+i :=
  block_witness 11904
    [687081537, 640162, 20485185, 608451, 638311, 20425953, 541159, 17317089,
      554146849, 20485186, 670979, 21471329, 730371, 23371873, 17317090, 554146881,
      20424935, 653597921, 21471330, 21867, 699745, 20908, 669057, 21409825,
      731332, 23402625, 748884001, 699746, 22391873, 669058, 670950, 699719,
      730342, 23370945, 747870241, 22391874, 716539969, 21409858, 21470402, 540108,
      608452, 19470465, 20392263, 22358247, 18299238, 585575617, 699747, 18926,
      605633, 730372, 603564, 19978, 639297, 20457505, 22391906, 605634,
      670022, 640164, 19948, 638337, 20426785, 653657121, 716540994, 19380290,
      668040, 573894, 21928, 701697, 22454305, 718537761, 17317092, 554146945,
      21377282, 18364610, 701698, 715, 22881, 732193, 639299, 20457569,
      21438726, 669992, 607528, 22882, 20006, 21898, 700737, 22855,
      731361, 666987, 21343585, 732226, 640194, 700738, 22423617, 731362,
      23403585, 21343586, 682994753, 23431234, 20486210, 686, 21953, 19015,
      608481, 19471393, 623084577, 18394405, 670981, 21954, 702529, 608482,
      700739, 701670, 731363, 639300, 20457601, 702530, 640165, 17965,
      574881, 18396193, 638340, 639271, 20456673, 22480962, 20485282, 574882]
    (by decide +kernel) i hi


private theorem block94 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12032+i)) w = 12032+i :=
  block_witness 12032
    [21955, 702561, 608483, 19471457, 623086625, 719390786, 655529026, 18396226,
      702562, 22481985, 19471458, 22884, 732289, 23433249, 20457603, 18297195,
      699749, 604617, 574883, 732290, 640196, 700740, 22423681, 731364,
      23403649, 19347746, 18396258, 702563, 637321, 670951, 21470433, 730343,
      23370977, 747871265, 574856, 18395393, 573835, 21956, 702593, 608484,
      19471489, 623087649, 18395394, 20939, 18987, 607585, 19442721, 541160,
      639301, 20457633, 23403651, 670050, 607586, 19442753, 22482019, 574884,
      607559, 19441889, 23370979, 21441602, 19442754, 18395395, 18364613, 701701,
      656, 20993, 671777, 21496865, 687899681, 588652642, 670051, 607587,
      20994, 671809, 22825, 730401, 23372833, 747930657, 21441634, 19442786,
      671810, 640197, 730402, 20007, 640225, 541100, 17315201, 23403652,
      21497922, 20486306, 23372866, 20995, 671841, 18957, 606625, 19412001,
      22389000, 571852, 21957, 702625, 608485, 606626, 19412033, 19471492,
      623087745, 18299266, 702626, 670052, 607588, 669062, 640227, 637351,
      701671, 22453473, 22484034, 21441666, 574885, 18396321, 671843, 21498977,
      606627, 19412065, 621186081, 686133314, 18396322, 702627, 22484065, 19471523]
    (by decide +kernel) i hi


private theorem block95 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12160+i)) w = 12160+i :=
  block_witness 12160
    [20996, 671873, 21499937, 16168365, 517387681, 22484066, 21441667, 23,
      737, 23585, 754721, 639302, 20457665, 22391973, 19347749, 738,
      23617, 755745, 638342, 640228, 20487297, 17315204, 554086529, 23618,
      755777, 668041, 701702, 21929, 701729, 606628, 19412097, 755778,
      24184897, 21377314, 739, 23649, 756769, 669002, 21408065, 24184898,
      670053, 607589, 23650, 756801, 640198, 700742, 573866, 731366,
      23403713, 19442850, 756802, 24217665, 20486338, 572844, 701731, 22455393,
      19412099, 621187169, 24217666, 774965313, 22454437, 23651, 756833, 608486,
      671876, 21500033, 19313994, 21441699, 19442851, 756834, 670983, 740,
      23681, 757793, 638282, 20425025, 653600801, 24218690, 507342, 23682,
      757825, 24250401, 20425026, 20487300, 18299240, 585575681, 16234946, 757826,
      756835, 24218721, 606629, 701732, 22455425, 636330, 20362561, 702629,
      670024, 607560, 23683, 757857, 24251425, 698698, 22358337, 22484130,
      21440770, 573896, 757858, 541131, 669063, 21410017, 18363716, 23403716,
      748918913, 18364674, 24251458, 17316194, 21410018, 19412131, 22455427, 23370982,
      20362563, 19439880, 22484131, 574857, 20008, 640257, 19979, 639329]
    (by decide +kernel) i hi


private theorem block96 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12288+i)) w = 12288+i :=
  block_witness 12288
    [16912, 541185, 17317921, 670054, 741, 23713, 758817, 23684,
      757889, 24252449, 639303, 20457697, 23714, 758849, 24283169, 757890,
      24252481, 638343, 20426977, 15153611, 758850, 24283201, 18395427, 640259,
      20998, 671937, 21501985, 541187, 17317985, 20362564, 21441731, 23715,
      21899, 700769, 22887, 732385, 23436321, 20457699, 19442853, 758882,
      700770, 22424641, 732386, 640230, 700743, 22423777, 731367, 23403745,
      22424642, 717588545, 23436354, 671939, 21502049, 606630, 19412161, 621189153,
      19347720, 18299270, 758883, 19918, 21959, 702689, 639332, 20458625,
      541188, 17318017, 24284258, 637378, 23716, 758913, 24285217, 757892,
      24252545, 23403747, 20457700, 572875, 758914, 24285249, 574887, 18396385,
      19412163, 20426980, 20456679, 18332002, 24285250, 24284259, 637379, 20970,
      716, 22913, 733217, 23462945, 22484133, 21440773, 20396130, 742,
      23745, 759841, 732388, 23436417, 749965345, 17315146, 668011, 23746,
      759873, 19017, 20909, 669089, 21410849, 685147169, 21376354, 759874,
      24315969, 608546, 669090, 22915, 733281, 23464993, 23370983, 24315970,
      18395429, 640261, 23747, 759905, 702692, 541189, 17318049, 17216940]
    (by decide +kernel) i hi


private theorem block97 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12416+i)) w = 12416+i :=
  block_witness 12416
    [17318020, 23717, 758945, 607591, 608547, 669091, 21410913, 603565,
      19314081, 758946, 24286273, 19442914, 19473506, 21410914, 733283, 19949,
      638369, 20427809, 653689889, 699752, 22392065, 759907, 24317025, 20999,
      22916, 733313, 23466017, 22392066, 758947, 700773, 22424737, 23748,
      759937, 730407, 23373025, 747936801, 24286306, 22424738, 21376356, 759938,
      668042, 608548, 21930, 701761, 22456353, 18299241, 22392067, 605640,
      19380481, 573836, 701762, 733315, 606631, 19412193, 621190177, 19380482,
      20940, 18988, 607617, 19443745, 19412194, 17318052, 554177665, 620175426,
      670082, 607618, 701704, 22454529, 19473539, 701763, 22456417, 19314084,
      574827, 18394465, 22454530, 22888, 732417, 23437345, 23466083, 638372,
      20427905, 21439752, 19440904, 732418, 607619, 22917, 733345, 671972,
      733316, 23466113, 750915617, 23437378, 23749, 759969, 743, 23777,
      760865, 24347681, 20457702, 18394467, 759970, 21960, 23778, 760897,
      24348705, 19473540, 701764, 22456449, 24319042, 702722, 760898, 24348737,
      733347, 637353, 701735, 22455521, 19412196, 22487106, 24348738, 759971,
      670084, 23779, 760929, 24349729, 21408071, 685058273, 758949, 24286369]
    (by decide +kernel) i hi


private theorem block98 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12544+i)) w = 12544+i :=
  block_witness 12544
    [702723, 760930, 24349761, 20487366, 19314085, 22456451, 24286370, 777163841,
      22487138, 24349762, 574858, 732420, 638373, 20427937, 653693985, 20427908,
      22392069, 19347752, 18395458, 637382, 760931, 733348, 23467137, 541162,
      17317185, 24286371, 17966, 574913, 759972, 24319105, 23780, 760961,
      24350753, 20425031, 574914, 18397249, 24319106, 702724, 18927, 605665,
      636331, 20362593, 541101, 670056, 607592, 19442945, 605666, 671046,
      22918, 733377, 23468065, 21441794, 19442946, 574915, 607621, 23750,
      760001, 760963, 24350817, 20392266, 22358343, 18397282, 19443874, 760002,
      21000, 672001, 669094, 21411009, 685152289, 17315235, 21441795, 24320066,
      672002, 21504065, 730408, 733379, 23468129, 750980129, 686137442, 778242114,
      21504066, 19443875, 760003, 640263, 20488417, 639335, 20458721, 541191,
      17318113, 759973, 574916, 23781, 687, 21985, 703521, 22512673,
      720405537, 24319138, 702725, 760994, 21986, 703553, 605668, 638374,
      22858, 731457, 23406625, 604619, 703554, 22513729, 669065, 671974,
      731458, 23406657, 17318115, 19347810, 22513730, 18397315, 760995, 21987,
      19018, 608577, 19474465, 24286373, 777163937, 22487203, 24351842, 703586]
    (by decide +kernel) i hi


private theorem block99 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12672+i)) w = 12672+i :=
  block_witness 12672
    [18958, 606657, 701766, 731459, 23406689, 23403751, 19347811, 744,
      23809, 761889, 572845, 19980, 639361, 20459553, 654705697, 23810,
      761921, 607622, 703587, 626, 20033, 641057, 20513825, 761922,
      24381505, 19443906, 22514786, 20034, 21988, 703617, 22515745, 24381506,
      18394470, 588623041, 23811, 761953, 22889, 732449, 639363, 20459617,
      731460, 23406721, 761954, 24382529, 732450, 21900, 20035, 22919,
      733409, 23469089, 24382530, 19443877, 760005, 700802, 23782, 761025,
      608580, 19474561, 623185953, 622204066, 24320162, 761955, 21961, 702753,
      606660, 669095, 21411041, 23406723, 749015137, 24382562, 702754, 23812,
      761985, 641123, 733411, 639364, 20459649, 654708769, 22488130, 761986,
      574889, 761027, 24352865, 20036, 641153, 20516897, 24319141, 24383554,
      760997, 21989, 703649, 641154, 703620, 22515841, 19314087, 22487205,
      24351906, 703650, 761987, 24383585, 20010, 640321, 638375, 20428001,
      23406724, 22516802, 24383586, 18396451, 640322, 700804, 641155, 733412,
      23469185, 751013921, 574918, 668043, 703651, 21931, 701793, 22457377,
      19474564, 623186049, 18397378, 21377378, 640264, 701794, 702756, 640323]
    (by decide +kernel) i hi


private theorem block100 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12800+i)) w = 12800+i :=
  block_witness 12800
    [541192, 701767, 22456545, 21441798, 23813, 762017, 24384545, 761988,
      639365, 20459681, 23469187, 20459652, 762018, 24384577, 21377379, 760006,
      20037, 641185, 20517921, 641156, 20516993, 656543777, 684076130, 24320194,
      641186, 21001, 672033, 21505057, 22456547, 718609505, 686137539, 762019,
      700776, 672034, 732423, 730409, 640324, 20490369, 20428004, 24384610,
      22424834, 21505090, 700805, 641187, 733413, 717, 22945, 734241,
      23495713, 24320165, 22425762, 761029, 21990, 22946, 734273, 23496737,
      751895585, 778245282, 24384611, 702757, 703682, 734274, 23496769, 20490371,
      731462, 23406785, 749017121, 22488226, 762020, 507374, 16235969, 23469219,
      22947, 734305, 23497761, 18332008, 24384642, 16235970, 24352931, 703683,
      734306, 23497793, 751929377, 20516996, 17216941, 574859, 703653, 671048,
      22920, 733441, 23470113, 23406787, 749017185, 18395490, 22516898, 23814,
      745, 23841, 762913, 734307, 23497825, 751930401, 21376360, 762050,
      23842, 762945, 669096, 20038, 641217, 22948, 734337, 23498785,
      762946, 657, 21025, 672801, 703684, 734338, 23498817, 751962145,
      24414274, 21026, 672833, 23843, 762977, 605671, 19381473, 20362599]
    (by decide +kernel) i hi


private theorem block101 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (12928+i)) w = 12928+i :=
  block_witness 12928
    [23406788, 672834, 21530689, 762978, 24415297, 700806, 641219, 733414,
      734339, 23498849, 16202187, 24415298, 21027, 20941, 18989, 607649,
      19444769, 622232609, 518469986, 22392072, 672866, 670114, 607650, 672007,
      733444, 23470209, 19314058, 639306, 20457793, 21443650, 19444802, 762052,
      23844, 763009, 638346, 20427073, 653666337, 686196802, 19345771, 672867,
      763010, 607651, 22949, 734369, 23499809, 734340, 23498881, 21531746,
      24416322, 21028, 19950, 21991, 703713, 636332, 20362625, 651604001,
      670088, 672898, 638402, 703714, 640326, 700746, 22423873, 731463,
      23406817, 21532738, 572907, 19019, 608609, 734371, 23499873, 23406818,
      23498883, 751964257, 18333026, 608610, 672899, 21962, 702785, 608583,
      19474657, 623189025, 18395493, 19475522, 21532770, 702786, 22489153, 606663,
      19413217, 541193, 17318177, 20457796, 762053, 23845, 23815, 762081,
      763012, 24416385, 639367, 20459745, 24385698, 763042, 762082, 24386625,
      702787, 22489185, 20039, 641249, 20519969, 24417346, 21029, 672929,
      21533729, 672900, 641250, 703716, 22518913, 20362628, 672930, 21533761,
      763043, 762083, 24386657, 732455, 23438561, 20459747, 21533762, 23406820]
    (by decide +kernel) i hi


private theorem block102 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13056+i)) w = 13056+i :=
  block_witness 13056
    [24417378, 24386658, 18333028, 608612, 700807, 22950, 734401, 23500833,
      752026657, 672931, 670117, 607653, 703686, 734402, 23500865, 19474660,
      623189121, 21533794, 21443746, 670058, 637385, 702759, 22488289, 19413220,
      20457797, 17318180, 574920, 18397441, 573899, 763044, 762084, 24386689,
      734403, 23500897, 18397442, 588718145, 18364770, 24417410, 605672, 734373,
      21002, 672065, 641252, 20520065, 19442952, 18395494, 672932, 20011,
      640353, 22921, 733473, 23471137, 751076385, 18397443, 21533826, 640354,
      23846, 763073, 24418337, 640327, 20490465, 20428007, 653696225, 20491330,
      763074, 24418369, 608553, 672067, 21506145, 734404, 23500929, 752029729,
      24418370, 21030, 672961, 637355, 733475, 541133, 17316257, 554120225,
      781387842, 672962, 21534785, 763075, 24418401, 17316258, 20490467, 17318151,
      22456551, 571854, 763045, 762085, 21992, 703745, 22519841, 20459749,
      19981, 639393, 20460577, 24386722, 703746, 670118, 607654, 641253,
      639394, 20460609, 20520068, 672933, 21533857, 21443778, 19444930, 746,
      23873, 763937, 24445985, 21533858, 18299331, 24417443, 24386723, 23874,
      763969, 24447009, 20427078, 639395, 20460641, 654740513, 780375138, 763970]
    (by decide +kernel) i hi


private theorem block103 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13184+i)) w = 13184+i :=
  block_witness 13184
    [606664, 19413249, 21932, 701825, 22951, 734433, 23501857, 23816,
      762113, 672964, 23875, 764001, 734434, 23501889, 752060449, 762114,
      24387649, 17967, 574945, 20040, 641281, 20520993, 20460643, 24387650,
      780404801, 574946, 18398273, 641282, 703748, 701827, 22458465, 734435,
      639396, 20460673, 762115, 24387681, 732456, 764003, 24448097, 23501922,
      20460674, 654741569, 24387682, 21533860, 574947, 700808, 641283, 23876,
      764033, 24449057, 20425034, 653601089, 18398306, 763077, 762086, 23847,
      763105, 24419361, 23501923, 20460675, 654741601, 24418466, 702760, 763106,
      24419393, 21411079, 701828, 22458497, 734436, 23501953, 672965, 762116,
      21031, 672993, 764035, 24449121, 23501954, 22358346, 21534882, 24387714,
      672994, 574948, 763107, 641284, 20521089, 656674849, 18299333, 24417445,
      21535810, 703749, 22519969, 20521090, 22519940, 639397, 20460705, 23501955,
      20460676, 22519970, 605643, 672995, 670119, 607655, 639338, 20458817,
      541194, 17318209, 19380578, 21535842, 23877, 764065, 24450081, 764036,
      24449153, 782372897, 18397446, 574921, 764066, 701800, 22457601, 18959,
      606689, 19414049, 621249569, 18397474, 24450114, 22457602, 22891, 732513]
    (by decide +kernel) i hi


private theorem block104 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13312+i)) w = 13312+i :=
  block_witness 13312
    [672070, 734437, 23501985, 17318211, 762117, 24387745, 732514, 764067,
      672996, 733478, 703719, 22519009, 24387746, 780407873, 574949, 18398369,
      641285, 20521121, 606691, 19414113, 22423879, 717564129, 18398370, 16202188,
      21963, 702817, 608615, 19475681, 23501987, 20460708, 654742657, 24387747,
      702818, 672966, 21534913, 637386, 702791, 22489313, 20458820, 654682241,
      22490178, 21534914, 574891, 18396513, 764068, 688, 22017, 704545,
      22545441, 18299334, 18396514, 702819, 763109, 22018, 704577, 606692,
      639398, 20460737, 654743585, 22490210, 24419490, 704578, 732516, 671050,
      22922, 733505, 23472161, 21534885, 24387748, 672997, 21535905, 23878,
      22019, 704609, 22547489, 721519649, 780407938, 21535906, 22490211, 764098,
      718, 22977, 735265, 23528481, 752911393, 18395496, 22519973, 24451138,
      22978, 735297, 701830, 733507, 734438, 23502017, 670059, 762118,
      23848, 763137, 764099, 704611, 639369, 20459809, 21441890, 24387778,
      763138, 764069, 24450209, 22979, 20041, 22020, 704641, 22548513,
      24420418, 21032, 673025, 21003, 672097, 704642, 22548545, 638378,
      20428097, 673026, 21536833, 672098, 21507137, 732457, 23438625, 672071]
    (by decide +kernel) i hi


private theorem block105 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13440+i)) w = 13440+i :=
  block_witness 13440
    [733508, 23472257, 751112225, 21507138, 24450211, 23438626, 735331, 641315,
      704643, 22548577, 636333, 20362657, 673027, 670120, 672099, 763110,
      22980, 735361, 701770, 22456641, 21536866, 702821, 22490273, 702761,
      735362, 23531585, 22456642, 23472259, 23502020, 22490274, 21441892, 22488354,
      763140, 607626, 19444033, 22548579, 20459812, 20362659, 651605089, 21536867,
      24420482, 573900, 22021, 704673, 641316, 704644, 22548609, 721555489,
      20942, 18990, 607681, 672100, 21507201, 22548610, 721555521, 639399,
      670146, 607682, 747, 23905, 20012, 640385, 20492321, 20460770,
      21444674, 19445826, 23906, 764993, 640386, 704675, 23879, 764129,
      24452129, 782468129, 764994, 670147, 607683, 22981, 735393, 606694,
      735364, 23531649, 24479810, 21444706, 19445858, 23907, 765025, 640387,
      637356, 701831, 22458593, 734439, 23502049, 765026, 762119, 24387809,
      20395394, 764131, 24452193, 23502050, 752065601, 24480834, 24387810, 19445859,
      735395, 641317, 704676, 22549633, 20522116, 22548612, 673029, 21536929,
      765027, 607684, 672041, 21505313, 22458595, 718675041, 21536930, 20460772,
      24480866, 19445890, 23908, 765057, 640388, 20492417, 655757345, 17317194]
    (by decide +kernel) i hi


private theorem block106 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13568+i)) w = 13568+i :=
  block_witness 13568
    [554150209, 16234955, 765058, 24481857, 20973, 22022, 22953, 734497,
      23503905, 21536931, 24481858, 24480867, 671138, 704706, 734498, 23503937,
      23531652, 753012865, 22490277, 21441864, 21476418, 765059, 540142, 17284545,
      733510, 23472321, 18397448, 23502052, 18364776, 24481890, 17284546, 671139,
      704707, 734499, 23503969, 752127009, 587672834, 783420482, 18364805, 704677,
      22982, 19951, 638433, 20429857, 653755425, 670149, 607685, 640360,
      735426, 638434, 20429889, 541195, 17318241, 21444770, 19445922, 23909,
      765089, 23849, 763169, 24421409, 23503971, 20458823, 654682337, 765090,
      24482881, 763170, 24421441, 735427, 21994, 703809, 734500, 23504001,
      21444771, 673030, 21033, 673057, 703810, 22521921, 606695, 19414241,
      731466, 23406913, 673058, 700779, 763171, 732519, 23440609, 21933,
      701857, 22459425, 21537858, 22424930, 703752, 22520065, 23533667, 701858,
      639400, 20460801, 20362662, 651605185, 22520066, 673059, 670121, 607657,
      735428, 638436, 20429953, 23406915, 749021281, 21537890, 637387, 23880,
      764161, 24453153, 701859, 639370, 20459841, 654714913, 20396386, 764162,
      24453185, 763172, 638348, 20042, 641345, 20523041, 18332011, 24453186]
    (by decide +kernel) i hi


private theorem block107 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13696+i)) w = 13696+i :=
  block_witness 13696
    [21537891, 671141, 704709, 19982, 22023, 704737, 22551585, 762120,
      670150, 607686, 764163, 22923, 733537, 23473185, 20459843, 24387842,
      21444802, 574952, 23910, 765121, 640390, 700810, 627, 20065,
      642081, 20546593, 765122, 24483905, 608617, 669099, 20066, 642113,
      20547617, 657523745, 24483906, 21444803, 19475746, 21964, 702849, 22983,
      735457, 23534625, 21444773, 19445925, 18398467, 702850, 22491201, 735458,
      23534657, 20067, 642145, 20548641, 765093, 24482977, 763173, 763143,
      24420577, 642146, 20548673, 641348, 20523137, 656740385, 24421538, 24420578,
      702851, 703813, 735459, 639428, 704740, 22551681, 21536965, 673061,
      673031, 21536993, 672103, 733540, 642147, 20548705, 20428103, 21537954,
      572878, 18332097, 765124, 24483969, 701861, 22459553, 20068, 642177,
      20549665, 22520069, 24483970, 22491235, 671142, 704710, 642178, 20549697,
      657590305, 20362663, 21537955, 21536995, 21476546, 702852, 22491265, 735460,
      23534721, 22456647, 718612705, 670091, 764165, 24453281, 17284550, 23534722,
      20459845, 642179, 20549729, 21442914, 24453282, 22457608, 24421540, 606696,
      641349, 20523169, 656741409, 20523140, 656740481, 718643458, 732520, 23440641]
    (by decide +kernel) i hi


private theorem block108 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13824+i)) w = 13824+i :=
  block_witness 13824
    [24, 769, 24609, 787489, 25199649, 21444805, 23440642, 670151,
      770, 24641, 788513, 25232417, 20549731, 657591393, 18398469, 765125,
      24642, 23911, 765153, 20069, 642209, 22954, 734529, 23504929,
      788546, 765154, 24484929, 771, 24673, 789537, 25265185, 808485921,
      25233474, 24484930, 702853, 24674, 789569, 19021, 608673, 19477537,
      23406918, 749021377, 22491298, 789570, 765155, 22024, 704769, 701862,
      734531, 23504993, 23502055, 25266242, 24484962, 704770, 24675, 789601,
      25267233, 639401, 20460833, 654746657, 783518786, 22552642, 789602, 25267265,
      772, 24705, 790561, 25297953, 21537957, 21536997, 25267266, 748,
      23937, 765985, 24511521, 23504995, 752159841, 574923, 18397537, 23938,
      22984, 735489, 23535649, 642212, 20550785, 734532, 23505025, 766018,
      735490, 21034, 673089, 24707, 790625, 734503, 23504097, 24512578,
      763144, 673090, 23939, 766049, 24513569, 608676, 19477633, 623284257,
      24420610, 21538882, 766050, 735491, 641320, 704772, 20070, 642241,
      20551713, 673032, 21537025, 672104, 673091, 670122, 642242, 20551745,
      23504099, 21537026, 689184833, 21507330, 21538914, 773, 24737, 791585]
    (by decide +kernel) i hi


private theorem block109 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (13952+i)) w = 13952+i :=
  block_witness 13952
    [24708, 790657, 25301025, 20457802, 21444837, 24738, 791617, 23940,
      766081, 642243, 20551777, 657656865, 21537027, 791618, 765157, 21995,
      703841, 20013, 640417, 20493345, 655787041, 25331778, 24485026, 703842,
      24739, 791649, 638410, 790659, 25301089, 23504100, 19347819, 22522946,
      791650, 673063, 766083, 24514657, 20551779, 19477636, 623284353, 23406919,
      25332802, 21538018, 703843, 608618, 640419, 637357, 642244, 20551809,
      670152, 607688, 19446017, 791651, 25332833, 702794, 22489409, 20460807,
      21444866, 19446018, 23912, 765185, 640392, 24740, 791681, 25333793,
      790660, 25301121, 765186, 24485953, 23941, 766113, 20043, 719,
      23009, 736289, 23561249, 21444867, 766114, 735493, 641378, 23010,
      736321, 640420, 641351, 20523233, 24515650, 765187, 673093, 736322,
      774, 24769, 792609, 704743, 22551777, 24485986, 21538978, 766115,
      24770, 792641, 23011, 736353, 23563297, 754025505, 689247298, 24515682,
      792642, 765158, 736354, 642245, 20551841, 20071, 642273, 20552737,
      604622, 702825, 22490401, 24771, 792673, 642274, 20552769, 657688609,
      19347906, 22490402, 24741, 791713, 702855, 736355, 735463, 23534817]
    (by decide +kernel) i hi


private theorem block110 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14080+i)) w = 14080+i :=
  block_witness 14080
    [25301124, 809635969, 791714, 25334849, 766116, 704774, 22025, 23012,
      736385, 23564321, 25334850, 19347907, 703845, 22523041, 704802, 736386,
      672074, 21506369, 20523236, 656743553, 22523042, 791715, 25334881, 640362,
      24772, 792705, 25366561, 22551780, 721656961, 25334882, 21538021, 23942,
      766145, 704803, 736387, 23564385, 754060321, 18397542, 21377387, 20974,
      18991, 22985, 735521, 23536673, 753173537, 642276, 20552833, 671170,
      607714, 735522, 23536705, 792707, 25366625, 20552834, 657690689, 765189,
      24486049, 763176, 766147, 24516705, 22553699, 23564387, 23534820, 24486050,
      783553601, 766117, 671171, 607715, 23013, 736417, 704804, 736388,
      639402, 20460865, 673064, 21538049, 736418, 23565377, 22553730, 638380,
      20428161, 653701153, 21538050, 21538981, 23565378, 24773, 792737, 775,
      24801, 793633, 25396257, 812680225, 24515747, 792738, 689, 22049,
      22955, 734561, 23505953, 20460867, 654747745, 25367618, 22050, 705601,
      734562, 735524, 642277, 20552865, 734535, 23505121, 705602, 764168,
      792739, 25367649, 24803, 793697, 25398305, 812745761, 22579266, 791717,
      670092, 22051, 21965, 702881, 608679, 19477729, 623287329, 25334946]
    (by decide +kernel) i hi


private theorem block111 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14208+i)) w = 14208+i :=
  block_witness 14208
    [21442946, 705634, 702882, 704805, 736420, 23565441, 22553732, 23505123,
      20460868, 670153, 607689, 733544, 574893, 793699, 25398369, 20428164,
      20460839, 21444898, 765190, 23913, 765217, 702883, 20072, 24804,
      793729, 25399329, 24486082, 765218, 766149, 24516769, 22052, 23014,
      736449, 23566369, 754123809, 24486978, 21035, 673121, 705666, 736450,
      23566401, 23536772, 20552868, 657691777, 673122, 21539905, 765219, 24487009,
      24774, 792769, 793731, 25399393, 21539906, 689276993, 24487010, 24516771,
      792770, 705667, 736451, 23566433, 19477732, 623287425, 24515749, 673123,
      670123, 736421, 23565473, 22553764, 23565444, 642278, 20552897, 21539938,
      21443938, 23565474, 19446052, 792771, 25368673, 20552898, 20458826, 654682433,
      18332104, 586627329, 792741, 765220, 24805, 21005, 672161, 793732,
      25399425, 812781601, 574924, 22053, 705697, 672162, 705668, 736452,
      23566465, 754126881, 18397570, 705698, 673124, 638411, 703847, 541166,
      640423, 20493537, 17315244, 22582338, 21539970, 20429154, 22523106, 793763,
      672163, 21509217, 606637, 19412385, 25334949, 18397571, 705699, 702885,
      22492321, 22581379, 19983, 639457, 20462625, 654804001, 22582370, 671174]
    (by decide +kernel) i hi


private theorem block112 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14336+i)) w = 14336+i :=
  block_witness 14336
    [776, 24833, 794657, 25429025, 20395431, 20552900, 21444901, 21477570,
      24834, 794689, 25430049, 21509219, 22489415, 19412387, 621196385, 24486085,
      794690, 765191, 763177, 642309, 793764, 22026, 704833, 22554657,
      25430082, 24486114, 24421666, 24835, 749, 23969, 23015, 736481,
      23567393, 673125, 21540001, 794722, 23970, 767041, 736482, 23567425,
      733514, 23472449, 751118369, 25431106, 767042, 792773, 25368737, 24806,
      793793, 25401377, 19412388, 621196417, 24545346, 25368738, 22054, 23971,
      22986, 735553, 639460, 20462721, 21540003, 21443941, 705730, 767074,
      24836, 794753, 25432097, 23472451, 642279, 20552929, 22583362, 23944,
      19022, 608705, 793795, 639372, 20459905, 18397544, 588721409, 766210,
      608706, 705731, 767075, 20044, 641409, 704836, 22554753, 24518722,
      705701, 673096, 21539073, 641410, 23972, 767105, 736484, 23567489,
      22582434, 21539074, 766211, 608707, 767106, 24547393, 23567490, 21506375,
      23472452, 751118465, 24518754, 765222, 24487105, 700812, 641411, 20073,
      642337, 20554785, 20362666, 24487106, 21539075, 22425986, 705732, 642338,
      735556, 23537793, 20462724, 654807169, 673126, 24837, 794785, 607719]
    (by decide +kernel) i hi


private theorem block113 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14464+i)) w = 14464+i :=
  block_witness 14464
    [794756, 25432193, 813830177, 751118467, 21540034, 794786, 25433153, 766212,
      608708, 19478657, 642339, 20554849, 18299339, 25433154, 24486117, 703848,
      22523137, 640424, 704837, 641412, 20525185, 541197, 17318305, 22523138,
      794787, 23973, 767137, 736485, 767108, 24547457, 23567492, 20460871,
      25433186, 767138, 23914, 765249, 640394, 20492609, 20428167, 653701345,
      813861954, 24548418, 765250, 24488001, 793797, 672166, 24807, 793825,
      25402401, 19446024, 24488002, 705733, 20014, 22055, 705761, 734567,
      23506145, 752196641, 765192, 24486145, 640450, 705762, 22584385, 23506146,
      25432196, 20552933, 24486146, 23505127, 766213, 608709, 641384, 23016,
      736513, 793827, 25402465, 812878881, 24518818, 19478690, 20524290, 736514,
      705763, 702887, 639462, 20462785, 654809121, 24486147, 21539077, 23568450,
      24838, 777, 24865, 795681, 25461793, 814777377, 689250466, 24518819,
      794818, 24866, 795713, 25462817, 25402467, 812878945, 653701348, 784602210,
      25434178, 795714, 765223, 24487137, 642341, 22956, 734593, 23506977,
      19347912, 25462850, 24487138, 794819, 24867, 795745, 736486, 23567553,
      754161697, 21540037, 794789, 673127, 795746, 25463873, 608681, 669101]
    (by decide +kernel) i hi


private theorem block114 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14592+i)) w = 14592+i :=
  block_witness 14592
    [21411233, 685159457, 25433250, 21540066, 25463874, 24487139, 704808, 736516,
      734595, 23507041, 752225313, 689282114, 22523141, 720740513, 705734, 795747,
      735558, 638442, 20430145, 653764641, 720740514, 25433251, 767141, 24548513,
      794820, 24868, 795777, 25464865, 20552934, 657693889, 24548514, 765253,
      23945, 766241, 24519713, 23507043, 638381, 20428193, 18397545, 671176,
      766242, 735528, 606699, 793829, 672167, 734596, 23507073, 21477634,
      24519746, 21036, 673153, 21540897, 795779, 25464929, 23567556, 24486149,
      23406922, 673154, 21540929, 766243, 24519777, 22523111, 19477796, 701866,
      22459713, 21540930, 21477635, 24519778, 736517, 23568545, 25402531, 642342,
      20554945, 19412391, 21538056, 702827, 673155, 670124, 607660, 19445121,
      23537860, 639463, 20462817, 22490466, 21540962, 794821, 24869, 24839,
      794849, 795780, 25464961, 20459850, 654715201, 25434274, 22056, 705793,
      22027, 704865, 22555681, 641354, 20523329, 656746529, 705794, 605646,
      704866, 22555713, 734597, 639434, 704839, 22554849, 22585410, 19380674,
      22555714, 795811, 794851, 23975, 767201, 736487, 23567585, 25433253,
      21540069, 705795, 765254, 767202, 24550465, 23567586, 20074, 642369]
    (by decide +kernel) i hi


private theorem block115 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14720+i)) w = 14720+i :=
  block_witness 14720
    [20555809, 22585442, 24488130, 22987, 735585, 23538721, 642370, 20555841,
      657786913, 21444904, 19446056, 735586, 640454, 705766, 767203, 735559,
      23537889, 20462820, 24486150, 17969, 575009, 18400289, 795812, 794852,
      720, 23041, 737313, 575010, 18400321, 21966, 20975, 671201,
      23042, 737345, 23595041, 18400322, 673128, 702914, 671202, 21478465,
      737346, 23595073, 641415, 20525281, 21540098, 22493250, 575011, 574925,
      794822, 24870, 795841, 23043, 737377, 23596065, 18400354, 18397602,
      702915, 795842, 25466945, 737378, 23596097, 20362667, 642372, 20555905,
      22493282, 25466946, 24487142, 735588, 23538817, 734598, 642343, 20554977,
      22490469, 18400355, 18397603, 23538818, 795843, 25466977, 737379, 23596129,
      755076129, 588811362, 25434277, 575012, 794853, 672168, 21509377, 25435268,
      23044, 737409, 23597089, 705797, 22585505, 702916, 671204, 704809,
      737410, 23597121, 755107873, 670155, 607691, 19446113, 21478530, 22553890,
      778, 24897, 796705, 25494561, 19446114, 23915, 765281, 640395,
      24898, 21997, 703905, 737411, 23597153, 765282, 24489025, 20492642,
      21006, 18992, 607745, 642373, 20555937, 734538, 23505217, 19446115]
    (by decide +kernel) i hi


private theorem block116 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14848+i)) w = 14848+i :=
  block_witness 14848
    [24840, 794881, 735529, 24899, 796769, 793831, 25402593, 812882977,
      794882, 673158, 21541057, 659, 21089, 674849, 21595169, 691045409,
      575013, 18400417, 24421672, 21090, 674881, 23045, 737441, 23598113,
      737412, 23597185, 702917, 674882, 23976, 767233, 796771, 25496673,
      639404, 20460929, 22493346, 21596226, 767234, 24551489, 21091, 674913,
      24900, 796801, 25497633, 18400419, 24551490, 765284, 674914, 23946,
      24871, 795873, 25467937, 23597187, 755109985, 24489090, 705798, 22057,
      705825, 607748, 19447937, 20460931, 654749793, 23505220, 22585538, 750,
      24001, 768033, 701836, 796803, 734599, 23507169, 752229409, 24002,
      768065, 24578081, 766275, 21092, 674945, 21598241, 691143713, 768066,
      24578113, 574956, 705827, 674946, 21598273, 737444, 642374, 20555969,
      23597188, 18398594, 24003, 768097, 767236, 24551553, 541167, 17317345,
      20460932, 19446117, 768098, 24579137, 24551554, 24901, 796833, 25498657,
      796804, 25497729, 765285, 575014, 765225, 796834, 703909, 766276,
      23046, 737473, 23599137, 18400450, 24487202, 768099, 607749, 705828,
      737474, 640426, 20493633, 20428199, 21540102, 794885, 25436321, 24004]
    (by decide +kernel) i hi


private theorem block117 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (14976+i)) w = 14976+i :=
  block_witness 14976
    [768129, 24580129, 22458756, 25497731, 23507172, 25436322, 18400451, 768130,
      21093, 674977, 701867, 737475, 23599201, 18400421, 588813473, 24580162,
      674978, 21599297, 737445, 23598241, 20493635, 23598212, 20555972, 22493349,
      21599298, 767237, 768131, 24580193, 24551556, 20460933, 17317348, 554155137,
      691177538, 24551586, 765256, 674979, 21599329, 796836, 25498753, 815960097,
      25497732, 815927425, 24488194, 21599330, 766277, 795877, 794855, 23018,
      736577, 23570465, 754254881, 22585541, 705829, 705799, 639435, 736578,
      541198, 17318337, 20523335, 21444966, 24005, 768161, 733547, 19023,
      24902, 796865, 22957, 734625, 768162, 765286, 24489153, 608738,
      796866, 20075, 642401, 19984, 639489, 20463649, 18398597, 19479618,
      672198, 642402, 20556865, 639490, 20463681, 642375, 20556001, 768163,
      794886, 24872, 795905, 796867, 25499745, 734627, 23508065, 24581218,
      25436354, 795906, 796837, 21094, 675009, 21600289, 639491, 20463713,
      18400453, 25468994, 575015, 675010, 21600321, 22028, 704897, 23047,
      737505, 23600161, 18400482, 637390, 795907, 690, 22081, 706593,
      22610977, 723551265, 25436325, 20396482, 768164, 22082, 706625, 608740]
    (by decide +kernel) i hi


private theorem block118 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15104+i)) w = 15104+i :=
  block_witness 15104
    [796868, 25499777, 734628, 23508097, 24581250, 706626, 21037, 673185,
      704899, 642404, 737507, 639492, 20463745, 22612034, 673186, 705830,
      22083, 706657, 22613025, 20463746, 654839873, 20556004, 21541954, 24006,
      768193, 795908, 25469057, 25499779, 23507174, 23508099, 21442923, 768194,
      766248, 673187, 670125, 675012, 21600385, 23600227, 20463747, 24582210,
      24519938, 21541986, 21444002, 20015, 640481, 704900, 22556801, 737508,
      23600257, 673160, 768195, 779, 24929, 22084, 706689, 22614049,
      723649569, 768165, 24581281, 24930, 797761, 706690, 22614081, 24903,
      796897, 25500705, 23508100, 797762, 765287, 24489185, 22058, 705857,
      639493, 20463777, 23600259, 25528386, 24489186, 24582243, 24931, 797793,
      706691, 22614113, 20556005, 657792161, 24581283, 25436357, 797794, 768196,
      608683, 19477857, 796899, 25500769, 25402599, 812883169, 705800, 22585601,
      675013, 705859, 21095, 675041, 21601313, 691242017, 22585602, 18400485,
      21600418, 797795, 675042, 640484, 737509, 23600289, 17318313, 23600260,
      670156, 607692, 22085, 24932, 797825, 706692, 22614145, 20460935,
      21444994, 19446146, 23947, 766305, 640396, 675043, 642376, 796900]
    (by decide +kernel) i hi


private theorem block119 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15232+i)) w = 15232+i :=
  block_witness 15232
    [25500801, 816025633, 766306, 673189, 21542049, 21601378, 705860, 736582,
      23570625, 754260001, 24521794, 21542050, 673130, 706723, 797827, 25530465,
      22614147, 723652705, 784697410, 575016, 768197, 766307, 24007, 768225,
      23048, 737537, 734630, 23508161, 24582306, 702920, 768226, 24583233,
      737538, 642406, 675044, 639494, 20463809, 22493442, 24583234, 21540163,
      640485, 20495521, 21601410, 20463810, 23600292, 20556006, 18400515, 24582307,
      24933, 797857, 24873, 795937, 25469985, 23508163, 24581285, 786601121,
      797858, 25531457, 795938, 675014, 796901, 672170, 21509441, 25500804,
      25531458, 24489189, 703851, 705861, 640427, 704902, 734601, 737510,
      23600321, 755210273, 22523234, 797859, 25531489, 22086, 706753, 22616097,
      20493639, 655796449, 574926, 18397633, 24582308, 706754, 768228, 24583297,
      737540, 23601281, 18397634, 22585605, 722739361, 22616130, 673190, 675045,
      21601441, 23507235, 639466, 20462913, 19446120, 622275841, 21542082, 21601442,
      24904, 796929, 25501729, 816055329, 622275842, 765288, 24489217, 706725,
      796930, 703912, 795940, 25470081, 815042593, 639405, 20460961, 766309,
      672200, 607752, 23019, 736609, 23571489, 704842, 22554945, 24521890]
    (by decide +kernel) i hi


private theorem block120 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15360+i)) w = 15360+i :=
  block_witness 15360
    [794888, 25436417, 736610, 796931, 23978, 767297, 736583, 23570657,
      25436418, 21540165, 673161, 24934, 797889, 706756, 22616193, 17318343,
      20460963, 24582309, 21541154, 797890, 21998, 703937, 608743, 796902,
      25500865, 734631, 23508193, 25532482, 703938, 22526017, 705862, 767299,
      642407, 20557025, 639495, 20463841, 22526018, 21541155, 797891, 25532513,
      796932, 25501825, 20463842, 654842945, 20556007, 797861, 25531553, 703939,
      795911, 25469153, 25500867, 20459914, 23508195, 25531554, 22585606, 705832,
      606670, 704873, 736612, 641418, 20525377, 20463843, 654842977, 24008,
      768257, 24584225, 23571586, 639436, 767300, 24553601, 737511, 768258,
      24584257, 19446150, 706757, 20046, 22087, 706785, 22617121, 24584258,
      786696257, 18398600, 766310, 641474, 706786, 22617153, 20076, 642433,
      20557857, 23508196, 768259, 607723, 735593, 673191, 642434, 20557889,
      20557028, 23600355, 24584290, 19447138, 23538978, 796933, 641475, 706787,
      22617185, 723749921, 24489221, 18400518, 575017, 18400545, 768230, 21007,
      672225, 23049, 737569, 23602209, 18400546, 24584291, 702921, 672226,
      21511233, 737570, 23602241, 20525380, 656812161, 25436421, 22493474, 768260]
    (by decide +kernel) i hi


private theorem block121 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15488+i)) w = 15488+i :=
  block_witness 15488
    [24584321, 767301, 640487, 20495585, 24553604, 785715329, 23600356, 24584322,
      797893, 25532577, 24935, 797921, 737571, 23602273, 755272737, 786698306,
      25532578, 22059, 705889, 734571, 23506273, 21509446, 642436, 20557953,
      657854497, 705890, 22588481, 23506274, 640458, 705863, 22587617, 20463845,
      654843041, 22588482, 24488200, 25532579, 20494658, 797923, 25533537, 23602275,
      755272801, 722831426, 25531557, 21442955, 705891, 702891, 22492513, 672228,
      21511297, 737572, 23602305, 755273761, 22588514, 22492514, 751, 24033,
      769057, 675047, 21601505, 691248161, 768261, 24584353, 24034, 769089,
      780, 24961, 22029, 704929, 22557729, 24489222, 769090, 24610881,
      24962, 721, 23073, 738337, 23626785, 20460966, 24610882, 24521925,
      798786, 23074, 738369, 642437, 20557985, 734602, 23507265, 673131,
      21540193, 738370, 23627841, 24963, 798817, 704931, 22557793, 21540194,
      689286209, 23627842, 25501861, 798818, 23075, 22989, 735649, 23540769,
      753304609, 18400549, 18400519, 25562178, 738402, 735650, 737573, 737543,
      23601377, 23602308, 21540195, 22493477, 23628866, 22088, 24036, 769153,
      24612897, 21601508, 20463846, 654843073, 24584356, 706818, 769154, 738403]
    (by decide +kernel) i hi


private theorem block122 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15616+i)) w = 15616+i :=
  block_witness 15616
    [24964, 798849, 704932, 22557825, 721850401, 22618178, 673192, 23948,
      766337, 25, 801, 25633, 820257, 26248225, 705893, 766338,
      706819, 802, 25665, 821281, 26280993, 23507268, 22588578, 768262,
      24009, 25666, 821313, 798851, 25563233, 22557827, 23600358, 24584386,
      768290, 821314, 766339, 641478, 803, 25697, 822305, 26313761,
      24585282, 21038, 18993, 607777, 25698, 822337, 642438, 541199,
      17318369, 673218, 607778, 24037, 769185, 706820, 769156, 24612993,
      787615777, 21542978, 19448898, 769186, 24613953, 24965, 798881, 25699,
      822369, 26315809, 22557828, 24613954, 673219, 798882, 23077, 738465,
      704874, 804, 25729, 823329, 26346529, 25564226, 738466, 23979,
      767329, 25730, 823361, 26347553, 21540197, 689286305, 23630914, 767330,
      798883, 823362, 822371, 767303, 24553697, 23570663, 22585608, 24554562,
      25564258, 738467, 735653, 23540897, 25731, 823393, 642378, 20556097,
      657795105, 673220, 767331, 703943, 823394, 26348609, 20556098, 17318372,
      23508199, 21543042, 706821, 769188, 24614017, 26315875, 24553699, 20557031,
      657824993, 20463847, 766312, 575018, 18400577, 798884, 25564289, 823395]
    (by decide +kernel) i hi


private theorem block123 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15744+i)) w = 15744+i :=
  block_witness 15744
    [23050, 737601, 23603233, 18400578, 766341, 702922, 805, 25761,
      824353, 25732, 823425, 26349601, 24522914, 22493506, 25762, 824385,
      19024, 608769, 19480609, 18400520, 24584389, 768293, 824386, 26380353,
      24966, 798913, 704934, 737603, 23603297, 24585378, 26380354, 24522915,
      798914, 25763, 824417, 706791, 823427, 26349665, 673221, 607781,
      19448993, 824418, 26381377, 608771, 19480673, 642439, 20558049, 19448994,
      769189, 24614049, 795944, 798915, 25565281, 20558050, 23603299, 755305569,
      24614050, 787649601, 798885, 25564321, 824419, 735654, 638445, 20430241,
      737604, 23603329, 25564322, 738469, 23631009, 23540930, 25764, 824449,
      737575, 823428, 26349697, 23631010, 767333, 706822, 22089, 706849,
      24906, 796993, 25503777, 816120865, 24554658, 765290, 706850, 22619201,
      796994, 703914, 22525249, 23603331, 755306593, 24489282, 22619202, 766342,
      672202, 806, 25793, 825377, 26412065, 23505226, 21543076, 640459,
      705895, 25794, 825409, 796995, 701869, 22459809, 718713889, 20494690,
      768294, 825410, 26413121, 21098, 675137, 21604385, 691340321, 24521989,
      24585410, 26413122, 736616, 675138, 25795, 825441, 26414113, 845251617]
    (by decide +kernel) i hi


private theorem block124 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (15872+i)) w = 15872+i :=
  block_witness 15872
    [23603332, 673222, 607782, 25765, 824481, 26383393, 824452, 26382465,
      23602404, 21543106, 19449026, 824482, 24937, 24039, 769249, 24615969,
      796996, 25503873, 24585381, 26383426, 797986, 769250, 24616001, 24967,
      798945, 704935, 22557921, 721853473, 25535554, 24616002, 22060, 705921,
      23079, 25796, 825473, 26415137, 19448997, 622367905, 705922, 24010,
      768321, 825474, 26415169, 20077, 642465, 20558881, 22589506, 768322,
      24586305, 26415170, 798947, 642466, 20558913, 657885217, 722864194, 24586306,
      19413448, 705923, 702892, 738531, 825475, 26415201, 20556102, 768264,
      24584449, 22589538, 768323, 824484, 26383489, 23602405, 642467, 20558945,
      657886241, 574958, 18398657, 706853, 797988, 769252, 24616065, 787714081,
      25503876, 18398658, 24489285, 766313, 24522017, 605679, 642440, 798948,
      737606, 23603393, 24584451, 24522018, 24522949, 19381730, 25797, 825505,
      807, 25825, 826401, 26444833, 673163, 21541217, 825506, 768324,
      25826, 826433, 26445857, 642468, 20558977, 24585413, 26416194, 768295,
      826434, 737576, 23602433, 20558978, 657887297, 786733218, 22493480, 24585442,
      26445890, 825507, 26416225, 25827, 826465, 26446881, 21543109, 21541219]
    (by decide +kernel) i hi


private theorem block125 (i : ℕ) (hi : i < 128) :
    ∃ w, digitsSum (budget (16000+i)) w = 16000+i :=
  block_witness 16000
    [660, 21121, 675873, 826466, 26446913, 20558054, 20558979, 657887329,
      21122, 675905, 769253, 21999, 703969, 22527009, 720864289, 786732197,
      675906, 705896, 22588673, 703970, 798949, 781, 24993, 799777,
      25592865, 22588674, 19380683, 21123, 675937, 24994, 799809, 25593889,
      25828, 826497, 26447905, 675938, 768325, 799810, 703971, 608746,
      826498, 26447937, 734634, 23508289, 24586402, 25593922, 22527074, 606702,
      24995, 799841, 25594913, 639498, 20463937, 654845985, 24040, 769281,
      799842, 25798, 825537, 826499, 26447969, 20556103, 769282, 24617025,
      21124, 675969, 20047, 641505, 20528161, 23508291, 575019, 18400609,
      675970, 23080, 738561, 23051, 737633, 23604257, 18400610, 588819521,
      702923, 738562, 23633985, 737634, 825539, 24996, 799873, 737607,
      23603425, 23633986, 19449030, 675971, 23980, 25829, 826529, 26448929,
      826500, 26448001, 18397611, 21631074, 767362, 22030, 704961, 608775,
      19480801, 623385633, 23508292, 22493539, 24555586, 704962, 673194, 798950,
      799875, 25596001, 23603427, 20463940, 654846081, 706824, 769284, 767363,
      691, 22113, 707617, 22643745, 724599841, 21125, 676001, 768326]
    (by decide +kernel) i hi


theorem smallCubeRep (n : ℕ) (hn : n ≤ 16000) :
    ∃ xs : Fin (budget n) → ℕ, (∑ i, xs i ^ 3) = n := by
  have hq : n/128 ≤ 125 := by omega
  have hr : n%128 < 128 := Nat.mod_lt _ (by decide)
  obtain ⟨w, hw⟩ : ∃ w, digitsSum (budget n) w = n := by
    interval_cases he : n/128

    · have hn' : 0+n%128=n := by omega
      simpa only [hn'] using block0 (n%128) hr
    · have hn' : 128+n%128=n := by omega
      simpa only [hn'] using block1 (n%128) hr
    · have hn' : 256+n%128=n := by omega
      simpa only [hn'] using block2 (n%128) hr
    · have hn' : 384+n%128=n := by omega
      simpa only [hn'] using block3 (n%128) hr
    · have hn' : 512+n%128=n := by omega
      simpa only [hn'] using block4 (n%128) hr
    · have hn' : 640+n%128=n := by omega
      simpa only [hn'] using block5 (n%128) hr
    · have hn' : 768+n%128=n := by omega
      simpa only [hn'] using block6 (n%128) hr
    · have hn' : 896+n%128=n := by omega
      simpa only [hn'] using block7 (n%128) hr
    · have hn' : 1024+n%128=n := by omega
      simpa only [hn'] using block8 (n%128) hr
    · have hn' : 1152+n%128=n := by omega
      simpa only [hn'] using block9 (n%128) hr
    · have hn' : 1280+n%128=n := by omega
      simpa only [hn'] using block10 (n%128) hr
    · have hn' : 1408+n%128=n := by omega
      simpa only [hn'] using block11 (n%128) hr
    · have hn' : 1536+n%128=n := by omega
      simpa only [hn'] using block12 (n%128) hr
    · have hn' : 1664+n%128=n := by omega
      simpa only [hn'] using block13 (n%128) hr
    · have hn' : 1792+n%128=n := by omega
      simpa only [hn'] using block14 (n%128) hr
    · have hn' : 1920+n%128=n := by omega
      simpa only [hn'] using block15 (n%128) hr
    · have hn' : 2048+n%128=n := by omega
      simpa only [hn'] using block16 (n%128) hr
    · have hn' : 2176+n%128=n := by omega
      simpa only [hn'] using block17 (n%128) hr
    · have hn' : 2304+n%128=n := by omega
      simpa only [hn'] using block18 (n%128) hr
    · have hn' : 2432+n%128=n := by omega
      simpa only [hn'] using block19 (n%128) hr
    · have hn' : 2560+n%128=n := by omega
      simpa only [hn'] using block20 (n%128) hr
    · have hn' : 2688+n%128=n := by omega
      simpa only [hn'] using block21 (n%128) hr
    · have hn' : 2816+n%128=n := by omega
      simpa only [hn'] using block22 (n%128) hr
    · have hn' : 2944+n%128=n := by omega
      simpa only [hn'] using block23 (n%128) hr
    · have hn' : 3072+n%128=n := by omega
      simpa only [hn'] using block24 (n%128) hr
    · have hn' : 3200+n%128=n := by omega
      simpa only [hn'] using block25 (n%128) hr
    · have hn' : 3328+n%128=n := by omega
      simpa only [hn'] using block26 (n%128) hr
    · have hn' : 3456+n%128=n := by omega
      simpa only [hn'] using block27 (n%128) hr
    · have hn' : 3584+n%128=n := by omega
      simpa only [hn'] using block28 (n%128) hr
    · have hn' : 3712+n%128=n := by omega
      simpa only [hn'] using block29 (n%128) hr
    · have hn' : 3840+n%128=n := by omega
      simpa only [hn'] using block30 (n%128) hr
    · have hn' : 3968+n%128=n := by omega
      simpa only [hn'] using block31 (n%128) hr
    · have hn' : 4096+n%128=n := by omega
      simpa only [hn'] using block32 (n%128) hr
    · have hn' : 4224+n%128=n := by omega
      simpa only [hn'] using block33 (n%128) hr
    · have hn' : 4352+n%128=n := by omega
      simpa only [hn'] using block34 (n%128) hr
    · have hn' : 4480+n%128=n := by omega
      simpa only [hn'] using block35 (n%128) hr
    · have hn' : 4608+n%128=n := by omega
      simpa only [hn'] using block36 (n%128) hr
    · have hn' : 4736+n%128=n := by omega
      simpa only [hn'] using block37 (n%128) hr
    · have hn' : 4864+n%128=n := by omega
      simpa only [hn'] using block38 (n%128) hr
    · have hn' : 4992+n%128=n := by omega
      simpa only [hn'] using block39 (n%128) hr
    · have hn' : 5120+n%128=n := by omega
      simpa only [hn'] using block40 (n%128) hr
    · have hn' : 5248+n%128=n := by omega
      simpa only [hn'] using block41 (n%128) hr
    · have hn' : 5376+n%128=n := by omega
      simpa only [hn'] using block42 (n%128) hr
    · have hn' : 5504+n%128=n := by omega
      simpa only [hn'] using block43 (n%128) hr
    · have hn' : 5632+n%128=n := by omega
      simpa only [hn'] using block44 (n%128) hr
    · have hn' : 5760+n%128=n := by omega
      simpa only [hn'] using block45 (n%128) hr
    · have hn' : 5888+n%128=n := by omega
      simpa only [hn'] using block46 (n%128) hr
    · have hn' : 6016+n%128=n := by omega
      simpa only [hn'] using block47 (n%128) hr
    · have hn' : 6144+n%128=n := by omega
      simpa only [hn'] using block48 (n%128) hr
    · have hn' : 6272+n%128=n := by omega
      simpa only [hn'] using block49 (n%128) hr
    · have hn' : 6400+n%128=n := by omega
      simpa only [hn'] using block50 (n%128) hr
    · have hn' : 6528+n%128=n := by omega
      simpa only [hn'] using block51 (n%128) hr
    · have hn' : 6656+n%128=n := by omega
      simpa only [hn'] using block52 (n%128) hr
    · have hn' : 6784+n%128=n := by omega
      simpa only [hn'] using block53 (n%128) hr
    · have hn' : 6912+n%128=n := by omega
      simpa only [hn'] using block54 (n%128) hr
    · have hn' : 7040+n%128=n := by omega
      simpa only [hn'] using block55 (n%128) hr
    · have hn' : 7168+n%128=n := by omega
      simpa only [hn'] using block56 (n%128) hr
    · have hn' : 7296+n%128=n := by omega
      simpa only [hn'] using block57 (n%128) hr
    · have hn' : 7424+n%128=n := by omega
      simpa only [hn'] using block58 (n%128) hr
    · have hn' : 7552+n%128=n := by omega
      simpa only [hn'] using block59 (n%128) hr
    · have hn' : 7680+n%128=n := by omega
      simpa only [hn'] using block60 (n%128) hr
    · have hn' : 7808+n%128=n := by omega
      simpa only [hn'] using block61 (n%128) hr
    · have hn' : 7936+n%128=n := by omega
      simpa only [hn'] using block62 (n%128) hr
    · have hn' : 8064+n%128=n := by omega
      simpa only [hn'] using block63 (n%128) hr
    · have hn' : 8192+n%128=n := by omega
      simpa only [hn'] using block64 (n%128) hr
    · have hn' : 8320+n%128=n := by omega
      simpa only [hn'] using block65 (n%128) hr
    · have hn' : 8448+n%128=n := by omega
      simpa only [hn'] using block66 (n%128) hr
    · have hn' : 8576+n%128=n := by omega
      simpa only [hn'] using block67 (n%128) hr
    · have hn' : 8704+n%128=n := by omega
      simpa only [hn'] using block68 (n%128) hr
    · have hn' : 8832+n%128=n := by omega
      simpa only [hn'] using block69 (n%128) hr
    · have hn' : 8960+n%128=n := by omega
      simpa only [hn'] using block70 (n%128) hr
    · have hn' : 9088+n%128=n := by omega
      simpa only [hn'] using block71 (n%128) hr
    · have hn' : 9216+n%128=n := by omega
      simpa only [hn'] using block72 (n%128) hr
    · have hn' : 9344+n%128=n := by omega
      simpa only [hn'] using block73 (n%128) hr
    · have hn' : 9472+n%128=n := by omega
      simpa only [hn'] using block74 (n%128) hr
    · have hn' : 9600+n%128=n := by omega
      simpa only [hn'] using block75 (n%128) hr
    · have hn' : 9728+n%128=n := by omega
      simpa only [hn'] using block76 (n%128) hr
    · have hn' : 9856+n%128=n := by omega
      simpa only [hn'] using block77 (n%128) hr
    · have hn' : 9984+n%128=n := by omega
      simpa only [hn'] using block78 (n%128) hr
    · have hn' : 10112+n%128=n := by omega
      simpa only [hn'] using block79 (n%128) hr
    · have hn' : 10240+n%128=n := by omega
      simpa only [hn'] using block80 (n%128) hr
    · have hn' : 10368+n%128=n := by omega
      simpa only [hn'] using block81 (n%128) hr
    · have hn' : 10496+n%128=n := by omega
      simpa only [hn'] using block82 (n%128) hr
    · have hn' : 10624+n%128=n := by omega
      simpa only [hn'] using block83 (n%128) hr
    · have hn' : 10752+n%128=n := by omega
      simpa only [hn'] using block84 (n%128) hr
    · have hn' : 10880+n%128=n := by omega
      simpa only [hn'] using block85 (n%128) hr
    · have hn' : 11008+n%128=n := by omega
      simpa only [hn'] using block86 (n%128) hr
    · have hn' : 11136+n%128=n := by omega
      simpa only [hn'] using block87 (n%128) hr
    · have hn' : 11264+n%128=n := by omega
      simpa only [hn'] using block88 (n%128) hr
    · have hn' : 11392+n%128=n := by omega
      simpa only [hn'] using block89 (n%128) hr
    · have hn' : 11520+n%128=n := by omega
      simpa only [hn'] using block90 (n%128) hr
    · have hn' : 11648+n%128=n := by omega
      simpa only [hn'] using block91 (n%128) hr
    · have hn' : 11776+n%128=n := by omega
      simpa only [hn'] using block92 (n%128) hr
    · have hn' : 11904+n%128=n := by omega
      simpa only [hn'] using block93 (n%128) hr
    · have hn' : 12032+n%128=n := by omega
      simpa only [hn'] using block94 (n%128) hr
    · have hn' : 12160+n%128=n := by omega
      simpa only [hn'] using block95 (n%128) hr
    · have hn' : 12288+n%128=n := by omega
      simpa only [hn'] using block96 (n%128) hr
    · have hn' : 12416+n%128=n := by omega
      simpa only [hn'] using block97 (n%128) hr
    · have hn' : 12544+n%128=n := by omega
      simpa only [hn'] using block98 (n%128) hr
    · have hn' : 12672+n%128=n := by omega
      simpa only [hn'] using block99 (n%128) hr
    · have hn' : 12800+n%128=n := by omega
      simpa only [hn'] using block100 (n%128) hr
    · have hn' : 12928+n%128=n := by omega
      simpa only [hn'] using block101 (n%128) hr
    · have hn' : 13056+n%128=n := by omega
      simpa only [hn'] using block102 (n%128) hr
    · have hn' : 13184+n%128=n := by omega
      simpa only [hn'] using block103 (n%128) hr
    · have hn' : 13312+n%128=n := by omega
      simpa only [hn'] using block104 (n%128) hr
    · have hn' : 13440+n%128=n := by omega
      simpa only [hn'] using block105 (n%128) hr
    · have hn' : 13568+n%128=n := by omega
      simpa only [hn'] using block106 (n%128) hr
    · have hn' : 13696+n%128=n := by omega
      simpa only [hn'] using block107 (n%128) hr
    · have hn' : 13824+n%128=n := by omega
      simpa only [hn'] using block108 (n%128) hr
    · have hn' : 13952+n%128=n := by omega
      simpa only [hn'] using block109 (n%128) hr
    · have hn' : 14080+n%128=n := by omega
      simpa only [hn'] using block110 (n%128) hr
    · have hn' : 14208+n%128=n := by omega
      simpa only [hn'] using block111 (n%128) hr
    · have hn' : 14336+n%128=n := by omega
      simpa only [hn'] using block112 (n%128) hr
    · have hn' : 14464+n%128=n := by omega
      simpa only [hn'] using block113 (n%128) hr
    · have hn' : 14592+n%128=n := by omega
      simpa only [hn'] using block114 (n%128) hr
    · have hn' : 14720+n%128=n := by omega
      simpa only [hn'] using block115 (n%128) hr
    · have hn' : 14848+n%128=n := by omega
      simpa only [hn'] using block116 (n%128) hr
    · have hn' : 14976+n%128=n := by omega
      simpa only [hn'] using block117 (n%128) hr
    · have hn' : 15104+n%128=n := by omega
      simpa only [hn'] using block118 (n%128) hr
    · have hn' : 15232+n%128=n := by omega
      simpa only [hn'] using block119 (n%128) hr
    · have hn' : 15360+n%128=n := by omega
      simpa only [hn'] using block120 (n%128) hr
    · have hn' : 15488+n%128=n := by omega
      simpa only [hn'] using block121 (n%128) hr
    · have hn' : 15616+n%128=n := by omega
      simpa only [hn'] using block122 (n%128) hr
    · have hn' : 15744+n%128=n := by omega
      simpa only [hn'] using block123 (n%128) hr
    · have hn' : 15872+n%128=n := by omega
      simpa only [hn'] using block124 (n%128) hr
    · have hn' : 16000+n%128=n := by omega
      simpa only [hn'] using block125 (n%128) hr

  exact ⟨fun i => rootAt w i, (digitsSum_eq _ _).trans hw⟩

end CrowdSharpCubeCertificate

namespace CrowdSharpWieferich

open CrowdSharpCubeCertificate

def Rep (n k : ℕ) : Prop := ∃ xs : Fin k → ℕ, (∑ i, xs i ^ 3) = n

private theorem repAdd {m n a b : ℕ} (hm : Rep m a) (hn : Rep n b) : Rep (m+n) (a+b) := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hn
  exact ⟨Fin.addCases u v, by simp [Fin.sum_univ_add, hu, hv]⟩

private theorem single (n : ℕ) : Rep (n ^ 3) 1 := ⟨fun _ => n, by simp⟩

private theorem pad {n a b : ℕ} (h : Rep n a) (hab : a ≤ b) : Rep n b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa only [Nat.add_zero] using repAdd h (show Rep 0 d from ⟨fun _ => 0, by simp⟩)

private theorem cube_le_from_square {x A m : ℕ} (hx : x^2 ≤ m) (hm : m ≤ A^2) : x ≤ A := by
  by_contra! h
  have hlt : A^2 < x^2 := Nat.pow_lt_pow_left h (by decide)
  omega

private theorem six_cubes {A m : ℕ} (hm : m ≤ A^2)
    (hs : ∃ x y z : ℕ, x^2+y^2+z^2=m) : Rep (6*A*(A^2+m)) 6 := by
  obtain ⟨x,y,z,h⟩ := hs
  have hx := cube_le_from_square (show x^2 ≤ m by omega) hm
  have hy := cube_le_from_square (show y^2 ≤ m by omega) hm
  have hz := cube_le_from_square (show z^2 ≤ m by omega) hm
  refine ⟨![A+x,A-x,A+y,A-y,A+z,A-z], ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hZ : (x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2=(m:ℤ) := by exact_mod_cast h
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hx, Nat.cast_sub hy, Nat.cast_sub hz]
  rw [← hZ]
  ring

private theorem residues :
    ∀ r : Fin 96, ∃ d : Fin 23,
      let h := (r.val + 96 - (d.val^3)%96)%96
      h%6=0 ∧ h≠0 ∧ h≠42 ∧ h≠72 ∧ h≠90 := by decide +kernel

private theorem normalized {r : ℕ} (hr : 10648 ≤ r) :
    ∃ d m : ℕ, r = d^3+6*m ∧ ∃ x y z : ℕ, x^2+y^2+z^2=m := by
  obtain ⟨d, ht, h₀, h₄₂, h₇₂, h₉₀⟩ := residues ⟨r%96, Nat.mod_lt _ (by decide)⟩
  have hd : d.val^3 ≤ r :=
    (Nat.pow_le_pow_left (show d.val ≤ 22 by have := d.isLt; omega) 3).trans hr
  have hmod : (r-d.val^3)%96 = (r%96+96-d.val^3%96)%96 := by omega
  have hm6 : (r-d.val^3)%6 = 0 := by
    have h := congrArg (fun u : ℕ => u%6) hmod
    rw [Nat.mod_mod_of_dvd _ (by decide : 6 ∣ 96)] at h
    exact h.trans ht
  let m := (r-d.val^3)/6
  have he : r = d.val^3+6*m := by dsimp [m]; omega
  refine ⟨d.val,m,he,(ThreeSquares.sum_three_sq_iff m).mpr ?_⟩
  rintro ⟨a,b,hab⟩
  have ht' : (6*m)%96 ≠ 0 ∧ (6*m)%96 ≠ 42 ∧ (6*m)%96 ≠ 72 ∧ (6*m)%96 ≠ 90 := by
    rw [show 6*m = r-d.val^3 by dsimp [m]; omega, hmod]
    exact ⟨h₀,h₄₂,h₇₂,h₉₀⟩
  rcases a with _|a
  · norm_num at hab
    omega
  · rcases a with _|a
    · norm_num at hab
      omega
    · obtain ⟨v,hv⟩ : 16 ∣ m := ⟨4^a*(8*b+7), by rw [hab]; ring⟩
      omega

private theorem odd_cube_mod_two_power (u e : ℕ) (hu : u%2=1) (he : 0 < e) :
    ∃ b < 2^e, b^3 ≡ u [MOD 2^e] := by
  letI : NeZero ((2:ℕ)^e) := ⟨by positivity⟩
  have hcop : u.Coprime (2^e) :=
    ((Nat.coprime_two_right).mpr (show Odd u from ⟨u/2,by omega⟩)).pow_right _
  let x := ZMod.unitOfCoprime u hcop
  have hcard : (Nat.card (ZMod (2^e))ˣ).Coprime 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two he]
    simpa using (show Nat.Coprime 2 3 by decide).pow_left (e-1)
  obtain ⟨v,hv⟩ := (powCoprime hcard).surjective x
  change v^3 = x at hv
  let a : ZMod (2^e) := v
  refine ⟨a.val, a.val_lt, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow,ZMod.natCast_zmod_val]
  have hv' := congrArg (fun w : (ZMod (2^e))ˣ => (w : ZMod (2^e))) hv
  simpa only [Units.val_pow_eq_pow_val, x, ZMod.coe_unitOfCoprime, a] using hv'

private theorem greedy (n : ℕ) : ∃ a : ℕ, a^3 ≤ n ∧ n < (a+1)^3 := by
  have hex : ∃ t : ℕ, n < t^3 := by
    refine ⟨n+1, ?_⟩
    have hle : n+1 ≤ (n+1)^3 := by
      calc n+1 = (n+1)^1 := by simp
           _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let t := Nat.find hex
  have ht : n < t^3 := Nat.find_spec hex
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have ht1 : t-1+1=t := by omega
  refine ⟨t-1, ?_, by rwa [ht1]⟩
  exact Nat.le_of_not_gt (Nat.find_min hex (show t-1<t by omega))

private theorem choose_scale {n : ℕ} (hn : 8^10 < n) :
    ∃ k : ℕ, 3 ≤ k ∧ 8*(8^k)^3 < n ∧ n ≤ 4096*(8^k)^3 := by
  let q := (n-1)/8
  let k := Nat.log 512 q
  have hq : 512^3 ≤ q := by dsimp [q]; omega
  have hk := Nat.le_log_of_pow_le (show 1<512 by decide) hq
  have h₁ : 512^k ≤ q := Nat.pow_log_le_self _ (by omega)
  have h₂ : q < 512^(k+1) := Nat.lt_pow_succ_log_self (by decide) q
  have he : (8^k)^3 = 512^k := by
    rw [← pow_mul, show (512:ℕ)=8^3 by decide, ← pow_mul, Nat.mul_comm k 3]
  refine ⟨k,hk,?_,?_⟩
  · rw [he]
    dsimp [q] at h₁
    omega
  · rw [he]
    rw [pow_succ] at h₂
    dsimp [q] at h₂
    omega

private theorem cube_mod_two (a : ℕ) : a^3 % 2 = a%2 := by
  rw [Nat.pow_mod]
  have h : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases ha : a%2 <;> decide

private theorem large {n : ℕ} (hn : 8^10 < n) : Rep n 9 := by
  obtain ⟨k,hk,hn₁,hn₂⟩ := choose_scale hn
  let A := 8^k
  change 8*A^3 < n at hn₁
  change n ≤ 4096*A^3 at hn₂
  have hA : 512 ≤ A := Nat.pow_le_pow_right (show 0 < (8:ℕ) by decide) hk
  obtain ⟨t,ht₁,ht₂⟩ := greedy (n-8*A^3)
  have ht0 : 0 < t := by
    by_contra! h
    have h0 : t=0 := by omega
    simp [h0] at ht₂
    omega
  have htbound : t < 16*A := by
    by_contra! h
    have h' : (16*A)^3 ≤ t^3 := Nat.pow_le_pow_left h _
    rw [mul_pow] at h'
    norm_num at h'
    omega
  let a := if (n-t^3)%2=1 then t else t-1
  have hat : a ≤ t ∧ t ≤ a+1 := by
    dsimp [a]
    split_ifs <;> omega
  have haN : a^3 ≤ n-8*A^3 := (Nat.pow_le_pow_left hat.1 3).trans ht₁
  have haOdd : (n-a^3)%2=1 := by
    dsimp [a]
    split_ifs with h
    · exact h
    · have hle : (t-1)^3 ≤ t^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      have h1 := cube_mod_two t
      have h2 := cube_mod_two (t-1)
      omega
  have hAeq : A = 2^(3*k) := by
    dsimp [A]
    rw [show (8:ℕ)=2^3 by decide, ← pow_mul]
  obtain ⟨b,hb,hmod⟩ := odd_cube_mod_two_power (n-a^3) (3*k) haOdd (by omega)
  rw [← hAeq] at hb hmod
  have hb3 : b^3 < A^3 := Nat.pow_lt_pow_left hb (by decide)
  have h₃ : b^3 ≤ n-a^3 := by omega
  have hdev : A ∣ n-a^3-b^3 :=
    Nat.modEq_zero_iff_dvd.mp (by
      simpa using Nat.ModEq.sub h₃ le_rfl hmod.symm (Nat.ModEq.refl (b^3)))
  let q := (n-a^3-b^3)/A
  have hq : n-a^3-b^3 = A*q := by
    dsimp [q]
    exact (Nat.mul_div_cancel' hdev).symm
  have hRlo : 7*A^3 ≤ n-a^3-b^3 := by omega
  have hRhi : n-a^3-b^3 < 12*A^3 := by
    have hlt : n-8*A^3 < (a+2)^3 :=
      ht₂.trans_le (Nat.pow_le_pow_left (by omega) 3)
    have hgap : (a+2)^3 = a^3 + 6*(a+1)^2 + 2 := by ring
    have hs : (a+1)^2 ≤ (16*A)^2 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at hs
    norm_num at hs
    have hscale := Nat.mul_le_mul_right (A^2) (show 1536 ≤ 3*A by omega)
    have heq : 3*A*A^2 = 3*A^3 := by ring
    rw [heq] at hscale
    have hA3 : 2 ≤ A^3 :=
      (show 2≤(512:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hA _)
    omega
  have hqlo : 7*A^2 ≤ q := by
    have h := hRlo
    rw [hq, show 7*A^3 = A*(7*A^2) by ring] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hqhi : q < 12*A^2 := by
    have h := hRhi
    rw [hq, show 12*A^3 = A*(12*A^2) by ring] at h
    exact Nat.lt_of_mul_lt_mul_left h
  let r := q-6*A^2
  have hr : 10648 ≤ r := by
    have h := (show 10648 ≤ (512:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hA 2)
    dsimp [r]
    omega
  obtain ⟨d,m,hrm,hms⟩ := normalized hr
  have hm : m ≤ A^2 := by dsimp [r] at hrm; omega
  have hdecomp : n = a^3 + b^3 + (2^k*d)^3 + 6*A*(A^2+m) := by
    have hq' : q = 6*A^2 + (d^3+6*m) := by dsimp [r] at hrm; omega
    have hd : (2^k*d)^3 = A*d^3 := by
      rw [mul_pow, ← pow_mul, hAeq, Nat.mul_comm k 3]
    have hn' : n = a^3 + b^3 + A*q := by omega
    rw [hd, hn', hq']
    ring
  rw [hdecomp]
  exact repAdd (repAdd (repAdd (single a) (single b)) (single (2^k*d))) (six_cubes hm hms)

private theorem removeOne {n U V aBound : ℕ} (hn : 10000 ≤ n) (hU : n ≤ U)
    (hA : U ≤ (aBound+1)^3) (hV : 10000+3*aBound^2+3*aBound+1 ≤ V) :
    ∃ a r : ℕ, n = a^3+r ∧ 10000 ≤ r ∧ r ≤ V := by
  obtain ⟨a,ha₁,ha₂⟩ := greedy (n-10000)
  have hab : a ≤ aBound := by
    by_contra! hh
    have hpow : (aBound+1)^3 ≤ a^3 := Nat.pow_le_pow_left (by omega) _
    omega
  have haSq := Nat.pow_le_pow_left hab 2
  have hgap : (a+1)^3 = a^3+3*a^2+3*a+1 := by ring
  rw [hgap] at ha₂
  exact ⟨a,n-a^3,by omega,by omega,by omega⟩

private theorem baseRep (n : ℕ) (hn : n ≤ 16000) : Rep n 9 := by
  apply pad (smallCubeRep n hn)
  simp [budget]
  split_ifs <;> omega

private theorem baseSix (n : ℕ) (hl : 10000 ≤ n) (hn : n ≤ 16000) : Rep n 6 := by
  have h : budget n = 6 := if_pos hl
  have hrep : Rep n (budget n) := smallCubeRep n hn
  rwa [h] at hrep

theorem cubes (n : ℕ) : Rep n 9 := by
  by_cases hlarge : 8^10<n
  · exact large hlarge
  by_cases hsmall : n ≤ 16000
  · exact baseRep n hsmall
  obtain ⟨a,m,hm,hm₀,hm₁⟩ := removeOne (by omega : 10000 ≤ n)
    (show n ≤ 8^10 by omega) (aBound := 1024) (V := 3200000) (by decide) (by decide)
  by_cases hmS : m ≤ 16000
  · rw [hm]
    exact pad (repAdd (single a) (baseSix m hm₀ hmS)) (by decide)
  obtain ⟨b,l,hl,hl₀,hl₁⟩ := removeOne hm₀ hm₁
    (aBound := 150) (V := 80000) (by decide) (by decide)
  by_cases hlS : l ≤ 16000
  · rw [hm,hl]
    exact pad (repAdd (single a) (repAdd (single b) (baseSix l hl₀ hlS))) (by decide)
  obtain ⟨c,r,hr,hr₀,hr₁⟩ := removeOne hl₀ hl₁
    (aBound := 44) (V := 16000) (by decide) (by decide)
  rw [hm,hl,hr]
  exact repAdd (single a) (repAdd (single b) (repAdd (single c) (baseSix r hr₀ hr₁)))

end CrowdSharpWieferich

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Wieferich (1909) / Kempner (1912) exact Waring constant `g(3) = 9`.
    Every natural number `n` is a sum of at most `⌊s⌋` cubes of natural numbers
    (exact optimal `s = 9`, since `23 = 2 * 2^3 + 7 * 1^3` and `239` require 9 cubes). -/
def B20WieferichG3Exact9Bound (s : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (xs : Fin k → ℕ), (k : ℝ) ≤ s ∧ (∑ i, (xs i) ^ 3) = n

end SharpBounds

namespace SharpBounds
theorem target_bound : B20WieferichG3Exact9Bound (9 : ℝ) := by
  intro n
  obtain ⟨xs, hxs⟩ := CrowdSharpWieferich.cubes n
  exact ⟨9, xs, by norm_num, hxs⟩
end SharpBounds

#print axioms SharpBounds.target_bound
