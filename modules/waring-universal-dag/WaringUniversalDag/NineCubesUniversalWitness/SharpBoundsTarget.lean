/- Nine cubes via the Wieferich-Kempner argument, using Nathanson,
Additive Number Theory: The Classical Bases, Theorem 2.1.
The finite ranges use explicit lists checked by kernel reduction.
The Gauss-Legendre proof is from Juan Pablo Traverso Gianini's
ThreeSquaresLib at commit 783ec66b0db2ff2acf75cc2cd22a9e69737411b5,
with upstream notices and the Apache license retained below.
-/

import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import WaringUniversalDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log


/- Port of Juan Pablo Traverso Gianini's Gauss-Legendre three-square theorem.
Source: https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5
The source files are combined here for CrowdSharp.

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








/- Source file: ThreeSquaresLib/Minkowski.lean -/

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

/- Source file: ThreeSquaresLib/Unimodular.lean -/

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

/- Source file: ThreeSquaresLib/Construct.lean -/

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

/- Source file: ThreeSquaresLib/Arith.lean -/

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

/- Source file: ThreeSquaresLib/Main.lean -/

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

namespace WaringUniversalDag.NineCubesPrefix

private def cubes (word : ℕ) (i : Fin 9) : ℕ := word / 32 ^ i.val % 32

private def total (word : ℕ) : ℕ :=
  (word % 32) ^ 3 + (word / 32 ^ 1 % 32) ^ 3 + (word / 32 ^ 2 % 32) ^ 3 +
  (word / 32 ^ 3 % 32) ^ 3 + (word / 32 ^ 4 % 32) ^ 3 + (word / 32 ^ 5 % 32) ^ 3 +
  (word / 32 ^ 6 % 32) ^ 3 + (word / 32 ^ 7 % 32) ^ 3 + (word / 32 ^ 8 % 32) ^ 3

private theorem sum_cubes_eq_total (word : ℕ) : (∑ i, (cubes word i) ^ 3) = total word := by
  simp [Fin.sum_univ_succ, cubes, total, add_assoc]

private def check : List ℕ → ℕ → Bool
  | [], _ => true
  | word :: rest, start => (total word == start) && check rest (start + 1)

private theorem checked (data : List ℕ) (start : ℕ) (h : check data start = true) :
    ∀ n, start ≤ n → n < start + data.length → ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n := by
  induction data generalizing start with
  | nil =>
    intro n hlo hhi
    simp at hhi
    omega
  | cons word rest ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    intro n hlo hhi
    by_cases heq : n = start
    · exact ⟨cubes word, (sum_cubes_eq_total word).trans (h.1.trans heq.symm)⟩
    · apply ih (start + 1) h.2 n (by omega)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hhi

private theorem prefix0 (n : ℕ) (hlo : 0 ≤ n) (hhi : n < 64) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [0, 1, 33, 1057, 33825, 1082401, 34636833, 1108378657,
       2, 65, 2081, 66593, 2130977, 68191265, 2182120481, 69827855393,
       66, 2113, 67617, 2163745, 69239841, 2215674913, 70901597217, 2268851110945,
       2114, 67649, 2164769, 3, 97, 3105, 99361, 3179553,
       67650, 2164801, 69273633, 98, 3137, 100385, 3212321, 102794273,
       2164802, 69273665, 2216757281, 3138, 100417, 3213345, 102827041, 3290465313,
       69273666, 2216757313, 70936234017, 100418, 3213377, 102828065, 99, 3169,
       101409, 3245089, 103842849, 3213378, 102828097, 3290499105, 3170, 101441] 0 rfl n hlo hhi

private theorem prefix64 (n : ℕ) (hlo : 64 ≤ n) (hhi : n < 128) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4, 129, 4129, 132129, 4228129, 135300129, 101442, 3246145,
       130, 4161, 133153, 4260897, 136348705, 4363158561, 3246146, 103876673,
       4162, 3171, 101473, 3247137, 103908385, 3325068321, 103876674, 3324053569,
       133186, 101474, 3247169, 131, 4193, 134177, 4293665, 137397281,
       4261954, 3247170, 103909441, 4194, 134209, 4294689, 137430049, 4397761569,
       136382530, 103909442, 3325102145, 134210, 101475, 3247201, 103910433, 3325133857,
       4364240962, 3325102146, 106403268673, 4294722, 3247202, 103910465, 4195, 134241,
       4295713, 137462817, 4398810145, 137431106, 103910466, 5, 161, 5153] 64 rfl n hlo hhi

private theorem prefix128 (n : ℕ) (hlo : 128 ≤ n) (hhi : n < 192) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [132, 4225, 135201, 4326433, 138445857, 162, 5185, 165921,
       4226, 135233, 4327457, 138478625, 4431316001, 5186, 165953, 5310497,
       135234, 134243, 4295777, 137464865, 4398875681, 165954, 5310529, 169936929,
       163, 5217, 166945, 4227, 135265, 4328481, 138511393, 4432364577,
       5218, 166977, 5343265, 135266, 4328513, 138512417, 4432397345, 141836715041,
       166978, 5343297, 170985505, 4328514, 4295779, 137464929, 4398877729, 140764087329,
       5343298, 170985537, 5471537185, 5219, 167009, 5344289, 135267, 4328545,
       138513441, 4432430113, 141837763617, 167010, 5344321, 164, 5249, 167969] 128 rfl n hlo hhi

private theorem prefix192 (n : ℕ) (hlo : 192 ≤ n) (hhi : n < 256) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4228, 135297, 4329505, 5344322, 171018305, 5250, 168001, 5376033,
       135298, 4329537, 138545185, 171018306, 5472585793, 168002, 167011, 5344353,
       4329538, 4328547, 138513505, 4432432161, 141837829153, 5376066, 5344354, 171019329,
       6, 193, 6177, 197665, 6325281, 202408993, 171019330, 5472618561,
       194, 6209, 198689, 6358049, 203457569, 6510642209, 5472618562, 175123793985,
       6210, 198721, 6359073, 203490337, 138513507, 4432432225, 141837831201, 4538810598433,
       198722, 6359105, 203491361, 195, 6241, 199713, 6390817, 204506145,
       6359106, 203491393, 165, 5281, 168993, 5252, 168065, 5378081] 192 rfl n hlo hhi

private theorem prefix256 (n : ℕ) (hlo : 256 ≤ n) (hhi : n < 320) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [135300, 4329601, 5282, 169025, 5408801, 168066, 5378113, 172099617,
       4329602, 138547265, 169026, 5408833, 173082657, 5378114, 6243, 199777,
       6392865, 204571681, 5408834, 173082689, 5538646049, 5283, 169057, 5409825,
       196, 6273, 200737, 6423585, 205554721, 169058, 5409857, 173115425,
       6274, 200769, 6424609, 205587489, 6578799649, 5409858, 173115457, 5539694625,
       200770, 199779, 6392929, 204573729, 6546359329, 173115458, 5539694657, 177270229025,
       169059, 5409889, 173116449, 6275, 200801, 6425633, 205620257, 6579848225,
       5409890, 173116481, 5284, 169089, 5410849, 168068, 5378177, 172101665] 256 rfl n hlo hhi

private theorem prefix320 (n : ℕ) (hlo : 320 ≤ n) (hhi : n < 384) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4329604, 138547329, 169090, 5410881, 6392931, 5378178, 172101697, 5507254305,
       138547330, 4433514561, 5410882, 5409891, 173116513, 172101698, 200803, 6425697,
       205622305, 6579913761, 173148226, 173116514, 5539728449, 197, 6305, 7,
       225, 7201, 230433, 7373857, 235963425, 6306, 201793, 226,
       7233, 231457, 7406625, 237012001, 7584384033, 201794, 6457409, 7234,
       231489, 7407649, 237044769, 7585432609, 242733843489, 6457410, 206637121, 231490,
       6307, 201825, 227, 7265, 232481, 7439393, 238060577, 5285,
       169121, 5411873, 7266, 232513, 7440417, 5378180, 172101761, 169122] 320 rfl n hlo hhi

private theorem prefix384 (n : ℕ) (hlo : 384 ≤ n) (hhi : n < 448) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5411905, 173180961, 232514, 7440449, 238094369, 172101762, 5507256385, 5411906,
       173180993, 5541791777, 7440450, 201827, 6458465, 7267, 232545, 7441441,
       238126113, 7620035617, 169123, 5411937, 173181985, 6308, 201857, 228,
       7297, 233505, 7472161, 239109153, 7651492897, 201858, 6459457, 7298,
       233537, 7473185, 239141921, 7652541473, 244881327137, 6459458, 6458467, 233538,
       232547, 7441505, 238128161, 7620101153, 243843236897, 5411939, 173182049, 7473218,
       198, 6337, 7299, 233569, 7474209, 239174689, 7653590049, 169124,
       6338, 202817, 233570, 7474241, 239175713, 172101764, 5507256449, 5411970] 384 rfl n hlo hhi

private theorem prefix448 (n : ℕ) (hlo : 448 ≤ n) (hhi : n < 512) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [202818, 6490177, 7474242, 7441507, 238128225, 7620103201, 243843302433, 173183042,
       6490178, 207685697, 239175746, 6339, 202849, 233571, 7474273, 239176737,
       207685698, 6645942337, 6309, 201889, 229, 7329, 234529, 7300,
       233601, 7475233, 201890, 6460481, 7330, 234561, 7505953, 233602,
       7475265, 239208481, 6460482, 206735425, 234562, 7505985, 202851, 6491233,
       7474275, 239176801, 206735426, 6615533633, 7505986, 201891, 6460513, 7331,
       6340, 202881, 233603, 7475297, 169125, 5412001, 173184033, 234594,
       202882, 6492225, 7475298, 239209537, 5412002, 173184065, 5541890081, 7507010] 448 rfl n hlo hhi

private theorem prefix512 (n : ℕ) (hlo : 512 ≤ n) (hhi : n < 576) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8, 257, 8225, 263201, 8422433, 269517857, 8624571425, 240224322,
       258, 8257, 264225, 202883, 6492257, 7475299, 239209569, 5412003,
       8258, 264257, 201892, 6460545, 7332, 234625, 7508001, 233604,
       264258, 8456257, 6460546, 259, 8289, 265249, 8487969, 7475330,
       8456258, 270600257, 206737474, 8290, 265281, 8488993, 6492259, 207752289,
       270600258, 8659208257, 173184099, 265282, 8489025, 6341, 202913, 230,
       7361, 235553, 7537697, 8489026, 5412004, 202914, 8291, 7362,
       235585, 7538721, 241239073, 271648834, 173184130, 6493250, 265314, 235586] 512 rfl n hlo hhi

private theorem prefix576 (n : ℕ) (hlo : 576 ≤ n) (hhi : n < 640) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [260, 8321, 266273, 8520737, 272663585, 207784002, 8490050, 7538754,
       8322, 266305, 7363, 235617, 7539745, 241271841, 271681602, 201893,
       266306, 7333, 234657, 7509025, 234628, 7508097, 240259105, 6460578,
       8521794, 234658, 7509057, 8323, 266337, 8522785, 272729121, 206738498,
       272697410, 7509058, 240289857, 266338, 8522817, 235619, 7539809, 241273889,
       7720764449, 240289858, 6460579, 8522818, 234659, 202916, 6493313, 7364,
       235649, 7540769, 241304609, 272730178, 7509090, 6493314, 266339, 235650,
       7540801, 241305633, 7721780257, 8727365698, 240290882, 261, 8353, 267297] 576 rfl n hlo hhi

private theorem prefix640 (n : ℕ) (hlo : 640 ≤ n) (hhi : n < 704) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8324, 266369, 8523809, 272761889, 8728380449, 8354, 267329, 8554529,
       6342, 202945, 235651, 7540833, 241306657, 267330, 8554561, 6460580,
       202946, 234660, 7509121, 240291873, 7508100, 8554562, 273745985, 206738562,
       8355, 267361, 8555553, 266371, 8523873, 272763937, 8728445985, 6615633986,
       267362, 8555585, 273778721, 202947, 6494305, 7540835, 241306721, 7721815073,
       8555586, 273778753, 202917, 6493345, 7365, 235681, 231, 7393,
       236577, 7570465, 6493346, 267363, 235682, 7541825, 7394, 236609,
       7571489, 242287649, 207787074, 8555618, 7541826, 8356, 267393, 8556577] 640 rfl n hlo hhi

private theorem prefix704 (n : ℕ) (hlo : 704 ≤ n) (hhi : n < 768) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [266372, 8523905, 272764961, 273779778, 241338434, 267394, 8556609, 235683,
       202948, 7395, 236641, 7572513, 6460581, 8556610, 234661, 7509153,
       6494338, 236642, 7572545, 242321441, 206738594, 273811522, 7509154, 240292929,
       262, 9, 289, 9249, 295969, 9471009, 303072289, 9698313249,
       8386, 290, 9281, 296993, 236643, 7572577, 242322465, 206738595,
       268354, 9282, 297025, 9504801, 235684, 7541889, 7396, 236673,
       7573537, 297026, 9504833, 8387, 291, 9313, 298017, 9536545,
       305169441, 9504834, 8357, 267425, 9314, 298049, 9537569, 7572579] 704 rfl n hlo hhi

private theorem prefix768 (n : ℕ) (hlo : 768 ≤ n) (hhi : n < 832) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8523908, 272765057, 267426, 8557633, 298050, 202949, 6494369, 7366,
       235713, 236675, 7573601, 242355233, 9537602, 6494370, 268387, 9315,
       298081, 9538593, 305234977, 9767519265, 305203266, 267427, 8557665, 298082,
       8388, 292, 9345, 299041, 9569313, 8557666, 273845313, 9538626,
       268418, 9346, 299073, 9570337, 7573603, 242355297, 7755369505, 6493349,
       8589378, 299074, 298083, 7397, 236705, 7574561, 236676, 7573633,
       8557667, 9570370, 9538658, 236706, 9347, 299105, 9571361, 306283553,
       273845346, 306251842, 267428, 8557697, 299106, 9571393, 306284577, 242355299] 768 rfl n hlo hhi

private theorem prefix832 (n : ℕ) (hlo : 832 ≤ n) (hhi : n < 896) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [272765060, 8728481921, 8557698, 273846337, 9571394, 9538659, 236707, 235716,
       7542913, 7573635, 242356321, 7509157, 240293025, 305237090, 7574626, 299107,
       9571425, 306285601, 9801139233, 240293026, 7689376833, 8389, 293, 263,
       8417, 9348, 299137, 9572385, 306316321, 268450, 9378, 8418,
       269377, 299138, 9572417, 306317345, 242356323, 8590402, 300098, 269378,
       8620097, 9572418, 9571427, 236708, 7574657, 242389025, 9603138, 8620098,
       268451, 9379, 8419, 269409, 299139, 9572449, 306318369, 267429,
       8557729, 300130, 269410, 8621121, 9572450, 306318401, 9802188833, 8557730] 832 rfl n hlo hhi

private theorem prefix896 (n : ℕ) (hlo : 896 ≤ n) (hhi : n < 960) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [273847361, 9604162, 8621122, 275875905, 235717, 7542945, 7398, 236737,
       7575585, 242418721, 275875906, 8590435, 300131, 269411, 236738, 7575617,
       242419745, 7757431841, 8557731, 273847393, 9604194, 268452, 9380, 8420,
       269441, 299140, 9572481, 306319393, 307334210, 8590466, 300162, 269442,
       8622145, 236739, 7575649, 242420769, 207787173, 274894914, 9605186, 8622146,
       236709, 7574689, 242390049, 7574660, 242389121, 273847395, 307365954, 275908674,
       8390, 294, 9409, 301089, 9634849, 308315169, 9866085409, 8557732,
       268482, 9410, 301121, 9635873, 7575651, 242420833, 7757466657, 273847426] 896 rfl n hlo hhi

private theorem prefix960 (n : ℕ) (hlo : 960 ≤ n) (hhi : n < 1024) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8591426, 301122, 9635905, 7574691, 7542948, 241374337, 236740, 7575681,
       242421793, 9635906, 308348993, 268483, 9411, 301153, 9636897, 308380705,
       9868182561, 308348994, 268453, 9381, 8421, 269473, 300164, 269444,
       8622209, 9572484, 8590498, 300194, 269474, 8623169, 9605250, 235718,
       7542977, 7575683, 242421857, 9606210, 8623170, 275941441, 8591459, 301155,
       10, 321, 10273, 328737, 10519585, 8590499, 300195, 269475,
       322, 10305, 329761, 10552353, 8557733, 273847457, 9606242, 8623202,
       10306, 329793, 10553377, 337708065, 273847458, 8763118657, 307399746, 275942466] 960 rfl n hlo hhi

private theorem prefix1024 (n : ℕ) (hlo : 1024 ≤ n) (hhi : n < 1088) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [264, 8449, 270369, 323, 10337, 7399, 236769, 7576609,
       8450, 270401, 8652833, 10338, 330817, 236770, 7576641, 242452513,
       270402, 8652865, 8590500, 330818, 269476, 8623233, 9605252, 8622212,
       8652866, 276891713, 274896002, 8451, 270433, 8653857, 10339, 330849,
       236771, 7576673, 242453537, 270434, 8653889, 7574693, 330850, 10587201,
       324, 10369, 331809, 10617889, 339772449, 268485, 9413, 8422,
       295, 9441, 302113, 9667617, 309363745, 8591522, 301218, 269506,
       9442, 302145, 9668641, 7576675, 242453601, 274928706, 9638978, 8624194] 1024 rfl n hlo hhi

private theorem prefix1088 (n : ℕ) (hlo : 1088 ≤ n) (hhi : n < 1152) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8452, 270465, 8654881, 10371, 331873, 236772, 7576705, 242454561,
       270466, 301219, 269507, 9443, 302177, 9669665, 309429281, 8590501,
       300197, 269477, 8623265, 302178, 9669697, 309430305, 242453603, 274896034,
       9606306, 8623266, 275944513, 270467, 8654945, 276958241, 331875, 10620001,
       7576707, 242454625, 7758548001, 8654946, 9639011, 325, 10401, 332833,
       10372, 331905, 10620961, 9606307, 8623267, 10402, 332865, 269508,
       9444, 302209, 9670689, 309462049, 275944546, 332866, 10651713, 8624258,
       302210, 9670721, 309463073, 242454627, 7758548065, 8453, 270497, 8655905] 1088 rfl n hlo hhi

private theorem prefix1152 (n : ℕ) (hlo : 1152 ≤ n) (hhi : n < 1216) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [10403, 332897, 236773, 331907, 10621025, 270498, 8655937, 276989985,
       332898, 9414, 301249, 302211, 9670753, 8655938, 276990017, 274896036,
       10652738, 301250, 9640001, 9670754, 309464129, 276990018, 8863680577, 8796673154,
       270499, 8655969, 276991009, 332899, 10652769, 7576739, 10621027, 339872865,
       8655970, 276991041, 242390181, 10652770, 301251, 10404, 332929, 10653729,
       331908, 10621057, 8591525, 301221, 269509, 9445, 8423, 269537,
       302212, 9670785, 309465121, 9639074, 8624290, 302242, 269538, 8625217,
       9670786, 309465153, 9902884897, 308450370, 275977282, 270500, 8656001, 9640035] 1152 rfl n hlo hhi

private theorem prefix1216 (n : ℕ) (hlo : 1216 ≤ n) (hhi : n < 1280) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [326, 10433, 333857, 10683425, 341869601, 8656002, 9639075, 8624291,
       10434, 333889, 10684449, 9670787, 309465185, 9606309, 8623269, 275944609,
       333890, 10684481, 341903393, 309465186, 9902885953, 307401890, 275944610, 8830227521,
       8454, 296, 9473, 10435, 333921, 236774, 7576769, 242456609,
       270530, 9474, 10405, 332961, 10654753, 332932, 10653825, 340922401,
       8656962, 303170, 332962, 10654785, 8624292, 302244, 269540, 8625281,
       9670788, 9701442, 10654786, 270531, 9475, 303201, 333923, 10685537,
       7576771, 242456673, 270501, 8656033, 303202, 332963, 10654817, 7576741] 1216 rfl n hlo hhi

private theorem prefix1280 (n : ℕ) (hlo : 1280 ≤ n) (hhi : n < 1344) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [10436, 333953, 10686497, 341967905, 9702466, 10654818, 301253, 269510,
       9446, 302273, 9672737, 309527585, 310478914, 340954178, 9640098, 303203,
       302274, 9672769, 309528609, 242456675, 7758613601, 8656035, 276993121, 9702498,
       270532, 9476, 303233, 333955, 10686561, 7576772, 242456705, 310479938,
       8657026, 303234, 332964, 302275, 9672801, 10653828, 340922497, 274928805,
       9639077, 9703490, 302245, 269541, 8625313, 9671812, 8625284, 276009089,
       308450466, 310511682, 9671842, 11, 353, 11297, 361505, 11568161,
       370181153, 11845796897, 8656036, 354, 11329, 10437, 333985, 327] 1280 rfl n hlo hhi

private theorem prefix1344 (n : ℕ) (hlo : 1344 ≤ n) (hhi : n < 1408) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [10465, 334881, 10716193, 11330, 362561, 333986, 10687553, 10466,
       334913, 10717217, 342950945, 362562, 11601985, 10687554, 355, 11361,
       363553, 11633697, 372278305, 11601986, 371263553, 270533, 11362, 8455,
       270561, 303236, 10467, 334945, 236775, 7576801, 363586, 270562,
       8657985, 301254, 334946, 10718273, 7576802, 242457665, 11634754, 8657986,
       277055553, 11363, 363617, 11635745, 372343841, 309497988, 372312130, 277055554,
       8657059, 363618, 270563, 356, 11393, 364577, 11666465, 7576803,
       242457697, 11635778, 8658018, 11394, 364609, 333988, 10687617, 10468] 1344 rfl n hlo hhi

private theorem prefix1408 (n : ℕ) (hlo : 1408 ≤ n) (hhi : n < 1472) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [334977, 10719265, 343016481, 364610, 363619, 302277, 269542, 9447,
       302305, 9673761, 309560353, 11667522, 11635810, 9672866, 11395, 364641,
       11668513, 373392417, 242457699, 373360706, 372345922, 8657060, 364642, 270564,
       10438, 334017, 334979, 10719329, 7576804, 242457729, 11668546, 8658050,
       334018, 10688577, 302307, 9673825, 309562401, 308450469, 373393474, 9671845,
       10688578, 364643, 11668577, 373394465, 11948622881, 9870415010, 11948591170, 309499042,
       357, 11425, 297, 9505, 304161, 9733153, 311460897, 242457731,
       11426, 365633, 9506, 304193, 10469, 335009, 10720289, 334980] 1408 rfl n hlo hhi

private theorem prefix1472 (n : ℕ) (hlo : 1472 ≤ n) (hhi : n < 1536) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [365634, 11700289, 304194, 9734209, 335010, 10720321, 8625348, 302308,
       9673857, 309563425, 9734210, 11427, 365665, 9507, 304225, 9735201,
       311526433, 9968845857, 8657061, 365666, 270565, 304226, 9735233, 335011,
       334020, 10688641, 10719363, 11701314, 8658082, 9735234, 9640133, 10720354,
       302278, 9672897, 9673859, 309563489, 277058626, 311527490, 365667, 11701345,
       328, 10497, 335905, 10748961, 343966753, 277025955, 11701346, 8658083,
       10498, 335937, 9508, 304257, 9736225, 311559201, 374443074, 277058658,
       335938, 10750017, 304258, 9736257, 335012, 10720385, 343052321, 10719364] 1472 rfl n hlo hhi

private theorem prefix1536 (n : ℕ) (hlo : 1536 ≤ n) (hhi : n < 1600) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8456, 270593, 8658977, 10499, 335969, 269543, 8625377, 9673860,
       270594, 8659009, 277088289, 358, 11457, 366625, 11732001, 375424033,
       8659010, 277088321, 277025956, 11458, 366657, 334021, 10688673, 10470,
       335041, 10721313, 343082017, 366658, 11733057, 10688674, 335971, 335042,
       10721345, 343083041, 309563523, 11733058, 375457857, 342037570, 11459, 366689,
       10500, 336001, 10752033, 344065057, 11010081825, 11429, 365729, 9509,
       9479, 303329, 335043, 10721377, 7576806, 365730, 11703361, 304290,
       303330, 335013, 10720417, 343053345, 10720388, 11703362, 374507585, 9737282] 1536 rfl n hlo hhi

private theorem prefix1600 (n : ℕ) (hlo : 1600 ≤ n) (hhi : n < 1664) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [270596, 366691, 11734113, 336003, 10752097, 8625380, 276012161, 311593026,
       365731, 11703393, 304291, 11460, 366721, 11735073, 375522337, 242457795,
       11703394, 8658085, 9737314, 366722, 11735105, 10688676, 342037633, 335044,
       10721409, 343085089, 311594050, 11735106, 11734115, 9672901, 10752099, 302310,
       9673921, 309565473, 9906095137, 11703395, 374508641, 10501, 336033, 10753057,
       336004, 10752129, 344068129, 374508642, 277058723, 336034, 10753089, 304292,
       303332, 9706625, 10721411, 343085153, 242457796, 10753090, 344098881, 9737346,
       9706626, 10720420, 9673923, 309565537, 343052420, 270597, 8659105, 277091361] 1600 rfl n hlo hhi

private theorem prefix1664 (n : ℕ) (hlo : 1664 ≤ n) (hhi : n < 1728) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [336035, 10753121, 8625381, 10752131, 344068193, 8659106, 277091393, 8866924577,
       11461, 366753, 359, 11489, 367649, 11764769, 376472609, 12047123489,
       366754, 11736129, 11490, 367681, 335045, 10721441, 10471, 335073,
       10722337, 343114785, 367682, 11765825, 10721442, 343086145, 335074, 10722369,
       343115809, 10979705889, 11765826, 366755, 11736161, 11491, 367713, 11766817,
       10752132, 344068225, 365733, 11703457, 304293, 367714, 270567, 8658145,
       9706628, 335075, 10722401, 7576807, 9737378, 11766850, 8658146, 277060673,
       9672902, 10722402, 343116865, 242457826, 311596098, 8659108, 11736163, 375557217] 1664 rfl n hlo hhi

private theorem prefix1728 (n : ℕ) (hlo : 1728 ≤ n) (hhi : n < 1792) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12, 385, 12321, 394273, 12616737, 11703459, 374510689, 9737379,
       386, 12353, 11492, 367745, 11767841, 376570913, 242457827, 311596130,
       12354, 395329, 367746, 11767873, 10721444, 343086209, 335076, 10722433,
       395330, 9480, 303361, 387, 12385, 396321, 302311, 9673953,
       12650562, 303362, 336037, 12386, 396353, 367747, 11767905, 376572961,
       404817986, 9707586, 10753186, 396354, 12683329, 11767906, 8658148, 335046,
       10721473, 10722435, 343117921, 12683330, 303363, 9707617, 12387, 396385,
       12684321, 9673955, 8659109, 277091489, 9707618, 10753187, 396386, 12684353] 1728 rfl n hlo hhi

private theorem prefix1792 (n : ℕ) (hlo : 1792 ≤ n) (hhi : n < 1856) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [388, 12417, 397345, 12715041, 406881313, 366757, 11736225, 11493,
       12418, 9511, 304353, 9739297, 311657505, 11736226, 375559233, 367778,
       397378, 304354, 9739329, 335077, 10722465, 343118881, 10722436, 11768898,
       12716098, 303364, 9707649, 12419, 397409, 12717089, 9673956, 309566593,
       11736227, 9707650, 367779, 397410, 304355, 9739361, 311659553, 11703461,
       374510753, 9737381, 11768930, 12717122, 9739362, 311659585, 10722467, 10721476,
       343087233, 311596194, 376605762, 360, 11521, 368673, 397411, 12717153,
       406948897, 309566595, 277091492, 11522, 368705, 389, 12449, 10503] 1792 rfl n hlo hhi

private theorem prefix1856 (n : ℕ) (hlo : 1856 ≤ n) (hhi : n < 1920) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12420, 397441, 12718113, 368706, 11798593, 12450, 398401, 336098,
       397442, 304356, 9739393, 11798594, 377555009, 398402, 11523, 368737,
       11799585, 9739394, 311660609, 10722468, 343118977, 12748866, 368738, 270599,
       12451, 398433, 336099, 397443, 12718177, 406981665, 11799618, 8659170,
       398434, 12749889, 11494, 367809, 11769889, 376636449, 377587778, 277093442,
       12749890, 368739, 367810, 11769921, 10721477, 343087265, 335078, 10722497,
       343119905, 11799650, 11769922, 11524, 368769, 11800609, 10722498, 343119937,
       10979837985, 377588802, 376637506, 368770, 11800641, 12452, 398465, 336100] 1856 rfl n hlo hhi

private theorem prefix1920 (n : ℕ) (hlo : 1920 ≤ n) (hhi : n < 1984) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [397444, 12718209, 11736229, 11800642, 367781, 398466, 304357, 303335,
       9706721, 10722499, 343119969, 377620546, 11768994, 12750914, 368771, 11800673,
       10722469, 343119009, 10979808289, 343118980, 376607810, 408029250, 11800674, 8659172,
       390, 12481, 399393, 12780577, 408978465, 375559331, 377621570, 11768995,
       12482, 399425, 367812, 11769985, 376639521, 12052464673, 311596197, 376607842,
       399426, 12781633, 11769986, 376639553, 343087268, 10978792577, 10722500, 343120001,
       11525, 368801, 9512, 12483, 399457, 12782625, 9673958, 309566657,
       368802, 11801665, 12453, 398497, 336101, 398468, 12750977, 10755204] 1920 rfl n hlo hhi

private theorem prefix1984 (n : ℕ) (hlo : 1984 ≤ n) (hhi : n < 2048) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [11801666, 377653313, 398498, 12751937, 10755234, 12750978, 9739428, 9706724,
       310615169, 343120003, 12751938, 368803, 11801697, 304387, 399459, 12782689,
       330, 10561, 337953, 10814497, 8659173, 398499, 12751969, 10755235,
       10562, 337985, 10815521, 346096673, 277093538, 12751970, 408063041, 367813,
       337986, 11495, 367841, 11770913, 376669217, 408063042, 11801699, 11770018,
       10504, 336129, 10756129, 10563, 338017, 335079, 10722529, 343120929,
       336130, 10756161, 304388, 338018, 10816577, 10722530, 343120961, 10979870753,
       10756162, 344197185, 398500, 12752001, 367843, 11770977, 376671265, 344166532] 1984 rfl n hlo hhi

private theorem prefix2048 (n : ℕ) (hlo : 2048 ≤ n) (hhi : n < 2112) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [270600, 8659201, 12752002, 336131, 10756193, 8658151, 338019, 10816609,
       8659202, 277094465, 408064066, 11526, 361, 11553, 369697, 11830305,
       10564, 338049, 10817569, 368834, 11554, 12485, 399521, 391,
       12513, 400417, 12813345, 11802690, 369730, 399522, 12784705, 12514,
       400449, 367844, 11771009, 376672289, 11831362, 12784706, 368835, 11555,
       369761, 11832353, 378635297, 338051, 10817633, 368805, 11801761, 369762,
       399523, 12784737, 12515, 400481, 12815393, 11801762, 377656385, 398501,
       12752033, 10755237, 400482, 12815425, 11771011, 376672353, 12053515297, 12752034] 2048 rfl n hlo hhi

private theorem prefix2112 (n : ℕ) (hlo : 2112 ≤ n) (hhi : n < 2176) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [8659204, 11802723, 369763, 11832417, 378637345, 277060836, 10817635, 346164321,
       11801763, 377656417, 11832418, 368836, 11556, 10565, 338081, 10818593,
       338052, 10817665, 12752035, 11802754, 369794, 338082, 10818625, 12516,
       400513, 12816417, 410125345, 377688130, 11833410, 10818626, 367845, 400514,
       304359, 9739489, 311663649, 377656419, 378669122, 336133, 10756257, 369795,
       338083, 10818657, 10722533, 10817667, 346165345, 10756258, 344200257, 11833442,
       12486, 399553, 400515, 12816481, 410127393, 344200258, 11014408257, 12752036,
       399554, 12785729, 12816482, 9739491, 311663713, 8659205, 277094561, 408065154] 2112 rfl n hlo hhi

private theorem prefix2176 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n < 2240) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12785730, 409143361, 11833443, 10818659, 346197089, 277094562, 346165347, 11077291105,
       368837, 11557, 11527, 9513, 304417, 338084, 10818689, 346198049,
       11802786, 369826, 368866, 304418, 12517, 13, 417, 13345,
       427041, 13665313, 11803714, 9741378, 400546, 418, 13377, 428065,
       13698081, 438338593, 377718850, 11802787, 369827, 13378, 428097, 13699105,
       10566, 338113, 10819617, 346227745, 11834466, 428098, 13699137, 400547,
       419, 13409, 429089, 13730849, 12752037, 13699138, 438372417, 12817506,
       13410, 429121, 13731873, 439419937, 408065186, 438372418, 377689187, 11834467] 2176 rfl n hlo hhi

private theorem prefix2240 (n : ℕ) (hlo : 2240 ≤ n) (hhi : n < 2304) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [392, 12545, 401441, 338115, 10819681, 10722534, 343121089, 378702946,
       12546, 401473, 368868, 13411, 429153, 13732897, 439452705, 408065187,
       401474, 12847169, 11803778, 429154, 400548, 420, 13441, 430113,
       13763617, 303368, 9707777, 12547, 401505, 13442, 430145, 13764641,
       440468513, 9707778, 10756261, 401506, 11558, 369857, 429155, 13732961,
       338116, 10819713, 346230817, 12848194, 369858, 399557, 12785825, 12518,
       13443, 430177, 13765665, 440501281, 11835458, 12785826, 401507, 400578,
       430178, 13765697, 440502305, 14096073761, 378734658, 409146434, 12848226, 369859] 2240 rfl n hlo hhi

private theorem prefix2304 (n : ℕ) (hlo : 2304 ≤ n) (hhi : n < 2368) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12548, 401537, 12849185, 10819715, 346230881, 11802789, 369829, 368869,
       401538, 304391, 400579, 430179, 13765729, 440503329, 11834530, 11803810,
       12849218, 400549, 421, 13473, 431137, 13444, 430209, 13766689,
       440534049, 12817570, 13474, 362, 11585, 370721, 11863073, 379618337,
       377689251, 11834531, 431170, 11586, 370753, 338117, 10819745, 10567,
       338145, 10820641, 13797442, 370754, 11864129, 13475, 431201, 338146,
       430211, 13766753, 440536097, 11528, 368897, 431202, 11587, 370785,
       367847, 11771105, 376675361, 368898, 11804737, 12549, 401569, 336135] 2304 rfl n hlo hhi

private theorem prefix2368 (n : ℕ) (hlo : 2368 ≤ n) (hhi : n < 2432) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [401540, 12849281, 338147, 10820705, 10722535, 401570, 12850241, 10756322,
       431203, 13798497, 10820706, 13766755, 440536161, 12850242, 368899, 11804769,
       13798498, 370787, 13476, 431233, 13799457, 430212, 13766785, 8659207,
       401571, 12850273, 431234, 11588, 370817, 11866145, 379716641, 277094626,
       12850274, 369861, 368870, 11559, 369889, 11836449, 378766369, 338148,
       10820737, 11835554, 11803842, 369890, 400581, 422, 13505, 432161,
       13829153, 442532897, 377722946, 368900, 11804801, 13506, 432193, 13830177,
       11771108, 376675457, 12053614625, 11804802, 11835555, 432194, 369891, 11836513] 2368 rfl n hlo hhi

private theorem prefix2432 (n : ℕ) (hlo : 2432 ≤ n) (hhi : n < 2496) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [338118, 10819777, 10820739, 11834533, 11803813, 13830210, 11836514, 12818595,
       13507, 432225, 13831201, 442598433, 377722018, 442566722, 11804803, 13477,
       431265, 13800481, 431236, 13799553, 441585697, 13766788, 440537217, 431266,
       11589, 393, 12577, 402465, 12878881, 412124193, 378705059, 13800514,
       370850, 12578, 402497, 432227, 338149, 10820769, 346264609, 10820740,
       11867202, 402498, 431267, 13800545, 10820770, 13508, 432257, 13832225,
       368901, 11804833, 304392, 370851, 12579, 402529, 12880929, 9739495,
       11804834, 377754689, 401573, 12850337, 402530, 12880961, 13831267, 10820771] 2432 rfl n hlo hhi

private theorem prefix2496 (n : ℕ) (hlo : 2496 ≤ n) (hhi : n < 2560) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [10819780, 346232961, 12850338, 411210817, 12880962, 13800547, 441617505, 400582,
       432259, 13832289, 442633249, 11804835, 377754721, 9740547, 11867235, 402531,
       10568, 338177, 10821665, 346293281, 277094629, 12850339, 411210849, 12880994,
       338178, 12580, 402561, 12881953, 412222497, 411210850, 11835557, 11803845,
       369893, 402562, 304423, 9741537, 10820772, 346264705, 378737826, 377723042,
       336136, 10756353, 13509, 432289, 423, 13537, 433185, 13861921,
       10756354, 344203329, 432290, 11590, 13538, 433217, 13862945, 443614241,
       344203330, 378737827, 13833282, 370882, 433218, 13862977, 443615265, 338150] 2496 rfl n hlo hhi

private theorem prefix2560 (n : ℕ) (hlo : 2560 ≤ n) (hhi : n < 2624) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [10820801, 346265633, 442665026, 11868226, 13862978, 432291, 13833313, 13539,
       433249, 13863969, 443647009, 368902, 11560, 369921, 370883, 433250,
       338180, 10821761, 346296353, 11804866, 369922, 370853, 12581, 12551,
       401633, 402564, 12882049, 412225569, 11837506, 11867298, 402594, 401634,
       12852289, 12882050, 433251, 13864033, 443649057, 379753538, 12883010, 369923,
       11837537, 11868259, 432292, 13833345, 13540, 433281, 13864993, 11837538,
       11867299, 402595, 401635, 370884, 433282, 13865025, 443680801, 12850341,
       411210913, 12883042, 12852322, 369894, 11836609, 13864035, 443649121, 10820804] 2560 rfl n hlo hhi

private theorem prefix2624 (n : ℕ) (hlo : 2624 ≤ n) (hhi : n < 2688) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [346265729, 412257346, 11837539, 11836610, 12818629, 13510, 432321, 433283,
       13865057, 443681825, 378801250, 11804868, 369924, 432322, 13834305, 13865058,
       10821764, 346296449, 411210915, 377755778, 11837570, 13834306, 402596, 401636,
       12852353, 12882052, 412225665, 378737829, 378802242, 11836581, 12883074, 12852354,
       432323, 13834337, 13865059, 443681889, 14197820449, 10756357, 363, 11617,
       371745, 13541, 433313, 13866017, 433284, 13865089, 11618, 371777,
       370885, 12582, 11591, 370913, 11869217, 379814945, 371778, 11896897,
       11868322, 402626, 370914, 11869249, 10820805, 346265761, 338151, 10820833] 2624 rfl n hlo hhi

private theorem prefix2688 (n : ℕ) (hlo : 2688 ≤ n) (hhi : n < 2752) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [346266657, 11619, 371809, 11897889, 433315, 432324, 13834369, 13865091,
       11804869, 371810, 368903, 304424, 402627, 370915, 11869281, 11771111,
       376675553, 11897922, 11804898, 402597, 401637, 424, 13569, 434209,
       13894689, 10820835, 346266721, 12883106, 371811, 13570, 434241, 13895713,
       13834371, 442699873, 443682915, 412259394, 11897954, 434242, 11620, 371841,
       394, 12609, 403489, 12911649, 13865092, 13895746, 371842, 11898945,
       12610, 403521, 370916, 11869313, 379818017, 444663874, 11898946, 11897955,
       14, 449, 14369, 459809, 14713889, 470844449, 10820836, 346266753] 2688 rfl n hlo hhi

private theorem prefix2752 (n : ℕ) (hlo : 2752 ≤ n) (hhi : n < 2816) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [450, 14401, 460833, 12611, 13542, 433345, 13867041, 443745313,
       14402, 460865, 14747681, 403554, 433346, 13867073, 443746337, 376675556,
       460866, 14747713, 471926817, 451, 14433, 13572, 434305, 13897761,
       14747714, 9707784, 310649089, 14434, 461889, 434306, 403555, 433347,
       13867105, 443747361, 344203429, 11621, 371873, 11561, 369953, 11838497,
       12612, 403585, 12914721, 371874, 11899969, 369954, 14435, 461921,
       12583, 402657, 12885025, 11899970, 380799041, 11838530, 461922, 14781505,
       452, 14465, 462881, 14812193, 473990177, 378832962, 371875, 11900001] 2752 rfl n hlo hhi

private theorem prefix2816 (n : ℕ) (hlo : 2816 ≤ n) (hhi : n < 2880) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14466, 462913, 14813217, 403587, 433348, 13867137, 11900002, 11804901,
       462914, 461923, 14781537, 402659, 12885089, 412322849, 380800066, 377756834,
       14813250, 14781538, 13573, 14467, 462945, 434308, 13897857, 444731425,
       474024002, 11900003, 434338, 11592, 370945, 432326, 13834433, 13867139,
       443748449, 380800098, 13898818, 370946, 11870273, 12613, 403617, 338183,
       403588, 12914817, 413274145, 11870274, 379848769, 403618, 462947, 14814305,
       402660, 12885121, 412323873, 368904, 11804929, 453, 14497, 463905,
       14468, 462977, 14815265, 11804930, 377757761, 14498, 11622, 371905] 2816 rfl n hlo hhi

private theorem prefix2880 (n : ℕ) (hlo : 2880 ≤ n) (hhi : n < 2944) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [462978, 433349, 13867169, 13543, 433377, 463938, 371906, 11900993,
       14815298, 402630, 370918, 433378, 13868097, 14846018, 11900994, 380831809,
       14499, 463969, 434340, 462979, 14815329, 13897860, 10820838, 346266817,
       463970, 371907, 11901025, 370948, 11870337, 13834436, 433379, 13868129,
       371877, 11900065, 369957, 369927, 304425, 403620, 12915841, 10821860,
       11900066, 380802113, 11838626, 463971, 14847073, 13574, 425, 13601,
       435233, 13927457, 445678625, 14847074, 11901027, 14500, 13602, 435265,
       462980, 14815361, 474091553, 11900067, 380802145, 464002, 435266, 13928513] 2880 rfl n hlo hhi

private theorem prefix2944 (n : ℕ) (hlo : 2944 ≤ n) (hhi : n < 3008) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12614, 403649, 12916769, 433380, 13868161, 14848066, 13928514, 445712449,
       403650, 13603, 435297, 13929505, 445744161, 475138114, 445712450, 434341,
       454, 14529, 464929, 14877729, 476087329, 444731524, 380802147, 13898914,
       14530, 12584, 402689, 403651, 433350, 13867201, 13868163, 443781217,
       464962, 402690, 403621, 12915873, 435299, 13929569, 445746209, 346299524,
       14878786, 12886082, 12915874, 14531, 464993, 434372, 13604, 435329,
       13930529, 445776929, 14501, 464033, 402691, 464004, 435330, 13930561,
       10570, 338241, 464034, 371909, 11901089, 11623, 371937, 11901985] 2944 rfl n hlo hhi

private theorem prefix3008 (n : ℕ) (hlo : 3008 ≤ n) (hhi : n < 3072) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [338242, 10823745, 14849090, 11901090, 380834881, 371938, 464995, 14879841,
       402662, 435331, 13930593, 445778977, 14264927265, 464035, 14849121, 12886115,
       14532, 465025, 14880801, 338243, 10823777, 14849122, 11901091, 380834913,
       465026, 402692, 12886145, 10823778, 13867204, 11900069, 380802209, 11838629,
       14880834, 12886146, 12915876, 12885187, 13930595, 445779041, 376675559, 378836130,
       14849123, 475171937, 434373, 13605, 13575, 434401, 435332, 13930625,
       445780001, 380834915, 464036, 395, 12641, 404513, 12944417, 414221345,
       338244, 10823809, 14849154, 12642, 404545, 371940, 11902081, 12615] 3008 rfl n hlo hhi

private theorem prefix3072 (n : ℕ) (hlo : 3072 ≤ n) (hhi : n < 3136) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [403681, 12917793, 413369377, 404546, 12945473, 11902082, 435363, 403682,
       12917825, 13930627, 445780065, 12945474, 369928, 14533, 12643, 455,
       14561, 465953, 14910497, 10823811, 11837698, 465058, 404578, 14562,
       465985, 14911521, 403683, 433382, 13868225, 14881858, 12946498, 465986,
       14911553, 13931619, 12917858, 13868226, 443783233, 476219458, 414287938, 14911554,
       465059, 404579, 14563, 466017, 434404, 13900929, 13930628, 464037,
       14849185, 12946530, 466018, 12644, 404609, 338245, 10823841, 14849186,
       10823812, 346361985, 371941, 404610, 369959, 11838689, 378838049, 403684] 3072 rfl n hlo hhi

private theorem prefix3136 (n : ℕ) (hlo : 3136 ≤ n) (hhi : n < 3200) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12917889, 413372449, 11902114, 12947522, 11838690, 466019, 13606, 435393,
       13932577, 445842465, 14849187, 475173985, 11837700, 465060, 435394, 14564,
       466049, 14913569, 477234209, 346361987, 378806402, 14881922, 13932610, 466050,
       403654, 12916929, 12917891, 13868228, 443783297, 476221506, 445843522, 14913602,
       12916930, 435395, 13932641, 445844513, 14267024417, 475173987, 11624, 371969,
       14534, 465089, 466051, 14913633, 13900932, 444829825, 371970, 11903041,
       12645, 404641, 12585, 402721, 12887073, 10823844, 11903042, 380897345,
       404642, 12948545, 402722, 12887105, 403685, 426, 13633, 436257] 3136 rfl n hlo hhi

private theorem prefix3200 (n : ℕ) (hlo : 3200 ≤ n) (hhi : n < 3264) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [13960225, 371971, 11903073, 465091, 14882913, 13634, 436289, 13961249,
       446759969, 11903074, 465061, 404643, 14565, 466081, 14914593, 466052,
       338246, 10823873, 14881954, 12948578, 466082, 13576, 434433, 13901857,
       13635, 436321, 433383, 13868257, 14914626, 434434, 13901889, 444860449,
       436322, 13962305, 13868258, 443784257, 477268034, 13901890, 371972, 466083,
       12616, 403713, 12918817, 10823875, 14849189, 475174049, 11903106, 14914658,
       403714, 12918849, 402724, 436323, 13962337, 13868259, 443784289, 11902117,
       456, 14593, 466977, 14943265, 12917924, 13636, 436353, 13963297] 3200 rfl n hlo hhi

private theorem prefix3264 (n : ℕ) (hlo : 3264 ≤ n) (hhi : n < 3328) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14594, 467009, 14944289, 403715, 434406, 13607, 435425, 13933601,
       467010, 14944321, 14881956, 12646, 404673, 435426, 13933633, 14913668,
       14944322, 478218305, 476222594, 14595, 467041, 434436, 13901953, 403686,
       436355, 13963361, 13868260, 467042, 14945345, 13901954, 12918883, 12917954,
       435427, 13933665, 445877281, 371973, 11903137, 465093, 404675, 14566,
       466113, 14915617, 477299745, 11903138, 380900417, 404645, 467043, 466114,
       402695, 12886241, 12917955, 13963363, 446827617, 12948642, 14945378, 14915650,
       14596, 467073, 13637, 436385, 13964321, 436356, 13963393, 446828577] 3264 rfl n hlo hhi

private theorem prefix3328 (n : ℕ) (hlo : 3328 ≤ n) (hhi : n < 3392) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [467074, 14946369, 436386, 11594, 371009, 435428, 13933697, 14881957,
       14946370, 466085, 14914721, 371010, 11872321, 13933698, 445878337, 338247,
       10823905, 14914722, 434437, 467075, 371943, 436387, 13964385, 10823906,
       13963395, 446828641, 13901986, 370952, 11870465, 13964386, 371011, 11872353,
       13933699, 445878369, 444863554, 11870466, 14914723, 403717, 12918945, 466116,
       14915713, 477302817, 10823907, 346365025, 477271138, 12918946, 14946403, 15,
       481, 15393, 492577, 15762465, 504398881, 14597, 467105, 482,
       15425, 493601, 436388, 13964417, 446861345, 467106, 371974, 15426] 3328 rfl n hlo hhi

private theorem prefix3392 (n : ℕ) (hlo : 3392 ≤ n) (hhi : n < 3456) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [493633, 15796257, 435429, 371012, 11872385, 14947394, 11903170, 493634,
       404677, 12949665, 483, 15457, 494625, 15828001, 506496033, 15796290,
       467107, 14947425, 15458, 494657, 15829025, 13638, 436417, 13965345,
       14947426, 11903171, 494658, 15829057, 506529825, 436418, 13965377, 446892065,
       11903141, 380900513, 15829058, 12949667, 466117, 15459, 14567, 466145,
       14916641, 477332513, 12948645, 14947427, 14915746, 494690, 13608, 484,
       15489, 495649, 15860769, 507544609, 477303874, 467108, 435458, 15490,
       495681, 15861793, 13964420, 446861441, 14299566113, 14947458, 13934658, 495682] 3392 rfl n hlo hhi

private theorem prefix3456 (n : ℕ) (hlo : 3456 ≤ n) (hhi : n < 3520) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [396, 12673, 405537, 12977185, 415269921, 478318658, 14914725, 15861826,
       12674, 405569, 15491, 495713, 15862817, 507610145, 477271202, 13901989,
       14598, 457, 14625, 468001, 14976033, 436420, 13965441, 446894113,
       467138, 14626, 468033, 12675, 405601, 435430, 13933761, 445880353,
       14948418, 468034, 14977089, 405602, 12979265, 495715, 466148, 14916737,
       477335585, 14977090, 479266881, 467139, 485, 15521, 496673, 15492,
       495745, 15863841, 467109, 14947489, 15522, 496705, 405603, 495746,
       338248, 10823937, 14947490, 11903173, 496706, 371975, 369961, 466118] 3456 rfl n hlo hhi

private theorem prefix3520 (n : ℕ) (hlo : 3520 ≤ n) (hhi : n < 3584) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12676, 405633, 12980257, 415368225, 15894594, 11903202, 11838754, 15523,
       427, 13665, 437281, 13992993, 447775777, 14947491, 478319713, 496738,
       13666, 14628, 468097, 14979105, 13639, 436449, 13966369, 15895618,
       437314, 468098, 14979137, 405635, 436450, 13966401, 446924833, 508659778,
       13994050, 14979138, 496739, 13667, 437345, 13995041, 14916740, 10823910,
       346365121, 479332418, 15895650, 437346, 15524, 496769, 15896609, 436451,
       13966433, 13868263, 14947492, 12648, 404737, 12951585, 12980323, 13966434,
       10823940, 346366081, 478319746, 404738, 12951617, 12677, 405665, 403719] 3520 rfl n hlo hhi

private theorem prefix3584 (n : ℕ) (hlo : 3584 ≤ n) (hhi : n < 3648) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [405636, 12980353, 415371297, 12951618, 414451777, 405666, 12981313, 486,
       15553, 497697, 15926305, 509641761, 11837704, 467141, 14629, 15554,
       497729, 468100, 14979201, 479334433, 436452, 13966465, 468130, 497730,
       405667, 12981345, 12919011, 12980355, 435431, 13933793, 14980162, 15927362,
       12981346, 415403073, 15555, 497761, 15928353, 509707297, 479365186, 509675586,
       14948515, 15525, 496801, 15897633, 496772, 436422, 13965505, 13966467,
       446926945, 496802, 15897665, 404740, 12951681, 13965506, 446896193, 13933795,
       445881441, 15897666, 11903205, 12951682, 14915781, 497763, 466150, 14916801] 3584 rfl n hlo hhi

private theorem prefix3648 (n : ℕ) (hlo : 3648 ≤ n) (hhi : n < 3712) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12980356, 415371393, 380902562, 414453826, 496803, 13669, 437409, 15556,
       497793, 15929377, 509740065, 16311682081, 15897698, 437410, 11626, 372033,
       11905057, 436453, 13966497, 446927905, 13966468, 13997122, 372034, 11905089,
       12678, 405697, 371015, 11872481, 13933796, 445881473, 11905090, 15897699,
       405698, 12982337, 497795, 15929441, 509742113, 16311747617, 371976, 11903233,
       467142, 14630, 468161, 14981153, 13966499, 13965508, 11903234, 380903489,
       404741, 468162, 402728, 405699, 12982369, 11872483, 379919457, 445881475,
       12951714, 14981186, 405669, 12981409, 12919013, 13640, 436481, 13967393] 3648 rfl n hlo hhi

private theorem prefix3712 (n : ℕ) (hlo : 3712 ≤ n) (hhi : n < 3776) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [446956577, 11903235, 12981410, 14948547, 15557, 497825, 487, 15585,
       498721, 15959073, 14948517, 468133, 497826, 15930433, 15586, 498753,
       12618, 403777, 12920865, 14980258, 15930434, 434440, 498754, 15960129,
       403778, 12920897, 11872484, 379919489, 509773890, 13902082, 15960130, 497827,
       458, 14657, 469025, 15008801, 480281633, 444866626, 496805, 15897761,
       14658, 469057, 15009825, 403779, 436454, 13966529, 15897762, 508728385,
       469058, 15009857, 12887300, 12920930, 13966530, 446928961, 508728386, 380902565,
       14600, 467201, 14950433, 14659, 469089, 436484, 13967489, 446959649] 3712 rfl n hlo hhi

private theorem prefix3776 (n : ℕ) (hlo : 3776 ≤ n) (hhi : n < 3840) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [467202, 14950465, 437413, 469090, 497828, 435463, 15588, 498817,
       15962145, 510788641, 13997218, 372037, 12649, 404769, 498818, 15962177,
       403780, 12920961, 413470753, 467203, 404770, 405701, 469091, 12679,
       405729, 12983329, 415466529, 14950498, 12952642, 12982434, 15010914, 15558,
       14660, 469121, 15011873, 11903237, 380903585, 14948549, 468165, 497858,
       14631, 468193, 14982177, 12920963, 13966532, 12951717, 14981282, 15931458,
       468194, 14982209, 405731, 12983393, 13933798, 445881537, 479401026, 12981413,
       467204, 14950529, 497859, 469123, 15011937, 13967492, 446959745, 415405218] 3776 rfl n hlo hhi

private theorem prefix3840 (n : ℕ) (hlo : 3840 ≤ n) (hhi : n < 3904) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14950530, 497829, 15930529, 15589, 498849, 15963169, 498820, 15962241,
       14980261, 15930530, 509776961, 498850, 404772, 403781, 12920993, 10823943,
       12920964, 413470849, 13902085, 15963202, 12952706, 12920994, 15011939, 405732,
       12983425, 415469601, 444866722, 11870472, 15930531, 14661, 469153, 13671,
       437473, 13999137, 447972385, 15897765, 508728481, 469154, 372038, 437474,
       468196, 14982273, 479432737, 436455, 13966561, 15012930, 11905218, 488,
       15617, 499745, 15991841, 13966562, 446929985, 467205, 14950561, 15618,
       499777, 15992865, 437475, 13999201, 447974433, 14950562, 11903238, 499778] 3840 rfl n hlo hhi

private theorem prefix3904 (n : ℕ) (hlo : 3904 ≤ n) (hhi : n < 3968) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15992897, 468166, 14981313, 498852, 15963265, 510824481, 13966563, 15992898,
       11905189, 404773, 15619, 499809, 15993889, 12920996, 413471873, 511772738,
       14950563, 12952738, 499810, 15993921, 405733, 428, 13697, 438305,
       14025761, 448824353, 15993922, 511805505, 497861, 13698, 15590, 498881,
       15964193, 510854177, 511805506, 14981285, 15931554, 438338, 498882, 15964225,
       403782, 12921025, 413472801, 13966564, 446930049, 14026818, 435464, 15620,
       13699, 438369, 14027809, 13933799, 445881569, 14950564, 13934850, 499842,
       14662, 469185, 15013921, 480445473, 15374255137, 478418050, 15930533, 15994946] 3904 rfl n hlo hhi

private theorem prefix3968 (n : ℕ) (hlo : 3968 ≤ n) (hhi : n < 4032) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12680, 405761, 12984353, 12921027, 13966534, 446929089, 509777058, 511838274,
       405762, 12984385, 499843, 438371, 14027873, 448891937, 445881571, 444866725,
       467206, 14632, 468225, 469187, 15013985, 13700, 438401, 14028833,
       14950594, 11627, 372065, 405763, 437477, 438402, 498884, 15964289,
       338250, 372066, 11906113, 12984418, 404774, 372039, 11905249, 380967969,
       10824002, 11906114, 380995649, 14950595, 15621, 499873, 15995937, 499844,
       438403, 14028897, 14950565, 478418081, 499874, 15995969, 12984419, 497862,
       469188, 15014017, 480448545, 10824003, 15995970, 11903239, 14981317, 15931586] 3968 rfl n hlo hhi

private theorem prefix4032 (n : ℕ) (hlo : 4032 ≤ n) (hhi : n < 4096) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [405764, 12984449, 415502369, 346368098, 511871042, 380903650, 12952741, 499875,
       13672, 437505, 14000161, 14028899, 448924769, 478418083, 414487714, 15996002,
       437506, 468228, 13701, 438433, 436487, 438404, 14028929, 448925729,
       14000194, 372068, 438434, 12650, 404801, 15591, 498913, 15965217,
       10824004, 11906178, 14029890, 404802, 12953665, 498914, 15965249, 403783,
       12921057, 413473825, 448956482, 459, 14689, 470049, 15041569, 12921058,
       14028931, 448925793, 478418084, 14690, 470081, 469189, 404803, 14663,
       469217, 15014945, 480478241, 470082, 15042625, 405765, 12984481, 469218] 4032 rfl n hlo hhi

private theorem prefix4096 (n : ℕ) (hlo : 4096 ≤ n) (hhi : n < 4160) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16, 513, 16417, 525345, 16811041, 12984482, 14691, 15622,
       514, 16449, 526369, 16843809, 539001889, 14950597, 470114, 499906,
       16450, 526401, 469219, 15015009, 13967588, 14028932, 372069, 11906209,
       526402, 16844865, 15015010, 515, 16481, 527393, 16876577, 540050465,
       16844866, 470115, 499907, 16482, 527425, 16877601, 540083233, 12921060,
       413473921, 499877, 15996065, 14692, 470145, 13702, 438465, 14030881,
       448988193, 15996066, 511874113, 470146, 15044673, 438466, 16483, 527457,
       16878625, 540116001, 380903653, 15044674, 15043683, 14030914, 527458, 468199] 4096 rfl n hlo hhi

private theorem prefix4160 (n : ℕ) (hlo : 4160 ≤ n) (hhi : n < 4224) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [516, 16513, 528417, 16909345, 15996067, 437509, 470147, 499908,
       16514, 528449, 16910369, 541131809, 511874146, 14000290, 372040, 438437,
       528450, 527459, 16878689, 540118049, 446962820, 448009282, 11905282, 14029986,
       404805, 12681, 405793, 16515, 528481, 16911393, 541164577, 448959554,
       12953762, 405794, 12985409, 528482, 16911425, 13642, 436545, 13969441,
       14693, 470177, 14633, 468257, 14984225, 436546, 13969473, 447023137,
       470178, 372070, 468258, 14984257, 405795, 12985441, 528483, 16911457,
       15045698, 11906242, 14984258, 479496257, 12985442, 517, 16545, 529441] 4160 rfl n hlo hhi

private theorem prefix4224 (n : ℕ) (hlo : 4224 ≤ n) (hhi : n < 4288) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16516, 528513, 16912417, 470179, 499909, 16546, 15623, 499937,
       528514, 16912449, 541198369, 15045730, 15997090, 529474, 499938, 15998017,
       403784, 12921089, 413474849, 11906213, 380998817, 16943170, 15998018, 11838761,
       16547, 529505, 16944161, 528515, 16912481, 541199393, 15045731, 15997091,
       14664, 13673, 437537, 14001185, 448037921, 436548, 13969537, 447025185,
       469250, 437538, 468260, 14984321, 13703, 438497, 14031905, 449020961,
       15016002, 14001218, 14984322, 529507, 438498, 498918, 15965377, 510892065,
       467208, 14950657, 478421025, 469251, 437539, 16548, 529537, 16945185] 4224 rfl n hlo hhi

private theorem prefix4288 (n : ℕ) (hlo : 4288 ≤ n) (hhi : n < 4352) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [528516, 16912513, 14000293, 14694, 470209, 529538, 499940, 438499,
       14031969, 449023009, 448009378, 470210, 404776, 12952833, 15998082, 469222,
       15015105, 480483361, 15375467553, 15046722, 12952834, 12953765, 405797, 405767,
       518, 16577, 530465, 16974881, 543196193, 414520482, 470211, 499910,
       16578, 530497, 436549, 13969569, 447026209, 470181, 15045793, 468261,
       530498, 16975937, 13969570, 371018, 438500, 14032001, 11906245, 14984354,
       372071, 11906273, 12984547, 16579, 530529, 16976929, 543261729, 10824007,
       11906274, 15046755, 16549, 529569, 16946209, 529540, 16945281, 542248993] 4288 rfl n hlo hhi

private theorem prefix4352 (n : ℕ) (hlo : 4352 ≤ n) (hhi : n < 4416) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15045795, 15997093, 529570, 470212, 15046785, 438470, 14031041, 14032003,
       449024097, 511906978, 16946242, 15046786, 12952836, 14031042, 530531, 16976993,
       543263777, 17384440865, 542279746, 481497154, 414490754, 529571, 16946273, 490,
       15681, 501793, 16057377, 513836065, 511906979, 469253, 437541, 15682,
       501825, 16058401, 13969572, 447026305, 14304841761, 15016098, 12651, 404833,
       12954657, 438501, 429, 13729, 439329, 14058529, 404834, 15624,
       499969, 405798, 13730, 439361, 498919, 15965409, 12954690, 499970,
       15999041, 12985538, 439362, 14059585, 15965410, 436550, 13969601, 15999042] 4352 rfl n hlo hhi

private theorem prefix4416 (n : ℕ) (hlo : 4416 ≤ n) (hhi : n < 4480) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [470213, 404835, 14695, 470241, 15047713, 13731, 439393, 14060577,
       15046818, 12954722, 470242, 15047745, 12985539, 439394, 469223, 15015137,
       480484385, 414551106, 15047746, 12985509, 12984549, 16581, 530593, 519,
       16609, 531489, 17007649, 15046819, 12954723, 530594, 499942, 16610,
       531521, 17008673, 15045797, 481465505, 14984357, 16979010, 404836, 531522,
       12682, 405825, 13732, 439425, 14061601, 11906277, 12954754, 499972,
       405826, 12986433, 16611, 531553, 17009697, 544310305, 414552130, 529573,
       460, 14721, 471073, 15074337, 482378785, 13969604, 447027329, 16946338] 4416 rfl n hlo hhi

private theorem prefix4480 (n : ℕ) (hlo : 4480 ≤ n) (hhi : n < 4544) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14722, 471105, 470244, 405827, 438502, 439427, 14061665, 449973281,
       471106, 15075393, 15047810, 12986466, 14032066, 531555, 17009761, 544312353,
       15075394, 468232, 14983425, 14723, 15685, 501921, 16061473, 16612,
       531585, 372072, 11906305, 471138, 501922, 16061505, 12986467, 531586,
       17010753, 11906306, 381001793, 404837, 12954785, 404777, 12952865, 13733,
       439457, 14062625, 439428, 14061697, 499973, 15999137, 471139, 439458,
       16582, 530625, 531587, 17010785, 15999138, 511972417, 15076450, 14062658,
       14724, 471169, 15077409, 482477089, 436551, 13969633, 12954787, 470245] 4480 rfl n hlo hhi

private theorem prefix4544 (n : ℕ) (hlo : 4544 ≤ n) (hhi : n < 4608) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [471170, 468263, 439459, 14062689, 13969634, 14061699, 449974369, 15047842,
       437512, 14000385, 14062690, 530627, 16980065, 17010787, 544345185, 481530946,
       14000386, 14983428, 530597, 471171, 16613, 531617, 17011745, 531588,
       17010817, 11906308, 16979106, 404808, 531618, 499943, 15998177, 17010818,
       544346177, 381001858, 543331394, 12953858, 17011778, 405829, 12986529, 439460,
       14062721, 450007073, 14061700, 14696, 470273, 15048737, 15077475, 15686,
       501953, 16062497, 17010819, 470274, 15048769, 14725, 471201, 501954,
       471172, 15077505, 482480161, 15048770, 13969636, 471202, 404838, 12954817] 4544 rfl n hlo hhi

private theorem prefix4608 (n : ℕ) (hlo : 4608 ≤ n) (hhi : n < 4672) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [520, 16641, 13734, 439489, 14063649, 15078466, 470275, 499974,
       16642, 532545, 439490, 14063681, 15965414, 510893249, 15048802, 15999170,
       532546, 501925, 16061601, 15077507, 531620, 17011841, 11906309, 17010820,
       17041474, 16061602, 470246, 16643, 532577, 439491, 14063713, 450038817,
       12954789, 15048803, 15047874, 532578, 439461, 14062753, 15015142, 14062724,
       450007169, 15999141, 511972513, 470276, 15048833, 530629, 13705, 16614,
       531649, 17012769, 544408609, 15048834, 481562689, 471204, 438562, 531650,
       17012801, 13969637, 447028385, 481562690, 15047845, 15078530, 14033986, 17012802] 4608 rfl n hlo hhi

private theorem prefix4672 (n : ℕ) (hlo : 4672 ≤ n) (hhi : n < 4736) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16644, 532609, 439492, 14063745, 450039841, 14000389, 15048835, 15999172,
       532610, 438563, 531651, 17012833, 544410657, 448012450, 11905288, 16979109,
       14726, 471233, 15079457, 482542625, 17011844, 544379009, 380969218, 543331490,
       471234, 405800, 12985601, 532611, 17043553, 14063747, 450039905, 14401276961,
       15079490, 12985602, 491, 15713, 502817, 436552, 13969665, 447029281,
       470277, 15048865, 15714, 502849, 501957, 16062625, 15687, 501985,
       16063521, 11906310, 502850, 16091201, 16062626, 15078532, 501986, 16063553,
       403786, 12921153, 16091202, 12954821, 414554273, 15715, 502881, 439493] 4672 rfl n hlo hhi

private theorem prefix4736 (n : ℕ) (hlo : 4736 ≤ n) (hhi : n < 4800) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [532612, 13735, 439521, 14064673, 15999173, 502882, 499975, 15999201,
       14666, 469313, 15018017, 15965415, 510893281, 16092226, 15999202, 511974465,
       469314, 15018049, 480577569, 12921155, 13969638, 447028417, 511974466, 15047877,
       502883, 470247, 15047905, 17043587, 439523, 14064737, 450071585, 481532066,
       469256, 437544, 15716, 502913, 16093217, 13969668, 447029377, 14304940065,
       15016194, 14001410, 502914, 438565, 531653, 17012897, 16615, 531681,
       17013793, 544441377, 16093250, 12683, 405857, 12987425, 531682, 17013825,
       12921156, 413476993, 514984002, 405858, 12987457, 502915, 16093281, 405831] 4736 rfl n hlo hhi

private theorem prefix4800 (n : ℕ) (hlo : 4800 ≤ n) (hhi : n < 4864) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12986593, 439524, 14064769, 470278, 14697, 470305, 15049761, 501958,
       469316, 531683, 17013857, 15048898, 470306, 471237, 405859, 14727,
       471265, 15080481, 482575393, 481564738, 15049794, 15079586, 12987490, 471266,
       16646, 521, 16673, 533537, 17073185, 546341921, 15048899, 15717,
       502945, 16674, 533569, 17074209, 17013859, 15048869, 481563809, 502946,
       16094273, 533570, 471267, 501989, 16063649, 514036769, 531684, 17013889,
       11906311, 17074242, 15080546, 532675, 16675, 533601, 17075233, 546407457,
       381001954, 546375746, 502947, 13675, 437601, 14003233, 439525, 14064801] 4800 rfl n hlo hhi

private theorem prefix4864 (n : ℕ) (hlo : 4864 ≤ n) (hhi : n < 4928) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [450073633, 14064772, 16094306, 437602, 470308, 469317, 438566, 531654,
       17012929, 17013891, 544444513, 14003266, 15049858, 15018146, 14034114, 533603,
       17075297, 546409505, 17485104161, 13969639, 447028449, 16094307, 437603, 15688,
       502017, 16676, 533633, 17076257, 546440225, 15016197, 14003298, 502018,
       16064577, 533634, 17076289, 546441249, 544444515, 480518306, 404840, 12954881,
       471238, 15079617, 13736, 439553, 14065697, 450102305, 12954882, 499976,
       405861, 17, 545, 17441, 558113, 17859617, 571507745, 15999234,
       12987554, 546, 17473, 559137, 17892385, 13706, 438593, 14034977] 4864 rfl n hlo hhi

private theorem prefix4928 (n : ℕ) (hlo : 4928 ≤ n) (hhi : n < 4992) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15048901, 17474, 559169, 468265, 14984481, 438594, 501990, 16063681,
       514037793, 559170, 17893441, 14984482, 547, 461, 14753, 472097,
       15107105, 17893442, 572590145, 479503426, 17506, 14754, 16677, 16647,
       532705, 533636, 17076353, 546443297, 560194, 472130, 533666, 532706,
       469318, 15018177, 480581665, 510893286, 17926210, 15108162, 17077314, 17507,
       14755, 472161, 439556, 14065793, 450105377, 483461186, 546474050, 560226,
       472162, 548, 17537, 561185, 17957921, 574653473, 18388911137, 17927234,
       14728, 17538, 561217, 17958945, 574686241, 438596, 14035073, 449122337] 4928 rfl n hlo hhi

private theorem prefix4992 (n : ℕ) (hlo : 4992 ≤ n) (hhi : n < 5056) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [471298, 561218, 560227, 472163, 15109217, 438567, 531686, 17013953,
       15081538, 17958978, 17927266, 405862, 17539, 14756, 472193, 15110177,
       483525665, 14983432, 479469825, 471299, 561250, 472194, 533668, 532708,
       17046657, 17076356, 546443393, 15081570, 470310, 15049921, 17077378, 17046658,
       14034147, 17013955, 544446561, 12954885, 15049922, 15079621, 12987587, 561251,
       472195, 15110241, 14065796, 450105473, 15999237, 12987557, 549, 17569,
       562209, 17540, 561281, 17960993, 574751777, 415601826, 17570, 562241,
       471300, 15719, 503009, 16096289, 13969671, 14035076, 562242, 17991745] 4992 rfl n hlo hhi

private theorem prefix5056 (n : ℕ) (hlo : 5056 ≤ n) (hhi : n < 5120) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15081602, 503010, 16096321, 404810, 12953921, 501991, 16063713, 514038817,
       14000392, 17571, 14757, 472225, 561283, 472196, 15110273, 12921159,
       413477089, 562274, 472226, 14698, 470337, 15050785, 17077380, 17046660,
       439527, 14064865, 15111234, 470338, 15050817, 15018181, 12953923, 469319,
       15018209, 480582689, 483559490, 15050818, 562275, 472227, 15111265, 15018210,
       522, 16705, 534561, 470280, 15048961, 15111266, 17572, 492,
       15745, 503841, 16122913, 15048962, 481566785, 471301, 562306, 15746,
       503873, 503012, 16096385, 515084321, 447029476, 15081634, 17993794, 503874] 5056 rfl n hlo hhi

private theorem prefix5120 (n : ℕ) (hlo : 5120 ≤ n) (hhi : n < 5184) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16648, 532737, 439558, 16707, 534625, 531687, 17013985, 16123970,
       532738, 550, 17601, 563233, 18023457, 17013986, 544447553, 515967042,
       17047618, 17602, 563265, 470340, 15050881, 438598, 14035137, 449124385,
       14064868, 563266, 18024513, 532739, 17047649, 14035138, 534627, 17108065,
       17013987, 18024514, 576784449, 17047650, 17603, 14758, 472257, 15112225,
       16708, 534657, 17109025, 17573, 562337, 472258, 562308, 15748,
       16679, 533729, 17079329, 562338, 17994817, 15112258, 503013, 503938,
       533730, 17079361, 546539553, 17994818, 575834177, 483592258, 16096418, 563299] 5120 rfl n hlo hhi

private theorem prefix5184 (n : ℕ) (hlo : 5184 ≤ n) (hhi : n < 5248) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [12684, 405889, 12988449, 534659, 17109089, 17013988, 562339, 472229,
       405890, 17604, 563329, 533731, 17079393, 436554, 13969729, 15111330,
       470341, 14729, 471329, 15082529, 482640929, 13969730, 447031361, 483562562,
       15050914, 471330, 15082561, 405891, 12988513, 14034150, 17109091, 547490913,
       481629250, 15082562, 15720, 503041, 563331, 16709, 534689, 17110049,
       534660, 17109121, 503042, 562340, 15749, 503969, 502023, 503940,
       533732, 17079425, 16097346, 17994882, 503970, 16127041, 16064738, 16126082,
       17079426, 546541633, 515115074, 575836226, 16127042, 503043, 16097377, 18026595] 5184 rfl n hlo hhi

private theorem prefix5248 (n : ℕ) (hlo : 5248 ≤ n) (hhi : n < 5312) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [534691, 439559, 14065889, 17109123, 547491937, 16097378, 17605, 563361,
       551, 17633, 564257, 18056225, 577799201, 13969732, 563362, 18027585,
       17634, 564289, 18057249, 577831969, 438599, 14035169, 18027586, 576882753,
       564290, 18057281, 14984487, 17110115, 14035170, 16063718, 514038977, 16449247265,
       18057282, 563363, 503044, 17635, 14759, 472289, 15113249, 483623969,
       562341, 17994913, 16097410, 564322, 472290, 533733, 532711, 17046753,
       17994914, 575837249, 515117122, 405864, 12987649, 17079458, 17046754, 15018214,
       480582849, 15378651169, 16483747906, 12987650, 18027619, 405893, 564323, 472291] 5248 rfl n hlo hhi

private theorem prefix5312 (n : ℕ) (hlo : 5312 ≤ n) (hhi : n < 5376) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16710, 534721, 17111073, 17994915, 470312, 15049985, 563364, 15750,
       17636, 564353, 18059297, 577897505, 372075, 11906401, 471333, 504002,
       564354, 18059329, 577898529, 11872586, 11906402, 381004865, 15082658, 16128066,
       532742, 16680, 533761, 534723, 17111137, 17013990, 544447681, 503045,
       16097441, 17606, 563393, 564355, 472292, 15113345, 483627041, 16097442,
       17994916, 563394, 18028609, 18059362, 15113346, 17079460, 17046756, 545496193,
       575837314, 18028610, 576915521, 17047747, 533763, 17080417, 17111139, 547556449,
       544447683, 576915522, 16097443, 437608, 563395, 472262, 15112385, 15690] 5312 rfl n hlo hhi

private theorem prefix5376 (n : ℕ) (hlo : 5376 ≤ n) (hhi : n < 5440) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [502081, 16066593, 514130977, 563365, 18027681, 17637, 564385, 502082,
       564356, 18059393, 577900577, 18027682, 11906404, 564386, 404842, 12954945,
       503015, 16096481, 13738, 439617, 14067745, 18060354, 12954946, 502024,
       405894, 533764, 439618, 14067777, 16063719, 514039009, 14699, 470369,
       564387, 563396, 18028673, 18059395, 15113348, 17994917, 470370, 15051841,
       18060386, 471334, 470343, 15050977, 481631265, 439619, 14067809, 14064871,
       12987653, 552, 17665, 523, 16737, 535585, 17138721, 548439073,
       415604898, 17666, 565313, 16738, 535617, 534725, 17111201, 16711] 5376 rfl n hlo hhi

private theorem prefix5440 (n : ℕ) (hlo : 5440 ≤ n) (hhi : n < 5504) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [534753, 565314, 18090049, 535618, 504005, 564388, 15751, 504033,
       16129057, 18090050, 578881601, 17139778, 17667, 14760, 16739, 535649,
       405834, 12986689, 439620, 14067841, 565346, 472322, 535650, 532743,
       17047777, 17080452, 534755, 17112161, 18091074, 15114306, 470372, 15051905,
       17638, 564417, 18061345, 577963041, 578914370, 483657794, 15051906, 565347,
       564418, 535651, 17140833, 12986691, 14035174, 14067843, 450170977, 18091106,
       462, 14785, 473121, 16740, 535681, 17141793, 548537377, 578915394,
       14786, 473153, 15140897, 535682, 502085, 16066721, 514135073, 534756] 5440 rfl n hlo hhi

private theorem prefix5504 (n : ℕ) (hlo : 5504 ≤ n) (hhi : n < 5568) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [473154, 15140929, 564389, 18060449, 16066722, 18060420, 504036, 533735,
       17079521, 546544673, 18060450, 14787, 473185, 472324, 535683, 439621,
       14067873, 450171937, 14067844, 473186, 15141953, 15114370, 17141858, 405895,
       534726, 17111233, 17112195, 470373, 15051937, 470313, 15050017, 504006,
       564420, 18061441, 17079523, 15051938, 11906406, 15050018, 473187, 15141985,
       471335, 15082721, 14067875, 450172001, 381004994, 481600578, 17669, 565409,
       14788, 473217, 16681, 533793, 17081377, 546604065, 565410, 18093121,
       473218, 563398, 533794, 17081409, 534757, 17112225, 18093122, 17112196] 5504 rfl n hlo hhi

private theorem prefix5568 (n : ℕ) (hlo : 5568 ≤ n) (hhi : n < 5632) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15142978, 18028738, 17081410, 504037, 493, 15777, 504865, 16155681,
       516981793, 565411, 472325, 473219, 15778, 504897, 16156705, 14067876,
       450172033, 18093154, 15114402, 470344, 504898, 16156737, 517015585, 502086,
       16066753, 514136097, 483660866, 15051010, 16156738, 564421, 18061473, 15779,
       504929, 16157729, 517047329, 481632322, 18093155, 18061474, 15143011, 504930,
       16712, 534785, 439622, 14067905, 450172961, 14789, 473249, 15752,
       504065, 16130081, 533796, 17081473, 546607137, 473250, 470374, 504066,
       16130113, 18028740, 504931, 472295, 15113441, 15144002, 15051970, 16130114] 5568 rfl n hlo hhi

private theorem prefix5632 (n : ℕ) (hlo : 5632 ≤ n) (hhi : n < 5696) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [532744, 17047809, 16157794, 534787, 15780, 504961, 16158753, 517080097,
       473251, 17670, 553, 17697, 566305, 18121761, 579896353, 450172036,
       15144034, 565442, 17698, 566337, 18122785, 13708, 438657, 534758,
       17112257, 18094146, 566338, 18122817, 16128197, 438658, 504038, 504963,
       16158817, 517082145, 18122818, 15144035, 565443, 17699, 14761, 472353,
       534788, 17113217, 14067908, 565413, 18093217, 566370, 472354, 504068,
       438659, 14037089, 17112259, 18093218, 578982977, 18123842, 15115330, 16130178,
       564422, 18061505, 16158819, 15113444, 483630209, 579962946, 483690562, 18094179] 5632 rfl n hlo hhi

private theorem prefix5696 (n : ℕ) (hlo : 5696 ≤ n) (hhi : n < 5760) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [566371, 15781, 504993, 16159777, 504964, 16158849, 18093219, 15114405,
       14790, 473281, 17700, 566401, 18124833, 13969736, 447031553, 483660962,
       473282, 471336, 566402, 18124865, 16066757, 438660, 502087, 16066785,
       15145026, 404843, 12954977, 18123875, 504995, 13739, 439649, 14068769,
       12921162, 12954978, 503048, 473283, 15145057, 439650, 472356, 15115393,
       17113220, 439623, 473253, 15144097, 504069, 16130209, 15115394, 16130180,
       469322, 15018305, 15144098, 15051973, 16130210, 470375, 15052001, 16159843,
       439651, 14068833, 450202657, 481663138, 516166722, 15052002, 15145059, 484641889] 5696 rfl n hlo hhi

private theorem prefix5760 (n : ℕ) (hlo : 5760 ≤ n) (hhi : n < 5824) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14068834, 504996, 16159873, 517115937, 14067939, 15144099, 565445, 17701,
       17671, 565473, 16743, 535777, 17144865, 548635681, 18094242, 566434,
       565474, 18095169, 535778, 17144897, 17112261, 14037124, 534759, 17112289,
       18095170, 12954980, 17144898, 405866, 15782, 505025, 16160801, 517145633,
       579045442, 18094243, 566435, 565475, 505026, 535779, 17144929, 12986695,
       18093221, 14067940, 18125922, 14731, 471393, 15084577, 17047783, 16066758,
       15018308, 17112291, 547593313, 471394, 15084609, 15052004, 12987715, 505027,
       16160865, 517147681, 16548725793, 15084610, 482707521, 18125923, 504997, 16159905] 5760 rfl n hlo hhi

private theorem prefix5824 (n : ℕ) (hlo : 5824 ≤ n) (hhi : n < 5888) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [524, 16769, 536609, 17171489, 15049992, 473285, 471395, 14791,
       18, 577, 18465, 590881, 18908193, 15145122, 15084642, 473314,
       578, 18497, 591905, 18940961, 606110753, 484643906, 17112292, 15146050,
       18498, 591937, 439653, 16771, 536673, 17173537, 17079527, 16097541,
       591938, 565446, 17702, 579, 18529, 592929, 18973729, 15144101,
       18942018, 18094274, 566466, 18530, 592961, 438662, 14037185, 17112262,
       547592385, 579016770, 18126914, 592962, 18974785, 14037186, 536675, 17173601,
       549555233, 546544867, 580061250, 18974786, 18094275, 566467, 18531, 592993] 5824 rfl n hlo hhi

private theorem prefix5888 (n : ℕ) (hlo : 5888 ≤ n) (hhi : n < 5952) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16772, 536705, 17174561, 18094245, 566437, 565477, 592994, 473316,
       580, 18561, 593953, 19006497, 18125986, 18095266, 18975810, 15146114,
       18562, 593985, 439624, 14067969, 450175009, 579048514, 607225922, 16064776,
       593986, 554, 17729, 15783, 505057, 16161825, 470376, 15052033,
       473286, 17730, 567361, 18563, 594017, 438602, 14035265, 449128481,
       471397, 567362, 471337, 594018, 19008577, 14035266, 16066790, 514137281,
       15084706, 17672, 565505, 16744, 17731, 14762, 472385, 15116321,
       483722273, 565506, 18096193, 535810, 567394, 16773, 536737, 534791] 5888 rfl n hlo hhi

private theorem prefix5952 (n : ℕ) (hlo : 5952 ≤ n) (hhi : n < 6016) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [536708, 17174657, 15145125, 17145922, 473317, 581, 18593, 594977,
       18564, 594049, 19009569, 608306209, 565507, 18594, 595009, 567395,
       594050, 19009601, 14067972, 450175105, 18096226, 595010, 19040321, 18156642,
       536739, 17732, 567425, 505060, 16161921, 19040322, 15052036, 566469,
       18595, 17703, 566497, 594051, 19009633, 14035268, 449128577, 18127010,
       595042, 566498, 18127937, 19009634, 438663, 14037217, 17112294, 547593409,
       14792, 473345, 15147041, 535812, 567427, 472388, 15116417, 483725345,
       473346, 15147073, 18127011, 595043, 566499, 536740, 17175681, 17113316] 5952 rfl n hlo hhi

private theorem prefix6016 (n : ℕ) (hlo : 6016 ≤ n) (hhi : n < 6080) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15147074, 18125989, 18095269, 471398, 15084737, 18596, 595073, 19042337,
       594052, 19009665, 608309281, 473347, 15147105, 595074, 19042369, 18157667,
       19009666, 608309313, 450175108, 15147106, 484707393, 15723, 17733, 567457,
       16774, 536769, 17176609, 16161924, 517181569, 503138, 567458, 473318,
       582, 18625, 596001, 19072033, 610305057, 16100418, 18158658, 15146178,
       18626, 596033, 19073057, 12953930, 14037220, 16066791, 565509, 18096289,
       596034, 567459, 472389, 536771, 439655, 14068961, 18096290, 579081281,
       19073090, 18158690, 536741, 18627, 596065, 19074081, 610370593, 547626116] 6016 rfl n hlo hhi

private theorem prefix6080 (n : ℕ) (hlo : 6080 ≤ n) (hhi : n < 6144) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14067943, 15146149, 18597, 595105, 15784, 505089, 16162849, 15018311,
       19009668, 18096291, 595106, 19043393, 505090, 16162881, 17176675, 14068963,
       16714, 534849, 17115169, 15051016, 16162882, 503140, 596067, 15754,
       504129, 16132129, 516228129, 481632514, 18127013, 595107, 566501, 504130,
       18628, 596097, 19075105, 610403361, 580064418, 19043426, 405867, 494,
       15809, 505889, 13740, 439681, 14069793, 473349, 15147169, 15810,
       505921, 17734, 567489, 505062, 16161985, 15147170, 15052038, 505922,
       16189505, 567490, 18159681, 596099, 19075169, 14035270, 449128641, 16189506] 6080 rfl n hlo hhi

private theorem prefix6144 (n : ℕ) (hlo : 6144 ≤ n) (hhi : n < 6208) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15084741, 18159682, 15811, 505953, 505092, 439683, 14069857, 450235425,
       15147171, 565510, 17704, 566529, 16745, 535841, 17146913, 548701217,
       534852, 17115265, 566530, 567461, 535842, 536773, 17176737, 16775,
       536801, 17177633, 18128962, 18158754, 17146946, 18629, 596129, 583,
       18657, 597025, 19104801, 611353633, 18096323, 596130, 472360, 18658,
       597057, 19105825, 439684, 14069889, 450236449, 19076162, 437611, 597058,
       19105857, 567492, 536803, 17177697, 549686305, 13969738, 14003554, 19105858,
       14732, 471425, 18659, 597089, 19106849, 611419169, 448113730, 595109] 6144 rfl n hlo hhi

private theorem prefix6208 (n : ℕ) (hlo : 6208 ≤ n) (hhi : n < 6272) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [471426, 505093, 597090, 19106881, 16162948, 14069891, 450236513, 19043490,
       473350, 14793, 473377, 15148065, 535844, 534853, 17115297, 547689505,
       15147202, 473378, 15148097, 471427, 504133, 597091, 19106913, 536804,
       17177729, 15148098, 19043491, 15085666, 16132258, 596132, 19076225, 18660,
       597121, 19107873, 16097544, 15147203, 555, 17761, 568353, 597122,
       19107905, 14067975, 14069892, 450236545, 17762, 568385, 567493, 18159777,
       17735, 567521, 505063, 16162017, 568386, 18188353, 18159778, 15146182,
       18630, 596161, 597123, 19107937, 18188354, 582027329, 581112898, 17763] 6208 rfl n hlo hhi

private theorem prefix6272 (n : ℕ) (hlo : 6272 ≤ n) (hhi : n < 6336) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14763, 472417, 15117345, 483755041, 582027330, 450236547, 18096325, 568418,
       472418, 473380, 535815, 567523, 472391, 15116513, 483728417, 18189378,
       15117378, 15148162, 17146082, 596163, 536805, 525, 16801, 537633,
       17204257, 550536225, 568419, 472419, 18661, 16802, 537665, 597124,
       19107969, 611455009, 18189410, 15117410, 17764, 568449, 18190369, 19107970,
       534854, 17115329, 547690529, 471400, 568450, 18190401, 19077219, 504134,
       16803, 537697, 17206305, 15084802, 18190402, 471429, 15085729, 597155,
       537698, 17206337, 19107971, 611455073, 19043493, 15085730, 16162981, 15814] 6272 rfl n hlo hhi

private theorem prefix6336 (n : ℕ) (hlo : 6336 ≤ n) (hhi : n < 6400) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16776, 536833, 439686, 14069953, 450238497, 15147205, 473381, 506050,
       584, 18689, 598049, 537699, 17206369, 550603809, 15148194, 16193602,
       18690, 598081, 19138593, 17206370, 17177764, 16804, 537729, 17207329,
       598082, 19138625, 506051, 536835, 597156, 537730, 17207361, 19107972,
       19138626, 17765, 568481, 18691, 598113, 19139617, 17206371, 502090,
       16066881, 568482, 18191425, 598114, 503143, 567525, 438665, 536806,
       537731, 17207393, 550636577, 19139650, 16100578, 596165, 19077281, 18662,
       597185, 19109921, 439626, 14068033, 568483, 472421, 598115, 597186] 6336 rfl n hlo hhi

private theorem prefix6400 (n : ℕ) (hlo : 6400 ≤ n) (hhi : n < 6464) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [536836, 17178753, 14068034, 450177089, 18191458, 15117474, 470378, 15052097,
       18692, 598145, 19140641, 17207395, 550636641, 483759170, 15052098, 481667137,
       598146, 19140673, 16805, 537761, 17208353, 537732, 17207425, 18191459,
       19140674, 17736, 567553, 16746, 535873, 17147937, 15052040, 481665281,
       15147206, 567554, 15755, 504161, 16133153, 17115333, 547690657, 534855,
       17115361, 18161730, 504162, 16133185, 16100580, 537763, 504135, 16132321,
       17207427, 565512, 18096385, 535816, 567555, 472392, 535875, 597188,
       19110017, 18096386, 14068036, 17146114, 17766, 568513, 15815, 506081] 6400 rfl n hlo hhi

private theorem prefix6464 (n : ℕ) (hlo : 6464 ≤ n) (hhi : n < 6528) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16194593, 439687, 14069985, 15148197, 568514, 18693, 598177, 19141665,
       598148, 19140737, 16162022, 517184705, 18192450, 598178, 19141697, 18161763,
       596166, 19077313, 537764, 17208449, 550670369, 19141698, 612534337, 568515,
       14794, 473409, 15149089, 535876, 17148033, 548737057, 568485, 18191521,
       473410, 566535, 504164, 535847, 17147105, 548707361, 18191522, 17115364,
       15149122, 18129122, 16133250, 17147106, 17177797, 16806, 537793, 17209377,
       473352, 15147265, 18192483, 473411, 597189, 537794, 18663, 597217,
       19110945, 18191523, 15117477, 15149154, 568516, 18192513, 597218, 19110977] 6464 rfl n hlo hhi

private theorem prefix6528 (n : ℕ) (hlo : 6528 ≤ n) (hhi : n < 6592) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17115334, 14069988, 450239617, 15052101, 471401, 598180, 19141761, 16132294,
       537795, 17209441, 550702113, 15147267, 15084834, 19141762, 15149155, 537765,
       17208481, 597219, 19111009, 611552289, 482714690, 503144, 567557, 506054,
       473412, 16777, 536865, 17179681, 549749793, 16100610, 18161826, 504165,
       18694, 585, 18721, 599073, 19170337, 613450785, 581178434, 16133282,
       598210, 18722, 599105, 19171361, 15786, 505153, 16164897, 517276705,
       19142722, 599106, 19171393, 15149187, 505154, 16164929, 597220, 19111041,
       611553313, 568517, 18192545, 17767, 18723, 599137, 19172385, 13741] 6528 rfl n hlo hhi

private theorem prefix6592 (n : ℕ) (hlo : 6592 ≤ n) (hhi : n < 6656) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [439713, 14070817, 598181, 568546, 599138, 19172417, 14037286, 439714,
       14070849, 16162023, 19141794, 18193474, 19172418, 19077317, 610474145, 597190,
       534856, 17115393, 14068038, 450177217, 18192547, 473413, 568547, 599139,
       19172449, 536868, 439715, 14070881, 450268193, 15149218, 18193506, 19172450,
       598212, 18724, 599169, 19173409, 613549089, 484774978, 12987752, 15816,
       506113, 599170, 537797, 17209505, 16807, 537825, 17210401, 506114,
       16195649, 556, 17793, 569377, 537826, 17210433, 19111044, 16195650,
       518260801, 17794, 569409, 568548, 599171, 438666, 14037313, 439716] 6592 rfl n hlo hhi

private theorem prefix6656 (n : ℕ) (hlo : 6656 ≤ n) (hhi : n < 6720) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [14070913, 569410, 506115, 16195681, 19173474, 14037314, 16132326, 537827,
       17210465, 18221122, 566536, 18129153, 17795, 14764, 472449, 15118369,
       17115396, 547692673, 18129154, 18161829, 569442, 472450, 536869, 536839,
       17178849, 17179780, 14070915, 450269281, 18222146, 598213, 18725, 18695,
       598241, 599172, 19173505, 613552161, 583108674, 19142818, 599202, 598242,
       472451, 505157, 16165025, 517280801, 537828, 17210497, 19174466, 19143746,
       473414, 17796, 569473, 18223137, 17210498, 550735937, 18192549, 582161569,
       568549, 569474, 598243, 19143777, 439717, 14070945, 16066887, 14070916] 6656 rfl n hlo hhi

private theorem prefix6720 (n : ℕ) (hlo : 6720 ≤ n) (hhi : n < 6784) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [18193570, 18223170, 19143778, 15118435, 14070946, 537798, 17209537, 17210499,
       15147270, 473384, 15148289, 15149251, 569475, 472452, 597222, 19111105,
       611555361, 470379, 15052129, 18193571, 18223202, 15118466, 19111106, 14070947,
       15018314, 15052130, 481668161, 582194274, 15084838, 19142820, 495, 15841,
       506913, 16221217, 519078945, 484712643, 17768, 568577, 15842, 506945,
       16222241, 537829, 17210529, 550736929, 568578, 18194497, 17797, 569505,
       567559, 569476, 535879, 17148129, 18194498, 582223937, 569506, 18224193,
       598214, 15843, 506977, 16223265, 14070948, 450270337, 18224194, 568579] 6720 rfl n hlo hhi

private theorem prefix6784 (n : ℕ) (hlo : 6784 ≤ n) (hhi : n < 6848) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [472424, 506978, 16223297, 12987722, 505158, 16165057, 517281825, 18194530,
       15117570, 569507, 472453, 15118497, 16165058, 17148131, 19111108, 611555457,
       483762242, 18224226, 15118498, 568550, 506979, 16808, 537857, 439718,
       14070977, 450271265, 18194531, 599205, 598245, 537858, 15844, 507009,
       16224289, 519177249, 582224994, 14795, 473441, 15150113, 507010, 16224321,
       16778, 536897, 17180705, 473442, 15150145, 15149253, 569508, 15756,
       586, 18753, 600097, 19203105, 614499361, 18193573, 18224258, 504194,
       526, 16833, 538657, 17237025, 551584801, 582194338, 473443, 506118] 6784 rfl n hlo hhi

private theorem prefix6848 (n : ℕ) (hlo : 6848 ≤ n) (hhi : n < 6912) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16834, 538689, 17238049, 536899, 537830, 17210561, 15150178, 16195778,
       18696, 17798, 569537, 19, 609, 19489, 623649, 19956769,
       598274, 569538, 18225217, 610, 19521, 624673, 19989537, 14070980,
       19144770, 18225218, 16195779, 19522, 624705, 19990561, 507012, 16224385,
       519180321, 568581, 18194593, 624706, 569539, 472454, 611, 19553,
       625697, 20022305, 640713761, 569509, 18224289, 15118530, 19554, 625729,
       18756, 600193, 19206177, 18224290, 583177281, 19142853, 625730, 15787,
       16836, 538753, 17240097, 551683105, 18194595, 15117573, 20023362, 505186] 6848 rfl n hlo hhi

private theorem prefix6912 (n : ℕ) (hlo : 6912 ≤ n) (hhi : n < 6976) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [538754, 19555, 625761, 505159, 16165089, 517282849, 18224291, 16165954,
       598276, 625762, 20024385, 612, 19585, 626721, 20055073, 641762337,
       19144834, 471433, 505187, 19586, 626753, 20056097, 439719, 14071009,
       19174565, 567560, 18161921, 626754, 625763, 472394, 15116609, 483731489,
       473445, 15150241, 504168, 16133377, 20024418, 536901, 19587, 626785,
       20057121, 15052134, 16133378, 18224292, 504197, 18757, 600225, 19207201,
       600196, 19206273, 614600737, 17146120, 16134306, 16837, 15846, 507073,
       538756, 17240193, 551686177, 15150243, 568582, 17769, 568609, 18195489] 6912 rfl n hlo hhi

private theorem prefix6976 (n : ℕ) (hlo : 6976 ≤ n) (hhi : n < 7040) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17240194, 626787, 20057185, 537831, 17210593, 568610, 569541, 18225313,
       613, 19617, 627745, 19588, 626817, 20058145, 18225314, 583210049,
       19618, 627777, 20088865, 626818, 20058177, 641861665, 14071012, 18194627,
       627778, 472425, 15117601, 20058178, 20057187, 15116612, 17210595, 550739041,
       20088898, 15117602, 16133380, 19619, 627809, 20089889, 626819, 20058209,
       18224293, 583177377, 516268162, 627810, 20089921, 600228, 16809, 537889,
       17212449, 550798369, 582228067, 20089922, 505189, 538788, 537890, 17212481,
       17240196, 551686273, 483762341, 473446, 15150273, 568612, 627811, 20089953] 6976 rfl n hlo hhi

private theorem prefix7040 (n : ℕ) (hlo : 7040 ≤ n) (hhi : n < 7104) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [536902, 17180865, 549787681, 15150274, 15084840, 18195586, 20089954, 504198,
       19620, 627841, 20090913, 626820, 20058241, 641863713, 15085861, 16134338,
       16838, 538817, 17242145, 20058242, 641863745, 16100616, 15150275, 16195782,
       538818, 536872, 17179905, 17180867, 17210566, 15150245, 484807841, 16133381,
       598278, 18728, 599297, 614, 19649, 628769, 20120609, 643859489,
       19144898, 599298, 600229, 19650, 628801, 20121633, 537892, 17212545,
       550801441, 19177538, 538789, 628802, 20121665, 15847, 507105, 16227361,
       534858, 17115457, 568613, 568583, 599299, 507106, 19651, 628833] 7040 rfl n hlo hhi

private theorem prefix7104 (n : ℕ) (hlo : 7104 ≤ n) (hhi : n < 7168) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20122657, 643925025, 18195618, 18194658, 19177570, 19621, 557, 17825,
       570401, 18252833, 584090657, 20058244, 641863809, 627874, 17826, 15818,
       506177, 16197665, 439690, 14070081, 450242593, 20091970, 570434, 506178,
       16197697, 628835, 20122721, 16165094, 517283009, 642943042, 471403, 15084897,
       627875, 17827, 14765, 19652, 628865, 20123681, 15084898, 506120,
       16195841, 570466, 472482, 628866, 537863, 17211617, 17212548, 16195842,
       518266945, 17800, 569601, 16779, 536929, 507108, 16227457, 519278625,
       17115460, 569602, 473447, 587, 18785, 601121, 628867, 536903] 7104 rfl n hlo hhi

private theorem prefix7168 (n : ℕ) (hlo : 7168 ≤ n) (hhi : n < 7232) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17180897, 18227266, 15150306, 18786, 601153, 627876, 17828, 18759,
       600289, 19209249, 18129160, 601154, 569603, 538821, 570498, 16839,
       538849, 17243169, 14070084, 19236930, 18227298, 568614, 18787, 601185,
       19237921, 20123747, 17180899, 17210598, 550739137, 18195650, 601186, 598279,
       19653, 628897, 615, 19681, 629793, 20153377, 19237954, 19144930,
       628898, 20124737, 19682, 629825, 20154401, 644940833, 615614530, 17241253,
       14796, 473473, 629826, 536932, 17181825, 16227460, 519278721, 18195621,
       473474, 15151169, 20154434, 18788, 601217, 19683, 629857, 20155425] 7168 rfl n hlo hhi

private theorem prefix7232 (n : ℕ) (hlo : 7232 ≤ n) (hhi : n < 7296) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15151170, 484837441, 627877, 17829, 570529, 629858, 570500, 600292,
       19209345, 15148296, 20092066, 570530, 17770, 568641, 505191, 538852,
       17243265, 15052136, 481668353, 18256962, 568642, 18196545, 601219, 19239009,
       629859, 20155489, 16165095, 15084901, 18196546, 20092067, 15848, 507137,
       628900, 20124801, 19684, 629889, 568584, 18194689, 507138, 568643,
       538822, 17242305, 629890, 20156481, 18194690, 14071015, 569605, 18227361,
       473476, 15151233, 536873, 17179937, 15116615, 483731681, 18227362, 15150309,
       18789, 601249, 18729, 19654, 628929, 16810, 537921, 17213473] 7232 rfl n hlo hhi

private theorem prefix7296 (n : ℕ) (hlo : 7296 ≤ n) (hhi : n < 7360) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [601250, 19240001, 599330, 628930, 15788, 505217, 16166945, 19209348,
       19240002, 18227363, 19178562, 20125762, 505218, 507110, 16227521, 17243268,
       17115462, 547694785, 18195653, 601251, 568615, 599331, 628931, 20125793,
       537923, 17213537, 17210599, 19240034, 18195682, 628901, 17830, 19685,
       629921, 20157473, 629892, 473448, 15150337, 20124834, 570562, 629922,
       536904, 17180929, 20156546, 15150338, 484810817, 473477, 15151265, 504200,
       18760, 600321, 19210273, 17213539, 550833249, 15151266, 15084902, 16134402,
       16840, 538881, 629923, 628932, 20125825, 537924, 17213569, 20092069] 7296 rfl n hlo hhi

private theorem prefix7360 (n : ℕ) (hlo : 7360 ≤ n) (hhi : n < 7424) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [538882, 17244225, 20157538, 20125826, 505220, 537895, 17212641, 550804513,
       598280, 568645, 17801, 616, 19713, 630817, 20186145, 16066890,
       19144962, 18196642, 569634, 19714, 630849, 438668, 14037377, 17180902,
       17213571, 550834273, 18228290, 630850, 20187201, 14037378, 570564, 629924,
       20157569, 18194693, 20156548, 20187202, 18196643, 569635, 19715, 630881,
       20188193, 646022177, 645009538, 18227365, 583275681, 18228322, 630882, 20188225,
       600324, 19210369, 614731809, 583275682, 484809893, 601253, 19240097, 599333,
       538884, 17244289, 19686, 629953, 20158497, 19240098, 615683137, 19178658] 7360 rfl n hlo hhi

private theorem prefix7424 (n : ℕ) (hlo : 7424 ≤ n) (hhi : n < 7488) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17244290, 630883, 629954, 535882, 17148225, 17212644, 550804609, 613717058,
       473478, 15151297, 569636, 19716, 630913, 20189217, 646054945, 17115463,
       15151298, 18195685, 18228354, 630914, 20189249, 629955, 20158561, 645073953,
       484841538, 18161928, 15819, 506209, 629925, 17831, 570593, 18258977,
       15150341, 484810913, 506210, 16198721, 568646, 570594, 630915, 20189281,
       646056993, 14070087, 16198722, 518359105, 18196674, 600325, 19210401, 527,
       16865, 539681, 17269793, 552633377, 582293570, 506211, 507142, 16866,
       539713, 472487, 629956, 20158593, 18194694, 568616, 18195713, 539714] 7424 rfl n hlo hhi

private theorem prefix7488 (n : ℕ) (hlo : 7488 ≤ n) (hhi : n < 7552) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [473418, 15149377, 20158594, 17148228, 548743297, 18195714, 18196645, 569637,
       19717, 630945, 16867, 539745, 17271841, 552698913, 582292642, 18228386,
       630946, 20190273, 18791, 601313, 19242017, 537926, 17213633, 550836257,
       20190274, 15117608, 601314, 19242049, 505222, 570596, 600295, 19209441,
       614702113, 14003563, 19242050, 630947, 20190305, 539747, 538855, 17243361,
       551787553, 448114018, 615745602, 471435, 15085921, 601315, 537896, 16868,
       539777, 17272865, 19240101, 15085922, 19178661, 19242082, 570566, 539778,
       17272897, 19687, 629985, 20159521, 473449, 15150369, 18258114, 17272898] 7488 rfl n hlo hhi

private theorem prefix7552 (n : ℕ) (hlo : 7552 ≤ n) (hhi : n < 7616) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [16780, 536961, 17182753, 549848097, 15150370, 15151301, 15085923, 473479,
       588, 18817, 602145, 19268641, 616596513, 484841634, 482749538, 15151330,
       18818, 16841, 538913, 17245217, 629987, 20159585, 645106721, 17771,
       568673, 538914, 570597, 536963, 17182817, 18259076, 19209444, 568674,
       18197569, 599304, 569638, 18819, 617, 19745, 631841, 439722,
       14071105, 19177730, 18228418, 602210, 19746, 631873, 20219937, 539780,
       17272961, 552734753, 568675, 472427, 631874, 507143, 16228577, 17272962,
       17115464, 629988, 20159617, 15117666, 20219970, 16228578, 602211, 19747] 7552 rfl n hlo hhi

private theorem prefix7616 (n : ℕ) (hlo : 7616 ≤ n) (hhi : n < 7680) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [631905, 20220961, 14071107, 450275425, 18228389, 630949, 17832, 570625,
       18820, 602241, 19271713, 616694817, 583308450, 20190370, 570626, 601317,
       602242, 538916, 629958, 20158657, 537927, 17213665, 18260034, 568676,
       18197633, 17802, 569665, 505223, 16167137, 517348385, 15084904, 18197634,
       20190371, 569666, 472488, 602243, 19748, 631937, 20221985, 14071108,
       15085925, 558, 17857, 571425, 631938, 20222017, 647104545, 17213667,
       550837345, 17858, 571457, 536936, 569667, 570598, 629989, 20159649,
       645108769, 571458, 18286657, 18792, 601345, 536965, 17182881, 631939] 7616 rfl n hlo hhi

private theorem prefix7680 (n : ℕ) (hlo : 7680 ≤ n) (hhi : n < 7744) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20222049, 18286658, 585173057, 601346, 17859, 18821, 602273, 16870,
       539841, 17274913, 552797217, 19243074, 571490, 602274, 538917, 539842,
       17274945, 20159651, 20158660, 645077121, 568677, 18197665, 601347, 19243105,
       17182883, 569668, 18229377, 16167140, 18197666, 582325313, 19243106, 571491,
       602275, 19749, 19719, 631009, 631940, 20222081, 647106593, 18287714,
       19272802, 17860, 571521, 18288673, 20222082, 17213638, 550836417, 18197667,
       473480, 571522, 18288705, 17181956, 18229379, 18259140, 20159652, 645108865,
       15151362, 18288706, 18287715, 601348, 631971, 631011, 20192353, 20222083] 7680 rfl n hlo hhi

private theorem prefix7744 (n : ℕ) (hlo : 7744 ≤ n) (hhi : n < 7808) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [647106657, 585238594, 20190373, 570629, 571523, 602276, 15850, 507201,
       16230433, 519373857, 646091938, 18260130, 568648, 18196737, 507202, 16230465,
       519374881, 629990, 20159681, 645109793, 18196738, 504171, 569669, 18229409,
       536966, 15789, 505249, 16167969, 517375009, 16133474, 507144, 16228609,
       18822, 602305, 631012, 20192385, 20222084, 647106689, 17861, 571553,
       602306, 571524, 18288769, 585240609, 20159683, 645109857, 571554, 568678,
       18197697, 506215, 16198881, 17182915, 505251, 16168033, 18289730, 18197698,
       601349, 19243169, 599336, 602307, 19750, 632001, 20224033, 14071110] 7744 rfl n hlo hhi

private theorem prefix7808 (n : ℕ) (hlo : 7808 ≤ n) (hhi : n < 7872) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [19243170, 571555, 602277, 19272865, 632002, 20224065, 16871, 539873,
       17275937, 18289762, 19272866, 473450, 15150401, 16228582, 539874, 17275969,
       536906, 17180993, 549791777, 15150402, 18195719, 19178755, 17275970, 632003,
       18762, 600385, 19212321, 614794273, 18289763, 19272867, 631973, 17833,
       16842, 538945, 17246241, 15150344, 484811009, 616731746, 571556, 15820,
       506241, 601319, 439692, 14070145, 17213670, 15151365, 18289794, 506242,
       600328, 569670, 18229441, 618, 19777, 632865, 20251681, 16199746,
       538888, 17244417, 570659, 19778, 632897, 20252705, 648086561, 518391874] 7808 rfl n hlo hhi

private theorem prefix7872 (n : ℕ) (hlo : 7872 ≤ n) (hhi : n < 7936) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17244418, 17862, 571585, 632898, 20252737, 14070147, 539876, 17276033,
       19144968, 571586, 569640, 19720, 631041, 20193313, 19779, 632929,
       629991, 20159713, 18228482, 631042, 18793, 601377, 632930, 536967,
       600388, 19212417, 614797345, 20193346, 601378, 602309, 19273889, 18823,
       602337, 19274785, 616793121, 571557, 18289825, 19273890, 631043, 602338,
       538919, 632931, 20253793, 18289826, 18197701, 582326433, 568679, 601379,
       19244129, 20253794, 439723, 19780, 632961, 20254753, 18197730, 19244130,
       471436, 632005, 602339, 19751, 632033, 20225057, 18289827, 19272869] 7872 rfl n hlo hhi

private theorem prefix7936 (n : ℕ) (hlo : 7936 ≤ n) (hhi : n < 8000) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [15085954, 571588, 18290817, 632034, 20225089, 15116618, 17276036, 552833153,
       15150405, 473481, 15151393, 631044, 20193409, 14071139, 632963, 20254817,
       20159716, 15151394, 484844609, 20193410, 601380, 600389, 632035, 20225121,
       19212420, 614797441, 506216, 16198913, 570661, 538949, 507206, 602340,
       19274881, 616796193, 16198914, 18289828, 17803, 569697, 18230305, 19274882,
       17245412, 20254819, 648154209, 17213671, 569698, 18230337, 18197732, 16872,
       19781, 632993, 20255777, 632964, 20254849, 16198915, 16228614, 539906,
       632994, 20255809, 19274883, 632036, 20225153, 18195720, 571589, 569699] 7936 rfl n hlo hhi

private theorem prefix8000 (n : ℕ) (hlo : 8000 ≤ n) (hhi : n < 8043) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20, 641, 20513, 656417, 21005345, 672171041, 18290850, 18230370,
       642, 20545, 657441, 632995, 20255841, 20159717, 20254851, 648155233,
       20546, 657473, 601351, 599337, 632006, 16812, 537985, 17215521,
       657474, 21039169, 19243234, 643, 20577, 589, 18849, 603169,
       19301409, 617645089, 615783490, 20578, 658497, 18850, 603201, 19302433,
       17180998, 549791937, 17593341985] 8000 rfl n hlo hhi

theorem nine_cubes_through_8042 (n : ℕ) (hn : n ≤ 8042) :
    ∃ f : Fin 9 → ℕ, (∑ i, (f i) ^ 3) = n := by
  by_cases h4032 : n < 4032
  · by_cases h1984 : n < 1984
    · by_cases h960 : n < 960
      · by_cases h448 : n < 448
        · by_cases h192 : n < 192
          · by_cases h64 : n < 64
            · exact prefix0 n (by omega) (by omega)
            · by_cases h128 : n < 128
              · exact prefix64 n (by omega) (by omega)
              · exact prefix128 n (by omega) (by omega)
          · by_cases h320 : n < 320
            · by_cases h256 : n < 256
              · exact prefix192 n (by omega) (by omega)
              · exact prefix256 n (by omega) (by omega)
            · by_cases h384 : n < 384
              · exact prefix320 n (by omega) (by omega)
              · exact prefix384 n (by omega) (by omega)
        · by_cases h704 : n < 704
          · by_cases h576 : n < 576
            · by_cases h512 : n < 512
              · exact prefix448 n (by omega) (by omega)
              · exact prefix512 n (by omega) (by omega)
            · by_cases h640 : n < 640
              · exact prefix576 n (by omega) (by omega)
              · exact prefix640 n (by omega) (by omega)
          · by_cases h832 : n < 832
            · by_cases h768 : n < 768
              · exact prefix704 n (by omega) (by omega)
              · exact prefix768 n (by omega) (by omega)
            · by_cases h896 : n < 896
              · exact prefix832 n (by omega) (by omega)
              · exact prefix896 n (by omega) (by omega)
      · by_cases h1472 : n < 1472
        · by_cases h1216 : n < 1216
          · by_cases h1088 : n < 1088
            · by_cases h1024 : n < 1024
              · exact prefix960 n (by omega) (by omega)
              · exact prefix1024 n (by omega) (by omega)
            · by_cases h1152 : n < 1152
              · exact prefix1088 n (by omega) (by omega)
              · exact prefix1152 n (by omega) (by omega)
          · by_cases h1344 : n < 1344
            · by_cases h1280 : n < 1280
              · exact prefix1216 n (by omega) (by omega)
              · exact prefix1280 n (by omega) (by omega)
            · by_cases h1408 : n < 1408
              · exact prefix1344 n (by omega) (by omega)
              · exact prefix1408 n (by omega) (by omega)
        · by_cases h1728 : n < 1728
          · by_cases h1600 : n < 1600
            · by_cases h1536 : n < 1536
              · exact prefix1472 n (by omega) (by omega)
              · exact prefix1536 n (by omega) (by omega)
            · by_cases h1664 : n < 1664
              · exact prefix1600 n (by omega) (by omega)
              · exact prefix1664 n (by omega) (by omega)
          · by_cases h1856 : n < 1856
            · by_cases h1792 : n < 1792
              · exact prefix1728 n (by omega) (by omega)
              · exact prefix1792 n (by omega) (by omega)
            · by_cases h1920 : n < 1920
              · exact prefix1856 n (by omega) (by omega)
              · exact prefix1920 n (by omega) (by omega)
    · by_cases h3008 : n < 3008
      · by_cases h2496 : n < 2496
        · by_cases h2240 : n < 2240
          · by_cases h2112 : n < 2112
            · by_cases h2048 : n < 2048
              · exact prefix1984 n (by omega) (by omega)
              · exact prefix2048 n (by omega) (by omega)
            · by_cases h2176 : n < 2176
              · exact prefix2112 n (by omega) (by omega)
              · exact prefix2176 n (by omega) (by omega)
          · by_cases h2368 : n < 2368
            · by_cases h2304 : n < 2304
              · exact prefix2240 n (by omega) (by omega)
              · exact prefix2304 n (by omega) (by omega)
            · by_cases h2432 : n < 2432
              · exact prefix2368 n (by omega) (by omega)
              · exact prefix2432 n (by omega) (by omega)
        · by_cases h2752 : n < 2752
          · by_cases h2624 : n < 2624
            · by_cases h2560 : n < 2560
              · exact prefix2496 n (by omega) (by omega)
              · exact prefix2560 n (by omega) (by omega)
            · by_cases h2688 : n < 2688
              · exact prefix2624 n (by omega) (by omega)
              · exact prefix2688 n (by omega) (by omega)
          · by_cases h2880 : n < 2880
            · by_cases h2816 : n < 2816
              · exact prefix2752 n (by omega) (by omega)
              · exact prefix2816 n (by omega) (by omega)
            · by_cases h2944 : n < 2944
              · exact prefix2880 n (by omega) (by omega)
              · exact prefix2944 n (by omega) (by omega)
      · by_cases h3520 : n < 3520
        · by_cases h3264 : n < 3264
          · by_cases h3136 : n < 3136
            · by_cases h3072 : n < 3072
              · exact prefix3008 n (by omega) (by omega)
              · exact prefix3072 n (by omega) (by omega)
            · by_cases h3200 : n < 3200
              · exact prefix3136 n (by omega) (by omega)
              · exact prefix3200 n (by omega) (by omega)
          · by_cases h3392 : n < 3392
            · by_cases h3328 : n < 3328
              · exact prefix3264 n (by omega) (by omega)
              · exact prefix3328 n (by omega) (by omega)
            · by_cases h3456 : n < 3456
              · exact prefix3392 n (by omega) (by omega)
              · exact prefix3456 n (by omega) (by omega)
        · by_cases h3776 : n < 3776
          · by_cases h3648 : n < 3648
            · by_cases h3584 : n < 3584
              · exact prefix3520 n (by omega) (by omega)
              · exact prefix3584 n (by omega) (by omega)
            · by_cases h3712 : n < 3712
              · exact prefix3648 n (by omega) (by omega)
              · exact prefix3712 n (by omega) (by omega)
          · by_cases h3904 : n < 3904
            · by_cases h3840 : n < 3840
              · exact prefix3776 n (by omega) (by omega)
              · exact prefix3840 n (by omega) (by omega)
            · by_cases h3968 : n < 3968
              · exact prefix3904 n (by omega) (by omega)
              · exact prefix3968 n (by omega) (by omega)
  · by_cases h6016 : n < 6016
    · by_cases h4992 : n < 4992
      · by_cases h4480 : n < 4480
        · by_cases h4224 : n < 4224
          · by_cases h4096 : n < 4096
            · exact prefix4032 n (by omega) (by omega)
            · by_cases h4160 : n < 4160
              · exact prefix4096 n (by omega) (by omega)
              · exact prefix4160 n (by omega) (by omega)
          · by_cases h4352 : n < 4352
            · by_cases h4288 : n < 4288
              · exact prefix4224 n (by omega) (by omega)
              · exact prefix4288 n (by omega) (by omega)
            · by_cases h4416 : n < 4416
              · exact prefix4352 n (by omega) (by omega)
              · exact prefix4416 n (by omega) (by omega)
        · by_cases h4736 : n < 4736
          · by_cases h4608 : n < 4608
            · by_cases h4544 : n < 4544
              · exact prefix4480 n (by omega) (by omega)
              · exact prefix4544 n (by omega) (by omega)
            · by_cases h4672 : n < 4672
              · exact prefix4608 n (by omega) (by omega)
              · exact prefix4672 n (by omega) (by omega)
          · by_cases h4864 : n < 4864
            · by_cases h4800 : n < 4800
              · exact prefix4736 n (by omega) (by omega)
              · exact prefix4800 n (by omega) (by omega)
            · by_cases h4928 : n < 4928
              · exact prefix4864 n (by omega) (by omega)
              · exact prefix4928 n (by omega) (by omega)
      · by_cases h5504 : n < 5504
        · by_cases h5248 : n < 5248
          · by_cases h5120 : n < 5120
            · by_cases h5056 : n < 5056
              · exact prefix4992 n (by omega) (by omega)
              · exact prefix5056 n (by omega) (by omega)
            · by_cases h5184 : n < 5184
              · exact prefix5120 n (by omega) (by omega)
              · exact prefix5184 n (by omega) (by omega)
          · by_cases h5376 : n < 5376
            · by_cases h5312 : n < 5312
              · exact prefix5248 n (by omega) (by omega)
              · exact prefix5312 n (by omega) (by omega)
            · by_cases h5440 : n < 5440
              · exact prefix5376 n (by omega) (by omega)
              · exact prefix5440 n (by omega) (by omega)
        · by_cases h5760 : n < 5760
          · by_cases h5632 : n < 5632
            · by_cases h5568 : n < 5568
              · exact prefix5504 n (by omega) (by omega)
              · exact prefix5568 n (by omega) (by omega)
            · by_cases h5696 : n < 5696
              · exact prefix5632 n (by omega) (by omega)
              · exact prefix5696 n (by omega) (by omega)
          · by_cases h5888 : n < 5888
            · by_cases h5824 : n < 5824
              · exact prefix5760 n (by omega) (by omega)
              · exact prefix5824 n (by omega) (by omega)
            · by_cases h5952 : n < 5952
              · exact prefix5888 n (by omega) (by omega)
              · exact prefix5952 n (by omega) (by omega)
    · by_cases h7040 : n < 7040
      · by_cases h6528 : n < 6528
        · by_cases h6272 : n < 6272
          · by_cases h6144 : n < 6144
            · by_cases h6080 : n < 6080
              · exact prefix6016 n (by omega) (by omega)
              · exact prefix6080 n (by omega) (by omega)
            · by_cases h6208 : n < 6208
              · exact prefix6144 n (by omega) (by omega)
              · exact prefix6208 n (by omega) (by omega)
          · by_cases h6400 : n < 6400
            · by_cases h6336 : n < 6336
              · exact prefix6272 n (by omega) (by omega)
              · exact prefix6336 n (by omega) (by omega)
            · by_cases h6464 : n < 6464
              · exact prefix6400 n (by omega) (by omega)
              · exact prefix6464 n (by omega) (by omega)
        · by_cases h6784 : n < 6784
          · by_cases h6656 : n < 6656
            · by_cases h6592 : n < 6592
              · exact prefix6528 n (by omega) (by omega)
              · exact prefix6592 n (by omega) (by omega)
            · by_cases h6720 : n < 6720
              · exact prefix6656 n (by omega) (by omega)
              · exact prefix6720 n (by omega) (by omega)
          · by_cases h6912 : n < 6912
            · by_cases h6848 : n < 6848
              · exact prefix6784 n (by omega) (by omega)
              · exact prefix6848 n (by omega) (by omega)
            · by_cases h6976 : n < 6976
              · exact prefix6912 n (by omega) (by omega)
              · exact prefix6976 n (by omega) (by omega)
      · by_cases h7552 : n < 7552
        · by_cases h7296 : n < 7296
          · by_cases h7168 : n < 7168
            · by_cases h7104 : n < 7104
              · exact prefix7040 n (by omega) (by omega)
              · exact prefix7104 n (by omega) (by omega)
            · by_cases h7232 : n < 7232
              · exact prefix7168 n (by omega) (by omega)
              · exact prefix7232 n (by omega) (by omega)
          · by_cases h7424 : n < 7424
            · by_cases h7360 : n < 7360
              · exact prefix7296 n (by omega) (by omega)
              · exact prefix7360 n (by omega) (by omega)
            · by_cases h7488 : n < 7488
              · exact prefix7424 n (by omega) (by omega)
              · exact prefix7488 n (by omega) (by omega)
        · by_cases h7808 : n < 7808
          · by_cases h7680 : n < 7680
            · by_cases h7616 : n < 7616
              · exact prefix7552 n (by omega) (by omega)
              · exact prefix7616 n (by omega) (by omega)
            · by_cases h7744 : n < 7744
              · exact prefix7680 n (by omega) (by omega)
              · exact prefix7744 n (by omega) (by omega)
          · by_cases h7936 : n < 7936
            · by_cases h7872 : n < 7872
              · exact prefix7808 n (by omega) (by omega)
              · exact prefix7872 n (by omega) (by omega)
            · by_cases h8000 : n < 8000
              · exact prefix7936 n (by omega) (by omega)
              · exact prefix8000 n (by omega) (by omega)



end WaringUniversalDag.NineCubesPrefix

namespace WaringUniversalDag.SixCubesTo20000

private def cubes (word : ℕ) (i : Fin 6) : ℕ := word / 64 ^ i.val % 64

private def total (word : ℕ) : ℕ :=
  (word % 64) ^ 3 + (word / 64 ^ 1 % 64) ^ 3 + (word / 64 ^ 2 % 64) ^ 3 +
  (word / 64 ^ 3 % 64) ^ 3 + (word / 64 ^ 4 % 64) ^ 3 + (word / 64 ^ 5 % 64) ^ 3

private theorem sum_cubes_eq_total (word : ℕ) : (∑ i, (cubes word i) ^ 3) = total word := by
  simp [Fin.sum_univ_succ, cubes, total, add_assoc]

private def check : List ℕ → ℕ → Bool
  | [], _ => true
  | word :: rest, start => (total word == start) && check rest (start + 1)

private theorem checked (data : List ℕ) (start : ℕ) (h : check data start = true) :
    ∀ n, start ≤ n → n < start + data.length → ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n := by
  induction data generalizing start with
  | nil =>
    intro n hlo hhi
    simp at hhi
    omega
  | cons word rest ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    intro n hlo hhi
    by_cases heq : n = start
    · exact ⟨cubes word, (sum_cubes_eq_total word).trans (h.1.trans heq.symm)⟩
    · apply ih (start + 1) h.2 n (by omega)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hhi

private theorem prefix8043 (n : ℕ) (hlo : 8043 ≤ n) (hhi : n < 8107) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5255298, 336339073, 4771970, 305406081, 4256260, 4248323, 271892673, 17401131073,
       336339074, 21525700737, 305406082, 82115, 5255361, 74563, 4772033, 305410113,
       321155332, 238596680, 15270187521, 5255362, 3990278, 1284, 82177, 5259329,
       336597057, 237810379, 15219864257, 336343170, 255377794, 82178, 5259393, 336601153,
       78470, 5022081, 321413185, 20570443841, 16344178818, 5259394, 62411, 3994305,
       5022082, 321413249, 4248324, 271892737, 4502216, 288141825, 3994306, 255635585,
       82179, 5259457, 74564, 4772097, 305414209, 271098506, 4506309, 288403777,
       5259458, 78408, 5018113, 5022083, 321413313, 320631238, 288403778, 18457841793] 8043 rfl n hlo hhi

private theorem prefix8107 (n : ℕ) (hlo : 8107 ≤ n) (hhi : n < 8171) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [336605314, 5018114, 5022021, 70474, 4510337, 3986247, 255119809, 288141827,
       238334664, 321159298, 321409346, 4510338, 4768198, 4772099, 305414337, 221561482,
       288907589, 288403779, 1285, 82241, 5263425, 82180, 5259521, 336609345,
       21542998081, 18457841858, 82242, 5263489, 336863297, 5259522, 4510339, 3724106,
       5022084, 321413377, 5263490, 336863361, 304906693, 336609410, 3994308, 4248325,
       5018054, 321155457, 336863362, 3728075, 238596801, 82243, 5263553, 74565,
       4772161, 305418305, 4772100, 305414401, 19546521665, 5263554, 336867457, 4772162,
       74442, 4764289, 304914497, 321413379, 271622791, 336867458, 70536, 4514305] 8107 rfl n hlo hhi

private theorem prefix8171 (n : ℕ) (hlo : 8171 ≤ n) (hhi : n < 8235) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [66443, 4252353, 272150593, 4510340, 4760199, 304652737, 4514306, 288915585,
       4252354, 272150657, 4772163, 4510279, 4252295, 272146881, 288915586, 18490597505,
       4764168, 4506310, 82244, 1227, 78529, 1040, 66561, 4259905,
       272633921, 4514307, 5263618, 78530, 5025921, 66562, 4259969, 78471,
       5022145, 321417281, 336871554, 5025922, 321659009, 4259970, 272638081, 5022146,
       321417345, 288141829, 18441077057, 321659010, 288403843, 1286, 82305, 5267521,
       66563, 4260033, 272642113, 288403781, 288915651, 82306, 5267585, 5014023,
       4260034, 272642177, 5022147, 321417409, 320631239, 58254, 3728257, 3986123] 8171 rfl n hlo hhi

private theorem prefix8235 (n : ℕ) (hlo : 8235 ≤ n) (hhi : n < 8299) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4252356, 272150785, 4248326, 271892865, 304652740, 3728258, 238608513, 255111874,
       82307, 5267649, 74566, 4772225, 305422401, 238608514, 15270944897, 82245,
       5263681, 336875585, 4772226, 78532, 5026049, 66564, 4260097, 5263682,
       3728259, 238608577, 305422466, 5026050, 321667201, 4260098, 272646273, 5022148,
       321417473, 288137736, 18440815105, 5267651, 337129665, 4772227, 305422529, 5018055,
       321155521, 20553953345, 5263683, 336875713, 4772165, 82308, 5267713, 337133633,
       4260099, 272646337, 336875714, 238608579, 305418562, 1103, 70593, 4517953,
       5022086, 321413505, 4248202, 4514309, 288915777, 70594, 4518017, 4252233] 8235 rfl n hlo hhi

private theorem prefix8299 (n : ℕ) (hlo : 8299 ≤ n) (hhi : n < 8363) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [272142913, 3986186, 255115905, 288915778, 288141830, 4518018, 289153153, 272142914,
       5267715, 337133761, 4772228, 305422593, 19547045953, 289153154, 288403845, 5263684,
       70595, 62349, 66565, 4260161, 3461964, 4260100, 272646401, 336875778,
       4518082, 3990338, 4260162, 4510342, 5022149, 321417537, 20570722369, 321417476,
       289157250, 255381634, 272650370, 288661890, 321417538, 305422595, 19547046081, 321155524,
       20553953537, 16344424578, 82309, 5267777, 1287, 82369, 5271617, 337383489,
       272646403, 17449369793, 5267778, 337137793, 82370, 70596, 4518145, 289161281,
       321413508, 20570464513, 3728261, 238608705, 5271682, 4518146, 289161345, 272142916] 8299 rfl n hlo hhi

private theorem prefix8363 (n : ℕ) (hlo : 8363 ≤ n) (hhi : n < 8427) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [321155462, 4248327, 271892929, 238596806, 337387650, 5267779, 70412, 82371,
       78472, 74567, 4772289, 305426497, 5263685, 336875841, 4506370, 5271746,
       5022210, 4772290, 4260164, 272650497, 336875842, 238608707, 4514310, 70537,
       4514369, 288919617, 272650498, 288661892, 271892931, 17401147585, 288915842, 4514370,
       5014024, 4506371, 5271747, 5022211, 4772291, 305426625, 19547304001, 288919682,
       320897538, 4764232, 5267780, 78534, 82372, 66566, 4260225, 272654401,
       17449881665, 304910850, 70597, 4518209, 5271810, 4260226, 272654465, 5022150,
       321417601, 20570726465, 4518210, 289165441, 337395842, 3994311, 255635905, 321417602] 8363 rfl n hlo hhi

private theorem prefix8427 (n : ℕ) (hlo : 8427 ≤ n) (hhi : n < 8491) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [271360650, 271892932, 289165442, 288141831, 304910851, 82310, 5267841, 5271811,
       4260227, 4772292, 305426689, 19547308097, 336875844, 5267842, 70475, 4510401,
       5018119, 321159617, 321417603, 20570726593, 21560054018, 3728262, 4510402, 4514372,
       288919809, 321417541, 4510343, 288661953, 255119815, 238608770, 288665730, 288919810,
       5267843, 337141953, 4772230, 305422721, 305426691, 19547308225, 238072523, 5267781,
       337137985, 82373, 5271873, 5026180, 66506, 4256385, 272408641, 337137986,
       238608771, 5271874, 4518212, 62412, 3994369, 255639617, 238342791, 321417604,
       20570726657, 4506312, 288403969, 3994370, 255639681, 305422723, 271892933, 66381] 8427 rfl n hlo hhi

private theorem prefix8491 (n : ℕ) (hlo : 8491 ≤ n) (hhi : n < 8555) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4248385, 271896641, 337137987, 74443, 4764353, 5267844, 4772293, 4248386,
       271896705, 305426692, 19547308289, 4764354, 304918657, 70598, 4518273, 4764295,
       304914881, 19514552385, 271884934, 304918658, 4514373, 1288, 82433, 5275713,
       337645633, 255115910, 4248387, 271896769, 288919874, 82434, 5275777, 337649729,
       337142019, 305426755, 271896770, 272146887, 17417400769, 5275778, 337649793, 337137988,
       4518275, 5271876, 78535, 5026241, 66567, 4260289, 272658497, 4518213,
       82435, 5275841, 74568, 4772353, 4260290, 272658561, 5022151, 321417665,
       5275842, 337653889, 4772354, 305430657, 272658562, 4244234, 271630977, 4248388] 8491 rfl n hlo hhi

private theorem prefix8555 (n : ℕ) (hlo : 8555 ≤ n) (hhi : n < 8619) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [271896833, 17401397313, 5267845, 4764356, 82374, 74506, 4768385, 4260291,
       272658625, 17450152001, 337142082, 5275843, 5271938, 66444, 4252417, 272154689,
       17417900097, 321417667, 238608773, 337653954, 3728263, 1166, 74625, 4776001,
       305664065, 271892934, 271896835, 17401397441, 238608834, 74626, 4776065, 5271939,
       1228, 78593, 5029953, 321916993, 337137989, 4776066, 5271877, 337400129,
       78594, 5030017, 5026244, 321679617, 4260292, 272658689, 337400130, 4514374,
       74627, 4776129, 4772356, 305430785, 272658690, 17450156161, 321417668, 288919938,
       4776130, 5018120, 321159681, 78595, 5030081, 321925185, 321155527, 271896836] 8555 rfl n hlo hhi

private theorem prefix8619 (n : ℕ) (hlo : 8619 ≤ n) (hhi : n < 8683) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4764357, 304918849, 4764233, 5030082, 5271940, 4768388, 305176833, 272658691,
       304918850, 19514806401, 4518277, 4776131, 70599, 4518337, 289173569, 321417606,
       20570726785, 288919877, 82437, 5275969, 4518338, 74628, 4776193, 305676353,
       255115911, 16327418305, 5275970, 337662081, 289173634, 4776194, 305676417, 337404163,
       78596, 5030145, 321929281, 20603473985, 18507112578, 305676418, 70538, 4514433,
       5030146, 4260293, 272658753, 221565703, 272658692, 5275971, 4514434, 4772357,
       4776195, 305676481, 305430788, 321417669, 20570730817, 337662146, 288923778, 305430850,
       4764296, 304914945, 271630981, 5030147, 321929409, 20603482177, 4514312, 288915969] 8619 rfl n hlo hhi

private theorem prefix8683 (n : ℕ) (hlo : 8683 ≤ n) (hhi : n < 8747) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4252360, 4514435, 4768389, 82375, 5272001, 337408065, 288915970, 18490622081,
       272151042, 288923842, 4252421, 5272002, 4518340, 289173761, 18507120705, 20570726788,
       304906760, 238608837, 74629, 78536, 5026305, 66568, 4260353, 4248390,
       271896961, 288915971, 4776258, 5026306, 321683585, 78597, 5030209, 5022215,
       5030148, 321929473, 305680514, 321683586, 20587749505, 5030210, 4514436, 288923905,
       321929474, 272658756, 17450160385, 20587749506, 288919941, 82438, 1289, 82497,
       5279809, 337907777, 271896963, 17401405633, 18490876226, 5276034, 82498, 5279873,
       5030211, 321933505, 321421763, 321929475, 20603486401, 3728264, 5279874, 337911937] 8683 rfl n hlo hhi

private theorem prefix8747 (n : ℕ) (hlo : 8747 ≤ n) (hhi : n < 8811) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [321933506, 288923907, 5026246, 5272004, 4260294, 272658817, 337911938, 289169733,
       5276035, 82499, 5279937, 74569, 4772417, 305434689, 321417670, 5275973,
       337662273, 5279938, 4776260, 4772418, 305434753, 4260356, 3986250, 255120001,
       238608899, 337916034, 305680642, 305434754, 5271942, 5030212, 321933569, 272658819,
       321929476, 20603486465, 3990219, 4514437, 5279939, 4252422, 4772419, 305434817,
       19547828289, 3461965, 221565761, 288923970, 337916098, 74630, 82500, 5280001,
       337920065, 221565762, 14180208769, 18491134082, 21626630274, 70600, 4518401, 66507,
       78598, 5030273, 321937473, 288915973, 18490622273, 4518402, 289177729, 4256450] 8747 rfl n hlo hhi

private theorem prefix8811 (n : ℕ) (hlo : 8811 ≤ n) (hhi : n < 8875) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5030274, 321937537, 321679748, 4256391, 272409025, 289177730, 18507374721, 272412802,
       4776323, 5280003, 3994375, 4772420, 305434881, 271622794, 17383858817, 4776261,
       4518403, 3990344, 4256451, 5030275, 321937601, 4760202, 4248391, 271897025,
       289177794, 255382018, 5030213, 70476, 4510465, 4252298, 272147073, 17417412673,
       18507378818, 16344449154, 321933634, 4510466, 4518342, 289173889, 305434883, 221561610,
       14179943041, 221565764, 5276037, 82501, 82439, 5276097, 5280004, 337920257,
       78474, 5022337, 321429569, 5280066, 62350, 3990401, 4510467, 4256452,
       5022338, 321429633, 238608901, 337924226, 3990402, 255385729, 4514438, 288924033] 8811 rfl n hlo hhi

private theorem prefix8875 (n : ℕ) (hlo : 8875 ≤ n) (hhi : n < 8939) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [321429634, 5026247, 321679809, 4260295, 272658881, 337666371, 5280067, 5276099,
       4772421, 4772359, 305430977, 5022339, 321429697, 321417671, 337924290, 3990403,
       74507, 4768449, 305180737, 321429698, 271630983, 304652932, 271897028, 4514376,
       4768450, 4252361, 272151105, 4510468, 4768391, 305177025, 272658883, 4502219,
       288142017, 272151106, 337670339, 288669954, 4252423, 272155073, 321429699, 288142018,
       18441089153, 304910856, 4776325, 4768451, 74631, 4776385, 66569, 4260417,
       5022340, 321429761, 4518405, 289177921, 4776386, 5030277, 4260418, 78599,
       5030337, 321941569, 289177922, 238334667, 305688706, 321937730, 272666754, 5030338] 8875 rfl n hlo hhi

private theorem prefix8939 (n : ℕ) (hlo : 8939 ≤ n) (hhi : n < 9003) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [321941633, 321679812, 20587507969, 272658884, 17450168577, 5276038, 82502, 5280129,
       62413, 3994433, 255643713, 321429763, 305680709, 337666434, 5280130, 337928321,
       3994434, 255643777, 5030339, 321941697, 20604268609, 238608902, 3728265, 238608961,
       4510469, 288670017, 321941698, 288669956, 305177028, 19531329793, 238608962, 288142020,
       288670018, 5280131, 337928385, 3994435, 255643841, 16361205825, 15270973570, 337666373,
       5280069, 5276101, 337670465, 255643842, 4776388, 5022341, 4260420, 272666881,
       337924418, 70539, 4514497, 3994376, 255640065, 321429826, 272666882, 5030340,
       321941761, 4514498, 288927873, 255640066, 337928387, 1290, 82561, 5283905] 8939 rfl n hlo hhi

private theorem prefix9003 (n : ℕ) (hlo : 9003 ≤ n) (hhi : n < 9067) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [338169921, 288927874, 18491383937, 4764360, 304919041, 82562, 1104, 70657,
       4522049, 289411137, 18522312769, 304919042, 4514499, 5283970, 70658, 4522113,
       5030278, 321937793, 4248330, 271893121, 288927938, 82440, 5276161, 337674305,
       82563, 5284033, 74570, 4772481, 305438785, 5276162, 337674369, 21611159617,
       5284034, 70659, 66445, 4252481, 272158785, 337674370, 21611159681, 288927939,
       338178178, 4522178, 4252482, 4260421, 4260359, 272662977, 272666884, 289177925,
       5276163, 4514500, 4772360, 5284035, 5030341, 1229, 78657, 5034049,
       322179137, 288928002, 305431042, 338178242, 4522179, 78658, 5034113, 322183233] 9003 rfl n hlo hhi

private theorem prefix9067 (n : ℕ) (hlo : 9067 ≤ n) (hhi : n < 9131) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20619726913, 18491392130, 337666437, 5280133, 5276102, 82503, 70660, 4522241,
       5022342, 321429889, 20571512897, 337928514, 3990406, 5280194, 4522242, 289423489,
       78659, 5034177, 322187329, 238608965, 255385986, 74632, 4776449, 305692737,
       5034178, 322187393, 4772484, 305438977, 19548094529, 4776450, 305692801, 4506377,
       78600, 5030401, 4252484, 272158977, 17418174529, 305692802, 337670469, 288408130,
       5030402, 321945729, 272158978, 5034179, 322187457, 255120007, 4514501, 288928065,
       4776451, 305692865, 305431044, 322187458, 321941828, 78660, 5034241, 322191425,
       305692866, 255374023, 82565, 5284161, 338186305, 5034242, 322191489, 20620255297] 9067 rfl n hlo hhi

private theorem prefix9131 (n : ℕ) (hlo : 9131 ≤ n) (hhi : n < 9195) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [304919045, 19514818881, 5284162, 70661, 4522305, 5280196, 4522244, 289423617,
       321429892, 288928067, 338186370, 4522306, 4518407, 289178049, 4256455, 5030342,
       5034243, 322191553, 5276165, 337674561, 289178050, 5284163, 338186433, 4772485,
       305439041, 19548098625, 337674562, 21611171969, 18507395202, 338186434, 4522307, 4252485,
       5030404, 321945857, 272158980, 17418174721, 18491396291, 21643931778, 4514440, 4510409,
       4252362, 272151169, 321941891, 322191555, 304652935, 337674563, 288924162, 3990283,
       255378113, 321941829, 78661, 5034305, 322195521, 5034244, 322191617, 255378114,
       304914952, 289427651, 5034306, 78538, 5026433, 66570, 4260481, 272670785] 9131 rfl n hlo hhi

private theorem prefix9195 (n : ℕ) (hlo : 9195 ≤ n) (hhi : n < 9259) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [337928517, 288924163, 5280197, 5026434, 66508, 4256513, 272416833, 5022343,
       321429953, 4514502, 288928129, 3990407, 1167, 74689, 4780097, 305926209,
       322191619, 288928130, 4776453, 5026312, 74690, 82566, 5284225, 338190401,
       4260483, 272670913, 305692994, 321683970, 4780162, 5284226, 70662, 4522369,
       289431617, 18523623489, 321429955, 20571517121, 305930370, 3728266, 4522370, 74691,
       4780225, 305934401, 271893126, 288928069, 18491396417, 5276166, 82504, 5280257,
       5284227, 338190529, 5034308, 322195713, 20620525633, 337674626, 5280258, 5284165,
       338186561, 4522371, 4252486, 5026436, 321691905, 4260484, 272670977, 338186562] 9195 rfl n hlo hhi

private theorem prefix9259 (n : ℕ) (hlo : 9259 ≤ n) (hhi : n < 9323) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4522309, 289427777, 21, 1345, 86081, 5509185, 352587841, 321429956,
       289427778, 5280259, 1346, 86145, 74692, 78662, 5034369, 322199617,
       20620775489, 337936578, 86146, 5513345, 4780290, 5034370, 322199681, 20620779585,
       272670979, 17450942657, 5513346, 352854145, 305938562, 1347, 86209, 5517377,
       353112129, 22599176257, 352854146, 288924165, 337936579, 86210, 5517441, 4780291,
       5034371, 322199745, 20620783681, 18491146562, 4506315, 5517442, 74633, 4776513,
       70477, 4510529, 288673857, 18475126849, 288404162, 4518408, 4776514, 4256456,
       86211, 78601, 5030465, 321949761, 221565706, 289178114, 305696898, 272413186] 9259 rfl n hlo hhi

private theorem prefix9323 (n : ℕ) (hlo : 9323 ≤ n) (hhi : n < 9387) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5517506, 5030466, 1348, 86273, 5521473, 353374273, 288928133, 288404163,
       1291, 82625, 86274, 5521537, 4780292, 5034372, 322199809, 305692997,
       82626, 5288065, 5521538, 5517507, 82567, 5284289, 338194497, 21644447809,
       5288066, 338436225, 353378434, 4522373, 5284290, 86275, 5521601, 353382465,
       338436226, 21659918465, 238609029, 82627, 5288129, 74571, 4772545, 305442881,
       322199811, 271893127, 337674629, 5288130, 5276167, 4772546, 4776516, 5284291,
       4510532, 4772487, 305439169, 338440322, 3990408, 255386113, 305697026, 338194626,
       5521603, 5030468, 321949953, 20604796993, 255386114, 289427781, 70540, 1349] 9323 rfl n hlo hhi

private theorem prefix9387 (n : ℕ) (hlo : 9387 ≤ n) (hhi : n < 9451) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [86337, 5525569, 86276, 5521665, 353386561, 22616739905, 4514562, 86338,
       82628, 5288193, 5521666, 353386625, 78663, 5034433, 322203713, 5525634,
       5288194, 338444417, 353386626, 5026438, 5034434, 4260486, 272671105, 353640578,
       338444418, 4514563, 86339, 5525697, 4256518, 5521667, 353386689, 321429958,
       20571517313, 288932034, 5525698, 5288195, 74694, 4780417, 305946689, 5034435,
       322203841, 288404165, 353644674, 4776517, 4780418, 4510533, 4260424, 272667137,
       272671107, 305439172, 289178117, 305697090, 305946754, 5525699, 5030469, 5030407,
       321946049, 321949956, 20604797185, 19564613762, 19580592258, 353644738, 4514564, 86340] 9387 rfl n hlo hhi

private theorem prefix9451 (n : ℕ) (hlo : 9451 ≤ n) (hhi : n < 9515) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5525761, 353648705, 5521668, 353386753, 22616752193, 82629, 5288257, 82505,
       5280321, 337940545, 353386754, 22616752257, 5034436, 5288258, 338448513, 5280322,
       337940609, 5284293, 338194753, 321692036, 4256394, 272409217, 238608968, 337940610,
       289431877, 338194754, 1350, 86401, 5529665, 353898561, 238596811, 15270195905,
       5288259, 338448577, 86402, 5529729, 4780420, 5034374, 322199937, 4248394,
       271897217, 337674693, 5529730, 62414, 3994497, 255647809, 3986252, 255120129,
       16327688257, 4514504, 288928257, 3994498, 255647873, 86403, 5529793, 353906753,
       22650032193, 288928258, 18491408513, 4514565, 86341, 82568, 5284353, 5525764] 9451 rfl n hlo hhi

private theorem prefix9515 (n : ℕ) (hlo : 9515 ≤ n) (hhi : n < 9579) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [353648897, 22633529409, 271897219, 288932162, 5525826, 5284354, 70664, 4522497,
       66571, 4260545, 272674881, 17451192385, 353652866, 338198658, 4522498, 289439873,
       4260546, 5030470, 5026439, 321692097, 4260487, 5276168, 337674753, 5525827,
       5284355, 338198721, 86404, 5529857, 353910849, 337674754, 321429959, 353652930,
       82630, 5288321, 5529858, 74695, 4780481, 305950785, 19580850241, 271897220,
       5288322, 338452609, 353910914, 4780482, 5284294, 4768394, 305177217, 272671171,
       3728267, 238609089, 353652931, 305950850, 4510473, 78664, 5034497, 322207809,
       238609090, 15270981761, 22633787586, 5288323, 5525828, 74634, 4776577, 305700929] 9515 rfl n hlo hhi

private theorem prefix9579 (n : ℕ) (hlo : 9579 ≤ n) (hhi : n < 9643) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [19564859457, 17401160134, 5288261, 338448705, 5280325, 66446, 4252545, 272162881,
       78602, 5030529, 321953857, 238609091, 337940802, 4252546, 272162945, 288670275,
       5030530, 321953921, 321692100, 20588294401, 272671172, 4776456, 4514566, 86405,
       1230, 1351, 86465, 5533761, 354160705, 305693186, 288932226, 5529922,
       78722, 86466, 5533825, 5030531, 5034438, 322204033, 20621058113, 353915010,
       70603, 4518593, 289189953, 321953986, 322204034, 305177220, 288928261, 18491408705,
       4518594, 289190017, 5529923, 78723, 86467, 5533889, 354168897, 22666809409,
       289190018, 5525829, 5284357, 5038274, 5533890, 4776580, 305701121, 322204035] 9579 rfl n hlo hhi

private theorem prefix9643 (n : ℕ) (hlo : 9643 ≤ n) (hhi : n < 9707) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20621058241, 353653058, 338198850, 4518595, 3990347, 4252548, 272163073, 4510535,
       5030532, 321954049, 20605059137, 289190082, 255382210, 272163074, 5038275, 5533891,
       5030471, 321950145, 337674757, 21611184449, 353653059, 338198851, 322449602, 5529924,
       78724, 86468, 5533953, 354172993, 22667071553, 5288325, 338452801, 82631,
       5288385, 5533954, 354173057, 321954051, 322204036, 338452802, 288924168, 5288386,
       4518596, 289190145, 354169027, 5284295, 338194881, 238609093, 15270981953, 338456706,
       289190146, 288670277, 86406, 5529985, 5533955, 354173121, 22667079745, 21661229186,
       338452803, 4506379, 5529986, 5026440, 4772551, 4260488, 272671233, 338448709] 9643 rfl n hlo hhi

private theorem prefix9707 (n : ℕ) (hlo : 9707 ≤ n) (hhi : n < 9771) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [21660717377, 288408258, 4252549, 3994502, 4256520, 5030533, 321954113, 288674244,
       321954052, 288928262, 4514505, 288928321, 74696, 4780545, 305954881, 354173123,
       321950148, 20604809473, 288928322, 288932229, 4780546, 1292, 82689, 5292097,
       5038340, 5533956, 354173185, 22667083841, 305954946, 82690, 5292161, 70665,
       4522561, 289443905, 18524409921, 5034439, 322204097, 5292162, 338698369, 4522562,
       289443969, 321950086, 4248332, 271893249, 272671174, 338698370, 5280264, 337936897,
       82691, 5292225, 74572, 4772609, 305446977, 19548606529, 337936898, 338198853,
       5292226, 338702465, 4772610, 4780486, 305951105, 272671236, 322204099, 20621062337] 9707 rfl n hlo hhi

private theorem prefix9771 (n : ℕ) (hlo : 9771 ≤ n) (hhi : n < 9835) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [338702466, 4510411, 1352, 86529, 5537857, 354422849, 22683062337, 17450955139,
       238609094, 288666306, 86530, 5537921, 4780548, 4772611, 78665, 5034561,
       322211905, 221565770, 5537922, 354427009, 305955074, 82692, 5292289, 338706497,
       322453764, 354173188, 354427010, 22683328641, 5288389, 86531, 5537985, 4522564,
       5030534, 321954177, 20605067329, 322204100, 338456898, 5537986, 3994379, 255640257,
       321954178, 5034563, 322212033, 272409223, 288404168, 354431106, 4776520, 5529989,
       78726, 86470, 5534081, 354181185, 22667595841, 289178120, 4764363, 1105,
       70721, 4526145, 289673281, 321954179, 322204038, 304652938, 304919234, 70722] 9771 rfl n hlo hhi

private theorem prefix9835 (n : ℕ) (hlo : 9835 ≤ n) (hhi : n < 9899) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4526209, 289677377, 86532, 5538049, 354435137, 255120135, 16327688641, 4526210,
       82632, 5288449, 5538050, 5038467, 5534083, 354181313, 5034564, 322212097,
       5288450, 338460801, 70723, 70541, 4514625, 5292292, 338706689, 21677228097,
       5022346, 321430145, 4526274, 4514626, 4522565, 5538051, 354435265, 4260551,
       272675265, 17451216961, 289681538, 5288451, 338460865, 4772552, 305443329, 272675266,
       321950150, 322212099, 20621574337, 338460866, 337674759, 4526275, 4514627, 4772613,
       5038468, 5534084, 354181377, 321430147, 255386120, 289681602, 288936130, 70724,
       4526337, 289685569, 4780487, 305951169, 19580874817, 18539622530, 4514568, 86533] 9835 rfl n hlo hhi

private theorem prefix9899 (n : ℕ) (hlo : 9899 ≤ n) (hhi : n < 9963) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5538113, 354439233, 5538052, 354435329, 305177223, 19531342273, 288932354, 5538114,
       74635, 4776641, 5529990, 5034565, 5034503, 322208193, 322212100, 354439298,
       4776642, 305705089, 4526339, 78603, 5030593, 66572, 4260609, 272678977,
       305705090, 288932355, 5538115, 5030594, 4252551, 1168, 74753, 4784193,
       306188353, 19596054593, 354439362, 4776643, 4780550, 74754, 4784257, 306192449,
       19596316737, 20621574403, 22684119170, 305705154, 305955202, 82694, 5292417, 78727,
       86471, 5534145, 354185281, 304919237, 70725, 4526401, 289689665, 5038530,
       74755, 4784321, 306196545, 322204102, 4526402, 3728268, 238609153, 5538116] 9899 rfl n hlo hhi

private theorem prefix9963 (n : ℕ) (hlo : 9963 ≤ n) (hhi : n < 10027) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4784322, 306196609, 354435332, 3986253, 255120193, 5288453, 338460993, 5280328,
       5292419, 338714817, 5038531, 5534147, 354185409, 338460994, 21661503617, 4526403,
       4514629, 288936257, 322465986, 4784323, 306196673, 4260612, 272679169, 289689794,
       288936258, 4514506, 86534, 1353, 86593, 74756, 4784385, 306200641,
       338460995, 288928386, 5538178, 86594, 5542017, 82570, 5284481, 338206785,
       21645234241, 18491416706, 354443394, 5542018, 354689153, 5284482, 70666, 4522625,
       5534148, 354185473, 22667870273, 354689154, 4526404, 70604, 86595, 5542081,
       4784387, 306200769, 271893130, 288932357, 5538117, 4518658, 5542082, 354693249] 9963 rfl n hlo hhi

private theorem prefix10027 (n : ℕ) (hlo : 10027 ≤ n) (hhi : n < 10091) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5284483, 338206913, 4772490, 305439361, 354439490, 4776645, 4522504, 4776521,
       5038470, 4522627, 4252490, 272159361, 17418199105, 305705282, 289440258, 70726,
       4526465, 5542083, 4260613, 272679233, 272671239, 272679172, 17451467009, 4526466,
       289693825, 354693314, 74757, 86596, 5542145, 78666, 5034625, 322216001,
       5288454, 82633, 5288513, 5542146, 354697345, 5034626, 322216065, 20621828161,
       338461058, 5288514, 4526467, 4514630, 82695, 5292481, 4522628, 289448193,
       354185476, 4526405, 289689921, 288936322, 5292482, 4784451, 5542147, 354697409,
       5034627, 322216129, 238609157, 338461059, 5288515, 4776584, 4772553, 305443393] 10027 rfl n hlo hhi

private theorem prefix10091 (n : ℕ) (hlo : 10091 ≤ n) (hhi : n < 10155) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [322216130, 271893255, 305439364, 19548119297, 338464962, 4252552, 4506380, 5292483,
       5030536, 4772615, 305447361, 19548631105, 289689923, 272163330, 288408322, 4526468,
       289693953, 305447362, 272679236, 322216131, 20621832385, 305693192, 288928389, 5538181,
       86597, 86535, 5538241, 5542148, 354697473, 5034628, 322216193, 354443586,
       5542210, 5538242, 62415, 3994561, 255651905, 5034567, 322212289, 20621586497,
       4518600, 289190401, 3994562, 4522629, 5292484, 4260614, 272679297, 17451475009,
       289190402, 289689924, 4518661, 5542211, 5538243, 74758, 4784513, 306208833,
       322216195, 354439493, 289194306, 354701506, 354447554, 4784514, 306208897, 305439365] 10091 rfl n hlo hhi

private theorem prefix10155 (n : ℕ) (hlo : 10155 ≤ n) (hhi : n < 10219) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [322212291, 20621586625, 305705285, 289190403, 305697349, 5292422, 338715009, 5038534,
       5534150, 354185601, 22667878465, 18508185794, 4526469, 289694017, 70727, 4526529,
       4784515, 306208961, 19597373505, 20621836483, 289694018, 238609158, 4526530, 4784453,
       5542212, 5538244, 5034629, 322216257, 20621840449, 322216196, 5288517, 5288455,
       5280329, 337941057, 3994564, 5026442, 321692289, 4260490, 272671361, 3990411,
       255386305, 4526531, 1293, 82753, 5296193, 338956353, 289689925, 255386306,
       16344723585, 289697986, 82754, 86598, 74698, 4780673, 305963073, 19581636673,
       20621836547, 338465091, 5296258, 5542274, 66510, 4256641, 272425025, 4248396] 10155 rfl n hlo hhi

private theorem prefix10219 (n : ℕ) (hlo : 10219 ≤ n) (hhi : n < 10283) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [271897345, 17401430081, 338960514, 4768459, 4256642, 82755, 5296321, 74573,
       4772673, 305451073, 288928328, 305181378, 4780552, 5296322, 5542275, 1231,
       78785, 5042241, 322703425, 20653019201, 305955330, 82696, 5292545, 78786,
       5042305, 322707521, 271897347, 17401430209, 19581141122, 5292546, 338722945, 5042306,
       5296323, 4260553, 4772675, 305451201, 19548876865, 338722946, 21678268545, 4526470,
       289694081, 272675394, 1354, 86657, 5546049, 354947137, 337936904, 289694082,
       5292547, 338723009, 86658, 5546113, 74759, 4784577, 306212929, 19597627457,
       338723010, 5288518, 5546114, 3994443, 4784578, 306212993, 19597631553, 271897348] 10219 rfl n hlo hhi

private theorem prefix10283 (n : ℕ) (hlo : 10283 ≤ n) (hhi : n < 10347) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17401430273, 338465154, 86536, 5538305, 5292486, 86659, 5546177, 4772676,
       305451265, 289694021, 5538306, 4526533, 289698113, 5546178, 5034568, 78788,
       5042433, 322715713, 354451586, 289698114, 338465155, 74636, 4776705, 5042434,
       4510538, 288674433, 255120199, 338465093, 338461125, 4776706, 4252553, 272163393,
       78604, 5030657, 321962049, 20605571137, 4514507, 288928449, 272163394, 82757,
       5296449, 338972737, 86660, 5546241, 354959425, 22717403201, 305697288, 5296450,
       82634, 78729, 86599, 5542337, 4784580, 306213121, 304919240, 70728,
       4526593, 70667, 4522689, 5030659, 5284487, 338207169, 21645258817, 4526594] 10283 rfl n hlo hhi

private theorem prefix10347 (n : ℕ) (hlo : 10347 ≤ n) (hhi : n < 10411) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289702017, 4522690, 5296451, 338972865, 4772677, 5546243, 354959553, 289702018,
       5288456, 338461185, 338972866, 5288579, 78789, 5042497, 322719809, 5042436,
       322715905, 20653817921, 4526595, 4514632, 5042498, 4776708, 305709313, 322715906,
       288674436, 305439367, 289702082, 288936450, 322719874, 305709314, 272163396, 305451331,
       5030660, 321962241, 20605583425, 338461187, 288928452, 305443336, 4526534, 86661,
       78667, 5034689, 66573, 4260673, 272683073, 289702083, 289698178, 5546306,
       5034690, 5038660, 4260674, 272683137, 5034631, 322216385, 70542, 4514689,
       5288519, 4522692, 289452289, 321962243, 322216386, 272671366, 4514690, 5538309] 10347 rfl n hlo hhi

private theorem prefix10411 (n : ℕ) (hlo : 10411 ≤ n) (hhi : n < 10475) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [354451777, 289452290, 82758, 5296513, 338976833, 4260675, 272683201, 354451778,
       4776648, 305705473, 5296514, 5542278, 5042500, 322720001, 20654080065, 322216387,
       305705474, 4514691, 4776709, 5030600, 4256646, 4260616, 272679425, 271897350,
       17401430401, 288940226, 305709378, 321958402, 272425346, 74760, 4784641, 4772678,
       305451393, 288928453, 18491420993, 305705475, 5296453, 4784642, 306217089, 78790,
       5042561, 322723905, 4260676, 272683265, 338972994, 5288581, 82697, 5292609,
       5538247, 354447809, 272683266, 17451729025, 4526597, 289702209, 5292610, 338727041,
       4784643, 3994567, 255652289, 16361746497, 289702210, 238609160, 338727042, 338972995] 10411 rfl n hlo hhi

private theorem prefix10475 (n : ℕ) (hlo : 10475 ≤ n) (hhi : n < 10539) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [306217154, 255652290, 86662, 5546369, 354967617, 272683267, 17451729089, 337941000,
       338469187, 5292611, 70605, 4518721, 4784582, 306213249, 19597647937, 289702211,
       288936453, 338727106, 4518722, 3994506, 255648385, 272679428, 255120138, 16327688833,
       18491932994, 288928392, 5538310, 86600, 5542401, 5546371, 354967745, 305451396,
       19548889345, 18491417090, 354451842, 5542402, 5546309, 4518723, 3990349, 5042564,
       322724097, 221565772, 272683268, 354713730, 354963778, 4776710, 5292612, 338727169,
       4260554, 272675457, 17451229249, 4514693, 288940353, 4518664, 5542403, 4256523,
       5030662, 321962369, 321692295, 288940354, 354451781, 289194498, 354713794, 74699] 10475 rfl n hlo hhi

private theorem prefix10539 (n : ℕ) (hlo : 10539 ≤ n) (hhi : n < 10603) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4780737, 82759, 5296577, 338980929, 21694779457, 305705477, 289440264, 4780738,
       5288582, 5296578, 4518724, 4780679, 305963457, 19581661249, 288940355, 4526598,
       70729, 4526657, 289706049, 4256647, 272425409, 305177226, 271897351, 289702274,
       4526658, 289706113, 4780739, 5542404, 5296579, 5034632, 4772679, 305451457,
       289706114, 5288520, 338465281, 354713858, 5042565, 4776586, 78791, 5042625,
       322728001, 338465282, 289702275, 4526659, 5292551, 4252554, 5042626, 322728065,
       5030538, 321954433, 20605083713, 289706178, 3990412, 1355, 86721, 5550145,
       355209281, 305451459, 19548893377, 18541195394, 255386370, 86722, 5550209, 4780740] 10539 rfl n hlo hhi

private theorem prefix10603 (n : ℕ) (hlo : 10603 ≤ n) (hhi : n < 10667) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [78730, 86663, 5546433, 354971713, 22718189633, 5550210, 355213441, 4518725,
       5038722, 5546434, 354971777, 4784583, 306213313, 355213442, 4514694, 288940417,
       86723, 5550273, 355217473, 306213314, 19597652097, 22733660290, 288940418, 354451845,
       5550274, 5538311, 5296518, 5038723, 5546435, 354971841, 305451460, 288404171,
       355217538, 4776649, 3994568, 4510539, 288674497, 305701508, 5042628, 322728193,
       289190408, 305705538, 255652354, 5550275, 4776711, 22, 1409, 90177,
       5771329, 369365057, 289194501, 355217602, 305709506, 1410, 90241, 5775425,
       369627201, 23656140865, 18508448066, 82635, 5288641, 90242, 5775489, 5042566] 10603 rfl n hlo hhi

private theorem prefix10667 (n : ℕ) (hlo : 10667 ≤ n) (hhi : n < 10731) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5038724, 5546436, 354971905, 5288642, 338473089, 5775490, 5292614, 5288583,
       1411, 90305, 5779521, 369889345, 289702277, 4526661, 4526599, 289702337,
       90306, 5779585, 369893441, 338207175, 4248397, 271897409, 5288643, 338473153,
       5779586, 369893505, 5546374, 354967937, 271897410, 17401434241, 338473154, 338461191,
       369893506, 338727299, 4518726, 90307, 5779649, 369897537, 322728196, 255386312,
       289706307, 289702339, 82760, 5296641, 338985025, 1412, 90369, 5783617,
       370151489, 4514571, 86725, 5550401, 86601, 90370, 5783681, 370155585,
       23689957441, 288932546, 5550402, 5288644, 5542466, 82698, 5292673, 5034695] 10667 rfl n hlo hhi

private theorem prefix10731 (n : ℕ) (hlo : 10731 ≤ n) (hhi : n < 10795) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [322220481, 4260679, 272683457, 338473218, 354717826, 5292674, 70668, 4522753,
       90371, 5783745, 370159681, 288940421, 288932547, 1294, 1169, 74817,
       4788289, 306450497, 271893258, 17401168513, 271897412, 82818, 74818, 4788353,
       5292675, 5296582, 4772618, 305447553, 272683459, 5300354, 4788354, 306454657,
       338731202, 4522755, 4252492, 5783747, 370159809, 339222658, 306454658, 289702278,
       82819, 74819, 1413, 90433, 5787713, 90372, 5783809, 370163777,
       5300418, 4788418, 90434, 5787777, 5542468, 78668, 5034753, 322224193,
       5288645, 338473281, 5787778, 370417793, 354717954, 5034754, 5042630, 322728321] 10731 rfl n hlo hhi

private theorem prefix10795 (n : ℕ) (hlo : 10795 ≤ n) (hhi : n < 10859) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [338473282, 272683460, 5538312, 5300419, 4788419, 90435, 5787841, 370421825,
       5783811, 370163905, 354451970, 339226818, 306458818, 82820, 74820, 4788481,
       5034755, 322224321, 20622356545, 338473283, 21662290113, 5300482, 4788482, 306462849,
       5038726, 5546438, 354972033, 22718210113, 17451741443, 339230850, 3994507, 70730,
       4526721, 4518727, 289198529, 370163907, 288928456, 18491421185, 255648450, 4526722,
       5300483, 4788483, 90436, 5787905, 370425921, 5783812, 370163969, 5550405,
       5288584, 5542469, 5787906, 66511, 4256705, 5034756, 322224385, 4526600,
       289702401, 4522696, 4526723, 4256706, 272429185, 322224386, 322728324, 289702402] 10795 rfl n hlo hhi

private theorem prefix10859 (n : ℕ) (hlo : 10859 ≤ n) (hhi : n < 10923) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [321430154, 289452546, 289710274, 4522757, 289456449, 1414, 90497, 5791809,
       370675777, 23723249729, 82821, 74821, 4788545, 90498, 5791873, 370679873,
       322224387, 20622360769, 5300546, 4788546, 306466945, 5791874, 4780743, 305967553,
       5296583, 338981313, 339234946, 306466946, 19613884545, 370679938, 305967554, 4526724,
       90499, 5791937, 370683969, 238609099, 15270982337, 5300547, 4788547, 90437,
       5787969, 370430017, 5787908, 370426113, 271897414, 339235010, 306467010, 5787970,
       4776650, 305705601, 5034757, 4256708, 272429313, 322224388, 4514696, 288940545,
       4252555, 272163521, 322224450, 5791939, 370684097, 5042631, 322728385, 354451973] 10859 rfl n hlo hhi

private theorem prefix10923 (n : ℕ) (hlo : 10923 ≤ n) (hhi : n < 10987) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [272163522, 306467011, 5787971, 82761, 5296705, 90500, 5792001, 370688065,
       305705480, 288932550, 5300548, 78731, 86727, 66574, 4260737, 272687169,
       17451978817, 288940547, 339235074, 5038786, 5550530, 4260738, 272687233, 5038727,
       5546439, 354972097, 22718214209, 4518603, 4526725, 4784648, 5296707, 338989249,
       1232, 78849, 5046337, 322965569, 289710402, 82822, 74822, 4788609,
       78850, 5046401, 322969665, 255120202, 355225925, 5300610, 4788610, 306471041,
       5046402, 322969729, 322478531, 354972099, 289702405, 3728270, 238609281, 289710403,
       322969730, 338989251, 272159494, 78851, 5046465, 322973761, 221565773, 14180209473] 10923 rfl n hlo hhi

private theorem prefix10987 (n : ℕ) (hlo : 10987 ≤ n) (hhi : n < 11051) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5300611, 4788611, 1356, 86785, 1415, 90561, 5795905, 5300549,
       4788549, 306467137, 86786, 5554305, 90562, 5795969, 370942017, 339235138,
       306467138, 19613896833, 5554306, 355475585, 5795970, 370942081, 5046467, 322973889,
       354972100, 22718214401, 355475586, 5542408, 354714113, 86787, 5554369, 90563,
       78852, 5046529, 322977857, 354714114, 5787973, 5554370, 4788612, 5796034,
       5046530, 322977921, 305439370, 271897415, 370430274, 70606, 4518785, 289202241,
       4510540, 288674561, 272159370, 288940549, 18492195137, 4518786, 289202305, 4526726,
       5554371, 5030665, 5796035, 5046531, 322977985, 289202306, 18508947585, 4780744] 10987 rfl n hlo hhi

private theorem prefix11051 (n : ℕ) (hlo : 11051 ≤ n) (hhi : n < 11115) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5296709, 5296647, 86788, 5554433, 90564, 5796097, 370950209, 305967618,
       82699, 5292737, 5554434, 4256710, 5796098, 370950273, 23740817473, 289702406,
       5292738, 338735233, 4522697, 289452609, 5292679, 338731457, 322977987, 20670591169,
       338735234, 289710405, 289452610, 338989379, 338731458, 78853, 5046593, 5796099,
       5046532, 322978049, 5300613, 5292739, 82823, 74823, 4788673, 306475073,
       322978050, 20670595201, 339239234, 338735298, 5300674, 4788674, 306475137, 338731459,
       288674564, 305447559, 238609285, 15270994241, 339243138, 86728, 5550593, 355237953,
       5046595, 322982081, 370950339, 322978051, 20670595265, 5550594, 4514572, 86789] 11051 rfl n hlo hhi

private theorem prefix11115 (n : ℕ) (hlo : 11115 ≤ n) (hhi : n < 11179) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5554497, 90565, 5796161, 4260681, 5796100, 370950401, 288932610, 5554498,
       5292740, 5796162, 3994570, 255652481, 5034759, 322224577, 288940550, 4514697,
       5550595, 355238081, 255652482, 322982083, 322224578, 322728390, 20654616961, 288940610,
       355238082, 288932611, 5554499, 5296710, 5796163, 5046596, 322982145, 370950403,
       322978052, 370430277, 355487938, 5038790, 5300676, 4788676, 306475265, 322224579,
       20622373057, 304919243, 70731, 4526785, 289714241, 1416, 90625, 5800001,
       371200065, 23756804161, 4526786, 289714305, 289710469, 90626, 5800065, 371204161,
       78854, 5046657, 322986049, 5288648, 338473473, 5800066, 4788614, 5554500] 11115 rfl n hlo hhi

private theorem prefix11179 (n : ℕ) (hlo : 11179 ≤ n) (hhi : n < 11243) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5046658, 5796164, 370954497, 338473474, 370950404, 4526787, 4514635, 5292617,
       90627, 5800129, 4256711, 272429505, 322224580, 289714370, 288936642, 338727490,
       5800130, 371208321, 82762, 5296769, 338993217, 21695565889, 338473475, 21662302401,
       371208322, 306471299, 86790, 70669, 90566, 5796225, 370958401, 339239237,
       289714371, 5300677, 5554562, 4522818, 5796226, 370958465, 23741341761, 271897354,
       17401430657, 339243330, 4526788, 3994508, 255648513, 90628, 5800193, 4772682,
       305451649, 288932552, 5550597, 355238209, 5542472, 5800194, 4522819, 78794,
       5042817, 322740289, 355238210, 4776651, 5554501, 5292680, 5796165, 5042818] 11179 rfl n hlo hhi

private theorem prefix11243 (n : ℕ) (hlo : 11243 ≤ n) (hhi : n < 11307) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [322740353, 370954500, 23741088001, 305705666, 355488066, 4518790, 4522760, 289456641,
       5800195, 371212481, 78669, 5034817, 322228289, 82824, 74824, 4788737,
       74763, 4784833, 86666, 5546625, 354984001, 5300738, 4788738, 306479233,
       4784834, 306229377, 5546626, 4522820, 5796228, 370958593, 306479234, 19614670977,
       5292742, 338735489, 5038791, 5550535, 4260743, 5034819, 322228417, 4526789,
       5300739, 4788739, 90629, 5800257, 371216449, 5546627, 354984129, 289714498,
       339247298, 306479298, 5800258, 371216513, 354718212, 5046661, 322986305, 78855,
       5046721, 322990145, 371216514, 338735491, 5300678, 4788678, 306475393, 5046722] 11243 rfl n hlo hhi

private theorem prefix11307 (n : ℕ) (hlo : 11307 ≤ n) (hhi : n < 11371) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [322990209, 20671373377, 289714499, 339247299, 339243394, 5800259, 371216577, 322990210,
       5030666, 321962625, 5034820, 322228481, 238609287, 74638, 86729, 5550657,
       4784836, 306229505, 5046723, 322990273, 20671377473, 4776834, 5550658, 5554565,
       78732, 86791, 5554625, 90567, 5796289, 370962497, 355242114, 4526728,
       5038850, 5554626, 355496065, 5796290, 370962561, 322228483, 20622622913, 289710594,
       4776835, 5550659, 5800260, 371216641, 305451653, 322990275, 20671377601, 355238213,
       305717442, 355242178, 371216642, 5038851, 5554627, 355496129, 5796291, 5046724,
       322990337, 355488069, 289710595, 322486466, 355496130, 306475396, 370962626, 322990338] 11307 rfl n hlo hhi

private theorem prefix11371 (n : ℕ) (hlo : 11371 ≤ n) (hhi : n < 11435) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20671381633, 22751236418, 4526790, 289714561, 1295, 82881, 1417, 90689,
       5804097, 371462209, 5300741, 4788741, 82882, 5304449, 90690, 5804161,
       5046662, 322986369, 4260682, 272683649, 5304450, 339484801, 5804162, 371466369,
       5038852, 5554628, 355496193, 5796292, 370962689, 289714563, 4514698, 82883,
       5304513, 90691, 5804225, 371470401, 289714501, 339247427, 288940674, 5304514,
       339488897, 5804226, 5296774, 338993537, 21695586369, 272683651, 17451753665, 339488898,
       305705608, 371470466, 5554566, 4522822, 5046725, 322990401, 370962691, 322990340,
       272163528, 288940675, 5304515, 5300679, 5804227, 371470529, 23774113857, 20671381762] 11371 rfl n hlo hhi

private theorem prefix11435 (n : ℕ) (hlo : 11435 ≤ n) (hhi : n < 11499) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [17418465794, 18492203202, 339488962, 5296712, 82884, 5304577, 90692, 5804289,
       371474497, 23774367809, 4776837, 5550661, 5304578, 4260744, 5804290, 5042822,
       322740609, 20655398977, 305717570, 355242306, 339492994, 82700, 5292801, 1357,
       86849, 5558337, 355733569, 370962692, 289710597, 5292802, 338739329, 86850,
       78856, 5046785, 5034822, 322228609, 20622630977, 5300742, 82825, 74825,
       4788801, 306483265, 5546630, 354984321, 22718996545, 339247490, 5300802, 4788802,
       5292803, 338739393, 86851, 5558465, 355741761, 238609288, 339251330, 306483330,
       338739394, 21679321217, 5558466, 5046787, 322994369, 322228611, 20622631105, 289714565] 11435 rfl n hlo hhi

private theorem prefix11499 (n : ℕ) (hlo : 11499 ≤ n) (hhi : n < 11563) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [339247491, 82885, 86792, 90693, 90631, 5800385, 5804292, 371474689,
       306479429, 5304642, 5554690, 5804354, 5800386, 5558467, 5034761, 5046726,
       322990465, 339497090, 355500162, 371478658, 371224706, 5292804, 338739457, 86852,
       5558529, 355745857, 255386315, 288940677, 5304643, 82763, 5296833, 5558530,
       5046788, 322994433, 322228612, 20622631169, 339497154, 5296834, 5300804, 4788804,
       306483457, 5296775, 338993601, 21695590465, 21727817858, 4518792, 289202689, 4256651,
       5038854, 5554630, 5558531, 5796294, 370962817, 289202690, 305181387, 70732,
       4526849, 289718337, 4772683, 305451713, 19548909633, 18508972162, 19531608770, 4526850] 11499 rfl n hlo hhi

private theorem prefix11563 (n : ℕ) (hlo : 11563 ≤ n) (hhi : n < 11627) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289718401, 5304644, 78795, 5042881, 66575, 4260801, 272691265, 289718402,
       5292744, 338735617, 5042882, 322744449, 4260802, 272691329, 5042823, 322740673,
       338735618, 21679079553, 4526851, 4514636, 86853, 5558593, 355749953, 5558532,
       355746049, 22767747137, 289718466, 288936706, 82886, 86730, 90694, 5804417,
       371482689, 5034823, 322228673, 5300805, 5304706, 5550722, 5804418, 4784839,
       5038730, 5546631, 354984385, 339251522, 3990414, 255386497, 371482754, 5558595,
       355750081, 354984386, 355746051, 370962820, 255386498, 5550600, 355238401, 5304707,
       5550723, 5804419, 371482817, 272687559, 322228675, 355238402, 5304645, 5554693] 11563 rfl n hlo hhi

private theorem prefix11627 (n : ℕ) (hlo : 11627 ≤ n) (hhi : n < 11691) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5804357, 5800389, 5042884, 322744577, 4260804, 272691457, 339497282, 355500354,
       4776715, 305709761, 322744578, 322224709, 272691458, 17452253313, 5046727, 322990529,
       305709762, 272163529, 339501251, 5030667, 5558596, 1418, 90753, 5808193,
       371724353, 339497283, 5296837, 338997569, 5304708, 90754, 5808257, 371728449,
       23790620737, 322228676, 338997570, 5288650, 70607, 1170, 74881, 4792385,
       306712641, 322990531, 4526792, 289714689, 4518850, 74882, 4792449, 86854,
       90755, 5808321, 5796295, 370962881, 4526853, 4792450, 306716801, 5558658,
       5808322, 78857, 5046849, 322998337, 289718594, 306716802, 5300806, 4518851] 11627 rfl n hlo hhi

private theorem prefix11691 (n : ℕ) (hlo : 11691 ≤ n) (hhi : n < 11755) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [74883, 4792513, 306720833, 255120204, 272691460, 289714691, 339251586, 289206466,
       4792514, 306720897, 5558659, 5808323, 371732673, 370962883, 322990532, 289718595,
       306720898, 5558597, 5296776, 338993665, 5046851, 90756, 5808385, 371736641,
       23791145025, 5304709, 5550725, 82887, 5304769, 90695, 5804481, 371486785,
       339251525, 339501378, 355246402, 5304770, 4518852, 74884, 4792577, 306724929,
       19630395457, 4514699, 288940737, 339505282, 289206530, 4792578, 4522762, 5558660,
       5808387, 371736769, 370962884, 23741624577, 339501379, 82826, 74826, 4788865,
       5804483, 5046852, 322998529, 339497285, 355500357, 5300866, 70670, 4522881] 11691 rfl n hlo hhi

private theorem prefix11755 (n : ℕ) (hlo : 11755 ≤ n) (hhi : n < 11819) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4792579, 306725057, 305447562, 19548643969, 288940739, 339255426, 4522882, 289464449,
       306725058, 289456771, 5034824, 322228737, 20622639169, 5300744, 4788744, 4526854,
       5300867, 1233, 78913, 5050433, 323227713, 5808388, 371736833, 289718658,
       339255490, 78914, 5050497, 5304772, 4260806, 5804484, 371486977, 23775166529,
       338473605, 5050498, 74885, 4792641, 306729025, 4792580, 306725121, 289714693,
       339247619, 323231874, 4792642, 306729089, 78915, 78733, 86855, 5558721,
       355758145, 289718597, 306729090, 19630661761, 5050562, 5038914, 5558722, 5046791,
       322994625, 322998532, 20671906049, 339251589, 323235970, 4792643, 4522884, 289464577] 11755 rfl n hlo hhi

private theorem prefix11819 (n : ℕ) (hlo : 11819 ≤ n) (hhi : n < 11883) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [306725123, 354984390, 22719000961, 21712101698, 255386502, 306729154, 289464578, 5050563,
       5038915, 5558723, 355758273, 22768529473, 16344736130, 4776840, 5550664, 355242497,
       322490562, 78916, 5050625, 323240001, 20687360065, 305717762, 355242498, 355246405,
       5304773, 5050626, 5804485, 5800391, 371225025, 371486980, 23775166721, 289710600,
       339505474, 323240066, 4792644, 306729217, 355758275, 306725124, 288940741, 18492207425,
       305717763, 355242499, 306729218, 289456773, 5050627, 90758, 5808513, 371744833,
       23791669313, 22735519938, 5300869, 4788869, 5296839, 5808514, 371744897, 322994628,
       20671656193, 20671906052, 339255618, 4522885, 4518854, 74886, 4792705, 306733121] 11819 rfl n hlo hhi

private theorem prefix11883 (n : ℕ) (hlo : 11883 ≤ n) (hhi : n < 11947) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [338993607, 21695590849, 289714694, 4526793, 82888, 5304833, 90696, 5804545,
       5808515, 371744961, 339247621, 289714754, 5304834, 339509377, 78917, 5050689,
       323244097, 5050628, 323240193, 20687372353, 339509378, 21728600193, 5050690, 323244161,
       4792707, 5042887, 322744769, 4260807, 272691649, 17452265537, 323244162, 5304835,
       339509441, 5804547, 371491009, 272691650, 17452265601, 322740679, 20655403457, 339509442,
       86731, 5550785, 82764, 5296897, 339001409, 5808516, 371745025, 23791681601,
       5550786, 355250305, 5296898, 5304774, 5550727, 5804486, 371487105, 23775174721,
       355250306, 22736019585, 339001474, 339505538, 4256652, 4792708, 306733313, 322478727] 11883 rfl n hlo hhi

private theorem prefix11947 (n : ℕ) (hlo : 11947 ≤ n) (hhi : n < 12011) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [354984391, 288940742, 18492207489, 5550787, 74702, 4780929, 5804548, 4772684,
       78858, 5046913, 323002433, 355250370, 4780930, 5300870, 5050692, 78796,
       5042945, 322748481, 20655902785, 22736023682, 305979522, 5292808, 4522886, 86856,
       5558785, 355762241, 22768783425, 272691652, 17452265729, 338739714, 289464706, 5558786,
       1419, 90817, 5812289, 5046915, 323002561, 339247622, 5300808, 4788808,
       90818, 78918, 86794, 5554817, 90759, 5808577, 5288651, 338473665,
       5812354, 5050754, 5554818, 355508353, 5808578, 371748993, 338473666, 21662314625,
       371990658, 323248258, 1358, 86913, 74887, 4792769, 306737217, 19631181889] 11947 rfl n hlo hhi

private theorem prefix12011 (n : ℕ) (hlo : 12011 ≤ n) (hhi : n < 12075) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289714757, 5304837, 86914, 5562497, 4792770, 5554819, 5558726, 5808579,
       5046916, 323002625, 5562498, 5050693, 70733, 4526913, 289722433, 5042948,
       5046855, 322998721, 355999874, 323244354, 4526914, 86915, 5562561, 4792771,
       306737345, 19631190081, 22783991938, 20687638658, 289722498, 5562562, 356003969, 306737346,
       90820, 5812481, 371998785, 323002627, 288932555, 5550789, 4776841, 4526915,
       5812482, 5050756, 5554820, 355508481, 5808580, 371749121, 305717826, 289722562,
       5562563, 5038857, 5304775, 339505601, 5804487, 371487169, 23775178817, 4526856,
       289718785, 4522763, 86916, 5562625, 4792772, 306737409, 19631194177, 289718786] 12011 rfl n hlo hhi

private theorem prefix12075 (n : ℕ) (hlo : 12075 ≤ n) (hhi : n < 12139) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [82827, 74827, 4788929, 306491457, 4260808, 5046917, 323002689, 371749123,
       5300930, 4788930, 306491521, 356004035, 4526916, 4788871, 306487745, 371487171,
       339259522, 306491522, 289718787, 289464709, 5558789, 1296, 82945, 5308481,
       339742785, 21743538241, 18542002370, 5300931, 4788931, 82946, 5308545, 90697,
       5804609, 371494977, 23775678529, 339259586, 306491586, 5308546, 5050757, 5804610,
       78919, 5050817, 4260684, 272683777, 371749124, 339746946, 323248450, 371495042,
       82947, 5308609, 74765, 4784961, 306237505, 355238408, 4514700, 86917,
       5562689, 4792773, 4784962, 306237569, 306737412, 19631194369, 288940802, 5562690] 12075 rfl n hlo hhi

private theorem prefix12139 (n : ℕ) (hlo : 12139 ≤ n) (hhi : n < 12203) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5300932, 4788932, 5296902, 5050819, 5038919, 5558727, 355758529, 356012162,
       339259650, 4526917, 289722689, 5308611, 339751105, 4784963, 306237633, 19599208513,
       21712617602, 289722690, 5562691, 356012225, 306737475, 82948, 5308673, 339755073,
       255120205, 16327693121, 356012226, 339259651, 23, 1473, 94273, 6033473,
       5046918, 323002753, 355250501, 305717829, 1474, 94337, 6037569, 5042950,
       5050820, 323252481, 272683780, 17451761921, 94338, 6037633, 5292809, 5558790,
       86857, 5558849, 4784964, 306237697, 6037634, 386408577, 338739778, 1475,
       94401, 6041665, 5296778, 338993793, 386408578, 5300933, 4788933, 94402] 12139 rfl n hlo hhi

private theorem prefix12203 (n : ℕ) (hlo : 12203 ≤ n) (hhi : n < 12267) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6041729, 5050758, 5554822, 4522826, 5808582, 371749249, 306491714, 6041730,
       386670721, 323248514, 4518732, 5558851, 355766465, 306237699, 19599212737, 386670722,
       24746926209, 355762501, 94403, 6041793, 4792774, 5308676, 339755265, 305451658,
       339259715, 306491715, 6041794, 5304839, 1476, 94465, 6045761, 5042826,
       322740865, 20655415361, 386674818, 3994510, 94466, 6045825, 386932801, 322740866,
       323252484, 288940744, 18492207617, 255648642, 6045826, 6041795, 386674881, 4784965,
       5558852, 355766529, 5034826, 322228865, 5562693, 5300872, 4788872, 94467,
       6045889, 386936897, 5546634, 354984577, 356012354, 339255810, 4522888, 6045890] 12203 rfl n hlo hhi

private theorem prefix12267 (n : ℕ) (hlo : 12267 ≤ n) (hhi : n < 12331) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4260747, 5296903, 339001793, 289460868, 371749252, 23791952129, 289464834, 386936962,
       272687810, 339001794, 306237763, 355766531, 371487174, 322228867, 306479624, 356012355,
       4526857, 78920, 5050881, 78859, 5046977, 66576, 4260865, 272695361,
       5300934, 1477, 94529, 6049857, 94468, 6045953, 386940993, 5046919,
       323002817, 94530, 6049921, 387194945, 6045954, 386941057, 5042951, 322748865,
       238609291, 6049922, 387195009, 289718851, 5050883, 82950, 5308801, 339763265,
       4260867, 272695489, 322228868, 339259779, 94531, 86795, 5554881, 90823,
       5812673, 372011073, 323002819, 306491717, 6049986, 5554882, 355512449, 5812674] 12267 rfl n hlo hhi

private theorem prefix12331 (n : ℕ) (hlo : 12331 ≤ n) (hhi : n < 12395) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5050822, 5554823, 355508673, 5808583, 371749313, 355512450, 22752796801, 372011138,
       5308803, 339763393, 4784966, 306237825, 19599220801, 305717768, 288940806, 6049987,
       78734, 86919, 5562817, 5046980, 323006721, 4260868, 272695553, 387199170,
       5038978, 94532, 6050049, 387203137, 6045956, 386941185, 371749315, 323002820,
       4518795, 6050050, 387203201, 4526919, 289722817, 306237827, 322748868, 322998727,
       289202882, 387203202, 387199171, 5038979, 82890, 1420, 90881, 5816385,
       372248641, 356012357, 339255813, 322494658, 1478, 94593, 6053953, 5812676,
       372011265, 23808720961, 272683658, 5292747, 94594, 6054017, 74889, 82765] 12331 rfl n hlo hhi

private theorem prefix12395 (n : ℕ) (hlo : 12395 ≤ n) (hhi : n < 12459) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5296961, 339005505, 21696352321, 338735810, 6054018, 387457153, 4792898, 5296962,
       90883, 5816513, 372256833, 371487175, 387457154, 289718853, 5050885, 94595,
       6054081, 5562820, 4260869, 272695617, 271897420, 272695556, 94533, 6050113,
       4788935, 4792899, 5296963, 339005633, 4772685, 305451841, 6050114, 387207297,
       306491842, 306745538, 339005634, 5816515, 78797, 5043009, 322752577, 20656164929,
       5550792, 355250689, 6054083, 387461313, 82951, 90884, 5816577, 372260929,
       355250690, 6050115, 5554885, 355512641, 94596, 6054145, 5804615, 371495361,
       23775703105, 387207362, 355512642, 338735812, 6054146, 5292810, 4792900, 86858] 12395 rfl n hlo hhi

private theorem prefix12459 (n : ℕ) (hlo : 12459 ≤ n) (hhi : n < 12523) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5558913, 355770433, 288940745, 355250691, 4780936, 305979905, 4522764, 5558914,
       5816579, 4784967, 306237889, 19599224897, 305979906, 82828, 74828, 4788993,
       306495553, 306237890, 272695620, 17452519681, 19582713986, 5300994, 4788994, 5558792,
       355762689, 306745603, 5558915, 355770561, 305451844, 4526795, 289714881, 355762690,
       90824, 5812737, 372015169, 372261059, 5043012, 322752769, 339251720, 306483720,
       5812738, 4788995, 90885, 5816641, 5308868, 5816580, 372261121, 23824711745,
       372015234, 94597, 6054209, 1479, 94657, 6058049, 387715137, 323002822,
       289714883, 6054210, 86920, 94658, 6058113, 387719233, 306745604, 5558916] 12459 rfl n hlo hhi

private theorem prefix12523 (n : ℕ) (hlo : 12523 ≤ n) (hhi : n < 12587) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [355770625, 387469442, 5562882, 6058114, 387719297, 5816643, 5038921, 5558855,
       355766721, 306237892, 356024450, 387719298, 6054211, 5300996, 94659, 6058177,
       387723329, 338993799, 21695603137, 6050117, 387207489, 5562883, 6058178, 387723393,
       323252614, 305451845, 355770627, 387207490, 24781279361, 356024514, 387723394, 4526858,
       5812740, 5043013, 322752833, 20656181313, 322752772, 355250693, 305717832, 289718914,
       5038982, 6058179, 5816644, 372265217, 4260810, 272691841, 387207491, 70734,
       4526977, 6054212, 387469569, 94660, 6058241, 387727425, 322740871, 4526978,
       289726593, 387469570, 5562884, 74703, 4780993, 5034827, 322228929, 4260685] 12523 rfl n hlo hhi

private theorem prefix12587 (n : ℕ) (hlo : 12587 ≤ n) (hhi : n < 12651) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5300936, 4788936, 306491905, 4780994, 5304966, 90886, 5816705, 372269121,
       339259906, 306491906, 4526979, 4788997, 94598, 6054273, 6058243, 387727553,
       322478730, 354984583, 289726658, 306495810, 6054274, 82952, 5308929, 5296966,
       339005825, 21696372801, 272683843, 339259907, 387473538, 5308930, 339771521, 5804616,
       5816707, 372269249, 23825231937, 21712634050, 24798306434, 339771522, 306495811, 6054275,
       5050887, 323256769, 5046983, 323006913, 4260871, 272695745, 6054213, 4526980,
       94661, 1359, 86977, 5566529, 356257857, 22800502849, 387469634, 5562885,
       6058306, 86978, 5566593, 4780996, 5043014, 90762, 5808769, 371761217] 12587 rfl n hlo hhi

private theorem prefix12651 (n : ℕ) (hlo : 12651 ≤ n) (hhi : n < 12715) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4776843, 5566594, 356262017, 5296905, 5308870, 5808770, 371761281, 272695747,
       305717954, 356262018, 289726723, 6058307, 86979, 74890, 4792961, 306749505,
       387207493, 24781279553, 356024643, 387731650, 5566658, 74766, 4785025, 5558918,
       5808771, 371761345, 371749319, 305717955, 1480, 94721, 6062145, 4518733,
       78860, 5047041, 323010625, 20672680001, 94722, 6062209, 4788998, 5566659,
       1234, 78977, 5054529, 323489857, 6062210, 387981441, 306495874, 356266178,
       78978, 86980, 5566721, 356270145, 387981442, 289714886, 18541752705, 94723,
       6062273, 90825, 5812801, 5047043, 323010753, 5808772, 371761409, 6062274] 12651 rfl n hlo hhi

private theorem prefix12715 (n : ℕ) (hlo : 12715 ≤ n) (hhi : n < 12779) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [387985537, 5812802, 86796, 78979, 90887, 5816769, 372273217, 387985538,
       306495813, 6054277, 5554946, 94662, 6058369, 4792964, 306749697, 19631980609,
       19615732034, 387473730, 6062275, 86921, 5562945, 4785028, 5296967, 339005889,
       371761411, 23792730305, 387985602, 5562946, 94724, 6062337, 5054659, 5816771,
       5047044, 323010817, 20672692289, 356028546, 6062338, 4526921, 6058371, 387735745,
       78980, 5054721, 323502145, 387469637, 387989634, 6058309, 86981, 5566785,
       5054722, 5566724, 356270337, 305451847, 356024645, 387731778, 5566786, 6062339,
       387989697, 78922, 5051009, 5043015, 322752961, 371761412, 356274306, 387989698] 12715 rfl n hlo hhi

private theorem prefix12779 (n : ℕ) (hlo : 12779 ≤ n) (hhi : n < 12843) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289722947, 5051010, 5554948, 5054723, 5816772, 372273409, 23825498177, 4526982,
       5292811, 5566787, 86859, 5558977, 355774529, 306749700, 19631980801, 289726850,
       338739906, 5050888, 5558978, 5562948, 5051011, 4260872, 5558919, 355770817,
       339259910, 94725, 6062401, 387993665, 6062340, 5047045, 323010881, 372273411,
       323010820, 6062402, 387993729, 338739907, 6054278, 78981, 5054785, 323506241,
       5054724, 323502337, 20704149569, 21679354050, 387473794, 5054786, 82953, 5308993,
       339775553, 355770819, 22769332417, 21712634243, 6062403, 5554888, 5308994, 5812743,
       5804617, 5051012, 323264769, 322752964, 387993794, 355512834, 339775618, 5554949] 12779 rfl n hlo hhi

private theorem prefix12843 (n : ℕ) (hlo : 12843 ≤ n) (hhi : n < 12907) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5054787, 5816773, 1421, 90945, 5820481, 372510785, 387473733, 355516738,
       6058373, 86982, 90946, 5820545, 372514881, 23840952385, 24798318914, 387993795,
       5562949, 5566850, 5820546, 372514945, 323264771, 5808774, 371761537, 23792738369,
       356028738, 6062404, 3994574, 255652737, 372273475, 90947, 5820609, 372518977,
       289202888, 387993858, 255652738, 387735875, 5566851, 5820610, 372519041, 23841218625,
       323502340, 271897421, 4526859, 5566789, 5304968, 90888, 5816833, 372277313,
       371761539, 23792738497, 289718978, 356274498, 94726, 1481, 94785, 6066241,
       5820611, 372519105, 23841222721, 338735816, 6062466, 94786, 6066305, 5296968] 12843 rfl n hlo hhi

private theorem prefix12907 (n : ℕ) (hlo : 12907 ≤ n) (hhi : n < 12971) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [78982, 5054849, 90948, 5820673, 372523073, 6066306, 1297, 83009,
       5312577, 5566852, 5820674, 372523137, 23841480769, 388243586, 83010, 5312641,
       94787, 6066369, 4780999, 305983937, 322228935, 371761540, 5312642, 340009089,
       6066370, 388247681, 5554950, 5054851, 5816774, 5820675, 372523201, 255386507,
       388247682, 83011, 82829, 74829, 4789057, 306499649, 19615977537, 16344736450,
       355250696, 5312706, 5301058, 4789058, 5308935, 5816836, 372277505, 305451786,
       5046922, 323003009, 339267714, 306499714, 6062468, 94788, 6066433, 5042954,
       322749057, 20655939649, 21713133698, 305709771, 5312707, 6066434, 4789059, 90949] 12907 rfl n hlo hhi

private theorem prefix12971 (n : ℕ) (hlo : 12971 ≤ n) (hhi : n < 13035) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5820737, 372527169, 5820676, 372523265, 340013250, 388251778, 83012, 78798,
       86983, 5566913, 5034828, 322228993, 20622655553, 5301000, 5312770, 5043074,
       5566914, 5051014, 5554826, 355508865, 5808775, 371761601, 340017282, 4518859,
       74891, 4793025, 5820739, 372527297, 371761602, 372523267, 23841489089, 289206978,
       4793026, 5312771, 86922, 5563009, 4792967, 306749889, 19631992897, 289718981,
       306753666, 340017346, 5563010, 356032641, 4785031, 306241985, 4260873, 272695873,
       323003012, 6062469, 94789, 94727, 6062529, 6066436, 388251905, 5047047,
       323011009, 387998018, 6066498, 6062530, 388001921, 5563011, 356032705, 78983] 12971 rfl n hlo hhi

private theorem prefix13035 (n : ℕ) (hlo : 13035 ≤ n) (hhi : n < 13099) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5054913, 323514433, 388255874, 83013, 5312833, 340021313, 5312772, 5054914,
       5566916, 356282625, 322228996, 5312834, 340021377, 6066499, 6062531, 388001985,
       5812807, 372019649, 323011011, 340021378, 371761604, 388255938, 388001986, 289206980,
       4793028, 5554951, 90950, 5820801, 372531265, 23842000961, 5312835, 5301061,
       4789061, 5566854, 5820802, 372531329, 306749892, 19631993089, 340021442, 339267906,
       5300938, 5038985, 5562951, 356028865, 306241988, 323003013, 272695876, 4526984,
       289726977, 4522891, 6066500, 6062532, 388002049, 5820803, 372531393, 289726978,
       18542526593, 289465026, 388256002, 4781000, 5820741, 82954, 5309057, 5054916] 13035 rfl n hlo hhi

private theorem prefix13099 (n : ℕ) (hlo : 13099 ≤ n) (hhi : n < 13163) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [323514625, 306491912, 289718982, 5312836, 78923, 5051073, 90889, 5816897,
       372281409, 23826010177, 289726979, 340021506, 5051074, 94790, 6066561, 388259905,
       5051015, 323264961, 322752967, 20656189889, 323268738, 6066562, 388259969, 4792905,
       5309059, 339779777, 5820804, 372531457, 23842013249, 388259970, 83014, 5312897,
       5038923, 5816899, 4260749, 272687937, 17452027969, 24848638082, 5312898, 340025473,
       6066563, 388260033, 272687938, 323264963, 272695815, 355770823, 4514702, 6066501,
       6062533, 86984, 5566977, 356286529, 323011013, 78861, 5047105, 323014721,
       388002114, 5566978, 5301062, 4789062, 5054917, 5047106, 323014785, 323514628] 13099 rfl n hlo hhi

private theorem prefix13163 (n : ℕ) (hlo : 13163 ≤ n) (hhi : n < 13227) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5312837, 340021569, 339267970, 306499970, 1482, 94849, 6070337, 388501569,
       340021570, 288940931, 388256067, 388002115, 94850, 6070401, 388505665, 322749062,
       5047107, 323014849, 20672950337, 24832135362, 6070402, 4785032, 306242049, 86860,
       5559041, 90951, 5820865, 372535361, 94728, 6062593, 5312900, 94851,
       6070465, 5820866, 372535425, 23842267201, 6062594, 388006017, 70735, 4527041,
       78984, 5054977, 323518529, 323014851, 388006018, 24832385153, 4527042, 289730689,
       5054978, 5566980, 5559043, 355778753, 5820867, 5047108, 323014913, 6062595,
       388006081, 5812808, 6070467, 388509889, 372535490, 323014914, 20672954497, 388006082] 13163 rfl n hlo hhi

private theorem prefix13227 (n : ℕ) (hlo : 13227 ≤ n) (hhi : n < 13291) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [340021572, 4527043, 5554952, 5054979, 94852, 6070529, 388513857, 322740874,
       20655415937, 289730754, 6066565, 6062534, 94791, 6066625, 388264001, 372535491,
       323014915, 20672954561, 388260162, 5562952, 6066626, 388264065, 339005959, 5559044,
       355778817, 5820868, 372535553, 5312901, 6062596, 83015, 5312961, 6070531,
       388513985, 372535554, 354984586, 340025666, 388006146, 5312962, 4527044, 6066627,
       5054980, 323518721, 20705198145, 288940933, 388256069, 340029570, 5566981, 356286785,
       323518722, 356286724, 5047109, 323014977, 372535555, 323014916, 356286786, 4780939,
       5312963, 5301063, 4789063, 5046986, 323007105, 4260874, 272695937, 305980098] 13227 rfl n hlo hhi

private theorem prefix13291 (n : ℕ) (hlo : 13291 ≤ n) (hhi : n < 13355) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [340029634, 94853, 6070593, 388517953, 6070532, 388514049, 24864899137, 289726982,
       4526985, 6070594, 5558984, 355774977, 74767, 4785089, 306245697, 19599724609,
       289727042, 388518018, 355774978, 90827, 5812929, 5309062, 5820869, 372535617,
       272695939, 6062597, 388006209, 5812930, 6070595, 5312964, 5816902, 5566919,
       356282817, 388006210, 24832397441, 4527045, 289730881, 5054981, 323518785, 4785091,
       306245825, 355508871, 22752567745, 289730882, 255386508, 86923, 5563073, 4793031,
       306753985, 372535619, 323014980, 20672958721, 388006211, 5563074, 5312902, 340025729,
       5038986, 5563015, 356032961, 323007108, 20672454913, 356036738, 340025730, 4526923] 13291 rfl n hlo hhi

private theorem prefix13355 (n : ℕ) (hlo : 13355 ≤ n) (hhi : n < 13419) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289723073, 6070596, 1360, 87041, 5570625, 356520001, 288940934, 289723074,
       5563075, 6066629, 87042, 5570689, 4785092, 5047110, 323015041, 20672962625,
       356036802, 388264258, 5570690, 5812932, 5304970, 90890, 5816961, 372285505,
       340025669, 388006212, 5312965, 340029761, 94854, 87043, 5570753, 356528193,
       22817804353, 24832397570, 340029762, 356036803, 6070658, 1422, 91009, 5824577,
       372772929, 23857467457, 289718984, 356286789, 388522114, 91010, 5824641, 5559046,
       5816963, 5820870, 372535681, 5300939, 6062598, 94792, 6066689, 6070659,
       5570755, 5047049, 323011137, 339260098, 388006274, 6066690, 6070597, 388518209] 13355 rfl n hlo hhi

private theorem prefix13419 (n : ℕ) (hlo : 13419 ≤ n) (hhi : n < 13483) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [91011, 78985, 87044, 5570817, 356532289, 388268162, 83016, 5313025,
       82955, 5309121, 5570818, 356532353, 5043018, 322753153, 5313026, 340033665,
       5309122, 339783809, 5812809, 372019777, 5309063, 5816964, 372285697, 23826284609,
       339783810, 388518211, 372019778, 5824707, 5055043, 5570819, 356532417, 5034829,
       322229057, 5313027, 5301064, 5309123, 6066630, 91012, 5824769, 5558922,
       355771009, 340033730, 5563077, 356036929, 5562953, 5824770, 372785281, 355771010,
       372285699, 372535684, 356036930, 339260100, 356028994, 6066692, 4789002, 306496129,
       356532419, 323011140, 322229059, 20622659777, 340033731, 388268290, 4522892, 87045] 13419 rfl n hlo hhi

private theorem prefix13483 (n : ℕ) (hlo : 13483 ≤ n) (hhi : n < 13547) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5570881, 5055044, 5570820, 356532481, 22818078785, 82830, 74830, 4789121,
       5309124, 339783937, 356532482, 22818078849, 5047111, 5301122, 4789122, 1483,
       94913, 78924, 5051137, 323272769, 323015106, 339271810, 306503810, 94914,
       6074497, 5051138, 5570883, 94855, 6070721, 388526145, 24865673281, 6074498,
       5301123, 4789123, 91013, 5824833, 4785094, 5824772, 372785409, 388767874,
       339271874, 306503874, 94915, 6074561, 5051139, 5038924, 5559047, 355779009,
       5820871, 372535745, 6074562, 6062599, 388006337, 322491138, 6070723, 388526273,
       372535746, 23842287745, 388771970, 388006338, 306503875, 5824835, 5055045, 5570884] 13483 rfl n hlo hhi

private theorem prefix13547 (n : ℕ) (hlo : 13547 ≤ n) (hhi : n < 13611) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [356536577, 323522820, 356532484, 5313029, 340033857, 6074563, 4789124, 5309001,
       339776065, 355779011, 22769856705, 340033858, 323015108, 388772034, 306503938, 94916,
       6074625, 5051140, 323272961, 20689469505, 272691850, 17452278401, 255648651, 6074626,
       388776065, 82893, 87046, 90953, 5820993, 372543553, 340033859, 388776066,
       388772035, 5305154, 5570946, 5820994, 372543617, 372785412, 23858266369, 356036933,
       339260040, 339529858, 6074627, 4256718, 272429953, 5816966, 372285825, 289726984,
       372535748, 289465032, 388776130, 272429954, 5305155, 5570947, 5820995, 372543681,
       23842795585, 18525762050, 24881672322, 289465093, 5570885, 91014, 78799, 5043137] 13547 rfl n hlo hhi

private theorem prefix13611 (n : ℕ) (hlo : 13611 ≤ n) (hhi : n < 13675) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [322760769, 20656689217, 5301125, 4789125, 5051080, 5824898, 5043138, 322760833,
       4260875, 272696001, 339272002, 306504002, 94917, 6074689, 94793, 6066753,
       388272193, 372543683, 323007111, 20672455105, 6074690, 388780161, 6066754, 388272257,
       5824899, 86986, 5567105, 5820996, 372543745, 339272003, 5313030, 83017,
       5313089, 5567106, 356294785, 4785095, 306246081, 5808778, 371761793, 5313090,
       5554891, 6066755, 5812935, 372027841, 86861, 5559105, 355782721, 340037762,
       355513026, 5566984, 356286977, 372793539, 5559106, 5047112, 323015169, 322229062,
       20622659969, 356286978, 5313091, 5301065, 4789065, 5824900, 5043140, 322760961] 13611 rfl n hlo hhi

private theorem prefix13675 (n : ℕ) (hlo : 13675 ≤ n) (hhi : n < 13739) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [371761795, 23792754881, 340037826, 5038987, 94856, 6070785, 388530241, 5559107,
       5047050, 323011201, 20672716865, 322495170, 6070786, 388530305, 6066756, 5042956,
       78986, 5055105, 323526721, 289202891, 388530306, 340037827, 5305157, 5570949,
       78862, 87047, 5571009, 356544577, 6062600, 5301126, 4789126, 6070787,
       90891, 5817025, 372289601, 323011203, 388006402, 339272066, 4527048, 94918,
       6074753, 5051142, 5554954, 1235, 79041, 5058625, 323752001, 6074754,
       388784257, 4793033, 5296971, 79042, 5058689, 323756097, 20720390209, 388784258,
       339272067, 306754114, 86924, 5563137, 91015, 5824961, 372797505, 339272005] 13675 rfl n hlo hhi

private theorem prefix13739 (n : ℕ) (hlo : 13739 ≤ n) (hhi : n < 13803) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [306504005, 289731075, 5563138, 356040833, 5824962, 372797569, 79043, 5058753,
       323760193, 6074693, 388780353, 6066757, 6066695, 388268481, 5058754, 323760257,
       5055108, 323526913, 20705722433, 388272450, 388268482, 5563139, 5567109, 5824963,
       5047172, 5571012, 356544769, 340033925, 5313093, 5313031, 340033985, 5309127,
       5817028, 5058755, 323760321, 322753159, 340037954, 4518798, 289203073, 6074756,
       388784385, 5559109, 355782977, 79044, 5058817, 323764289, 356286981, 388784386,
       356040899, 5305158, 5570950, 5058818, 323764353, 20720918593, 322229063, 340037955,
       340033987, 339530114, 5563140, 356040961, 5824964, 372797697, 355771015, 22769344961] 13739 rfl n hlo hhi

private theorem prefix13803 (n : ℕ) (hlo : 13803 ≤ n) (hhi : n < 13867) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5301003, 6070789, 388530497, 272429958, 372797698, 323011205, 5058819, 323764417,
       339264194, 388530498, 355774984, 388272452, 4785096, 5055109, 323526977, 20705726529,
       323526916, 20705722625, 22769598978, 5812936, 372027905, 24, 1537, 98369,
       6295617, 402919489, 339272069, 372027906, 5301127, 1538, 98433, 6299713,
       403181633, 323764419, 20720922817, 289731077, 6074757, 98434, 94919, 6074817,
       79045, 5058881, 90954, 5821057, 372547649, 6299778, 6074818, 388788353,
       1539, 98497, 6303809, 403443777, 25820401729, 403185794, 388788354, 5563141,
       98498, 6303873, 74893, 4793153, 306761793, 371761798, 23792755073, 356041026] 13803 rfl n hlo hhi

private theorem prefix13867 (n : ℕ) (hlo : 13867 ≤ n) (hhi : n < 13931) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6303874, 6074819, 87048, 5571073, 5559110, 5821059, 372547777, 372535751,
       403447938, 388788418, 5571074, 98499, 6303937, 403451969, 5047113, 323015233,
       20672974913, 24882458754, 356548738, 6303938, 403452033, 1540, 98561, 6307905,
       403705921, 340037957, 340033989, 403452034, 1484, 94977, 6078529, 389025857,
       372547779, 23843057857, 4526987, 289727169, 94978, 91016, 5825025, 372801601,
       5058884, 323768577, 5821060, 372547841, 6078594, 5825026, 83018, 5313153,
       98563, 6308033, 5820999, 372543937, 389030018, 6066696, 5313154, 94979,
       6078657, 389034049, 4793156, 306761985, 19632767041, 388268546, 340041858, 6078658] 13867 rfl n hlo hhi

private theorem prefix13931 (n : ℕ) (hlo : 13931 ≤ n) (hhi : n < 13995) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5825027, 5055048, 5571076, 79046, 5058945, 323772481, 5313032, 340034049,
       5309128, 5313155, 5301066, 5058946, 323772545, 372543939, 340034050, 21762179201,
       339784194, 340041922, 1541, 98625, 6312001, 98564, 6308097, 403718209,
       323003018, 339272133, 98626, 6312065, 94980, 6078721, 5058947, 323772609,
       20721446977, 340034051, 6312066, 6074821, 86987, 5567169, 78925, 5051201,
       323276865, 20689719361, 403972226, 388788546, 5567170, 98627, 6312129, 5043082,
       6308099, 403718337, 372543940, 305717963, 356298882, 6312130, 5313095, 6078723,
       389038273, 323772611, 306761988, 19632767233, 371761799, 403976322, 340038082, 5567171] 13931 rfl n hlo hhi

private theorem prefix13995 (n : ℕ) (hlo : 13995 ≤ n) (hhi : n < 14059) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4793034, 5051203, 5038925, 5058948, 323772673, 5301128, 4789128, 306504193,
       6312131, 403976385, 5563018, 356033153, 323015175, 339272194, 306504194, 94920,
       6074881, 5051144, 98628, 6312193, 403980353, 6308100, 403718401, 6074882,
       388792449, 94981, 6078785, 78987, 1423, 91073, 5828673, 373035073,
       339272195, 6078786, 5825029, 5055170, 91074, 5828737, 5051204, 5055111,
       323527105, 389042306, 6074883, 5313157, 5828738, 1542, 98689, 6316097,
       5571015, 356544961, 388792514, 340042050, 6078787, 98690, 6316161, 91075,
       5828801, 373043265, 23874768961, 21762691202, 389042370, 6316162, 6074822, 5828802] 13995 rfl n hlo hhi

private theorem prefix14059 (n : ℕ) (hlo : 14059 ≤ n) (hhi : n < 14123) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5058949, 323772737, 79047, 5059009, 323776577, 4776846, 5563081, 356037185,
       98691, 6316225, 5059010, 323776641, 20721705025, 305718146, 356037186, 98629,
       6312257, 5563143, 5828803, 5824967, 372797889, 403718404, 25837977857, 6312258,
       403984513, 6078788, 5571078, 87049, 91076, 5828865, 373047361, 403984514,
       305718147, 5567173, 356299073, 5571138, 5828866, 5309066, 339780225, 323527108,
       20705734913, 356299074, 6312259, 403984577, 5051082, 98692, 6316289, 404242497,
       356544964, 22818877697, 403984578, 340038085, 94982, 6078849, 5571139, 5828867,
       373047489, 23875039297, 289727174, 338739915, 82894, 74831, 91017, 5825089] 14059 rfl n hlo hhi

private theorem prefix14123 (n : ℕ) (hlo : 14123 ≤ n) (hhi : n < 14187) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [372805697, 23859564609, 5059012, 323776769, 5305218, 4789186, 5825090, 372805761,
       6316291, 404242625, 323776770, 20721713281, 6074885, 388792641, 6066760, 6078851,
       389046465, 356552899, 373047491, 372797892, 388792642, 24882729089, 6078789, 5305219,
       4789187, 91077, 5828929, 5571140, 5828868, 5047114, 323015297, 5313096,
       340038145, 5828930, 373051521, 356552962, 5043020, 322753281, 20656209985, 340038146,
       340042053, 373051522, 98693, 6316353, 1543, 98753, 6320193, 404492353,
       25887510593, 389042499, 6316354, 1361, 87105, 90955, 5821121, 372551745,
       323015299, 20672979137, 404246658, 87106, 5574785, 5821122, 5825092, 5059013] 14123 rfl n hlo hhi

private theorem prefix14187 (n : ℕ) (hlo : 14187 ≤ n) (hhi : n < 14251) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [323776833, 5821063, 372548033, 5574786, 6070792, 6316355, 404246721, 98755,
       6320321, 404500545, 25888034881, 356786306, 6312261, 5301004, 87107, 86925,
       5563201, 4793159, 306762177, 19632779329, 403984706, 339264258, 5574850, 5563202,
       5571141, 5828932, 373051649, 356552964, 372548035, 323015300, 5301129, 4789129,
       5817032, 4526925, 6320323, 404500673, 322753284, 323015239, 339272258, 6074886,
       94921, 6074945, 5563203, 79048, 98756, 6320385, 404504641, 388792706,
       6074946, 6078853, 389046593, 87108, 91078, 5828993, 373055553, 23875555393,
       388796546, 83019, 5313217, 5574914, 5828994, 373055617, 372805892, 323776836] 14187 rfl n hlo hhi

private theorem prefix14251 (n : ℕ) (hlo : 14251 ≤ n) (hhi : n < 14315) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20721717505, 5313218, 340045953, 6074947, 388796609, 98694, 6316417, 6320387,
       404504769, 340045954, 21762941057, 388796610, 389046595, 6316418, 5574915, 5828995,
       373055681, 306762180, 19632779521, 389042501, 5313219, 5301067, 5828933, 373051713,
       356553028, 373051652, 5059014, 323776897, 340046018, 339268290, 373051714, 306504260,
       6316419, 404250817, 323776898, 323007114, 20672455297, 289203080, 18508997121, 6316357,
       6074948, 98757, 82957, 5309249, 6320388, 404504833, 25888309313, 4526988,
       87109, 5574977, 5309250, 5574916, 5828996, 373055745, 23875567681, 289727234,
       5574978, 5313220, 5043083, 5567175, 4260814, 5051207, 323277249, 272683852] 14251 rfl n hlo hhi

private theorem prefix14315 (n : ℕ) (hlo : 14315 ≤ n) (hhi : n < 14379) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [356798594, 340046082, 322757314, 356299202, 6320451, 5309251, 339792065, 4784973,
       306238273, 403984709, 289727235, 5574979, 5563205, 356045121, 356794627, 78863,
       5047233, 323022913, 20673466433, 356798658, 5305222, 1544, 98817, 6324289,
       404754497, 322491207, 323776900, 339272261, 339534210, 98818, 6324353, 404758593,
       339792067, 356033159, 306238275, 19599249601, 388792709, 6324354, 6074887, 6066761,
       5059077, 6320452, 87050, 5571201, 356556865, 404758658, 388792770, 388272706,
       98819, 1485, 95041, 91079, 5829057, 373059649, 5313221, 340046145,
       6324418, 95042, 6082689, 5829058, 373059713, 5816970, 372286081, 23826309185] 14315 rfl n hlo hhi

private theorem prefix14379 (n : ℕ) (hlo : 14379 ≤ n) (hhi : n < 14443) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [404762754, 6082690, 6316421, 404250945, 98758, 6320513, 404512833, 306238276,
       19599249665, 389292162, 404250946, 87110, 95043, 91018, 5825153, 5047236,
       323023105, 340046147, 339268293, 5575042, 6082754, 98820, 6324481, 404766785,
       372286083, 5059015, 323776961, 356802690, 94984, 74894, 4793217, 6320515,
       5047052, 323011329, 289727176, 18542539265, 6078978, 4793218, 5575043, 6082755,
       78988, 5055233, 5571204, 356557057, 389054594, 5574981, 5313160, 340042241,
       5055234, 95044, 6082817, 5829060, 373059841, 356798786, 340042242, 6078979,
       4793219, 6082818, 389300353, 373059842, 339780231, 372286084, 23826309377, 389054658] 14379 rfl n hlo hhi

private theorem prefix14443 (n : ℕ) (hlo : 14443 ≤ n) (hhi : n < 14507) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6074950, 388796801, 5554956, 5055235, 79049, 5059137, 323784769, 322229066,
       388796802, 340042243, 355517186, 5575044, 5059138, 5825156, 372809985, 323023108,
       20673478913, 5313222, 98821, 6324545, 4789191, 6324484, 404766977, 25905086529,
       23826309379, 340046210, 6324546, 404770945, 6078980, 4793220, 306766081, 5059139,
       323784897, 288940939, 404770946, 388792773, 5567176, 356299265, 5051208, 5571205,
       5055236, 323535105, 4260877, 272696129, 356299266, 6324547, 95045, 6082881,
       5829061, 6082820, 389300481, 373059844, 323015303, 404771010, 6082882, 94922,
       6075009, 5051146, 323273345, 322753287, 20656210369, 25905344642, 389304450, 6075010] 14443 rfl n hlo hhi

private theorem prefix14507 (n : ℕ) (hlo : 14507 ≤ n) (hhi : n < 14571) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [388800641, 6320517, 5309254, 98759, 6320577, 404516929, 306504200, 388800642,
       5575045, 78926, 87111, 5575105, 5821127, 372552129, 23843336257, 6074888,
       388792833, 5051266, 5575106, 356806785, 372552130, 404766980, 323776965, 388792834,
       372548039, 6078981, 4793221, 5055176, 91080, 5829121, 6320579, 404517057,
       25889091649, 389054786, 306766146, 323531266, 5829122, 5575107, 5563207, 5047238,
       323023233, 20673486913, 388792835, 340042245, 373063810, 98822, 1545, 98881,
       6328385, 405016641, 25921065025, 21762703682, 389054787, 6324610, 98882, 6328449,
       405020737, 404517059, 25889091777, 20656210372, 24899506370, 404775042, 6328450, 6074951] 14507 rfl n hlo hhi

private theorem prefix14571 (n : ℕ) (hlo : 14571 ≤ n) (hhi : n < 14635) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [388796865, 5059141, 90956, 5821185, 372555841, 305718152, 405020802, 388796866,
       6324611, 98883, 6328513, 5829062, 373059969, 23875838017, 340046213, 6324549,
       5313223, 6328514, 405024897, 4793161, 5296973, 339006273, 21696401473, 404771138,
       340046274, 405024898, 388796867, 5571144, 5829124, 5821187, 372555969, 23843582017,
       21762961538, 356299269, 22803153217, 5575046, 6328515, 5825158, 5043146, 322761345,
       20656726081, 22803153218, 404771139, 6082885, 389304641, 6324612, 98884, 6328577,
       405028929, 323776966, 20721725825, 389304642, 6075013, 94985, 6079041, 389058625,
       372555971, 5043021, 322753345, 289727177, 5305224, 6079042, 5825096, 4785099] 14571 rfl n hlo hhi

private theorem prefix14635 (n : ℕ) (hlo : 14635 ≤ n) (hhi : n < 14699) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6320581, 5309255, 5821188, 372556033, 339534338, 389058690, 83020, 5313281,
       340049985, 6328579, 405029057, 373059972, 388792837, 371761802, 5313282, 340050049,
       6079043, 389058753, 356299207, 306762308, 5559114, 355783297, 340050050, 339534339,
       389058754, 5829125, 373064001, 404517187, 5059142, 323785089, 306238279, 340038152,
       5563083, 5313283, 5301068, 4789068, 306500353, 372810116, 5047239, 323023297,
       356037314, 340050114, 6324613, 98885, 98823, 6324673, 6328580, 405029121,
       323011210, 20672717441, 404775234, 87112, 5575169, 87051, 5571265, 356560961,
       5055114, 323527297, 20705747009, 5575170, 4780942, 5571266, 356561025, 5821189] 14635 rfl n hlo hhi

private theorem prefix14699 (n : ℕ) (hlo : 14699 ≤ n) (hhi : n < 14763) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5047178, 5571207, 356557249, 356810882, 305980290, 356561026, 6328643, 6324675,
       95047, 6083009, 5829063, 373060033, 404771141, 340046277, 5575171, 6075014,
       6083010, 389312641, 373060034, 79050, 5059201, 323788865, 356810946, 388800898,
       91019, 5825217, 372813889, 5059202, 323788929, 20722491457, 339272264, 306504264,
       5825218, 5051270, 5575110, 6083011, 5825159, 372810177, 323023300, 388792838,
       70737, 4527169, 289738817, 6328644, 6324676, 1424, 91137, 5832769,
       4527170, 289738881, 86926, 82895, 5305281, 91138, 5832833, 373301313,
       289738882, 5313224, 5563266, 5305282, 339538049, 5832834, 373301377, 5055239] 14699 rfl n hlo hhi

private theorem prefix14763 (n : ℕ) (hlo : 14763 ≤ n) (hhi : n < 14827) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [323535297, 340046338, 356049026, 4527171, 4526989, 6324614, 98886, 6328705,
       91139, 5832897, 373305409, 289738946, 289727298, 5563267, 6328706, 405037185,
       5832898, 373305473, 322229067, 5059204, 323789057, 356049090, 405037186, 388796870,
       5825220, 372814081, 5821190, 5059143, 323785153, 356037317, 289738947, 289727299,
       372814082, 6328707, 405037249, 5832899, 373305537, 23891554369, 18543292610, 404775237,
       4527172, 6324677, 5309256, 339792385, 404779268, 91140, 5832961, 373309505,
       5575173, 356811073, 5563268, 5305284, 5571145, 5832962, 373309569, 23891812417,
       5301131, 4789131, 306504385, 339538178, 356553282, 1546, 98945, 6332481] 14763 rfl n hlo hhi

private theorem prefix14827 (n : ℕ) (hlo : 14827 ≤ n) (hhi : n < 14891) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [405278785, 306504386, 94923, 6075073, 5051147, 98946, 86989, 5567297,
       5832963, 373309633, 6075074, 388804737, 323273410, 82958, 74832, 4789249,
       5059205, 323789121, 5821066, 372548225, 306504387, 98824, 6324737, 5825097,
       98947, 6332609, 6320583, 404517313, 25889108033, 6324738, 5313286, 340050305,
       1299, 83137, 5320769, 340529217, 21793869889, 4527173, 289739073, 388272712,
       83138, 5320833, 91141, 5833025, 373313601, 5832964, 373309697, 5563269,
       5320834, 95048, 6083073, 6332611, 405287105, 5047116, 323015425, 356049218,
       340533378, 6083074, 389316737, 83139, 5320897, 98948, 6332673, 405291073] 14827 rfl n hlo hhi

private theorem prefix14891 (n : ℕ) (hlo : 14891 ≤ n) (hhi : n < 14955) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289739075, 389316738, 6075076, 5320898, 94986, 98887, 6328769, 405041217,
       373309699, 23891820737, 388804866, 5575174, 87113, 5575233, 4789252, 306512129,
       323015427, 20672987329, 372548228, 356811138, 1486, 95105, 6086721, 5559052,
       6332675, 5821191, 372556225, 23843598401, 95106, 6086785, 389554241, 6079107,
       83140, 5320961, 340541505, 21794656321, 6086786, 389554305, 4527052, 5575235,
       5320962, 340541569, 5833028, 5059206, 323789185, 373309700, 289731330, 95107,
       6086849, 6083076, 389316865, 4260815, 272692161, 323015428, 306504389, 6086850,
       389558401, 389316866, 98949, 6332737, 405295169, 6332676, 405291265, 6075077] 14891 rfl n hlo hhi

private theorem prefix14955 (n : ℕ) (hlo : 14955 ≤ n) (hhi : n < 15019) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4527174, 6074953, 6332738, 5567301, 6079108, 91142, 5833089, 373317697,
       289739138, 388796994, 6086851, 4789253, 5575236, 5833090, 5051210, 323277441,
       322753351, 340046342, 6324741, 404783425, 95108, 6086913, 389562433, 355779332,
       405291267, 372556228, 404783426, 289739139, 6086914, 83141, 5321025, 5559115,
       5833091, 373317825, 289739077, 18543300929, 389562498, 5321026, 340545665, 5833029,
       373313857, 323277443, 373313796, 323789188, 356049221, 340545666, 6083077, 6086915,
       389562561, 389316868, 323015429, 272692164, 17452298497, 21794922626, 389316930, 6075016,
       5321027, 340545729, 6332740, 405295361, 25938903105, 405291268, 25938641153, 388801026] 14955 rfl n hlo hhi

private theorem prefix15019 (n : ℕ) (hlo : 15019 ≤ n) (hhi : n < 15083) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [340545730, 6079109, 6328773, 6324679, 91082, 5829249, 373071937, 23876603969,
       356811141, 5575237, 5575175, 5047179, 5829250, 4260878, 272696193, 323527303,
       339272390, 95109, 6086977, 5817035, 74895, 98950, 6332801, 90957,
       5821249, 6086978, 6075078, 388804993, 4793282, 6332802, 79051, 5059265,
       78864, 5047297, 323027009, 289731333, 306770050, 5309318, 5059266, 323793025,
       5047298, 323027073, 5059207, 323789249, 6086979, 6324742, 98888, 6328833,
       6332803, 405299393, 5821251, 372560065, 389566658, 404783490, 6328834, 6332741,
       83142, 5321089, 340549697, 5047299, 323027137, 289739141, 405045378, 4527175] 15019 rfl n hlo hhi

private theorem prefix15083 (n : ℕ) (hlo : 15083 ≤ n) (hhi : n < 15147) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5321090, 340549761, 87052, 5571329, 91143, 5833153, 373321793, 289739202,
       5038990, 6328835, 1362, 87169, 5578817, 357044289, 22850834497, 404783429,
       322495362, 6086980, 87170, 5578881, 4793284, 6332804, 405299457, 5821252,
       372560129, 389566722, 5578882, 83021, 5313345, 5571331, 5059268, 5833155,
       5047300, 323027201, 357048450, 5313346, 5575238, 87171, 5578945, 357052481,
       323027202, 20673740929, 323789252, 340054146, 95110, 6087041, 6328836, 405045505,
       405299459, 372556230, 372560131, 339264203, 6087042, 6079048, 5313347, 5301069,
       5321092, 340549889, 373321923, 323027203, 389570690, 389059074, 340054210, 339268418] 15083 rfl n hlo hhi

private theorem prefix15147 (n : ℕ) (hlo : 15147 ≤ n) (hhi : n < 15211) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [78927, 5051329, 5571332, 356565249, 5833156, 373321985, 5313288, 6087043,
       1547, 99009, 87172, 5579009, 357056577, 22851620929, 6086981, 389566785,
       99010, 6336641, 5579010, 357056641, 98951, 6332865, 405303361, 372560132,
       6336642, 6075079, 388805057, 87114, 5575297, 5047301, 323027265, 373321987,
       405545090, 388805058, 389570755, 99011, 6336705, 5579011, 357056705, 323789253,
       20722512193, 389566787, 404783493, 6336706, 6087044, 4793163, 306762433, 6332867,
       405303489, 404517319, 25889108417, 5575176, 356811265, 5321093, 5575299, 83143,
       5321153, 340553793, 21795442753, 356811266, 289739205, 340549954, 6336707, 5321154] 15147 rfl n hlo hhi

private theorem prefix15211 (n : ℕ) (hlo : 15211 ≤ n) (hhi : n < 15275) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5051332, 5833157, 373322049, 272696137, 373321988, 5301132, 4789132, 87173,
       99012, 6336769, 5579012, 357056769, 323015431, 339272450, 306504450, 94987,
       6079169, 5051148, 5321155, 5059208, 6332868, 405303553, 25939427393, 6079170,
       5313349, 340054337, 340553922, 5575300, 5829254, 373072257, 23876624449, 389066882,
       340054338, 5313226, 5579075, 6336771, 405553345, 357056771, 22851633345, 24900280450,
       4527176, 6087045, 6079171, 95111, 6087105, 91144, 5833217, 5821254,
       372560257, 389570882, 5563272, 6087106, 389574785, 5833218, 5059270, 5321156,
       5047302, 323027329, 356049410, 389574786, 340046467, 5051333, 323285313, 340553986] 15211 rfl n hlo hhi

private theorem prefix15275 (n : ℕ) (hlo : 15275 ≤ n) (hhi : n < 15339) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [323027330, 373322052, 323789254, 289739267, 389570883, 99013, 6336833, 98889,
       6328897, 405049409, 372560259, 389566789, 24932274497, 6336834, 405557377, 6328898,
       5321094, 6332869, 5309258, 339792513, 405303556, 405557378, 388805061, 5567179,
       5575301, 5051211, 5571334, 5821193, 5833158, 373322113, 23892615233, 356299458,
       6336835, 405557441, 87174, 5579137, 357064769, 323277447, 20689756609, 4526990,
       289727361, 389570884, 5579138, 6087108, 389574913, 5833220, 373326081, 289727362,
       356811269, 22835921217, 357064834, 5313350, 5321157, 340554049, 372556355, 5047242,
       323023489, 306504392, 19616281089, 340054402, 340554050, 98952, 6332929, 405307457] 15275 rfl n hlo hhi

private theorem prefix15339 (n : ℕ) (hlo : 15339 ≤ n) (hhi : n < 15403) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [25939677249, 19616281090, 6075080, 388805121, 5579077, 6332930, 5567304, 6328900,
       405049601, 25923174465, 5047117, 323015489, 6079173, 5309320, 4789256, 91083,
       5829313, 373076033, 5571210, 356557441, 389067074, 6324744, 404783617, 5829314,
       6332931, 95050, 6083201, 5829255, 373072321, 404783618, 340046469, 5313289,
       99014, 6336897, 5579140, 357064961, 272696199, 323015491, 389570885, 340050498,
       6336898, 86990, 5567361, 4793287, 6332870, 405303681, 5821255, 372560321,
       405561474, 5567362, 356311169, 5575302, 6083203, 5059271, 323793345, 5047303,
       323027393, 356311170, 340050499, 6336899, 405561537, 6332932, 405307649, 323027394] 15339 rfl n hlo hhi

private theorem prefix15403 (n : ℕ) (hlo : 15403 ≤ n) (hhi : n < 15467) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20673753217, 323789255, 6336837, 405557569, 5567363, 6328839, 405045697, 405303683,
       323011338, 372560323, 405557570, 356811270, 5575240, 4785038, 5571273, 5829316,
       5055242, 323535489, 323027395, 20673753281, 95112, 6087169, 389578817, 373076226,
       5047180, 6083204, 389325057, 5833159, 6087170, 389578881, 306504454, 5579141,
       78990, 87175, 5579201, 357068865, 389578882, 24933048449, 289731336, 6079174,
       5055362, 5579202, 357068929, 79052, 5059329, 323797057, 372560324, 6087171,
       4789195, 5825225, 5313351, 5059330, 323797121, 323793348, 373322179, 389578946,
       306508482, 372814402, 6332933, 5055363, 5579203, 357068993, 22852415553, 388805125] 15403 rfl n hlo hhi

private theorem prefix15467 (n : ℕ) (hlo : 15467 ≤ n) (hhi : n < 15531) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289739270, 4527177, 289739329, 6087110, 82959, 5309377, 91145, 5833281,
       373329985, 289739330, 389578947, 5563273, 5309378, 339800193, 5833282, 373330049,
       323535492, 20706271489, 404783621, 356049474, 6087172, 389579009, 6083205, 5051335,
       323285441, 389325060, 24916803841, 373322180, 389579010, 6336901, 405561665, 99015,
       6336961, 5833283, 373330113, 23893127233, 24933056642, 405561666, 87115, 5575361,
       5821131, 372552385, 339792518, 5059332, 323797249, 20723023937, 5575362, 356823169,
       372552386, 5051274, 5575303, 356819393, 323027397, 20673753409, 356823170, 388801032,
       405561667, 323281538, 6336963, 405565633, 373330115, 23893127361, 22836682882, 405557573] 15467 rfl n hlo hhi

private theorem prefix15531 (n : ℕ) (hlo : 15531 ≤ n) (hhi : n < 15595) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [339264267, 5575363, 5563211, 356045505, 5309380, 339800321, 5833284, 373330177,
       23893131329, 356823234, 356045506, 1487, 95169, 6090817, 5321159, 340554177,
       21795467329, 6087173, 389579073, 95170, 6090881, 1548, 99073, 87053,
       5571393, 356569153, 388805126, 6090882, 389816449, 99074, 1425, 91201,
       5836865, 373559361, 323015494, 389816450, 389067141, 6340738, 91202, 5836929,
       5059333, 323797313, 5821194, 372556417, 5313227, 340046529, 5836930, 373563521,
       99075, 6340801, 5571395, 356569281, 340046530, 21762977921, 373563522, 405307717,
       6340802, 91203, 91021, 5825345, 372822081, 23860613185, 289739333, 289739271] 15531 rfl n hlo hhi

private theorem prefix15595 (n : ℕ) (hlo : 15595 ≤ n) (hhi : n < 15659) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [405811330, 5836994, 5825346, 5833285, 5833223, 373326273, 373330180, 340046531,
       356049477, 373567618, 87176, 95172, 6091009, 389824577, 340554180, 323027398,
       20673753473, 389579076, 5579266, 6091010, 5836995, 99076, 6340865, 5571396,
       356569345, 22820438081, 357073026, 5313352, 94988, 6079233, 25, 1601,
       102465, 6557761, 419696705, 5575365, 6079234, 5579267, 1602, 102529,
       6561857, 419958849, 372556420, 356823362, 6087174, 95113, 102530, 6561921,
       6340867, 405815489, 356569347, 373322182, 389579138, 6087234, 6561922, 6079235,
       5055366, 1603, 102593, 6565953, 420220993, 389582978, 83022, 74833] 15595 rfl n hlo hhi

private theorem prefix15659 (n : ℕ) (hlo : 15659 ≤ n) (hhi : n < 15723) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4789313, 102594, 6566017, 5059334, 4260879, 272696257, 5313410, 4789314,
       95173, 6091073, 5579268, 6091012, 389824769, 24948785217, 340058242, 306516098,
       6091074, 389828737, 99077, 6340929, 102595, 6566081, 420229185, 356569348,
       389828738, 5313411, 6340930, 91205, 5837121, 5571274, 1604, 102657,
       6570049, 420483137, 405819522, 5837122, 95051, 6083265, 102658, 6570113,
       420487233, 340046533, 21762978113, 373575810, 6083266, 6340931, 6570114, 6566083,
       6083207, 389325249, 373072327, 356811272, 389329026, 405819586, 5837123, 5825349,
       372822337, 102659, 6570177, 5059210, 323789441, 20722524225, 5313412, 6083267] 15659 rfl n hlo hhi

private theorem prefix15723 (n : ℕ) (hlo : 15723 ≤ n) (hhi : n < 15787) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5567367, 6570178, 420491393, 323789442, 272696260, 372560327, 340058370, 5579269,
       6091076, 389828865, 420229315, 389325251, 323793351, 20722774465, 323027399, 6079176,
       4527178, 289739393, 6340932, 405819649, 6570179, 91146, 5833345, 373334081,
       289739394, 6079237, 5563274, 1605, 102721, 6574145, 102660, 6570241,
       420495425, 389071170, 356049538, 102722, 6574209, 74896, 4793345, 306774081,
       289739272, 389579141, 6087237, 6574210, 420749441, 99078, 6340993, 5571398,
       5833347, 373334209, 389583170, 420749442, 389071171, 6340994, 102723, 6574273,
       5579207, 6570243, 420495553, 5313413, 4789317, 306516289, 6574274, 420753537] 15723 rfl n hlo hhi

private theorem prefix15787 (n : ℕ) (hlo : 15787 ≤ n) (hhi : n < 15851) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [4793347, 306774209, 5059335, 323797441, 306516290, 6091077, 389828929, 6328904,
       6340995, 405823681, 323797442, 373334211, 23893389505, 389828930, 24949051521, 6340933,
       405819713, 6574275, 5825350, 5043149, 322761537, 5833348, 373334273, 405819714,
       5837125, 373576001, 372822402, 102724, 6574337, 5833287, 6570244, 420495617,
       373576002, 6083269, 5579270, 87177, 5579329, 98954, 6333057, 405315649,
       25940201537, 389329218, 6075082, 5579330, 357077121, 6333058, 5567306, 356307585,
       373334275, 23893393601, 388805250, 357077122, 6079238, 5309322, 1606, 102785,
       6578241, 421007425, 372548234, 340058436, 5051275, 5575367, 102786, 6578305] 15787 rfl n hlo hhi

private theorem prefix15851 (n : ℕ) (hlo : 15851 ≤ n) (hhi : n < 15915) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6333059, 5559117, 355783489, 22770143297, 323281602, 6087238, 6578306, 421011585,
       83146, 5321345, 340566081, 21796229185, 389067269, 389583234, 421011586, 5829320,
       5321346, 102787, 6578369, 421015617, 26944999489, 373334276, 5313414, 4789318,
       102725, 6574401, 420761665, 6574340, 420757761, 373330372, 340058498, 306516354,
       6574402, 99017, 95175, 6091201, 389836865, 6333060, 405315841, 389583173,
       420761730, 6337090, 6091202, 389836929, 99079, 6341057, 5571399, 356569537,
       22820450369, 405573762, 389836930, 87116, 5575425, 91207, 102788, 6578433,
       421019713, 306516293, 19617042753, 5575426, 95114, 6087297, 6578434, 421019777] 15851 rfl n hlo hhi

private theorem prefix15915 (n : ℕ) (hlo : 15915 ≤ n) (hhi : n < 15979) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [79053, 5059393, 323801153, 356827266, 6087298, 389587073, 421019778, 6341059,
       5059394, 323801217, 20723277889, 22836945026, 389587074, 306242440, 5575427, 5563212,
       5837251, 6578435, 421019841, 323789446, 6087176, 389579265, 356827330, 6087299,
       6574404, 420761857, 373330373, 5059395, 323801281, 20723281985, 4527054, 289731457,
       5579333, 6337092, 6091204, 389837057, 24949571649, 405315844, 289731458, 388805253,
       6079177, 389067329, 4781007, 5059336, 6341060, 5833350, 373334401, 389579267,
       389067330, 389071237, 305984450, 102789, 6578497, 1607, 102849, 6582337,
       421269569, 5313291, 340050625, 6578498, 6087300, 102850, 6582401, 421273665] 15915 rfl n hlo hhi

private theorem prefix15979 (n : ℕ) (hlo : 15979 ≤ n) (hhi : n < 16043) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5059396, 323801345, 389583237, 421023874, 6087239, 6582402, 5833288, 373330433,
       323801346, 20723286145, 24933327170, 356049480, 389583298, 421273730, 6578499, 421023937,
       102851, 6582465, 421277761, 340058501, 340050627, 1300, 83201, 5324865,
       6582466, 421277825, 323797446, 323801347, 20723286209, 83202, 5324929, 6091205,
       86991, 5567425, 356315201, 22804172865, 24933323077, 5324930, 5575368, 356823553,
       5567426, 6341061, 1549, 99137, 6344769, 406065217, 356823554, 305980299,
       83203, 5324993, 99138, 6344833, 406069313, 102852, 6582529, 421281857,
       5324994, 6087301, 6344834, 5567427, 4793290, 6582530, 421281921, 5821258] 15979 rfl n hlo hhi

private theorem prefix16043 (n : ℕ) (hlo : 16043 ≤ n) (hhi : n < 16107) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [372560513, 389587266, 406069378, 356315330, 4785102, 99139, 6344897, 406073409,
       5047306, 323027585, 20673765441, 95176, 6091265, 6344898, 102790, 6578561,
       6582531, 421281985, 323789447, 6091266, 389841025, 83204, 5325057, 78991,
       5055425, 323547201, 372560515, 4527179, 289739457, 5325058, 91208, 5837313,
       91147, 5833409, 373338177, 289739458, 18543325313, 5563275, 5837314, 373588097,
       5833410, 6578563, 99140, 6344961, 5833351, 373334465, 373588098, 306516358,
       5325059, 95052, 102853, 6582593, 421285953, 6582532, 421282049, 289727307,
       340803778, 6083330, 87054, 5571457, 4793351, 306774465, 19633565761, 372560516] 16043 rfl n hlo hhi

private theorem prefix16107 (n : ℕ) (hlo : 16107 ≤ n) (hhi : n < 16171) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [356049603, 389333122, 5571458, 5313354, 6341062, 6344963, 406077633, 373334467,
       323027588, 20673765633, 5579272, 6091268, 6083331, 1363, 87233, 5582913,
       357306433, 22867611713, 83205, 5325121, 6087302, 87234, 5582977, 5055428,
       5059398, 323801473, 5325122, 340807809, 6079240, 91022, 1608, 102913,
       6586433, 421531713, 340807810, 356823557, 389071362, 5825410, 102914, 99141,
       87235, 5583041, 6344964, 406077697, 373334468, 5325123, 6586498, 6345026,
       99018, 6337153, 6582596, 421286145, 373330375, 6075083, 388805313, 406081666,
       6337154, 102915, 6586561, 5051213, 6333063, 405316033, 5313416, 4789320] 16107 rfl n hlo hhi

private theorem prefix16171 (n : ℕ) (hlo : 16171 ≤ n) (hhi : n < 16235) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5309323, 6586562, 6345027, 5583043, 5059337, 323797569, 340058626, 306516482,
       6091269, 389841217, 406081730, 6337155, 405577921, 87236, 5583105, 357318721,
       389841218, 340050630, 5325124, 83147, 5321409, 82960, 5309441, 339804225,
       323801476, 340058627, 340807938, 5321410, 340570241, 5309442, 102916, 6586625,
       421544001, 26978816065, 356049605, 340570242, 6083272, 389329409, 6586626, 6345028,
       5583107, 357318849, 406077700, 25988972801, 389329410, 83206, 5325185, 6582597,
       5309443, 91085, 5829441, 373084225, 23877390401, 5325186, 340811905, 5571461,
       5567430, 5829442, 373084289, 323277636, 405316036, 5301134, 4789134, 5575369] 16171 rfl n hlo hhi

private theorem prefix16235 (n : ℕ) (hlo : 16235 ≤ n) (hhi : n < 16299) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [356823617, 373084290, 99142, 6345089, 406085697, 339272578, 306504578, 95115,
       6087361, 5051276, 87237, 5583169, 5829443, 5583108, 357318913, 6087362,
       389591169, 323281666, 5583170, 5321412, 340570369, 5309444, 339804417, 5059399,
       323801537, 306504579, 5825413, 102917, 1488, 95233, 6094913, 390074433,
       323027590, 20673765761, 6087363, 6586690, 95234, 6094977, 6578566, 421028225,
       357318915, 22868410561, 389591234, 421548162, 6094978, 5325188, 99081, 6341185,
       5571401, 5829444, 373084417, 289739462, 390078594, 83023, 5313473, 95235,
       6095041, 390082625, 339792522, 340058629, 306516485, 5313474, 340062337, 6095042] 16235 rfl n hlo hhi

private theorem prefix16299 (n : ℕ) (hlo : 16299 ≤ n) (hhi : n < 16363) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [390082689, 421028227, 6345092, 406085889, 373334470, 340062338, 21763989633, 6087364,
       389591297, 6341187, 5583172, 357323009, 102855, 6582721, 421294145, 389591298,
       5313475, 5305229, 6095043, 5825353, 6582722, 421294209, 26962829377, 323801540,
       340062402, 339534658, 390082754, 6586692, 95236, 6095105, 390086721, 323023498,
       20673503873, 389329413, 389591299, 5579336, 6095106, 87238, 5583233, 6582723,
       421294273, 26962833473, 5325189, 340812097, 83207, 5325249, 6341188, 405836033,
       356569668, 373084420, 340812098, 21811974273, 5325250, 5313476, 102918, 1609,
       102977, 6590529, 421793857, 306504581, 340816002, 340062466, 6586754, 102978] 16299 rfl n hlo hhi

private theorem prefix16363 (n : ℕ) (hlo : 16363 ≤ n) (hhi : n < 16427) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6590593, 99143, 6345153, 406089793, 6087365, 389591361, 6087241, 6590594,
       87117, 5575489, 5821259, 372560577, 6582724, 421294337, 389583426, 421798018,
       5575490, 6586755, 102979, 6590657, 421802049, 4260880, 272696321, 5313417,
       6586693, 95237, 6095169, 390090817, 6345155, 406089921, 25989754945, 340058690,
       421548354, 6095170, 6091271, 5575491, 5563213, 5583236, 357327105, 421294339,
       26962837697, 390090882, 389841346, 6341189, 5325252, 6590659, 5055431, 323547585,
       272696323, 17452564673, 5313477, 5575432, 6095171, 5837319, 6586756, 102980,
       6590721, 421806145, 340062530, 356827650, 6087304, 87179, 5579457, 6590722] 16363 rfl n hlo hhi

private theorem prefix16427 (n : ℕ) (hlo : 16427 ≤ n) (hhi : n < 16491) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5059400, 6345156, 406089985, 373334471, 389587458, 5579458, 357085313, 421806210,
       5575492, 6582725, 421294401, 26962841665, 421294340, 357085314, 5313355, 340054721,
       5047182, 5571463, 6590723, 5059338, 323797633, 272696324, 340054722, 389587459,
       5579459, 6095172, 6345094, 406086017, 406089987, 25989759169, 289731464, 6087366,
       389591425, 390091010, 5583237, 79054, 87239, 5583297, 357331009, 389591426,
       4527180, 5325253, 340816193, 5059458, 5583298, 91148, 5833473, 373342273,
       289739522, 340816194, 5563276, 6586757, 102981, 1426, 91265, 5840961,
       373821505, 340050632, 356049666, 99019, 6337217, 91266, 5841025, 5583299] 16427 rfl n hlo hhi

private theorem prefix16491 (n : ℕ) (hlo : 16491 ≤ n) (hhi : n < 16555) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [357331137, 406089988, 25989759233, 6337218, 405581953, 5841026, 6341190, 6337159,
       5833475, 373342401, 23893913665, 405581954, 388805319, 5313478, 5575370, 6590787,
       91267, 5841089, 373829697, 323797636, 340058693, 83208, 5325313, 340820033,
       5841090, 373829761, 357331139, 323797575, 306238285, 5325314, 340820097, 389591428,
       5567432, 356315649, 405578179, 5059460, 5583300, 357331201, 356823560, 22836707841,
       356315650, 356823683, 99144, 6345217, 5309447, 5833476, 373342465, 340062533,
       5325315, 340820161, 6345218, 95178, 6091393, 91268, 5841153, 373833793,
       340820162, 389587461, 5579461, 6091394, 5579337, 99082, 6341249, 5571402] 16491 rfl n hlo hhi

private theorem prefix16555 (n : ℕ) (hlo : 16555 ≤ n) (hhi : n < 16619) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [356569729, 22820462657, 6079179, 389067457, 5325254, 6341250, 91210, 5837441,
       5829447, 373084609, 389067458, 6091272, 389841409, 1550, 99201, 102982,
       6590849, 421814337, 372556426, 389841410, 339272583, 99202, 74897, 4793409,
       6341251, 6345158, 406090113, 289739464, 389591429, 6348930, 4793410, 306778241,
       83148, 5321473, 5825354, 372822657, 357331204, 406331522, 306778242, 19633807489,
       99203, 6348993, 6590851, 421814465, 339804612, 373342468, 323801543, 356049669,
       6348994, 4793411, 91269, 95239, 6095297, 5841156, 373833985, 23925375041,
       6337221, 405582145, 5841218, 6095298, 390099073, 6341252, 405840129, 356569732] 16555 rfl n hlo hhi

private theorem prefix16619 (n : ℕ) (hlo : 16619 ≤ n) (hhi : n < 16683) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [405582146, 25957257345, 373837954, 6348995, 6079242, 6341191, 1610, 103041,
       6594625, 422056001, 340062597, 406335682, 5313479, 99204, 103042, 6594689,
       422060097, 27011846209, 5325317, 340820289, 95116, 6087425, 6594690, 422060161,
       405840131, 5059401, 323801665, 20723306561, 6087426, 5825416, 102920, 6586881,
       5321476, 103043, 6594753, 6582727, 421294529, 372826626, 6586882, 6345221,
       6349059, 6594754, 422064257, 421294530, 272696266, 340820291, 421560450, 6087427,
       6091397, 389849409, 5841220, 6095300, 390099201, 373833988, 23925375233, 389595330,
       389849410, 6586883, 6341253, 5059462, 6594755, 422064321, 421294531, 389067461] 16619 rfl n hlo hhi

private theorem prefix16683 (n : ℕ) (hlo : 16683 ≤ n) (hhi : n < 16747) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [289739526, 421560514, 78929, 5051457, 323293249, 5833478, 103044, 6594817,
       422068289, 27012370497, 99205, 6349121, 6590853, 91270, 102983, 6590913,
       421818433, 26996379713, 6349122, 4793413, 6087428, 5841282, 6590914, 421818497,
       6345159, 406090177, 406343810, 306778434, 5567371, 5051459, 6586884, 5575495,
       356831681, 6594819, 422068417, 421294532, 356311746, 6349123, 406343873, 356831682,
       5841283, 6590915, 421818561, 26996387905, 272696327, 5325318, 83209, 5325377,
       6095301, 87055, 5571521, 356577345, 22820950081, 340820354, 5325378, 340824193,
       390099266, 5571522, 356577409, 323805572, 422068419, 5833354, 373334657, 356823624] 16683 rfl n hlo hhi

private theorem prefix16747 (n : ℕ) (hlo : 16747 ≤ n) (hhi : n < 16811) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [406343875, 356577410, 5051460, 103045, 6594881, 422072385, 6594820, 6087368,
       389591553, 5325379, 6349124, 6594882, 5571523, 5841284, 6590916, 421818625,
       26996392001, 6087429, 389595457, 5055371, 91086, 5829505, 373088321, 5821260,
       372560641, 389595458, 372826629, 6586885, 95240, 6095361, 6594883, 422072513,
       5047308, 323027713, 389591555, 421560642, 6095362, 99206, 6349185, 6590854,
       78992, 5055489, 323551297, 20707283009, 390103170, 6349186, 5325380, 5829507,
       5055490, 5571524, 356577537, 22820962369, 289739465, 5313480, 340062721, 6095363,
       5321478, 5833417, 5059463, 5583303, 357331393, 340062722, 356049609, 5051461] 16747 rfl n hlo hhi

private theorem prefix16811 (n : ℕ) (hlo : 16811 ≤ n) (hhi : n < 16875) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6349187, 406347969, 5571340, 5055491, 5833479, 373342657, 422068484, 6349125,
       406344001, 340824323, 87180, 5579521, 91271, 5841345, 373846081, 406344002,
       340062723, 389595460, 5579522, 5571465, 5841346, 373846145, 357331395, 372560644,
       23843881217, 5575371, 356823745, 5313356, 6095364, 390103297, 103046, 6594945,
       422076481, 356823746, 406344003, 340054786, 390103298, 5579523, 87241, 5583425,
       5055492, 323551489, 340820357, 5325381, 6087430, 389595521, 5583426, 357339265,
       5321354, 340566657, 21796266049, 340824386, 5305230, 4789198, 6586886, 102984,
       6590977, 6594947, 422076609, 357331396, 339534722, 306508674, 95179, 6091457] 16811 rfl n hlo hhi

private theorem prefix16875 (n : ℕ) (hlo : 16875 ≤ n) (hhi : n < 16939) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6594885, 5583427, 357339329, 323551491, 373342660, 23893930241, 6091458, 389853313,
       99083, 6341313, 5579524, 357089537, 5841348, 373846273, 389853314, 339534723,
       6341314, 91211, 5837505, 373600321, 6341255, 405840321, 356569735, 340058696,
       405844098, 5837506, 5051462, 5575434, 356827777, 5837447, 6594948, 422076673,
       27012907073, 373600386, 6349189, 6341315, 99207, 6349249, 5583428, 357339393,
       5059402, 323801729, 406348098, 87118, 5575553, 4793415, 5309449, 339804737,
       323801730, 20723310721, 340062725, 5575554, 356835457, 306778562, 339804738, 6590980,
       421822721, 422076675, 27012907201, 356835458, 323293509, 5579464, 6091460, 6349251] 16875 rfl n hlo hhi

private theorem prefix16939 (n : ℕ) (hlo : 16939 ≤ n) (hhi : n < 17003) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [406352065, 357339395, 91149, 5833537, 373346369, 357085698, 5575555, 5579525,
       6341316, 5841349, 5833538, 373346433, 373846276, 23926161665, 356835522, 6079243,
       389071553, 1611, 103105, 6598721, 422318145, 373334662, 356823749, 389071554,
       357085699, 103106, 6598785, 6594949, 422076737, 103047, 6595009, 422080577,
       6087369, 6598786, 422322305, 5583429, 6349252, 6595010, 422080641, 27013161025,
       389591618, 422322306, 389071555, 5575556, 103107, 6598849, 422326337, 372560646,
       323801671, 5313419, 4789323, 306516673, 6598850, 91272, 5841409, 373850177,
       6595011, 422080705, 306516674, 6091461, 389853505, 83210, 5325441, 340828225] 16939 rfl n hlo hhi

private theorem prefix17003 (n : ℕ) (hlo : 17003 ≤ n) (hhi : n < 17067) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5055494, 323551617, 5833540, 373346561, 23894179905, 5325442, 83024, 5313537,
       5567434, 356315777, 373346562, 23894179969, 340058819, 340828290, 5313538, 340066433,
       5841411, 103108, 99146, 6345345, 406102081, 5325320, 340820481, 6083275,
       5325443, 6598914, 6345346, 5567309, 356307777, 6595012, 422080769, 389329602,
       340828354, 5313539, 5579526, 4789261, 5841350, 6590919, 421818817, 372560522,
       5575557, 356835649, 6345224, 406094337, 6598915, 6345347, 406102209, 406090183,
       356835650, 340058820, 406094338, 6091400, 389849601, 83149, 5321537, 340578369,
       422080771, 27013169345, 357085701, 389849602, 340066499, 5321538, 5583430, 5833541] 17003 rfl n hlo hhi

private theorem prefix17067 (n : ℕ) (hlo : 17067 ≤ n) (hhi : n < 17131) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [373346625, 23894184001, 373346564, 356835651, 357089605, 5325383, 5313540, 5047246,
       5571527, 356577729, 323015500, 389841416, 389071557, 1489, 95297, 6099009,
       102985, 6591041, 6345348, 406102273, 373334663, 95298, 6099073, 390340673,
       6591042, 6083338, 79055, 5059521, 323809345, 6099074, 390340737, 389583433,
       6341318, 5575497, 5059522, 323809409, 373846404, 390340738, 24981807233, 24933339714,
       95299, 95117, 6087489, 6591043, 421826753, 406102275, 340058821, 306516677,
       6099138, 6087490, 5841413, 6095367, 390103489, 87242, 5583489, 357343297,
       390344834, 389599362, 5325445, 340828481, 6349254, 5583490, 357343361, 5055495] 17067 rfl n hlo hhi

private theorem prefix17131 (n : ℕ) (hlo : 17131 ≤ n) (hhi : n < 17195) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [323551681, 20707307585, 340828482, 6099139, 6087491, 5825418, 103048, 6595073,
       422084673, 27013419073, 21813022850, 390344898, 389599426, 95300, 6099201, 6345349,
       5583491, 357343425, 406102276, 25990545665, 6087432, 6099202, 5579465, 357085761,
       6337162, 405578369, 5059524, 323809537, 389595650, 390348930, 6586888, 421560833,
       5055372, 6595075, 422084801, 5841351, 373846465, 356835653, 421560834, 406094341,
       6099203, 103110, 6599041, 5059340, 323797761, 20723056705, 26979893378, 389595651,
       390348994, 6599042, 5321541, 340578625, 355783499, 5583492, 357343489, 22869983297,
       389591622, 422338690, 340578626, 5321418, 5059465, 5583431, 357339585, 323551684] 17131 rfl n hlo hhi

private theorem prefix17195 (n : ℕ) (hlo : 17195 ≤ n) (hhi : n < 17259) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [20707307777, 289739529, 5051464, 323293697, 1551, 99265, 6352961, 406589505,
       26021728321, 340058822, 95301, 6099265, 99266, 6353025, 91273, 5841473,
       373854273, 23926673473, 6099266, 390353025, 6353026, 5325446, 5841474, 5059525,
       323809601, 5829450, 373084801, 23877427265, 406593666, 340828546, 5313542, 99267,
       6353089, 406597697, 272696205, 373846468, 23926173953, 6099267, 6087493, 6353090,
       5837511, 5841475, 6345350, 406102401, 5821261, 372560705, 5325384, 6087370,
       389591681, 5571528, 5583493, 5059403, 323801793, 5047309, 323027777, 389591682,
       24933867649, 356577794, 6353091, 6349255, 406352321, 323027778, 20673777793, 323801735] 17195 rfl n hlo hhi

private theorem prefix17259 (n : ℕ) (hlo : 17259 ≤ n) (hhi : n < 17323) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [390353091, 5051278, 1364, 87297, 99268, 6353153, 406601793, 372560707,
       23843885249, 323281794, 87298, 95180, 6091521, 5321542, 5841476, 373854465,
       323027779, 389595653, 5587074, 6091522, 5829512, 99084, 6341377, 5571404,
       356569857, 5833543, 373346753, 389857410, 6095368, 87299, 91212, 87181,
       5579585, 357093441, 22853980225, 24950874242, 390103554, 95302, 99209, 6349377,
       103111, 6599105, 422342721, 27029934145, 372560708, 6099330, 6349378, 4793417,
       6599106, 422342785, 5059526, 323809665, 6595015, 422080961, 406360194, 306778690,
       5587139, 5837571, 5579587, 357093569, 422080962, 27013181569, 26007052418, 323293701] 17259 rfl n hlo hhi

private theorem prefix17323 (n : ℕ) (hlo : 17323 ≤ n) (hhi : n < 17387) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6099331, 99269, 87300, 5587201, 6353156, 406601985, 26022527041, 6099269,
       83211, 5325505, 5587202, 6091524, 5841415, 5583494, 357343617, 390353218,
       5325506, 340832385, 357580930, 5567435, 5325447, 6341380, 405848321, 356569860,
       340832386, 373346756, 23894192385, 356315842, 6353219, 99147, 1612, 103169,
       6602817, 422580289, 390353219, 5325507, 340832449, 6345410, 103170, 6602881,
       6599108, 6345351, 406102465, 340832450, 389591685, 6087433, 6602882, 422584449,
       5575498, 356831873, 323809668, 20723818753, 422080964, 389595714, 422584450, 6590984,
       6345411, 103171, 6602945, 422588481, 421818823, 272696330, 6091464, 87301] 17323 rfl n hlo hhi

private theorem prefix17387 (n : ℕ) (hlo : 17387 ≤ n) (hhi : n < 17451) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5587265, 6602946, 5587204, 357581057, 406102467, 25990557889, 389853698, 5587266,
       5325508, 340832513, 5055435, 91087, 5829569, 373092417, 289739467, 357585026,
       340832514, 5837512, 6341381, 5829570, 6602947, 422588609, 373346757, 23894192449,
       356049611, 373600770, 5587267, 5837573, 99270, 6353281, 103172, 6603009,
       422592577, 27045924929, 6099333, 6349381, 95303, 6099393, 6603010, 6591047,
       421827009, 406102468, 390357314, 5575560, 6099394, 5571467, 356573889, 421827010,
       356831876, 5059527, 323809729, 356835842, 390361218, 356573890, 373604675, 6353283,
       406610113, 6603011, 422592705, 323797642, 20723049089, 390357315, 6353221, 6099395] 17387 rfl n hlo hhi

private theorem prefix17451 (n : ℕ) (hlo : 17451 ≤ n) (hhi : n < 17515) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [87243, 5583553, 87056, 5571585, 356581441, 5325509, 340832577, 5325385,
       5583554, 357347457, 5571586, 5829572, 5583495, 357343681, 22869995585, 340824642,
       5825419, 103112, 6599169, 422346817, 357343682, 5833482, 373342849, 23893942337,
       372826818, 6599170, 87302, 103173, 6603073, 91274, 5841537, 373858369,
       4527182, 289739649, 5587330, 6603074, 6099396, 91150, 5833601, 373350465,
       289739650, 18543337601, 5563278, 5305294, 6599171, 74898, 4793473, 306782273,
       373342851, 323809732, 356049794, 339538818, 422346946, 4793474, 6603075, 5579590,
       1427, 91329, 5845057, 374083649, 5587269, 6099334, 6349382, 406360449] 17451 rfl n hlo hhi

private theorem prefix17515 (n : ℕ) (hlo : 17515 ≤ n) (hhi : n < 17579) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [91330, 5845121, 5571588, 356581633, 357585218, 390357378, 5313544, 340066817,
       5845122, 374087809, 356581634, 373092612, 357343684, 22869995777, 340066818, 405848389,
       374087810, 6599172, 6345352, 91331, 5845185, 374091841, 23941877825, 357585219,
       390357379, 6353285, 5587332, 99271, 6353345, 5841540, 373858561, 390357317,
       5325510, 6099397, 87119, 5575617, 5829451, 5833604, 373350657, 356569738,
       340832642, 390361410, 5575618, 356839553, 373084866, 4793476, 5845187, 374091969,
       373084807, 306504587, 356839554, 389849608, 406610243, 99210, 103174, 6603137,
       91332, 5845249, 6087371, 389591745, 390361411, 26, 1665, 106561] 17515 rfl n hlo hhi

private theorem prefix17579 (n : ℕ) (hlo : 17579 ≤ n) (hhi : n < 17643) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6819905, 436473921, 389591746, 372560711, 340824645, 1666, 106625, 6824001,
       5321482, 340574849, 323801799, 20723315137, 323027783, 106626, 6824065, 95243,
       6095553, 6603139, 422600897, 5845251, 374096065, 6824066, 436740225, 6095554,
       1667, 106689, 6828097, 6353348, 406614273, 436740226, 27951374465, 390115458,
       106690, 6828161, 5575620, 5829574, 373092737, 373350660, 23894442241, 356049797,
       6828162, 6087496, 6095555, 390115521, 6341383, 405848513, 103050, 6595201,
       422092865, 389599746, 390115522, 106691, 6828225, 91333, 5845313, 374100033,
       5845252, 374096129, 389591748, 6828226, 6099398, 1668, 106753, 6832193] 17579 rfl n hlo hhi

private theorem prefix17643 (n : ℕ) (hlo : 17643 ≤ n) (hhi : n < 17707) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5059404, 323801857, 20723318849, 437006466, 5575561, 106754, 6832257, 437264449,
       323801858, 6595203, 422092993, 422080967, 95118, 6087553, 6828227, 6095556,
       5845315, 374100161, 23942410305, 374096131, 6087554, 389603457, 437006530, 390115586,
       106755, 6832321, 5571590, 5833545, 373346881, 340832645, 390361413, 5575621,
       6832322, 437268609, 356581762, 373346882, 422092995, 27013951681, 24983130434, 6087555,
       389603521, 6599174, 103113, 6599233, 422350913, 373342854, 6595204, 422093057,
       27013955649, 422347138, 6599234, 6832323, 6345415, 103175, 6603201, 422604865,
       374096132, 389591625, 1669, 106817, 6836289, 106756, 6832385, 437272641] 17643 rfl n hlo hhi

private theorem prefix17707 (n : ℕ) (hlo : 17707 ≤ n) (hhi : n < 17771) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [323801860, 20723319041, 106818, 6836353, 99272, 6353409, 406618177, 356831879,
       272696331, 422093059, 6836354, 437526657, 6353410, 406618241, 5841480, 373854721,
       91334, 5845377, 374104129, 23942664257, 406618242, 106819, 6836417, 437530689,
       5845378, 5571530, 356577921, 373346884, 23894200577, 6836418, 437530753, 6353411,
       95181, 6091585, 5829575, 373092801, 23877939265, 437530754, 389599749, 406618306,
       6091586, 389861505, 99148, 6345473, 5571405, 356569921, 422093060, 389591688,
       6836419, 437530817, 6345474, 91213, 5837633, 6603204, 422605057, 27046723649,
       437530818, 390361477, 106820, 6836481, 5829514, 6832388, 437272833, 372560650] 17707 rfl n hlo hhi

private theorem prefix17771 (n : ℕ) (hlo : 17771 ≤ n) (hhi : n < 17835) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [23843881601, 356835909, 87304, 5587457, 6353412, 6345475, 406110401, 356569923,
       323809735, 6087557, 5587458, 6091528, 4793294, 6349446, 5837635, 5825357,
       5845380, 374104321, 357597314, 389857794, 306770818, 1670, 106881, 6840385,
       5047310, 5571591, 356581825, 289739531, 356839749, 106882, 6840449, 5579592,
       6091588, 389861633, 373092804, 357343687, 389603651, 6840450, 95305, 6099521,
       91275, 5841601, 6345476, 79056, 5059585, 323813441, 6099522, 390369409,
       106883, 6840513, 6603205, 1613, 103233, 6606913, 422842433, 106821,
       6836545, 437538881, 6836484, 103234, 6606977, 422846529, 27062177857, 6836546] 17771 rfl n hlo hhi

private theorem prefix17835 (n : ℕ) (hlo : 17835 ≤ n) (hhi : n < 17899) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [437538945, 6099523, 87182, 5579649, 4793479, 306782657, 5059587, 323813569,
       5325512, 340832769, 5579650, 6840515, 437792961, 87244, 103235, 91335,
       5845441, 374108225, 6836547, 5313421, 4789325, 106884, 6840577, 5845442,
       374108289, 356581828, 437539010, 340058946, 306516802, 6840578, 103176, 6603265,
       422608961, 323813571, 20724068545, 340832771, 6087558, 389603713, 6603266, 6345477,
       5583619, 6607043, 5845443, 5059588, 323813633, 437539011, 422609026, 406110530,
       6840579, 437797057, 6353351, 103236, 6607105, 422854721, 27062702145, 6836548,
       5051342, 6603267, 422609089, 6607106, 422854785, 27062706241, 389853704, 5587461] 17835 rfl n hlo hhi

private theorem prefix17899 (n : ℕ) (hlo : 17899 ≤ n) (hhi : n < 17963) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [99211, 6349505, 5579652, 357097729, 422850755, 374108355, 323813635, 357597506,
       6349506, 4793419, 306778817, 5829576, 6349447, 5583620, 6607107, 5845444,
       374108417, 306778818, 106885, 6840641, 1671, 1552, 99329, 6357057,
       406851649, 26038505537, 6840642, 6349507, 106946, 99330, 6357121, 406855745,
       26038767681, 20724072643, 437801090, 6099525, 6844546, 6357122, 6095559, 5841481,
       5059589, 323813697, 5833546, 373346945, 438050946, 6840643, 437801153, 106947,
       99331, 6357185, 406859841, 6607108, 6836549, 437539137, 406368451, 6844610,
       6357186, 103114, 6599297, 422355009, 437539138, 339272588, 390369603, 5579653] 17899 rfl n hlo hhi

private theorem prefix17963 (n : ℕ) (hlo : 17963 ≤ n) (hhi : n < 18027) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6349508, 6599298, 6345478, 406110593, 356569926, 6595207, 422093249, 6087435,
       389595841, 422355074, 6844611, 6357187, 5845445, 374108481, 422854915, 389595842,
       340058949, 6599176, 6840644, 437801217, 106948, 99332, 6357249, 406863937,
       26039291969, 422347266, 5587462, 87305, 95244, 6095617, 390119489, 24967647297,
       422093251, 389603717, 357597570, 5587522, 1490, 95361, 6103105, 390598721,
       323813700, 20724076801, 373346948, 357601410, 95362, 106886, 6840705, 6844675,
       6357251, 406864065, 373346887, 422854916, 6103170, 6840706, 5587523, 6095619,
       91336, 5845505, 6345354, 406102657, 390602882, 6349509, 6099526, 95363] 17963 rfl n hlo hhi

private theorem prefix18027 (n : ℕ) (hlo : 18027 ≤ n) (hhi : n < 18091) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6103233, 6599239, 422351297, 5059590, 323813761, 406368578, 390369666, 6103234,
       6840707, 437805249, 438059203, 103238, 6607233, 422862913, 27063226433, 6840645,
       437801281, 106949, 99333, 6357313, 6844676, 6357252, 406864129, 437801282,
       406368579, 6844738, 6357314, 5587524, 6095620, 5321546, 340578945, 289727374,
       390369605, 5325513, 5575624, 356839937, 95364, 6103297, 6607235, 5845446,
       374108545, 340832834, 356839938, 340058950, 6103298, 6357315, 406868161, 374108546,
       406864131, 437539141, 28002505025, 21763772802, 390611074, 95306, 6099585, 103177,
       6603329, 422613057, 406102660, 25990570241, 340832835, 1672, 107009, 6848577] 18027 rfl n hlo hhi

private theorem prefix18091 (n : ℕ) (hlo : 18091 ≤ n) (hhi : n < 18155) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [438308929, 6345479, 5059530, 323809921, 389595845, 107010, 6848641, 5829515,
       5575500, 356832001, 5837639, 6607236, 422863105, 6848642, 438313089, 6095560,
       6099587, 6844740, 6603331, 422613185, 438059268, 5059405, 323801921, 4527183,
       107011, 6848705, 438317121, 5055499, 91151, 5833665, 373354561, 289739714,
       6848706, 95365, 6103361, 390615105, 5833666, 373354625, 422863107, 374108548,
       438317186, 6103362, 6840709, 437805377, 106950, 99334, 6357377, 406872129,
       323801923, 390615170, 437805378, 6848707, 6844802, 6357378, 406872193, 5833667,
       373354689, 23894700097, 406368581, 438317250, 6103363, 107012, 6848769, 5841607] 18091 rfl n hlo hhi

private theorem prefix18155 (n : ℕ) (hlo : 18155 ≤ n) (hhi : n < 18219) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [373862849, 406110660, 5059591, 323813825, 390615234, 6848770, 438321281, 6844803,
       6357379, 406872257, 103239, 6607297, 6087560, 389603841, 6844741, 6357317,
       406868289, 6599302, 6607298, 422867073, 389603842, 323801924, 438063426, 406868290,
       6848771, 5579655, 357097921, 5571593, 5833668, 373354753, 340832837, 356839941,
       438321346, 6103364, 390615297, 5059468, 5583623, 6607299, 5845447, 374108609,
       306508683, 390615298, 83213, 5325633, 99274, 6353537, 406626369, 26024087617,
       19616555714, 6091467, 5325634, 5587526, 6353538, 91276, 5841665, 373866561,
       23927459905, 389853890, 107013, 6848833, 95366, 6103425, 5833609, 99149] 18155 rfl n hlo hhi

private theorem prefix18219 (n : ℕ) (hlo : 18219 ≤ n) (hhi : n < 18283) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6345537, 406114369, 6848834, 438325377, 6103426, 5325635, 4793481, 6345538,
       406114433, 406614471, 6607300, 422867201, 390619266, 340840642, 306782786, 83151,
       5321665, 91337, 5845569, 374116417, 289739717, 6848835, 438325441, 5321666,
       340586625, 5845570, 6345539, 406114497, 373354756, 438325442, 6103365, 390615361,
       6091592, 389861889, 406114498, 6607238, 422863233, 422867203, 390615362, 437805381,
       389861890, 6844805, 87306, 106951, 99335, 6357441, 406876225, 26040078401,
       438325443, 438067522, 5587586, 87120, 5575681, 5841668, 373866753, 23927472193,
       28052828354, 390615363, 6848836, 5575682, 6103428, 6341386, 405848705, 6345540] 18219 rfl n hlo hhi

private theorem prefix18283 (n : ℕ) (hlo : 18283 ≤ n) (hhi : n < 18347) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [406114561, 373346951, 5587464, 95182, 103115, 6599361, 6844867, 6357443,
       406876353, 389603845, 357597698, 6091650, 6599362, 99212, 6349569, 5321668,
       6599303, 5845572, 374116609, 389865602, 422359170, 107014, 1673, 107073,
       6852673, 438571073, 406114563, 25991332033, 422093255, 6848898, 107074, 6852737,
       5321484, 340574977, 87245, 5583681, 357355585, 438329474, 6852738, 5325637,
       6349571, 6353541, 5583682, 6844868, 6357444, 406876417, 438575234, 340840770,
       6848899, 107075, 6852801, 103240, 6607361, 422871105, 27063750721, 6848837,
       438325569, 6852802, 438579329, 95367, 6103489, 5583683, 357355713, 438325570] 18283 rfl n hlo hhi

private theorem prefix18347 (n : ℕ) (hlo : 18347 ≤ n) (hhi : n < 18411) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [28052836481, 438579330, 5579656, 6103490, 6599364, 6357382, 103178, 6603393,
       422617153, 27047497793, 357097986, 390623362, 6852803, 6349572, 6603394, 5845511,
       374112705, 374116612, 438325571, 340058952, 6087436, 6848900, 1614, 103297,
       6611009, 423104577, 323813830, 390615365, 389595906, 438329602, 103298, 6611073,
       423108673, 6603395, 5583684, 357355777, 389603846, 6087561, 6611074, 5587589,
       6844869, 6357445, 5309453, 339804993, 406876420, 389603906, 423108738, 357605698,
       5575685, 103299, 6611137, 6607364, 422871297, 27063763009, 5313422, 4789326,
       306516865, 6611138, 423112833, 6103492, 390623489, 357355779, 340059010, 306516866] 18347 rfl n hlo hhi

private theorem prefix18411 (n : ℕ) (hlo : 18411 ≤ n) (hhi : n < 18475) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [95307, 6099649, 5325638, 6599241, 6353542, 406626689, 6603396, 422617345,
       6099650, 390377601, 6349573, 406372673, 6611139, 5841670, 6603335, 5047311,
       323027905, 340059011, 6848901, 107077, 107015, 99336, 103300, 6611201,
       423116865, 323809927, 438329666, 6852930, 6848962, 6357506, 6611202, 5583685,
       357355841, 422617347, 357355780, 438587522, 438333570, 406880386, 423116930, 5321670,
       5583562, 5845574, 5571594, 356582017, 323801927, 438329667, 6852931, 6848963,
       6357507, 95245, 6095681, 5833671, 373354945, 23894716481, 438587586, 438333634,
       6103493, 87183, 5579713, 357101633, 22854504513, 373342858, 23893942913, 357097989] 18411 rfl n hlo hhi

private theorem prefix18475 (n : ℕ) (hlo : 18475 ≤ n) (hhi : n < 18539) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6099652, 5579714, 5587590, 6603397, 6357446, 5841546, 373858945, 389595848,
       390377730, 357101698, 5313485, 5575686, 6095683, 5833610, 373351041, 323027908,
       20673786113, 389595909, 340063042, 103301, 6611265, 6357508, 6611204, 423117057,
       27079491649, 323813831, 357597702, 6611266, 6599366, 4793358, 306774913, 406876547,
       91338, 5845633, 374120513, 423121026, 95368, 6103553, 390627393, 390123715,
       5845634, 374120577, 356582020, 22821249281, 6103554, 6848902, 107078, 1365,
       87361, 5591105, 357830721, 373354948, 390627458, 438329730, 6852994, 87362,
       5591169, 5579716, 5583686, 5845635, 374120641, 6099653, 390377793, 5591170] 18475 rfl n hlo hhi

private theorem prefix18539 (n : ℕ) (hlo : 18539 ≤ n) (hhi : n < 18603) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [357834881, 5325639, 340840897, 6353543, 5059593, 323813953, 20724092993, 357834882,
       438329731, 6852995, 87363, 5591233, 103241, 6607425, 422875201, 438329669,
       6852933, 6848965, 5591234, 6611268, 6607426, 422875265, 6345543, 406114753,
       438587714, 438333762, 357838978, 5579657, 357098049, 6349450, 6603398, 422617473,
       5845636, 374120705, 356839944, 357098050, 6103556, 1674, 107137, 6856769,
       5845575, 374116801, 272696333, 438587715, 390627586, 107138, 103302, 87364,
       5591297, 357843009, 22901952577, 28069613762, 323281803, 87307, 5587649, 5591298,
       357843073, 422617475, 357355908, 374120707, 23943725249, 107016, 6849025, 438337601] 18539 rfl n hlo hhi

private theorem prefix18603 (n : ℕ) (hlo : 18603 ≤ n) (hhi : n < 18667) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [107139, 6856897, 6844871, 6357447, 406876609, 6849026, 438337665, 340063045,
       6856898, 6611331, 5591299, 357843137, 6607428, 422875393, 340059014, 306516870,
       5587651, 5837579, 5579595, 357094081, 422875394, 323801928, 6595210, 422093441,
       6849027, 6349513, 6091655, 6856899, 79057, 5059649, 323817537, 20724322369,
       438337730, 6103557, 390627649, 438841538, 5059650, 107140, 6856961, 438845505,
       374116804, 390627650, 438329733, 6852997, 87365, 1428, 91393, 5849153,
       374345793, 422093443, 27013980353, 438591810, 5591362, 91394, 5849217, 5059651,
       5059469, 5583687, 357355969, 5325515, 340832961, 5849218, 374349953, 323817666] 18603 rfl n hlo hhi

private theorem prefix18667 (n : ℕ) (hlo : 18667 ≤ n) (hhi : n < 18731) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6856963, 438845633, 5833548, 373347073, 23894212673, 374349954, 438591811, 5591363,
       91395, 5849281, 91277, 5841729, 373870657, 438587717, 438333765, 357847234,
       5849282, 103179, 6603457, 422621249, 357355971, 22870782145, 340832963, 21813309633,
       374354050, 6603458, 422621313, 438845635, 5059652, 6603399, 422617537, 27047522369,
       389595849, 422621314, 107141, 6857025, 438849601, 5841731, 373870785, 23927730241,
       24934134338, 27047764098, 6857026, 6611333, 6603459, 91396, 5849345, 374358081,
       23958917185, 389853896, 5587653, 357609793, 5587529, 5849346, 374358145, 323817731,
       5845638, 374120833, 6849029, 438337857, 6103558, 95369, 6103617, 6345544] 18667 rfl n hlo hhi

private theorem prefix18731 (n : ℕ) (hlo : 18731 ≤ n) (hhi : n < 18795) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [406114817, 339804999, 438337858, 28053622913, 390627714, 6103618, 1553, 99393,
       6361153, 407113793, 5841732, 373870849, 23927734337, 83214, 99394, 6361217,
       407117889, 6603460, 6345482, 406110849, 356569930, 5325698, 6361218, 6099655,
       6103619, 5059653, 323817793, 5837642, 373609089, 340844674, 407117954, 390377922,
       390631618, 99395, 99213, 6349633, 6607430, 422875521, 323027911, 20673786305,
       5325699, 6361282, 91397, 5849409, 6357511, 5849348, 374358273, 23958929473,
       340844738, 407122050, 5849410, 5575688, 356844033, 5571595, 356582081, 372822858,
       374120836, 23943733505, 374362242, 356844034, 6361283, 107142, 6857089, 438853697] 18731 rfl n hlo hhi

private theorem prefix18795 (n : ℕ) (hlo : 18795 ≤ n) (hhi : n < 18859) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [374116806, 356582023, 357597704, 6091656, 6599368, 6857090, 99396, 6361345,
       6095687, 390123969, 373870852, 389865986, 422359554, 95308, 6099713, 5055438,
       5579719, 357102017, 406110852, 5059594, 323814017, 6099714, 107080, 6853121,
       6857091, 438853825, 5059532, 103242, 6607489, 422879297, 6853122, 6857029,
       4793483, 6361347, 6349636, 6607490, 422879361, 27064279105, 438599810, 438849858,
       6099715, 6087500, 5849412, 91339, 5845697, 91152, 5833729, 373358657,
       390381762, 6853123, 5571470, 5845698, 5059654, 5833730, 6607491, 5845639,
       374120897, 438599874, 6103621, 6103559, 390627777, 6857092, 438853889, 374120898] 18795 rfl n hlo hhi

private theorem prefix18859 (n : ℕ) (hlo : 18859 ≤ n) (hhi : n < 18923) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [23943737473, 28070391938, 390631746, 99397, 6361409, 91398, 87367, 5591489,
       5833731, 373358785, 5325701, 6361410, 407130241, 5849474, 5591490, 357855361,
       373358786, 422879427, 340844866, 407130242, 390377925, 5575627, 103304, 6611457,
       423133249, 27080527937, 323810052, 6607492, 422879489, 356840130, 6611458, 6349637,
       5849475, 5591491, 5841734, 6607431, 422875585, 340844867, 423133314, 5849413,
       6349514, 6603462, 422621569, 5845700, 374124801, 5833732, 373358849, 374362434,
       1675, 107201, 6860865, 439095361, 323817860, 373358850, 422879491, 374120900,
       107202, 6860929, 95183, 6091713, 107143, 99338, 6357633, 406888513] 18859 rfl n hlo hhi

private theorem prefix18923 (n : ℕ) (hlo : 18923 ≤ n) (hhi : n < 18987) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6860930, 439099521, 6091714, 6361412, 99276, 6353665, 5591492, 357855489,
       439099522, 28102369409, 6099717, 107203, 6860993, 91215, 5837761, 373616705,
       323814021, 20724097345, 390381890, 6860994, 6849031, 5837762, 6611460, 6857155,
       6357635, 406888641, 406876615, 439103618, 438337986, 373616770, 99398, 6361473,
       83152, 5321729, 340590657, 422875588, 27064037633, 5325702, 6361474, 407134337,
       5321730, 5829517, 5833733, 373358913, 372560716, 340844930, 407134338, 438337987,
       107204, 6861057, 439107649, 5059655, 323817921, 323027788, 306504590, 390631749,
       6861058, 6361475, 6091716, 5321731, 6857156, 6357636, 406888705, 6087563] 18923 rfl n hlo hhi

private theorem prefix18987 (n : ℕ) (hlo : 18987 ≤ n) (hhi : n < 19051) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6361413, 407130433, 87308, 5587713, 91399, 5849537, 374370369, 389604034,
       407130434, 26056347777, 5587714, 6861059, 95370, 1615, 103361, 6615105,
       423366721, 27095470145, 357613698, 6611461, 95246, 103362, 6615169, 423370817,
       406888707, 373347079, 389604035, 423133506, 6095746, 6615170, 6361476, 5849539,
       5321732, 5841735, 373871041, 23927746625, 6103560, 6099718, 6349577, 1491,
       95425, 6107201, 390860865, 323814022, 390627842, 107205, 6861121, 95426,
       6107265, 390864961, 323810054, 6607494, 422879617, 6861122, 439111809, 6107266,
       390865025, 6857157, 6357637, 5583689, 357356097, 439111810, 28103155841, 390865026] 18987 rfl n hlo hhi

private theorem prefix19051 (n : ℕ) (hlo : 19051 ≤ n) (hhi : n < 19115) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [390381955, 6353669, 95427, 6107329, 5849540, 5833734, 373358977, 390381893,
       6861123, 439111873, 6107330, 390869121, 6103684, 103364, 6615297, 423379009,
       439111874, 438337989, 390869122, 6091595, 6095748, 6615298, 423379073, 27096260673,
       28103159938, 28053631298, 25015623810, 6361477, 407134529, 99399, 103180, 6603521,
       422625345, 373871044, 340844933, 407134530, 87121, 107144, 6857217, 95428,
       6107393, 390873153, 323809930, 20723835521, 5575746, 6857218, 6611462, 103305,
       6611521, 423137345, 373609095, 422879620, 356847746, 5587656, 357609985, 6611522,
       6361539, 6603523, 422625473, 357356100, 389604037, 6849032, 438338049, 5575747] 19051 rfl n hlo hhi

private theorem prefix19115 (n : ℕ) (hlo : 19115 ≤ n) (hhi : n < 19179) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6857219, 5849541, 6107395, 390873281, 5833674, 373355137, 23894728769, 356847810,
       107206, 6861185, 103365, 6615361, 423383105, 6615300, 423379201, 340059017,
       6861186, 6095749, 6615362, 423383169, 6857158, 6357638, 406888833, 5833549,
       373347137, 6099657, 390378049, 5841611, 6353670, 6361540, 6603524, 422625537,
       5047312, 323027969, 390381957, 6861187, 95429, 6107457, 103243, 6607553,
       422883393, 27064537153, 6861125, 439112001, 6107458, 91400, 5849601, 6611524,
       423137537, 323810055, 6607495, 422879681, 390877314, 5849602, 6361478, 407134593,
       5321734, 340590977, 422879682, 323027971, 20673790145, 374374530, 407134594, 6107459] 19115 rfl n hlo hhi

private theorem prefix19179 (n : ℕ) (hlo : 19179 ≤ n) (hhi : n < 19243) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [5583627, 6607555, 5845703, 374124993, 5833735, 373359041, 340058955, 390877378,
       5849603, 374374593, 87184, 5579777, 357105729, 422879683, 374120903, 23943737793,
       374374594, 6603464, 5579778, 357105793, 6353546, 406626945, 26024124481, 373347140,
       407134533, 422621698, 6361541, 6603525, 5849542, 5591495, 357855681, 373359043,
       323027972, 5575749, 6857221, 438862145, 6107460, 103366, 6615425, 6345546,
       406114945, 356847938, 438862146, 423133573, 6611525, 91278, 5841793, 373874753,
       356307789, 22803698497, 422879684, 6349515, 406368961, 5841794, 373874817, 5321674,
       91340, 5845761, 374128705, 406368962, 356847939, 6103624, 390631937, 95430] 19179 rfl n hlo hhi

private theorem prefix19243 (n : ℕ) (hlo : 19243 ≤ n) (hhi : n < 19307) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6107521, 390881345, 406114947, 25991356609, 373359044, 6861189, 99400, 107207,
       87369, 5591617, 5579780, 357105921, 22854778945, 5325704, 6361602, 6861250,
       5591618, 6091719, 5587594, 5845763, 6357639, 406888897, 407142530, 439120002,
       357863554, 389870018, 6107523, 6353671, 406634945, 357855684, 22902763777, 28103680130,
       439116099, 6361603, 95309, 6099777, 5837767, 6615428, 423387393, 406114948,
       340845059, 407142594, 6099778, 6091658, 6599370, 5841796, 373874945, 5059533,
       323810113, 20723847233, 390385794, 389866114, 422359682, 6361542, 6603526, 5321735,
       5845764, 374128897, 389595851, 24934134465, 5575750, 1676, 107265, 6864961] 19243 rfl n hlo hhi

private theorem prefix19307 (n : ℕ) (hlo : 19307 ≤ n) (hhi : n < 19371) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [439357505, 373359045, 23894978881, 389865992, 356848002, 107266, 6865025, 6861252,
       5591620, 357863681, 5583690, 357356161, 22870794305, 6865026, 5587657, 6095627,
       390120129, 422625667, 357356162, 374128899, 406888900, 439361666, 6853128, 95371,
       107267, 6865089, 439365697, 5849543, 374370753, 23959728193, 438600194, 6103746,
       6865090, 439365761, 6099780, 6103687, 103367, 6615489, 423391297, 390639746,
       439365762, 357610051, 5841797, 6095751, 6615490, 5833736, 6603402, 422617729,
       406368965, 438600195, 6103747, 6865091, 439365825, 5845765, 374128961, 340591044,
       374128900, 23944249601, 390639810, 439365826, 6107525, 107268, 95431, 6107585] 19307 rfl n hlo hhi

private theorem prefix19371 (n : ℕ) (hlo : 19371 ≤ n) (hhi : n < 19435) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [390885441, 25016668225, 439116101, 6361605, 83215, 5325761, 91401, 5849665,
       374378561, 422617731, 357356164, 407142722, 5325762, 340848769, 5849666, 5567439,
       356316097, 406888901, 357356103, 22870790593, 340848770, 356840136, 6611464, 6103748,
       6865155, 99277, 6353729, 406638657, 373359046, 23894978945, 423133698, 5325763,
       340848833, 6353730, 5579782, 5841737, 6615492, 423391489, 27097055297, 340848834,
       6099658, 390378113, 6603465, 422621761, 423391490, 373359108, 422617732, 27047534849,
       107208, 6861313, 439124033, 439369923, 6353731, 6603527, 422625729, 323027914,
       6861314, 439124097, 107269, 6865217, 6857223, 6865156, 6107588, 390885633] 19371 rfl n hlo hhi

private theorem prefix19435 (n : ℕ) (hlo : 19435 ≤ n) (hhi : n < 19499) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [439124098, 372560717, 6865218, 439373953, 5325764, 5841798, 5849668, 374378753,
       323801931, 20723323585, 439373954, 6861315, 439124161, 5837768, 373617153, 5833675,
       5845766, 374129025, 356582026, 439124162, 6103749, 6865219, 6103625, 87309,
       5587777, 6353732, 406638849, 373355143, 390639938, 439374018, 6361606, 99401,
       6361665, 6615493, 423391553, 373871172, 423391492, 340845062, 5325705, 6361666,
       407146625, 5571534, 6345484, 406110977, 406888902, 373858954, 340845122, 407146626,
       6861316, 439124225, 5587779, 5837644, 5579597, 357094209, 22854029377, 323027975,
       439124226, 407142787, 6361667, 6107589, 87247, 5583809, 357363777, 389604040] 19435 rfl n hlo hhi

private theorem prefix19499 (n : ℕ) (hlo : 19499 ≤ n) (hhi : n < 19563) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [407142725, 5325765, 5587720, 5849669, 5583810, 357363841, 374378756, 323810118,
       5845642, 374121089, 357614082, 374378818, 6103688, 103368, 6615553, 423395393,
       374121090, 23943749761, 22887301250, 423133701, 6095752, 107270, 6865281, 87370,
       5591681, 357867585, 22903525441, 373359047, 390128130, 6865282, 439378049, 5591682,
       5055502, 5579783, 357106113, 374121091, 390627848, 439378050, 6099721, 95432,
       6107649, 390889537, 406110980, 5059596, 323814145, 6861317, 439124289, 6107650,
       6865283, 439378113, 5591683, 103244, 6607617, 422887489, 27064799297, 6865221,
       439374145, 438862277, 357867714, 6607618, 5583812, 357363969, 406114951, 439374146] 19499 rfl n hlo hhi

private theorem prefix19563 (n : ℕ) (hlo : 19563 ≤ n) (hhi : n < 19627) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [28119945345, 390382147, 6107651, 390889665, 5841799, 373875137, 5833737, 373359169,
       439124291, 28103954625, 390889666, 439378115, 373875138, 107146, 6857345, 5845767,
       374129089, 390639941, 439374147, 390632005, 5587781, 6857346, 6107590, 5591684,
       357867777, 22903537729, 28119945410, 407142789, 6361669, 6361607, 5849670, 5591623,
       5829581, 373093185, 23877963841, 340845125, 5575752, 6857224, 5575691, 6107652,
       6857347, 438870209, 374129091, 323814148, 356848130, 438862338, 356844226, 6611528,
       423137793, 6353734, 406638977, 6607620, 422887681, 357609992, 6091659, 6599371,
       422359745, 5583813, 357364033, 422887682, 357363972, 438338056, 389866178, 422359746] 19563 rfl n hlo hhi

private theorem prefix19627 (n : ℕ) (hlo : 19627 ≤ n) (hhi : n < 19691) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [6349579, 406373057, 390889731, 438870211, 5059658, 323818113, 373359172, 23894987009,
       6861318, 107209, 6861377, 95247, 6095809, 6857348, 438870273, 374129092,
       439124354, 6861378, 6865285, 6095810, 107271, 91402, 5849729, 5571597,
       356582209, 4527185, 289739841, 390131842, 6865346, 1554, 99457, 6365249,
       407375937, 289739842, 18543349889, 5575566, 6861379, 99458, 6365313, 407380033,
       438870275, 28087697601, 439124293, 356836226, 439128258, 6365314, 6103751, 6865347,
       5849731, 374382785, 5841738, 373871233, 289739843, 407380098, 390640066, 6361670,
       27, 1729, 110657, 7082049, 453251137, 29008072769, 356836227, 407146882] 19627 rfl n hlo hhi

private theorem prefix19691 (n : ℕ) (hlo : 19691 ≤ n) (hhi : n < 19755) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [1730, 110721, 7086145, 453513281, 323818116, 422617735, 27047535041, 389595915,
       110722, 103307, 6611649, 6095812, 390131969, 91341, 5845825, 374132801,
       7086210, 6611650, 423145601, 1731, 110785, 7090241, 453775425, 356582212,
       453517442, 423145602, 407142853, 110786, 7090305, 99460, 1616, 103425,
       6619201, 423628865, 438862341, 7090306, 95372, 6103809, 103426, 6619265,
       5845827, 374132929, 306516875, 453779586, 6103810, 6865286, 110787, 7090369,
       6353735, 406639041, 373871236, 6099659, 390378177, 5325706, 7090370, 5575629,
       1732, 110849, 7094337, 454037569, 29058404417, 340845186, 5313550, 6103811] 19691 rfl n hlo hhi

private theorem prefix19755 (n : ℕ) (hlo : 19755 ≤ n) (hhi : n < 19819) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [110850, 7094401, 454041665, 374132931, 272696335, 439124357, 6861381, 6861319,
       7094402, 7090371, 6349642, 6607622, 422887809, 5845828, 374132993, 439124418,
       454041730, 83153, 1677, 107329, 6869057, 439619649, 289739845, 18543350081,
       29058670722, 5321794, 107330, 6869121, 439623745, 6365444, 103428, 6619393,
       423641153, 340594818, 6869122, 439623809, 6103812, 6857350, 6619394, 423641217,
       374132995, 23944511681, 439623810, 390640069, 5321795, 107331, 6869185, 439627841,
       406639044, 26024898817, 28135923842, 390378180, 340594882, 1733, 110913, 7098433,
       110852, 7094529, 454049857, 323814026, 356848134, 110914, 7098497, 454303809] 19755 rfl n hlo hhi

private theorem prefix19819 (n : ℕ) (hlo : 19819 ≤ n) (hhi : n < 19883) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [7094530, 454049921, 323810058, 6607498, 422879873, 95310, 6099841, 390389825,
       6869187, 439627969, 5845829, 374133057, 23944515649, 6099842, 390389889, 422359750,
       110915, 7098561, 107332, 6869249, 439631937, 5833738, 373359233, 6103752,
       7098562, 454307969, 6869250, 103429, 6619457, 423645249, 6619396, 423641345,
       6099843, 6103813, 87371, 5591745, 91279, 5841857, 373878849, 23928246337,
       390389954, 390644034, 5591746, 7098563, 5841858, 6869251, 5591687, 357867969,
       373359235, 289739846, 357871746, 454308034, 373878914, 110916, 7098625, 454312001,
       7094532, 454050049, 29059203137, 390389955, 390644035, 7098626, 6107655, 5841859] 19819 rfl n hlo hhi

private theorem prefix19883 (n : ℕ) (hlo : 19883 ≤ n) (hhi : n < 19947) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [373878977, 23928254529, 323814151, 422879876, 5325768, 6099844, 5849672, 374379009,
       439632067, 357867971, 6607623, 422887873, 340849154, 390390018, 5321797, 107333,
       1734, 110977, 7102529, 454561857, 29091958849, 373359236, 340595010, 6869314,
       110978, 7102593, 1429, 91457, 5853249, 374607937, 423641348, 439636098,
       7102594, 6611654, 91458, 5853313, 5841860, 5845830, 374133121, 23944519745,
       5587659, 357610177, 5853314, 110979, 7102657, 454570049, 357867972, 22903550209,
       6861320, 439124481, 110917, 7098689, 454316097, 91459, 103430, 6619521,
       423649345, 27113558081, 7098690, 454316161, 99278, 6353793, 6619522, 6345548] 19883 rfl n hlo hhi

private theorem prefix19947 (n : ℕ) (hlo : 19947 ≤ n) (hhi : n < 20001) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n :=
  checked [406115073, 356569933, 6099845, 390390081, 6353794, 4793423, 7102659, 454570177,
       5321738, 340591233, 390390082, 439124483, 406642818, 7098691, 454316225, 6869316,
       110980, 7102721, 454574145, 29092745281, 390640133, 454316226, 340067206, 6353795,
       7102722, 454574209, 91460, 5853441, 374620225, 390390083, 390644037, 5591749,
       91403, 5849793, 5853442, 374620289, 373879044, 374133124, 340845128, 357871938,
       5849794, 5321798, 107334, 6869377, 5849735, 374383041, 356582215, 22821261761,
       374386818, 340595074, 6869378, 5575692, 99463, 103370] 19947 rfl n hlo hhi

theorem six_cubes_middle (n : ℕ) (hlo : 8043 ≤ n) (hhi : n ≤ 20000) :
    ∃ f : Fin 6 → ℕ, (∑ i, (f i) ^ 3) = n := by
  by_cases h13995 : n < 13995
  · by_cases h10987 : n < 10987
    · by_cases h9515 : n < 9515
      · by_cases h8747 : n < 8747
        · by_cases h8363 : n < 8363
          · by_cases h8171 : n < 8171
            · by_cases h8107 : n < 8107
              · exact prefix8043 n (by omega) (by omega)
              · exact prefix8107 n (by omega) (by omega)
            · by_cases h8235 : n < 8235
              · exact prefix8171 n (by omega) (by omega)
              · by_cases h8299 : n < 8299
                · exact prefix8235 n (by omega) (by omega)
                · exact prefix8299 n (by omega) (by omega)
          · by_cases h8555 : n < 8555
            · by_cases h8427 : n < 8427
              · exact prefix8363 n (by omega) (by omega)
              · by_cases h8491 : n < 8491
                · exact prefix8427 n (by omega) (by omega)
                · exact prefix8491 n (by omega) (by omega)
            · by_cases h8619 : n < 8619
              · exact prefix8555 n (by omega) (by omega)
              · by_cases h8683 : n < 8683
                · exact prefix8619 n (by omega) (by omega)
                · exact prefix8683 n (by omega) (by omega)
        · by_cases h9131 : n < 9131
          · by_cases h8939 : n < 8939
            · by_cases h8811 : n < 8811
              · exact prefix8747 n (by omega) (by omega)
              · by_cases h8875 : n < 8875
                · exact prefix8811 n (by omega) (by omega)
                · exact prefix8875 n (by omega) (by omega)
            · by_cases h9003 : n < 9003
              · exact prefix8939 n (by omega) (by omega)
              · by_cases h9067 : n < 9067
                · exact prefix9003 n (by omega) (by omega)
                · exact prefix9067 n (by omega) (by omega)
          · by_cases h9323 : n < 9323
            · by_cases h9195 : n < 9195
              · exact prefix9131 n (by omega) (by omega)
              · by_cases h9259 : n < 9259
                · exact prefix9195 n (by omega) (by omega)
                · exact prefix9259 n (by omega) (by omega)
            · by_cases h9387 : n < 9387
              · exact prefix9323 n (by omega) (by omega)
              · by_cases h9451 : n < 9451
                · exact prefix9387 n (by omega) (by omega)
                · exact prefix9451 n (by omega) (by omega)
      · by_cases h10219 : n < 10219
        · by_cases h9835 : n < 9835
          · by_cases h9643 : n < 9643
            · by_cases h9579 : n < 9579
              · exact prefix9515 n (by omega) (by omega)
              · exact prefix9579 n (by omega) (by omega)
            · by_cases h9707 : n < 9707
              · exact prefix9643 n (by omega) (by omega)
              · by_cases h9771 : n < 9771
                · exact prefix9707 n (by omega) (by omega)
                · exact prefix9771 n (by omega) (by omega)
          · by_cases h10027 : n < 10027
            · by_cases h9899 : n < 9899
              · exact prefix9835 n (by omega) (by omega)
              · by_cases h9963 : n < 9963
                · exact prefix9899 n (by omega) (by omega)
                · exact prefix9963 n (by omega) (by omega)
            · by_cases h10091 : n < 10091
              · exact prefix10027 n (by omega) (by omega)
              · by_cases h10155 : n < 10155
                · exact prefix10091 n (by omega) (by omega)
                · exact prefix10155 n (by omega) (by omega)
        · by_cases h10603 : n < 10603
          · by_cases h10411 : n < 10411
            · by_cases h10283 : n < 10283
              · exact prefix10219 n (by omega) (by omega)
              · by_cases h10347 : n < 10347
                · exact prefix10283 n (by omega) (by omega)
                · exact prefix10347 n (by omega) (by omega)
            · by_cases h10475 : n < 10475
              · exact prefix10411 n (by omega) (by omega)
              · by_cases h10539 : n < 10539
                · exact prefix10475 n (by omega) (by omega)
                · exact prefix10539 n (by omega) (by omega)
          · by_cases h10795 : n < 10795
            · by_cases h10667 : n < 10667
              · exact prefix10603 n (by omega) (by omega)
              · by_cases h10731 : n < 10731
                · exact prefix10667 n (by omega) (by omega)
                · exact prefix10731 n (by omega) (by omega)
            · by_cases h10859 : n < 10859
              · exact prefix10795 n (by omega) (by omega)
              · by_cases h10923 : n < 10923
                · exact prefix10859 n (by omega) (by omega)
                · exact prefix10923 n (by omega) (by omega)
    · by_cases h12459 : n < 12459
      · by_cases h11691 : n < 11691
        · by_cases h11307 : n < 11307
          · by_cases h11115 : n < 11115
            · by_cases h11051 : n < 11051
              · exact prefix10987 n (by omega) (by omega)
              · exact prefix11051 n (by omega) (by omega)
            · by_cases h11179 : n < 11179
              · exact prefix11115 n (by omega) (by omega)
              · by_cases h11243 : n < 11243
                · exact prefix11179 n (by omega) (by omega)
                · exact prefix11243 n (by omega) (by omega)
          · by_cases h11499 : n < 11499
            · by_cases h11371 : n < 11371
              · exact prefix11307 n (by omega) (by omega)
              · by_cases h11435 : n < 11435
                · exact prefix11371 n (by omega) (by omega)
                · exact prefix11435 n (by omega) (by omega)
            · by_cases h11563 : n < 11563
              · exact prefix11499 n (by omega) (by omega)
              · by_cases h11627 : n < 11627
                · exact prefix11563 n (by omega) (by omega)
                · exact prefix11627 n (by omega) (by omega)
        · by_cases h12075 : n < 12075
          · by_cases h11883 : n < 11883
            · by_cases h11755 : n < 11755
              · exact prefix11691 n (by omega) (by omega)
              · by_cases h11819 : n < 11819
                · exact prefix11755 n (by omega) (by omega)
                · exact prefix11819 n (by omega) (by omega)
            · by_cases h11947 : n < 11947
              · exact prefix11883 n (by omega) (by omega)
              · by_cases h12011 : n < 12011
                · exact prefix11947 n (by omega) (by omega)
                · exact prefix12011 n (by omega) (by omega)
          · by_cases h12267 : n < 12267
            · by_cases h12139 : n < 12139
              · exact prefix12075 n (by omega) (by omega)
              · by_cases h12203 : n < 12203
                · exact prefix12139 n (by omega) (by omega)
                · exact prefix12203 n (by omega) (by omega)
            · by_cases h12331 : n < 12331
              · exact prefix12267 n (by omega) (by omega)
              · by_cases h12395 : n < 12395
                · exact prefix12331 n (by omega) (by omega)
                · exact prefix12395 n (by omega) (by omega)
      · by_cases h13227 : n < 13227
        · by_cases h12843 : n < 12843
          · by_cases h12651 : n < 12651
            · by_cases h12523 : n < 12523
              · exact prefix12459 n (by omega) (by omega)
              · by_cases h12587 : n < 12587
                · exact prefix12523 n (by omega) (by omega)
                · exact prefix12587 n (by omega) (by omega)
            · by_cases h12715 : n < 12715
              · exact prefix12651 n (by omega) (by omega)
              · by_cases h12779 : n < 12779
                · exact prefix12715 n (by omega) (by omega)
                · exact prefix12779 n (by omega) (by omega)
          · by_cases h13035 : n < 13035
            · by_cases h12907 : n < 12907
              · exact prefix12843 n (by omega) (by omega)
              · by_cases h12971 : n < 12971
                · exact prefix12907 n (by omega) (by omega)
                · exact prefix12971 n (by omega) (by omega)
            · by_cases h13099 : n < 13099
              · exact prefix13035 n (by omega) (by omega)
              · by_cases h13163 : n < 13163
                · exact prefix13099 n (by omega) (by omega)
                · exact prefix13163 n (by omega) (by omega)
        · by_cases h13611 : n < 13611
          · by_cases h13419 : n < 13419
            · by_cases h13291 : n < 13291
              · exact prefix13227 n (by omega) (by omega)
              · by_cases h13355 : n < 13355
                · exact prefix13291 n (by omega) (by omega)
                · exact prefix13355 n (by omega) (by omega)
            · by_cases h13483 : n < 13483
              · exact prefix13419 n (by omega) (by omega)
              · by_cases h13547 : n < 13547
                · exact prefix13483 n (by omega) (by omega)
                · exact prefix13547 n (by omega) (by omega)
          · by_cases h13803 : n < 13803
            · by_cases h13675 : n < 13675
              · exact prefix13611 n (by omega) (by omega)
              · by_cases h13739 : n < 13739
                · exact prefix13675 n (by omega) (by omega)
                · exact prefix13739 n (by omega) (by omega)
            · by_cases h13867 : n < 13867
              · exact prefix13803 n (by omega) (by omega)
              · by_cases h13931 : n < 13931
                · exact prefix13867 n (by omega) (by omega)
                · exact prefix13931 n (by omega) (by omega)
  · by_cases h17003 : n < 17003
    · by_cases h15467 : n < 15467
      · by_cases h14699 : n < 14699
        · by_cases h14315 : n < 14315
          · by_cases h14123 : n < 14123
            · by_cases h14059 : n < 14059
              · exact prefix13995 n (by omega) (by omega)
              · exact prefix14059 n (by omega) (by omega)
            · by_cases h14187 : n < 14187
              · exact prefix14123 n (by omega) (by omega)
              · by_cases h14251 : n < 14251
                · exact prefix14187 n (by omega) (by omega)
                · exact prefix14251 n (by omega) (by omega)
          · by_cases h14507 : n < 14507
            · by_cases h14379 : n < 14379
              · exact prefix14315 n (by omega) (by omega)
              · by_cases h14443 : n < 14443
                · exact prefix14379 n (by omega) (by omega)
                · exact prefix14443 n (by omega) (by omega)
            · by_cases h14571 : n < 14571
              · exact prefix14507 n (by omega) (by omega)
              · by_cases h14635 : n < 14635
                · exact prefix14571 n (by omega) (by omega)
                · exact prefix14635 n (by omega) (by omega)
        · by_cases h15083 : n < 15083
          · by_cases h14891 : n < 14891
            · by_cases h14763 : n < 14763
              · exact prefix14699 n (by omega) (by omega)
              · by_cases h14827 : n < 14827
                · exact prefix14763 n (by omega) (by omega)
                · exact prefix14827 n (by omega) (by omega)
            · by_cases h14955 : n < 14955
              · exact prefix14891 n (by omega) (by omega)
              · by_cases h15019 : n < 15019
                · exact prefix14955 n (by omega) (by omega)
                · exact prefix15019 n (by omega) (by omega)
          · by_cases h15275 : n < 15275
            · by_cases h15147 : n < 15147
              · exact prefix15083 n (by omega) (by omega)
              · by_cases h15211 : n < 15211
                · exact prefix15147 n (by omega) (by omega)
                · exact prefix15211 n (by omega) (by omega)
            · by_cases h15339 : n < 15339
              · exact prefix15275 n (by omega) (by omega)
              · by_cases h15403 : n < 15403
                · exact prefix15339 n (by omega) (by omega)
                · exact prefix15403 n (by omega) (by omega)
      · by_cases h16235 : n < 16235
        · by_cases h15851 : n < 15851
          · by_cases h15659 : n < 15659
            · by_cases h15531 : n < 15531
              · exact prefix15467 n (by omega) (by omega)
              · by_cases h15595 : n < 15595
                · exact prefix15531 n (by omega) (by omega)
                · exact prefix15595 n (by omega) (by omega)
            · by_cases h15723 : n < 15723
              · exact prefix15659 n (by omega) (by omega)
              · by_cases h15787 : n < 15787
                · exact prefix15723 n (by omega) (by omega)
                · exact prefix15787 n (by omega) (by omega)
          · by_cases h16043 : n < 16043
            · by_cases h15915 : n < 15915
              · exact prefix15851 n (by omega) (by omega)
              · by_cases h15979 : n < 15979
                · exact prefix15915 n (by omega) (by omega)
                · exact prefix15979 n (by omega) (by omega)
            · by_cases h16107 : n < 16107
              · exact prefix16043 n (by omega) (by omega)
              · by_cases h16171 : n < 16171
                · exact prefix16107 n (by omega) (by omega)
                · exact prefix16171 n (by omega) (by omega)
        · by_cases h16619 : n < 16619
          · by_cases h16427 : n < 16427
            · by_cases h16299 : n < 16299
              · exact prefix16235 n (by omega) (by omega)
              · by_cases h16363 : n < 16363
                · exact prefix16299 n (by omega) (by omega)
                · exact prefix16363 n (by omega) (by omega)
            · by_cases h16491 : n < 16491
              · exact prefix16427 n (by omega) (by omega)
              · by_cases h16555 : n < 16555
                · exact prefix16491 n (by omega) (by omega)
                · exact prefix16555 n (by omega) (by omega)
          · by_cases h16811 : n < 16811
            · by_cases h16683 : n < 16683
              · exact prefix16619 n (by omega) (by omega)
              · by_cases h16747 : n < 16747
                · exact prefix16683 n (by omega) (by omega)
                · exact prefix16747 n (by omega) (by omega)
            · by_cases h16875 : n < 16875
              · exact prefix16811 n (by omega) (by omega)
              · by_cases h16939 : n < 16939
                · exact prefix16875 n (by omega) (by omega)
                · exact prefix16939 n (by omega) (by omega)
    · by_cases h18475 : n < 18475
      · by_cases h17707 : n < 17707
        · by_cases h17323 : n < 17323
          · by_cases h17131 : n < 17131
            · by_cases h17067 : n < 17067
              · exact prefix17003 n (by omega) (by omega)
              · exact prefix17067 n (by omega) (by omega)
            · by_cases h17195 : n < 17195
              · exact prefix17131 n (by omega) (by omega)
              · by_cases h17259 : n < 17259
                · exact prefix17195 n (by omega) (by omega)
                · exact prefix17259 n (by omega) (by omega)
          · by_cases h17515 : n < 17515
            · by_cases h17387 : n < 17387
              · exact prefix17323 n (by omega) (by omega)
              · by_cases h17451 : n < 17451
                · exact prefix17387 n (by omega) (by omega)
                · exact prefix17451 n (by omega) (by omega)
            · by_cases h17579 : n < 17579
              · exact prefix17515 n (by omega) (by omega)
              · by_cases h17643 : n < 17643
                · exact prefix17579 n (by omega) (by omega)
                · exact prefix17643 n (by omega) (by omega)
        · by_cases h18091 : n < 18091
          · by_cases h17899 : n < 17899
            · by_cases h17771 : n < 17771
              · exact prefix17707 n (by omega) (by omega)
              · by_cases h17835 : n < 17835
                · exact prefix17771 n (by omega) (by omega)
                · exact prefix17835 n (by omega) (by omega)
            · by_cases h17963 : n < 17963
              · exact prefix17899 n (by omega) (by omega)
              · by_cases h18027 : n < 18027
                · exact prefix17963 n (by omega) (by omega)
                · exact prefix18027 n (by omega) (by omega)
          · by_cases h18283 : n < 18283
            · by_cases h18155 : n < 18155
              · exact prefix18091 n (by omega) (by omega)
              · by_cases h18219 : n < 18219
                · exact prefix18155 n (by omega) (by omega)
                · exact prefix18219 n (by omega) (by omega)
            · by_cases h18347 : n < 18347
              · exact prefix18283 n (by omega) (by omega)
              · by_cases h18411 : n < 18411
                · exact prefix18347 n (by omega) (by omega)
                · exact prefix18411 n (by omega) (by omega)
      · by_cases h19243 : n < 19243
        · by_cases h18859 : n < 18859
          · by_cases h18667 : n < 18667
            · by_cases h18539 : n < 18539
              · exact prefix18475 n (by omega) (by omega)
              · by_cases h18603 : n < 18603
                · exact prefix18539 n (by omega) (by omega)
                · exact prefix18603 n (by omega) (by omega)
            · by_cases h18731 : n < 18731
              · exact prefix18667 n (by omega) (by omega)
              · by_cases h18795 : n < 18795
                · exact prefix18731 n (by omega) (by omega)
                · exact prefix18795 n (by omega) (by omega)
          · by_cases h19051 : n < 19051
            · by_cases h18923 : n < 18923
              · exact prefix18859 n (by omega) (by omega)
              · by_cases h18987 : n < 18987
                · exact prefix18923 n (by omega) (by omega)
                · exact prefix18987 n (by omega) (by omega)
            · by_cases h19115 : n < 19115
              · exact prefix19051 n (by omega) (by omega)
              · by_cases h19179 : n < 19179
                · exact prefix19115 n (by omega) (by omega)
                · exact prefix19179 n (by omega) (by omega)
        · by_cases h19627 : n < 19627
          · by_cases h19435 : n < 19435
            · by_cases h19307 : n < 19307
              · exact prefix19243 n (by omega) (by omega)
              · by_cases h19371 : n < 19371
                · exact prefix19307 n (by omega) (by omega)
                · exact prefix19371 n (by omega) (by omega)
            · by_cases h19499 : n < 19499
              · exact prefix19435 n (by omega) (by omega)
              · by_cases h19563 : n < 19563
                · exact prefix19499 n (by omega) (by omega)
                · exact prefix19563 n (by omega) (by omega)
          · by_cases h19819 : n < 19819
            · by_cases h19691 : n < 19691
              · exact prefix19627 n (by omega) (by omega)
              · by_cases h19755 : n < 19755
                · exact prefix19691 n (by omega) (by omega)
                · exact prefix19755 n (by omega) (by omega)
            · by_cases h19883 : n < 19883
              · exact prefix19819 n (by omega) (by omega)
              · by_cases h19947 : n < 19947
                · exact prefix19883 n (by omega) (by omega)
                · exact prefix19947 n (by omega) (by omega)



end WaringUniversalDag.SixCubesTo20000

namespace WaringUniversalDag.WieferichKempner

abbrev SumCubes (k n : ℕ) := ∃ f : Fin k → ℕ, ∑ i, (f i) ^ 3 = n

theorem addCube {k n : ℕ} (a : ℕ) (h : SumCubes k n) : SumCubes (k + 1) (a ^ 3 + n) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨Fin.cons a f, by rw [Fin.sum_univ_succ]; simpa using hf⟩

theorem paired_cubes (A x : ℕ) (hx : x ≤ A) :
    (A + x) ^ 3 + (A - x) ^ 3 = 2 * A ^ 3 + 6 * A * x ^ 2 := by
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub hx]
  ring

theorem six_cubes_of_three_squares {A x y z m : ℕ} (h : x ^ 2 + y ^ 2 + z ^ 2 = m)
    (hm : m ≤ A ^ 2) :
    SumCubes 6 (6 * A * (A ^ 2 + m)) := by
  have hx : x ≤ A := le_of_not_gt fun hx =>
    (not_lt_of_ge (by omega : x ^ 2 ≤ A ^ 2)) (Nat.pow_lt_pow_left hx (by decide))
  have hy : y ≤ A := le_of_not_gt fun hy =>
    (not_lt_of_ge (by omega : y ^ 2 ≤ A ^ 2)) (Nat.pow_lt_pow_left hy (by decide))
  have hz : z ≤ A := le_of_not_gt fun hz =>
    (not_lt_of_ge (by omega : z ^ 2 ≤ A ^ 2)) (Nat.pow_lt_pow_left hz (by decide))
  refine ⟨![A + x, A - x, A + y, A - y, A + z, A - z], ?_⟩
  simp [Fin.sum_univ_succ]
  calc
    _ = ((A + x)^3 + (A - x)^3) + ((A + y)^3 + (A - y)^3) +
        ((A + z)^3 + (A - z)^3) := by ac_rfl
    _ = 6 * A * (A^2 + m) := by
      rw [paired_cubes A x hx, paired_cubes A y hy, paired_cubes A z hz, ← h]
      ring

private theorem splitResidue {M u : ℕ} (hM : 0 < M) :
    u % (2 * M) = u % M ∨ u % (2 * M) = u % M + M := by
  have hdiv : M ∣ 2 * M := ⟨2, Nat.mul_comm _ _⟩
  have hmod := Nat.mod_mod_of_dvd u hdiv
  have hlt := Nat.mod_lt u (Nat.mul_pos (by decide : 0 < 2) hM)
  by_cases hl : u % (2 * M) < M
  · exact Or.inl ((Nat.mod_eq_of_lt hl).symm.trans hmod)
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ u % (2 * M)),
      Nat.mod_eq_of_lt (by omega : u % (2 * M) - M < M)] at hmod
    exact Or.inr (by omega)

private theorem flipResidue {M u : ℕ} (hM : 0 < M) :
    (u + M) % (2 * M) = if u % (2 * M) < M then u % (2 * M) + M else u % (2 * M) - M := by
  have hlt := Nat.mod_lt u (Nat.mul_pos (by decide : 0 < 2) hM)
  have hsmall : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
  conv_lhs => rw [Nat.add_mod, hsmall]
  split
  · apply Nat.mod_eq_of_lt
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2 * M ≤ u % (2 * M) + M),
      Nat.mod_eq_of_lt (by omega : u % (2 * M) + M - 2 * M < 2 * M)]
    omega

theorem odd_cube_root_mod_two_pow (t w : ℕ) (ht : 0 < t) (hw : w % 2 = 1) :
    ∃ b < 2 ^ t, b % 2 = 1 ∧ b ^ 3 % (2 ^ t) = w % (2 ^ t) := by
  cases t with
  | zero => omega
  | succ t =>
    induction t with
    | zero => exact ⟨1, by decide, rfl, by simp [hw]⟩
    | succ t ih =>
      obtain ⟨b, hb, hbo, hrel⟩ := ih (by omega)
      let M := 2 ^ (t + 1)
      have hM : 0 < M := Nat.two_pow_pos _
      have hMe : M = 2 * 2 ^ t := by simp [M, pow_succ, Nat.mul_comm]
      have hpow : 2 ^ (t + 1 + 1) = 2 * M := by simp [M, pow_succ, Nat.mul_comm]
      change b < M at hb
      change b ^ 3 % M = w % M at hrel
      rw [hpow]
      by_cases hsame : b ^ 3 % (2 * M) = w % (2 * M)
      · exact ⟨b, by omega, hbo, hsame⟩
      · refine ⟨b + M, by omega, by omega, ?_⟩
        have heq : b = 2 * (b / 2) + 1 := by omega
        let q := b / 2
        have hexp : (b + M) ^ 3 = b ^ 3 + M +
            2 * M * (6 * q ^ 2 + 6 * q + 1 + 3 * b * 2 ^ t + 2 * (2 ^ t) ^ 2) := by
          have hbq : b = 2 * q + 1 := heq
          rw [hbq, hMe]
          ring
        rw [hexp, Nat.add_mul_mod_self_left, flipResidue hM]
        rcases splitResidue (u := b ^ 3) hM with h₁ | h₁ <;>
          rcases splitResidue (u := w) hM with h₂ | h₂ <;>
          have hr := Nat.mod_lt w hM <;> split <;> omega

theorem subtract_cube {n : ℕ} (hn : 20000 < n) :
    ∃ a r, n = a ^ 3 + r ∧ 10000 ≤ r ∧ r < 10000 + 4 * a ^ 2 := by
  let a := Nat.nthRoot 3 (n - 10000)
  have ha : a ^ 3 ≤ n - 10000 := (Nat.pow_nthRoot_le_iff).mpr (Or.inl (by decide))
  have hu : n - 10000 < (a + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have h21 : 21 ≤ a := (Nat.le_nthRoot_iff (by decide)).mpr (by norm_num; omega)
  have hgap : (a + 1) ^ 3 ≤ a ^ 3 + 4 * a ^ 2 := by nlinarith
  exact ⟨a, n - a ^ 3, by omega, by omega, by omega⟩

private theorem cube_le {a b : ℕ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 :=
  Nat.pow_le_pow_left h _

private theorem cube_bound {a b n : ℕ} (ha : a ^ 3 ≤ n) (hb : n ≤ b ^ 3) : a ≤ b :=
  le_of_not_gt fun h => (ha.trans hb).not_gt (Nat.pow_lt_pow_left h (by decide))

theorem medium (h6 : ∀ n, 8043 ≤ n → n ≤ 20000 → SumCubes 6 n)
    {n : ℕ} (hlo : 20000 < n) (hhi : n ≤ 1073741824) : SumCubes 9 n := by
  obtain ⟨a, r, rfl, hrlo, hrhi⟩ := subtract_cube hlo
  have ha : a ≤ 1024 := cube_bound (Nat.le_add_right _ _) hhi
  have hr : r ≤ 4204304 := by
    have h := Nat.pow_le_pow_left ha 2
    omega
  by_cases hr' : r ≤ 20000
  · simpa using addCube a (addCube 0 (addCube 0 (h6 r (by omega) hr')))
  obtain ⟨b, s, rfl, hslo, hshi⟩ := subtract_cube (by omega : 20000 < r)
  have hb : b ≤ 162 := cube_bound (Nat.le_add_right _ _) (by omega : b ^ 3 + s ≤ 162 ^ 3)
  have hs : s ≤ 114976 := by
    have h := Nat.pow_le_pow_left hb 2
    omega
  by_cases hs' : s ≤ 20000
  · simpa using addCube a (addCube b (addCube 0 (h6 s (by omega) hs')))
  obtain ⟨c, t, rfl, htlo, hthi⟩ := subtract_cube (by omega : 20000 < s)
  have hc : c ≤ 49 := cube_bound (Nat.le_add_right _ _) (by omega : c ^ 3 + t ≤ 49 ^ 3)
  have ht : t ≤ 20000 := by
    have h := Nat.pow_le_pow_left hc 2
    omega
  exact addCube a (addCube b (addCube c (h6 t (by omega) ht)))

private theorem power_band {n : ℕ} (hn : 1073741824 < n) :
    ∃ k, 3 ≤ k ∧ 8 * (8 ^ k) ^ 3 < n ∧ n ≤ 4096 * (8 ^ k) ^ 3 := by
  let p := Nat.nthRoot 3 ((n - 1) / 8)
  let k := Nat.log 8 p
  have hp : 512 ≤ p := (Nat.le_nthRoot_iff (by decide)).mpr (by omega)
  have hp0 : p ≠ 0 := by omega
  have hk : 3 ≤ k := (Nat.le_log_iff_pow_le (by decide) hp0).mpr hp
  have hlow := cube_le (Nat.pow_log_le_self 8 hp0)
  have hple : p ^ 3 ≤ (n - 1) / 8 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hphi : (n - 1) / 8 < (p + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hplog : p + 1 ≤ 8 * (8 ^ k) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 8) p
    rw [← show k = Nat.log 8 p from rfl, pow_succ, Nat.mul_comm] at h
    omega
  have hupper : (p + 1)^3 ≤ (8 * (8 ^ k))^3 := cube_le hplog
  rw [Nat.mul_pow] at hupper
  change (8 ^ k) ^ 3 ≤ p ^ 3 at hlow
  exact ⟨k, hk, by omega, by omega⟩

private theorem cube_mod_two (x : ℕ) : x ^ 3 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 2)
  interval_cases (x % 2) <;> decide

private theorem parity_cube {A n : ℕ} (hA : 512 ≤ A) (hlo : 8 * A ^ 3 < n)
    (hhi : n ≤ 4096 * A ^ 3) :
    ∃ a r, n = a ^ 3 + r ∧ r % 2 = 1 ∧ 8 * A ^ 3 ≤ r ∧ r < 11 * A ^ 3 := by
  let c := Nat.nthRoot 3 (n - 8 * A ^ 3)
  have hclo : 1 ≤ c := (Nat.le_nthRoot_iff (by decide)).mpr (by omega)
  have hcub : c ^ 3 ≤ n - 8 * A ^ 3 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hcup : n - 8 * A ^ 3 < (c + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hc16 : c < 16 * A := (Nat.nthRoot_lt_iff (by decide)).2 (by
    rw [Nat.mul_pow]
    omega)
  let d := c - 1
  have hdc : d + 1 = c := by omega
  have hdle := cube_le (show d ≤ c by omega)
  have hnodd (x : ℕ) (hx : x ^ 3 ≤ n) : (n - x ^ 3) % 2 = 1 ↔ n % 2 ≠ x % 2 := by
    have hsum : (n - x ^ 3) + x ^ 3 = n := by omega
    have hmod := congrArg (· % 2) hsum
    rw [Nat.add_mod, cube_mod_two] at hmod
    omega
  obtain ⟨a, hal, hau, hoa⟩ : ∃ a, d ≤ a ∧ a ≤ c ∧ (n - a ^ 3) % 2 = 1 := by
    by_cases hc : (n - c ^ 3) % 2 = 1
    · exact ⟨c, by omega, le_rfl, hc⟩
    · refine ⟨d, le_rfl, by omega, (hnodd d (by omega)).2 ?_⟩
      have heq := not_ne_iff.mp (mt (hnodd c (by omega)).2 hc)
      omega
  have hatop := cube_le hau
  have habot := cube_le hal
  have hgap : (d + 2) ^ 3 ≤ d ^ 3 + 6 * (d + 2) ^ 2 := by nlinarith
  have hsq := Nat.pow_le_pow_left (show d + 2 ≤ 16 * A by omega) 2
  rw [Nat.mul_pow] at hsq
  have h3 : 1536 * A ^ 2 ≤ 3 * A ^ 3 := by
    have hk := Nat.mul_le_mul_right (A ^ 2) hA
    nlinarith
  have hr : n - a ^ 3 < 11 * A ^ 3 := by
    rw [← show d + 2 = c + 1 by omega] at hcup
    omega
  exact ⟨a, n - a ^ 3, by omega, hoa, by omega, hr⟩


-- Residues for the final cube in the normalization modulo 96.
private def dTable : Fin 96 → ℕ := ![18, 13, 8, 15, 4, 11, 0, 1, 14, 3, 10, 5, 0, 1, 2, 3, 4, 5, 0, 1, 2, 9, 4, 11,
  0, 1, 2, 9, 4, 17, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 22, 5, 6, 7, 2, 3, 4, 5,
  0, 1, 8, 3, 4, 5, 0, 1, 2, 3, 10, 5, 0, 1, 2, 3, 10, 5, 0, 1, 2, 9, 4, 11,
  6, 7, 2, 3, 4, 5, 0, 1, 8, 3, 4, 5, 0, 1, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5]
private def mTable : Fin 96 → ℕ := ![4, 2, 11, 14, 6, 3, 1, 1, 8, 13, 11, 13, 2, 2, 1, 14, 8, 14, 3, 3, 2, 10, 9, 6,
  4, 4, 3, 11, 10, 2, 5, 5, 4, 1, 11, 1, 6, 6, 5, 2, 8, 2, 3, 14, 6, 3, 13, 3,
  8, 8, 3, 4, 14, 4, 9, 9, 8, 5, 3, 5, 10, 10, 9, 6, 4, 6, 11, 11, 10, 2, 1, 14,
  8, 3, 11, 8, 2, 8, 13, 13, 8, 9, 3, 9, 14, 14, 13, 10, 4, 10, 11, 6, 14, 11, 5, 11]

private theorem table_valid : ∀ r : Fin 96, dTable r ≤ 22 ∧ mTable r < 16 ∧
    mTable r ≠ 0 ∧ mTable r ≠ 7 ∧ mTable r ≠ 12 ∧ mTable r ≠ 15 ∧
    (dTable r ^ 3 + 6 * mTable r) % 96 = r.val := by decide

theorem normalize (r : ℕ) (hr : 10648 ≤ r) :
    ∃ d m, d ≤ 22 ∧ r = d ^ 3 + 6 * m ∧ ¬ ∃ s t : ℕ, m = 4 ^ s * (8 * t + 7) := by
  let u : Fin 96 := ⟨r % 96, Nat.mod_lt _ (by decide)⟩
  let d := dTable u
  let v := mTable u
  obtain ⟨hd, hv, h0, h7, h12, h15, hmod⟩ := table_valid u
  have hdle : d ^ 3 ≤ 22 ^ 3 := cube_le hd
  have hk : (r - d ^ 3) % 96 = 6 * v := by
    change (d ^ 3 + 6 * v) % 96 = r % 96 at hmod
    omega
  let m := (r - d ^ 3) / 6
  have hs : r = d ^ 3 + 6 * m := by omega
  have hm : m % 16 = v := by omega
  refine ⟨d, m, hd, hs, ?_⟩
  rintro ⟨s,t,heq⟩
  rcases s with _ | s
  · simp at heq
    omega
  rcases s with _ | s
  · norm_num at heq
    omega
  have hdvd : 16 ∣ m := by
    refine ⟨4 ^ s * (8 * t + 7), ?_⟩
    rw [heq]
    ring
  rw [Nat.mod_eq_zero_of_dvd hdvd] at hm
  exact h0 hm.symm

theorem large
    (three_sq : ∀ m : ℕ, (¬ ∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)
    {n : ℕ} (hn : 1073741824 < n) : SumCubes 9 n := by
  obtain ⟨k, hk, hlo, hhi⟩ := power_band hn
  let A := 8 ^ k
  have hA : 512 ≤ A := show 8 ^ 3 ≤ 8 ^ k from Nat.pow_le_pow_right (by decide) hk
  have hApos : 0 < A := by omega
  have hA2 : A = 2 ^ (3 * k) := (pow_mul (2 : ℕ) 3 k).symm
  obtain ⟨a,r,hna,hro,hrlo,hrhi⟩ := parity_cube hA hlo hhi
  obtain ⟨b,hb,_,hbr⟩ := odd_cube_root_mod_two_pow (3 * k) r (by omega) hro
  rw [← hA2] at hb hbr
  have hbc := cube_le hb.le
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : b ^ 3 ≤ r)).mp hbr
  have hrq : r = b ^ 3 + A * q := by omega
  have hmul (v : ℕ) : A * (v * A ^ 2) = v * A ^ 3 := by ring
  have hqlo' : A * (7 * A ^ 2) ≤ A * q := by rw [hmul]; omega
  have hqlo : 7 * A ^ 2 ≤ q := Nat.le_of_mul_le_mul_left hqlo' hApos
  have hqhi : q < 11 * A ^ 2 := by
    apply (Nat.mul_lt_mul_left hApos).mp
    rw [hmul]
    omega
  let s := q - 6 * A ^ 2
  have hs : 10648 ≤ s := by
    have hsq := Nat.pow_le_pow_left hA 2
    omega
  obtain ⟨d,m,_,hsm,hm⟩ := normalize s hs
  obtain ⟨x,y,z,hxyz⟩ := three_sq m hm
  have hmb : m ≤ A ^ 2 := by omega
  have hscaled : (2 ^ k * d) ^ 3 = A * d ^ 3 := by
    rw [Nat.mul_pow, ← pow_mul]
    rw [Nat.mul_comm k 3, ← hA2]
  have htotal : a ^ 3 + (b ^ 3 + ((2 ^ k * d) ^ 3 + (6 * A * (A ^ 2 + m)))) = n := by
    have hQ : q = 6 * A ^ 2 + d ^ 3 + 6 * m := by omega
    rw [hna, hrq, hQ, hscaled]
    ring
  exact htotal ▸ addCube a (addCube b (addCube (2 ^ k * d) (six_cubes_of_three_squares hxyz hmb)))

end WaringUniversalDag.WieferichKempner


namespace WaringUniversalDag.NineCubesUniversalWitness

open WieferichKempner

theorem nine_cubes_universal_ok : Specs.NineCubesUniversalWitnessSpec := by
  intro n
  by_cases hlo : n ≤ 8042
  · exact NineCubesPrefix.nine_cubes_through_8042 n hlo
  by_cases hmid : n ≤ 20000
  · simpa using addCube 0 (addCube 0 (addCube 0
      (SixCubesTo20000.six_cubes_middle n (by omega) hmid)))
  by_cases hlarge : n ≤ 1073741824
  · exact medium SixCubesTo20000.six_cubes_middle (by omega) hlarge
  exact large (fun m hm => (ThreeSquares.sum_three_sq_iff m).mpr hm) (by omega)

#print axioms nine_cubes_universal_ok

end WaringUniversalDag.NineCubesUniversalWitness
