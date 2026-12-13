import JohnsonLindenstraussDag.Specs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

/-
Adapted the Gaussian square moment integration step from claytomode's JL proof.
Copyright (c) 2026 claytomode. All rights reserved.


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

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace JohnsonLindenstraussDag.RademacherUnitVectorConcentrationWitness

private def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

private noncomputable def row {D : ℕ} (w : Fin D → ℝ) (s : Fin D → Bool) : ℝ :=
  ∑ j : Fin D, signed (s j) (w j)

private theorem row_second (D : ℕ) (w : Fin D → ℝ) :
    (∑ s : Fin D → Bool, (row w s)^2) = (2 : ℝ)^D * ∑ j : Fin D, (w j)^2 := by
  classical
  induction D with
  | zero => simp [row]
  | succ D ih =>
    let wt : Fin D → ℝ := fun j => w j.succ
    have hcons (b : Bool) (s : Fin D → Bool) :
        row w (Fin.cons b s) = signed b (w 0) + row wt s := by
      rw [row, Fin.sum_univ_succ]
      simp [row, wt]
    calc
      _ = ∑ p : Bool × (Fin D → Bool), (row w (Fin.cons p.1 p.2))^2 :=
        (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (D + 1) => Bool)) _ _
          (fun _ => rfl)).symm
      _ = ∑ s : Fin D → Bool, ∑ b : Bool, (row w (Fin.cons b s))^2 :=
        Fintype.sum_prod_type_right _
      _ = ∑ s : Fin D → Bool, 2 * ((w 0)^2 + (row wt s)^2) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [Fintype.sum_bool, hcons, hcons]
        simp [signed]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ih wt, Fin.sum_univ_succ, pow_succ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, wt]
        ring

private theorem row_exp_bound {D : ℕ} (w : Fin D → ℝ) (t : ℝ) :
    (∑ s : Fin D → Bool, Real.exp (t * row w s)) ≤
      (2 : ℝ)^D * Real.exp (t ^ 2 * (∑ j : Fin D, (w j)^2) / 2) := by
  classical
  have hrow (s : Fin D → Bool) : Real.exp (t * row w s) =
      ∏ j : Fin D, Real.exp (t * signed (s j) (w j)) := by
    rw [row, Finset.mul_sum, Real.exp_sum]
  have hsum (j : Fin D) : (∑ b : Bool, Real.exp (t * signed b (w j))) ≤
      2 * Real.exp (t^2 * (w j)^2 / 2) := by
    have h := Real.cosh_le_exp_half_sq (t * w j)
    rw [Real.cosh_eq, mul_pow] at h
    rw [Fintype.sum_bool]
    simp [signed, mul_neg]
    linarith
  have hsep :
      (∑ s : Fin D → Bool, ∏ j : Fin D, Real.exp (t * signed (s j) (w j))) =
      ∏ j : Fin D, ∑ b : Bool, Real.exp (t * signed b (w j)) := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.sum_prod_piFinset (ι := Fin D) (Finset.univ : Finset Bool)
        (fun j b => Real.exp (t * signed b (w j))))
  simp_rw [hrow, hsep]
  calc
    _ ≤ ∏ j : Fin D, 2 * Real.exp (t^2 * (w j)^2 / 2) :=
      Finset.prod_le_prod₀
        (fun j _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
        (fun j _ => hsum j)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_div,
        ← Finset.mul_sum]

private noncomputable def normal : Measure ℝ := gaussianReal 0 1

private theorem normal_square {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) normal ∧
      (∫ x, Real.exp (t * x ^ 2) ∂normal) = (Real.sqrt (1 - 2 * t))⁻¹ := by
  have hb : (0 : ℝ) < 1 / 2 - t := by linarith
  have he (x : ℝ) :
      gaussianPDFReal 0 1 x * Real.exp (t * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    rw [gaussianPDFReal]
    norm_num
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  constructor
  · rw [normal, gaussianReal_of_var_ne_zero _ (show (1 : ℝ≥0) ≠ 0 by norm_num),
      integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    simp_rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, he]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [normal, integral_gaussianReal_eq_integral_smul (by norm_num)]
    simp_rw [smul_eq_mul, he]
    rw [integral_const_mul, integral_gaussian]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
    congr 1
    field_simp [Real.pi_ne_zero, hb.ne']

private theorem row_square_upper {D : ℕ} (w : Fin D → ℝ)
    (hw : ∑ j : Fin D, (w j)^2 = 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1 / 2) :
    (∑ s : Fin D → Bool, Real.exp (t * (row w s)^2)) ≤
      (2 : ℝ)^D * (Real.sqrt (1 - 2 * t))⁻¹ := by
  classical
  let r := Real.sqrt (2*t)
  have hr : r^2 = 2 * t := Real.sq_sqrt (by positivity)
  have hmgf (s : Fin D → Bool) :
      (∫ x, Real.exp ((r * row w s)*x) ∂normal) = Real.exp (t * (row w s)^2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (r * row w s)
    change (∫ x, Real.exp ((r * row w s)*x) ∂normal) =
      Real.exp (0 * (r * row w s) + (↑(1 : ℝ≥0) : ℝ) * (r * row w s)^2 / 2) at h
    rw [h, mul_pow, hr]
    congr 1
    norm_num
    ring
  have hi (s : Fin D → Bool) : Integrable (fun x => Real.exp ((r * row w s)*x)) normal :=
    integrable_exp_mul_gaussianReal _
  have hpoint (x : ℝ) : (∑ s : Fin D → Bool, Real.exp ((r * row w s)*x)) ≤
      (2 : ℝ)^D * Real.exp (t*x^2) := by
    have hh (s : Fin D → Bool) : (r * row w s)*x = (r*x)*row w s := by ring
    simp_rw [hh]
    have h := row_exp_bound w (r*x)
    rw [hw, mul_one, mul_pow, hr] at h
    have hh' : (2*t)*x^2/2 = t*x^2 := by ring
    simpa only [hh'] using h
  calc
    _ = ∫ x, ∑ s : Fin D → Bool, Real.exp ((r * row w s)*x) ∂normal := by
      simp_rw [← hmgf]
      exact (integral_finsetSum _ (fun s _ => hi s)).symm
    _ ≤ ∫ x, (2 : ℝ)^D * Real.exp (t*x^2) ∂normal :=
      integral_mono (integrable_finsetSum _ (fun s _ => hi s))
        ((normal_square ht).1.const_mul _) hpoint
    _ = _ := by rw [integral_const_mul, (normal_square ht).2]

private theorem sqrt_recip_bound {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 12) :
    (Real.sqrt (1 - 2*t))⁻¹ ≤ 1 + t + 3*t^2 := by
  have hpos : 0 < 1 - 2*t := by linarith
  have ht₂ : t ^ 2 ≤ (1/12 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀ ht 2
  have ht₃ : t ^ 3 ≤ (1/12 : ℝ) ^ 3 := pow_le_pow_left₀ ht₀ ht 3
  have hp : 0 ≤ 3 - 8*t - 3*t^2 - 18*t^3 := by nlinarith only [ht, ht₂, ht₃]
  rw [← one_div]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2
  have hsq : 1 ≤ ((1+t+3*t^2) * Real.sqrt (1-2*t))^2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    nlinarith only [mul_nonneg (sq_nonneg t) hp]
  exact (one_le_sq_iff_one_le_abs _).1 hsq |>.trans_eq
    (abs_of_nonneg (mul_nonneg (by linarith only [ht₀, sq_nonneg t]) (Real.sqrt_nonneg _)))

private theorem neg_exp_le_pos_sub {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ Real.exp u - 2*u := by
  have h := Real.self_le_sinh_iff.mpr hu
  rw [Real.sinh_eq] at h
  linarith

private theorem matrix_tail {Ω : Type*} [Fintype Ω] {k : ℕ}
    (Y : Ω → ℝ) (bad : Finset (Fin k → Ω)) (t a b : ℝ) (N : ℝ)
    (hrow : (∑ s : Ω, Real.exp (t * Y s)) ≤ N * Real.exp b)
    (hbad : ∀ S ∈ bad, a ≤ t * ∑ i : Fin k, Y (S i)) :
    (bad.card : ℝ) ≤ N^k * Real.exp ((k : ℝ)*b - a) := by
  classical
  have hprod :
      (∑ S : Fin k → Ω, Real.exp (t * ∑ i : Fin k, Y (S i))) =
      (∑ s : Ω, Real.exp (t * Y s))^k := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    simpa only [Fintype.piFinset_univ] using
      (Finset.sum_pow' (Finset.univ : Finset Ω) (fun s => Real.exp (t * Y s)) k).symm
  apply (mul_le_mul_iff_left₀ (Real.exp_pos a)).mp
  calc
    (bad.card : ℝ) * Real.exp a = ∑ _S ∈ bad, Real.exp a := by simp
    _ ≤ ∑ S ∈ bad, Real.exp (t * ∑ i : Fin k, Y (S i)) :=
      Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr (hbad S hS)
    _ ≤ ∑ S : Fin k → Ω, Real.exp (t * ∑ i : Fin k, Y (S i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ = (∑ s : Ω, Real.exp (t * Y s))^k := hprod
    _ ≤ (N * Real.exp b)^k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hrow _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; ring_nf

private theorem row_tilt {D : ℕ} (w : Fin D → ℝ)
    (hw : ∑ j : Fin D, (w j)^2 = 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ 1/12) :
    ((∑ s : Fin D → Bool, Real.exp (t * (row w s)^2)) ≤
      (2 : ℝ)^D * Real.exp (t + 3*t^2)) ∧
    ((∑ s : Fin D → Bool, Real.exp ((-t) * (row w s)^2)) ≤
      (2 : ℝ)^D * Real.exp (-t + 3*t^2)) := by
  classical
  let N := (2 : ℝ)^D
  have hN : 0 ≤ N := by positivity
  have hbound : (∑ s : Fin D → Bool, Real.exp (t * (row w s)^2)) ≤ N * (1+t+3*t^2) :=
    (row_square_upper w hw ht₀ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (sqrt_recip_bound ht₀ ht) hN)
  constructor
  · exact hbound.trans (mul_le_mul_of_nonneg_left
      (by linarith only [Real.add_one_le_exp (t+3*t^2)]) hN)
  · have hrow := row_second D w
    rw [hw, mul_one] at hrow
    calc
      _ ≤ ∑ s : Fin D → Bool, (Real.exp (t * (row w s)^2) - (2*t) * (row w s)^2) := by
        apply Finset.sum_le_sum
        intro s _
        have h := neg_exp_le_pos_sub (mul_nonneg ht₀ (sq_nonneg (row w s)))
        simpa only [neg_mul, mul_assoc] using h
      _ = (∑ s : Fin D → Bool, Real.exp (t * (row w s)^2)) - (2*t) * N := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
      _ ≤ N * (1+t+3*t^2) - (2*t) * N := sub_le_sub_right hbound _
      _ = N * (1-t+3*t^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have h := Real.add_one_le_exp (-t+3*t^2)
        linarith only [h]) hN

theorem rademacher_unit_conc_ok : Specs.RademacherUnitVectorConcentrationWitnessSpec := by
  classical
  intro D k w ε _ hk hε hε₁ hw
  let Y (s : Fin D → Bool) := (row w s)^2
  let Z (S : Fin k → Fin D → Bool) := ∑ i : Fin k, Y (S i)
  let U := Finset.univ.filter (fun S : Fin k → Fin D → Bool => 1+ε < ((1 : ℝ) / k) * Z S)
  let L := Finset.univ.filter (fun S : Fin k → Fin D → Bool => ((1 : ℝ) / k) * Z S < 1-ε)
  let B := Finset.univ.filter (fun S : Fin k → Fin D → Bool =>
    ¬ (1-ε ≤ ((1 : ℝ) / k) * Z S ∧ ((1 : ℝ) / k) * Z S ≤ 1+ε))
  let t := ε / 6
  let E := Real.exp (-((k : ℝ) * ε^2) / 12)
  have hkp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : 0 < t := div_pos hε (by norm_num)
  have ht' : t ≤ 1/12 := by dsimp only [t]; linarith
  obtain ⟨hupper, hlower⟩ := row_tilt w hw ht.le ht'
  have hu : (U.card : ℝ) ≤ (2 : ℝ)^(k*D) * E := by
    have h := matrix_tail Y U t (t * ((1+ε) * (k : ℝ))) (t+3*t^2) ((2 : ℝ)^D)
      hupper (fun S hS => by
        have hU : 1+ε < ((1 : ℝ) / k) * Z S := (Finset.mem_filter.mp hS).2
        rw [one_div_mul_eq_div] at hU
        exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ hkp).mp hU).le ht.le)
    have hcalc : (k : ℝ)*(t+3*t^2) - t*((1+ε)*(k : ℝ)) = -((k : ℝ)*ε^2)/12 := by
      dsimp only [t]
      ring
    rw [hcalc, ← pow_mul, Nat.mul_comm D k] at h
    exact h
  have hl : (L.card : ℝ) ≤ (2 : ℝ)^(k*D) * E := by
    have h := matrix_tail Y L (-t) ((-t) * ((1-ε) * (k : ℝ))) (-t+3*t^2) ((2 : ℝ)^D)
      hlower (fun S hS => by
        have hL : ((1 : ℝ) / k) * Z S < 1-ε := (Finset.mem_filter.mp hS).2
        rw [one_div_mul_eq_div] at hL
        exact mul_le_mul_of_nonpos_left ((div_lt_iff₀ hkp).mp hL).le (neg_nonpos.mpr ht.le))
    have hcalc : (k : ℝ)*(-t+3*t^2) - (-t)*((1-ε)*(k : ℝ)) = -((k : ℝ)*ε^2)/12 := by
      dsimp only [t]
      ring
    rw [hcalc, ← pow_mul, Nat.mul_comm D k] at h
    exact h
  have hsplit : B = L ∪ U := by
    ext S
    simp only [B, L, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      not_and_or, not_le]
  change (B.card : ℝ) / ((2 : ℝ)^(k*D)) ≤ 2 * E
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^(k*D))).2
  calc
    (B.card : ℝ) ≤ (L.card : ℝ)+(U.card : ℝ) := by
      rw [hsplit]
      exact_mod_cast Finset.card_union_le L U
    _ ≤ ((2 : ℝ)^(k*D) * E) + ((2 : ℝ)^(k*D) * E) := add_le_add hl hu
    _ = _ := by ring

end JohnsonLindenstraussDag.RademacherUnitVectorConcentrationWitness
