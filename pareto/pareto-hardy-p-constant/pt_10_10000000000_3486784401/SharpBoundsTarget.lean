import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/-
Adapted from Lovely Arora's classical-analysis-lean, ClassicalAnalysis/Hardy.lean
https://github.com/lovely-arora/classical-analysis-lean/blob/16d1cc690735e22461bb0bc030975ffd6be7b7f2/ClassicalAnalysis/Hardy.lean
Uses its finite form of Elliott's Hardy proof. The infinite series theorem is omitted.
Changed the packaging and added the adapter between Fin indices and natural ranges.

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

open Finset Real

namespace ClassicalAnalysis

/-- The pointwise estimate behind Elliott's proof. In the `1`-indexed notation of the module
docstring, it is applied with `x = αₙ` and `y = αₙ₊₁`, so that `(n + 1) * y - n * x = aₙ₊₁`. -/
private lemma elliott_step {p : ℝ} (hp : 1 < p) {x y n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 ≤ n) :
    y ^ p - p / (p - 1) * (((n + 1) * y - n * x) * y ^ (p - 1)) ≤
      (n * x ^ p - (n + 1) * y ^ p) / (p - 1) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := (holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hp₀ : p ≠ 0 := hpq.ne_zero
  have hp₁ : p - 1 ≠ 0 := hpq.sub_one_ne_zero
  have hy' : y * y ^ (p - 1) = y ^ p := by
    rw [← rpow_one_add' hy (by simpa using hp₀), add_sub_cancel]
  have young : x * y ^ (p - 1) ≤ x ^ p / p + y ^ p / (p / (p - 1)) := by
    simpa only [← rpow_mul hy, hpq.sub_one_mul_conj] using
      young_inequality_of_nonneg hx (rpow_nonneg hy (p - 1)) hpq
  calc y ^ p - p / (p - 1) * (((n + 1) * y - n * x) * y ^ (p - 1))
      = y ^ p - p / (p - 1) * (n + 1) * (y * y ^ (p - 1)) +
          p / (p - 1) * n * (x * y ^ (p - 1)) := by ring
    _ ≤ y ^ p - p / (p - 1) * (n + 1) * y ^ p +
          p / (p - 1) * n * (x ^ p / p + y ^ p / (p / (p - 1))) := by
        rw [hy']
        exact add_le_add le_rfl <|
          mul_le_mul_of_nonneg_left young (mul_nonneg (div_pos hpq.pos hpq.sub_one_pos).le hn)
    _ = (n * x ^ p - (n + 1) * y ^ p) / (p - 1) := by
        field_simp
        ring

/-- The averages of a nonnegative sequence are nonnegative. -/
private lemma avg_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    0 ≤ (∑ k ∈ range (n + 1), a k) / (n + 1) :=
  div_nonneg (sum_nonneg fun k _ => ha k) n.cast_add_one_pos.le

/-- Elliott's telescoping estimate: `∑ αₙ ^ p ≤ p / (p - 1) * ∑ aₙ αₙ ^ (p - 1)`. -/
private lemma sum_rpow_avg_le {p : ℝ} (hp : 1 < p) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ p ≤
      p / (p - 1) * ∑ n ∈ range N, a n * ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ (p - 1) := by
  -- `f n = n * αₙ ^ p` in the `1`-indexed notation of the module docstring
  let f : ℕ → ℝ := fun n => n * ((∑ k ∈ range n, a k) / n) ^ p
  have hf₀ : f 0 = 0 := by simp [f]
  have hf : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg n.cast_nonneg <|
      rpow_nonneg (div_nonneg (sum_nonneg fun k _ => ha k) n.cast_nonneg) p
  have key : ∀ n, ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ p -
      p / (p - 1) * (a n * ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ (p - 1)) ≤
        (f n - f (n + 1)) / (p - 1) := by
    intro n
    have han : a n = (n + 1) * ((∑ k ∈ range (n + 1), a k) / (n + 1)) -
        n * ((∑ k ∈ range n, a k) / n) := by
      rw [mul_div_cancel₀ _ n.cast_add_one_pos.ne', sum_range_succ]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · rw [mul_div_cancel₀ _ (Nat.cast_pos.2 hn).ne']
        ring
    have hfn : f n - f (n + 1) =
        n * ((∑ k ∈ range n, a k) / n) ^ p -
          (n + 1) * ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ p := by
      simp only [f, Nat.cast_add, Nat.cast_one]
    rw [hfn, han]
    exact elliott_step hp (div_nonneg (sum_nonneg fun k _ => ha k) n.cast_nonneg)
      (avg_nonneg ha n) n.cast_nonneg
  have hsum := sum_le_sum fun n (_ : n ∈ range N) => key n
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, sum_range_sub' f N, hf₀] at hsum
  have : (0 - f N) / (p - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hf N]) (sub_pos.2 hp).le
  linarith

/-- If `S ≤ c * (T ^ (1 / p) * S ^ (1 / q))` for conjugate exponents `p` and `q`, then
`S ≤ c ^ p * T`. -/
private lemma le_mul_of_le_mul_rpow {p q S T c : ℝ} (hpq : p.HolderConjugate q) (hS : 0 ≤ S)
    (hT : 0 ≤ T) (hc : 0 ≤ c) (h : S ≤ c * (T ^ (1 / p) * S ^ (1 / q))) : S ≤ c ^ p * T := by
  rcases hS.eq_or_lt with rfl | hS
  · exact mul_nonneg (rpow_nonneg hc p) hT
  have key : S ^ (1 / p) ≤ c * T ^ (1 / p) := by
    refine le_of_mul_le_mul_right ?_ (rpow_pos_of_pos hS (1 / q))
    rwa [← rpow_add hS, hpq.one_div_add_one_div, div_one, rpow_one, mul_assoc]
  calc S = (S ^ (1 / p)) ^ p := by rw [one_div, rpow_inv_rpow hS.le hpq.ne_zero]
    _ ≤ (c * T ^ (1 / p)) ^ p := rpow_le_rpow (rpow_nonneg hS.le _) key hpq.nonneg
    _ = c ^ p * T := by
        rw [mul_rpow hc (rpow_nonneg hT _), one_div, rpow_inv_rpow hT hpq.ne_zero]

/-- **Hardy's inequality**, finite form. -/
theorem hardy_sum_le {p : ℝ} (hp : 1 < p) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ p ≤
      (p / (p - 1)) ^ p * ∑ n ∈ range N, a n ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := (holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hq : 0 ≤ p / (p - 1) := (div_pos hpq.pos hpq.sub_one_pos).le
  refine le_mul_of_le_mul_rpow hpq (sum_nonneg fun n _ => rpow_nonneg (avg_nonneg ha n) p)
    (sum_nonneg fun n _ => rpow_nonneg (ha n) p) hq ?_
  refine (sum_rpow_avg_le hp a ha N).trans (mul_le_mul_of_nonneg_left ?_ hq)
  have holder := inner_le_Lp_mul_Lq_of_nonneg (range N) hpq (fun n _ => ha n)
    (fun n _ => rpow_nonneg (avg_nonneg ha n) (p - 1))
  have hα : ∑ n ∈ range N, (((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ (p - 1)) ^ (p / (p - 1)) =
      ∑ n ∈ range N, ((∑ k ∈ range (n + 1), a k) / (n + 1)) ^ p :=
    sum_congr rfl fun n _ => by rw [← rpow_mul (avg_nonneg ha n), hpq.sub_one_mul_conj]
  rwa [hα] at holder


end ClassicalAnalysis

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-hardy-p-constant`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Discrete Hardy Exponent vs. Sharp Constant (p, (p/(p-1))^p) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 < x ∧ 1 < y ∧ ∀ (N : ℕ) (a : Fin N → ℝ), (∀ i, 0 ≤ a i) → (∑ k : Fin N, ((∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 ≤ k.1), a j) / ((k.1 + 1 : ℕ) : ℝ)) ^ x) ≤ y * ∑ k : Fin N, (a k) ^ x

open Finset

private theorem sum_fin_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin n, f i.val) = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc, sum_range_succ, ← ih]; rfl

theorem target_point : pareto_pred (10) (10000000000/3486784401) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro N f hf
  let A (i : ℕ) : ℝ := if hi : i < N then f ⟨i,hi⟩ else 0
  have hA : ∀ i, 0 ≤ A i := by
    intro i
    unfold A
    split
    · apply hf
    · exact le_rfl
  have ha (i : Fin N) : A i.val = f i := dif_pos i.isLt
  have hprefix (k : Fin N) :
      (∑ j ∈ univ.filter (fun j : Fin N => j.val ≤ k.val), f j) =
        ∑ j ∈ range (k.val+1), A j := by
    rw [sum_filter]
    simp_rw [← ha]
    rw [sum_fin_range N (fun i => if i ≤ k.val then A i else 0)]
    symm
    rw [← sum_filter]
    apply sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp_rw [hprefix, ← ha, Nat.cast_add, Nat.cast_one]
  rw [sum_fin_range N (fun k => ((∑ j ∈ range (k+1), A j) / ((k : ℝ)+1))^(10:ℝ)),
    sum_fin_range N (fun i => (A i)^(10:ℝ))]
  have h := ClassicalAnalysis.hardy_sum_le (p := 10) (by norm_num) A hA N
  have hc : ((10:ℝ)/(10-1)) ^ (10:ℝ) = (10000000000:ℝ)/3486784401 := by
    rw [show ((10:ℝ)/(10-1)) ^ (10:ℝ) = ((10:ℝ)/(10-1)) ^ (10:ℕ) from
      Real.rpow_natCast _ 10]
    norm_num
  rwa [hc] at h

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
