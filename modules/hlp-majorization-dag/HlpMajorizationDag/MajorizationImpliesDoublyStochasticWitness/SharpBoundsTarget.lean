import HlpMajorizationDag.Specs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-
Adapted from CrowdSharp summit record #381 by ChubbyChaCha.
The original submission credits Winston Yin and Frank Koppens (Axiomatic_AI / LeanPool).
This adaptation isolates the majorization-to-matrix direction and gives its helpers private names.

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

namespace HlpMajorizationDag.MajorizationImpliesDoublyStochasticWitness

private def padded {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then x ⟨i, hi⟩ else 0

private theorem prefix_range {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) =
      ∑ j ∈ Finset.range (k.val+1), padded x j := by
  apply Finset.sum_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact ⟨⟨j,hj'.trans_lt k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  · intro i _
    simp [padded, i.isLt]

private theorem crowdsharp_prefix_implies_sorted_dot {n : ℕ} (x y w : Fin n → ℝ)
    (hw : Antitone w) (htotal : ∑ i, x i = ∑ i, y i)
    (hp : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i) :
    (∑ i, w i * x i) ≤ ∑ i, w i * y i := by
  let d := fun i : ℕ => padded y i - padded x i
  have hzero : (∑ i ∈ Finset.range n, d i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range d]
    simp [d, padded, Finset.sum_sub_distrib, htotal]
  have hby := Finset.sum_range_by_parts (padded w) d n
  simp only [smul_eq_mul, hzero, mul_zero, zero_sub] at hby
  have hnonpos : (∑ i ∈ Finset.range (n-1),
      (padded w (i+1)-padded w i) * (∑ j ∈ Finset.range (i+1), d j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hi0 : i < n := by omega
    have hi1 : i+1 < n := by omega
    have hdiff : padded w (i+1) - padded w i ≤ 0 := by
      simp only [padded, dite_eq_left hi0, dite_eq_left hi1, sub_nonpos]
      exact hw (show (⟨i,hi0⟩ : Fin n) ≤ ⟨i+1,hi1⟩ from Nat.le_succ i)
    have hprefix := hp ⟨i, hi0⟩
    rw [prefix_range, prefix_range] at hprefix
    have hpre : 0 ≤ ∑ j ∈ Finset.range (i+1), d j := by
      simpa only [d, Finset.sum_sub_distrib, sub_nonneg] using hprefix
    exact mul_nonpos_of_nonpos_of_nonneg hdiff hpre
  have hpos : 0 ≤ ∑ i ∈ Finset.range n, padded w i * d i :=
    hby.symm ▸ neg_nonneg.mpr hnonpos
  rw [← Fin.sum_univ_eq_sum_range (fun i => padded w i * d i)] at hpos
  simpa [d, padded, mul_sub, Finset.sum_sub_distrib, sub_nonneg] using hpos

private theorem mem_perm_hull_of_prefix {n : ℕ} (x y : Fin n → ℝ)
    (hx : Antitone x) (htotal : ∑ i, x i = ∑ i, y i)
    (hp : ∀ k : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), x i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ k), y i) :
    x ∈ convexHull ℝ (Set.range (fun σ : Equiv.Perm (Fin n) => y ∘ σ)) := by
  classical
  let s := Set.range (fun σ : Equiv.Perm (Fin n) => y ∘ σ)
  have hs : IsClosed (convexHull ℝ s) := ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  by_contra h
  obtain ⟨f, c, hlow, hhigh⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ s) hs h
  let a (i : Fin n) := f (Pi.single i (1:ℝ))
  have ha (z : Fin n → ℝ) : f z = ∑ i, a i * z i := by
    have hsingle (i : Fin n) : Pi.single i (z i) = z i • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hj : j=i <;> simp [hj]
    calc
      _ = f (∑ i, Pi.single i (z i)) := congrArg f (Finset.univ_sum_single z).symm
      _ = _ := by simp only [map_sum, hsingle, map_smul, smul_eq_mul, a, mul_comm (z _)]
  let σ := Tuple.sortDesc a
  let w := a ∘ σ
  have hw : Antitone w := Tuple.antitone_sortDesc a
  have hmono : Monovary w x := by
    intro i j hij
    exact hw (le_of_not_ge (fun hji => (not_lt_of_ge (hx hji)) hij))
  have hcomp : (∑ i, a i * x i) ≤ ∑ i, w i * x i := by
    have hσ := hmono.sum_mul_comp_perm_le_sum_mul (σ := σ)
    have hre := Equiv.sum_comp σ (fun i => a i * x i)
    exact hre ▸ hσ
  have hnext := crowdsharp_prefix_implies_sorted_dot x y w hw htotal hp
  have hlast : (∑ i, w i * y i) = f (y ∘ σ.symm) := by
    rw [ha]
    simpa [w, Function.comp_def] using
      (Equiv.sum_comp σ (fun i => a i * y (σ.symm i)))
  have hz : y ∘ σ.symm ∈ convexHull ℝ s := subset_convexHull ℝ s ⟨σ.symm, rfl⟩
  rw [← ha] at hcomp
  exact (not_lt_of_ge (hcomp.trans (hnext.trans_eq hlast))) ((hlow _ hz).trans hhigh)

theorem majorization_implies_ds_ok :
    HlpMajorizationDag.Specs.MajorizationImpliesDoublyStochasticWitnessSpec := by
  classical
  intro n x y hm htotal hprefix
  have hx : Antitone x := fun _ _ hij => (hm _ _ hij).1

  obtain ⟨ι, inst, w, z, hw, hsum, hz, hcombo⟩ :=
    mem_convexHull_iff_exists_fintype.mp (mem_perm_hull_of_prefix x y hx htotal hprefix)
  choose σ hσ using hz
  let M (i j : Fin n) := ∑ k : ι, if σ k i = j then w k else 0
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg (fun k _ => by split <;> simp [hw])
  · intro i
    dsimp [M]
    rw [Finset.sum_comm]
    simpa [eq_comm] using hsum
  · intro j
    dsimp [M]
    rw [Finset.sum_comm]
    have hcol (k : ι) : (∑ i : Fin n, if σ k i = j then w k else 0) = w k := by
      rw [Equiv.sum_comp (σ k) (fun i => if i = j then w k else 0)]
      simp
    simpa [hcol] using hsum
  · intro i
    have hval := congrFun hcombo i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hσ, Function.comp_apply] at hval
    rw [← hval]
    simp only [M, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul, eq_comm]

end HlpMajorizationDag.MajorizationImpliesDoublyStochasticWitness
