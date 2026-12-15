/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ramanujan_partition_mod5_congruence_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ramanujan_partition_mod5_congruence_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ramanujan-partition-mod5-congruence`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ramanujan-partition-mod5-congruence/ (exclude .lake/) -/

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith

/-
Copyright Meta Platforms, Inc. and affiliates.
Apache-2.0 proof from https://github.com/facebookresearch/atlas-lean/tree/8e7cc22d71f59e1fee0171fb89e999c6a826e5f9
Combined dependent source modules and retained the modulo-five endpoint for CrowdSharp.
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


section
open scoped BigOperators
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

/-- **The partition function.** For a natural number $n$, $p(n)$ is the number of partitions of
$n$, that is, of ways of writing $n$ as a sum of positive integers, disregarding order.

Source: https://en.wikipedia.org/wiki/Pentagonal_number_theorem
("Pentagonal number theorem", statement `pentagonal-s1`). -/
def partitionFunction (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- **The partition number of zero.** Let $p(n)$ be the number of partitions of $n$. Then
$p(0) = 1$: the only partition of $0$ is the empty one. -/
@[simp]
theorem partitionFunction_zero : partitionFunction 0 = 1 :=
  Fintype.card_unique

/-- **The partition number of one.** Let $p(n)$ be the number of partitions of $n$. Then
$p(1) = 1$: the only partition of $1$ is $1$ itself. -/
@[simp]
theorem partitionFunction_one : partitionFunction 1 = 1 :=
  Fintype.card_unique

private theorem pentagonal_zero : pentagonal 0 = 0 := by simp [pentagonal_def]

private theorem genFun_one_coeff (n : ℕ) :
    (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff n = ((partitionFunction n : ℕ) : ℤ) := by
  rw [Nat.Partition.coeff_genFun]
  simp only [Finsupp.prod_fun_one]
  unfold partitionFunction
  rw [Finset.sum_const, Finset.card_univ]
  simp

/-- **Partition generating function with unit weights.** Let $p(n)$ be the number of partitions
of $n$. Over the integers, $\sum_{n \ge 0} p(n)\, x^n$ equals the weighted partition generating
function $\sum_{n \ge 0} \sum_{\lambda} \prod_{i} f(i, c_i(\lambda))\, x^n$ with all weights
$f(i, c) = 1$, where $\lambda$ runs over the partitions of $n$, $i$ over the distinct parts of
$\lambda$, and $c_i(\lambda)$ is the number of times $i$ occurs in $\lambda$. -/
theorem mk_partitionFunction_eq_genFun :
    PowerSeries.mk (fun n => ((partitionFunction n : ℕ) : ℤ))
      = Nat.Partition.genFun (fun _ _ => (1 : ℤ)) := by
  ext n
  rw [genFun_one_coeff]
  simp

private theorem factor_rewrite (i : ℕ) :
    (1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)) =
      ∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) := by
  have hs : Summable (fun j : ℕ => (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j)) := by
    have h : Summable (fun j : ℕ => ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) ^ j) := by
      apply PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
      simp
    simpa [pow_mul] using h
  have h2 := hs.tsum_eq_zero_add
  simp only [Nat.mul_zero, pow_zero] at h2
  rw [h2]
  congr 1
  apply tsum_congr
  intro j
  rw [one_smul]

private theorem factor_mul (i : ℕ) :
    (∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 1 := by
  have h : (∑' j : ℕ, ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) ^ j) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 1 := by
    apply PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    simp
  simpa [pow_mul] using h

/-- **Euler's identity for the partition generating function.** Let $p(n)$ be the number of
partitions of $n$. Over the integers,
$\left(\sum_{n \ge 0} p(n)\, x^n\right) \cdot \sum_{k \in \mathbb{Z}} (-1)^k x^{k(3k-1)/2} = 1$.
By the pentagonal number theorem the second factor equals $\prod_{i \ge 1} (1 - x^i)$. -/
theorem mk_partitionFunction_mul_pentagonalSeries :
    PowerSeries.mk (fun n => ((partitionFunction n : ℕ) : ℤ)) *
      PowerSeries.pentagonalSeries ℤ = 1 := by
  have hP : PowerSeries.mk (fun n => ((partitionFunction n : ℕ) : ℤ)) =
      ∏' i : ℕ, ((1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) := by
    rw [mk_partitionFunction_eq_genFun]
    exact Nat.Partition.genFun_eq_tprod (fun _ _ => (1 : ℤ))
  have hS : PowerSeries.pentagonalSeries ℤ =
      ∏' i : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) :=
    (PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ).symm
  have hmult1 : Multipliable (fun i : ℕ => ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) :=
    (Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))).multipliable
  have hmult2 : Multipliable (fun i : ℕ => (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) :=
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ).multipliable
  have hterm : ∀ i : ℕ, ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 1 := by
    intro i
    rw [factor_rewrite, factor_mul]
  have h1 : (∏' i : ℕ, ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) = 1 := by
    rw [tprod_congr hterm, tprod_one]
  have hprod : (∏' i : ℕ, ((1 : PowerSeries ℤ) +
      ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) =
      (∏' i : ℕ, ((1 : PowerSeries ℤ) +
        ∑' j : ℕ, (1 : ℤ) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))) *
      (∏' i : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) :=
    Multipliable.tprod_mul hmult1 hmult2
  rw [hP, hS, ← hprod, h1]

private theorem filter_one_eq_erase (n : ℕ) :
    Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1))
      = (Finset.range (n + 1)).erase 0 := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
  omega

private theorem natAbs_le_pentagonal (j : ℤ) (hj : j ≠ 0) :
    (j.natAbs : ℤ) ≤ (pentagonal j : ℤ) := by
  have h2 := two_mul_natCast_pentagonal j
  rw [Int.natCast_natAbs]
  rcases lt_or_gt_of_ne hj with h | h
  · rw [abs_of_neg h]
    have h1 : (0 : ℤ) ≤ -j := by omega
    have h2' : (0 : ℤ) ≤ -3 * j - 1 := by omega
    nlinarith [mul_nonneg h1 h2', h2]
  · rw [abs_of_pos h]
    have h1 : (0 : ℤ) ≤ j := by omega
    have h2' : (0 : ℤ) ≤ 3 * j - 3 := by omega
    nlinarith [mul_nonneg h1 h2', h2]

private theorem mem_s0 (n : ℕ) (j : ℤ) (hj : pentagonal j ≤ n) :
    j ∈ (Finset.image (fun m : ℕ => (m : ℤ))
        (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
      ∪ (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1))) := by
  by_cases hj0 : j = 0
  · subst hj0
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), by simp⟩
  · have hle : j.natAbs ≤ n := by
      have h1 := natAbs_le_pentagonal j hj0
      have h2 : ((pentagonal j : ℕ) : ℤ) ≤ (n : ℕ) := by exact_mod_cast hj
      exact_mod_cast le_trans h1 h2
    have hm1 : 1 ≤ j.natAbs := Int.natAbs_pos.mpr hj0
    have hmM : j.natAbs ∈ Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1)) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hm1⟩
    have hmR : j.natAbs ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rcases le_total 0 j with hle0 | hle0
    · have hjm : ((j.natAbs : ℕ) : ℤ) = j := by
        rw [Int.natCast_natAbs, abs_of_nonneg hle0]
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j.natAbs, hmM, hjm⟩
    · have hjm : ((j.natAbs : ℕ) : ℤ) = -j := by
        rw [Int.natCast_natAbs, abs_of_nonpos hle0]
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨j.natAbs, hmR, ?_⟩
      rw [hjm, neg_neg]

private theorem sum_range_conv (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (n + 1), (PowerSeries.pentagonalSeries ℤ).coeff k * f k
      = ∑ j ∈ Finset.filter (fun j : ℤ => pentagonal j ≤ n)
          ((Finset.image (fun m : ℕ => (m : ℤ))
              (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
            ∪ (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1)))),
          ((j.negOnePow : ℤ) * f (pentagonal j)) := by
  have himg_sub : Finset.image pentagonal (Finset.filter (fun j : ℤ => pentagonal j ≤ n)
      ((Finset.image (fun m : ℕ => (m : ℤ)) (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
        ∪ (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1)))))
      ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨j, hjf, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have h := (Finset.mem_filter.mp hjf).2; omega)
  have hvan : ∀ k ∈ Finset.range (n + 1),
      k ∉ Finset.image pentagonal (Finset.filter (fun j : ℤ => pentagonal j ≤ n)
        ((Finset.image (fun m : ℕ => (m : ℤ))
            (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
          ∪ (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1)))))
      → (PowerSeries.pentagonalSeries ℤ).coeff k * f k = 0 := by
    intro k hk hkm
    suffices h : (PowerSeries.pentagonalSeries ℤ).coeff k = 0 by rw [h, zero_mul]
    apply PowerSeries.coeff_pentagonalSeries_eq_zero
    rintro ⟨j, rfl⟩
    apply hkm
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · apply mem_s0
      have h : pentagonal j < n + 1 := Finset.mem_range.mp hk
      omega
    · have h : pentagonal j < n + 1 := Finset.mem_range.mp hk
      omega
  trans ∑ k ∈ Finset.image pentagonal (Finset.filter (fun j : ℤ => pentagonal j ≤ n)
      ((Finset.image (fun m : ℕ => (m : ℤ)) (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
        ∪ (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1))))),
      (PowerSeries.pentagonalSeries ℤ).coeff k * f k
  · exact (Finset.sum_subset himg_sub hvan).symm
  · rw [Finset.sum_image (fun _ _ _ _ h => pentagonal_injective h)]
    apply Finset.sum_congr rfl
    intro j _
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp only [Int.cast_id]

private theorem sum_s0_split (n : ℕ) (F : ℤ → ℤ) :
    ∑ j ∈ Finset.filter (fun j : ℤ => pentagonal j ≤ n)
        ((Finset.image (fun m : ℕ => (m : ℤ))
            (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
          ∪ (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1)))),
        F j
    = (∑ m ∈ Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1)),
        (if pentagonal (m : ℤ) ≤ n then F (m : ℤ) else 0))
      + F 0
      + (∑ m ∈ Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1)),
        (if pentagonal (-(m : ℤ)) ≤ n then F (-(m : ℤ)) else 0)) := by
  have hdisj : Disjoint
      (Finset.image (fun m : ℕ => (m : ℤ)) (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))))
      (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1))) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨m, hmM, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨m', _, hm'⟩ := Finset.mem_image.mp hxB
    have hm1 : 1 ≤ m := (Finset.mem_filter.mp hmM).2
    omega
  have hdisjF : Disjoint
      (Finset.filter (fun j : ℤ => pentagonal j ≤ n)
        (Finset.image (fun m : ℕ => (m : ℤ))
            (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1)))))
      (Finset.filter (fun j : ℤ => pentagonal j ≤ n)
        (Finset.image (fun m : ℕ => (-(m : ℤ))) (Finset.range (n + 1)))) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj
        (Finset.mem_of_subset (Finset.filter_subset _ _) hx1)
        (Finset.mem_of_subset (Finset.filter_subset _ _) hx2)
  rw [Finset.filter_union, Finset.sum_union hdisjF,
    Finset.filter_image (f := fun m : ℕ => (m : ℤ)),
    Finset.filter_image (f := fun m : ℕ => (-(m : ℤ)))]
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
    Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_injective h)),
    ← Finset.sum_filter, ← Finset.sum_filter]
  have hq0 : pentagonal (-(((0 : ℕ)) : ℤ)) ≤ n := by simp [pentagonal_zero]
  have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have h0mem :
      (0 : ℕ) ∈ Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n) (Finset.range (n + 1)) :=
    Finset.mem_filter.mpr ⟨h0, hq0⟩
  have he : F (-(((0 : ℕ)) : ℤ))
      + ∑ x ∈ (Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n)
          (Finset.range (n + 1))).erase 0,
        F (-(x : ℤ))
      = ∑ x ∈ Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n) (Finset.range (n + 1)),
        F (-(x : ℤ)) :=
    Finset.add_sum_erase _ (fun x : ℕ => F (-(x : ℤ))) h0mem
  have herase1 :
      (Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n) (Finset.range (n + 1))).erase 0
      = Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n)
        ((Finset.range (n + 1)).erase 0) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  have herase2 :
      Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n) ((Finset.range (n + 1)).erase 0)
      = Finset.filter (fun m : ℕ => pentagonal (-(m : ℤ)) ≤ n)
        (Finset.filter (fun m => 1 ≤ m) (Finset.range (n + 1))) := by
    rw [filter_one_eq_erase n]
  have hG0 : F (-(((0 : ℕ)) : ℤ)) = F 0 := by simp
  rw [← he, herase1, herase2, hG0]
  rw [add_assoc]

private theorem reflect_help (n : ℕ) (S P : ℕ → ℤ) :
    (∑ k ∈ Finset.range (n + 1), S (n - k) * P k)
      = (∑ k ∈ Finset.range (n + 1), S k * P (n - k)) := by
  have hr := Finset.sum_range_reflect (fun j => S j * P (n - j)) (n + 1)
  beta_reduce at hr
  rw [← hr]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : k < n + 1 := Finset.mem_range.mp hk
  have e1 : n + 1 - 1 - k = n - k := by omega
  have e2 : n - (n + 1 - 1 - k) = k := by omega
  rw [e2, e1]

private theorem coeff_conv (n : ℕ) :
    (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ)) *
      PowerSeries.pentagonalSeries ℤ).coeff n
    = ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.pentagonalSeries ℤ).coeff k
          * (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ))).coeff (n - k) := by
  have h1 : (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ)) *
        PowerSeries.pentagonalSeries ℤ).coeff n
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.pentagonalSeries ℤ).coeff ij.2
          * (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ))).coeff ij.1 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij _
    rw [mul_comm]
  have h2 := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (PowerSeries.pentagonalSeries ℤ).coeff b
      * (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ))).coeff a) n
  have h3 : Finset.range n.succ = Finset.range (n + 1) := by
    congr 1
  rw [h1]
  rw [h3] at h2
  exact h2.trans (reflect_help n (fun k => (PowerSeries.pentagonalSeries ℤ).coeff k)
    (fun k => (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ))).coeff k))

private theorem pow_neg_one_succ (m : ℕ) (X : ℤ) :
    (-1 : ℤ) ^ (m + 1) * X = -((m : ℤ).negOnePow * X) := by
  have hnegpow : (m : ℤ).negOnePow = (-1 : ℤ) ^ m := Int.coe_negOnePow_natCast m
  rw [pow_succ, ← hnegpow, mul_neg, mul_one, neg_mul]

private theorem negOnePow_neg_coe (m : ℕ) :
    ((-(m : ℤ)).negOnePow : ℤ) = ((m : ℤ).negOnePow : ℤ) := by
  rw [Int.negOnePow_neg]

/-- For an index map `j : ℕ → ℤ` with `((j m).negOnePow : ℤ) = ((m : ℤ).negOnePow : ℤ)` for every
`m : ℕ`, the sum over `S` of `(-1)^(m+1) * (if g(j m) ≤ n then p(n - g(j m)) else 0)` equals
minus the sum over `S` of `if g(j m) ≤ n then (j m).negOnePow * p(n - g(j m)) else 0`, where `g`
is `pentagonal` and `p` is `partitionFunction`. -/
private theorem signed_ite_sum (n : ℕ) (S : Finset ℕ) (j : ℕ → ℤ)
    (hj : ∀ m, ((j m).negOnePow : ℤ) = ((m : ℤ).negOnePow : ℤ)) :
    ∑ m ∈ S, (-1 : ℤ) ^ (m + 1) *
        (if pentagonal (j m) ≤ n then (partitionFunction (n - pentagonal (j m)) : ℤ) else 0)
      = -∑ m ∈ S, (if pentagonal (j m) ≤ n
          then ((j m).negOnePow : ℤ) * ((partitionFunction (n - pentagonal (j m)) : ℕ) : ℤ)
          else 0) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : pentagonal (j m) ≤ n
  · rw [ite_eq_left h, ite_eq_left h, pow_neg_one_succ, hj]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, neg_zero]

/-- **Euler's pentagonal recurrence for the partition function.** Let $p(n)$ be the number of
partitions of $n$, and for an integer $k$ let $g(k) = k(3k - 1)/2$ be the generalized pentagonal
number of $k$. For every natural number $n \ge 1$,
$p(n) = \sum_{k} (-1)^{k+1}\, p(n - g(k))$, where the sum runs over the nonzero integers $k$
with $g(k) \le n$.

Proves `Wanted` entry `pentagonal_number_theorem`.

Source: https://en.wikipedia.org/wiki/Pentagonal_number_theorem
("Pentagonal number theorem", statement `pentagonal-s1`). -/
theorem pentagonal_number_theorem (n : ℕ) (hn : 1 ≤ n) :
    (partitionFunction n : ℤ) =
      ∑ m ∈ Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)),
        (((-1 : ℤ) ^ (m + 1) *
          (if pentagonal (m : ℤ) ≤ n
            then (partitionFunction (n - pentagonal (m : ℤ)) : ℤ)
            else 0)) +
          ((-1 : ℤ) ^ (m + 1) *
            (if pentagonal (-(m : ℤ)) ≤ n
              then (partitionFunction (n - pentagonal (-(m : ℤ))) : ℤ)
              else 0))) := by
  have hprod := mk_partitionFunction_mul_pentagonalSeries
  have h0 : (PowerSeries.mk (fun j => ((partitionFunction j : ℕ) : ℤ)) *
      PowerSeries.pentagonalSeries ℤ).coeff n = 0 := by
    rw [hprod, PowerSeries.coeff_one, ite_eq_right (by omega)]
  rw [coeff_conv] at h0
  simp only [PowerSeries.coeff_mk] at h0
  have e2 := sum_range_conv n (fun l => ((partitionFunction (n - l) : ℕ) : ℤ))
  have e3 := sum_s0_split n
    (fun j => ((j.negOnePow : ℤ)) * ((partitionFunction (n - pentagonal j) : ℕ) : ℤ))
  beta_reduce at e2
  rw [e2, e3] at h0
  have hF0 : (((0:ℤ).negOnePow : ℤ)) * ((partitionFunction (n - pentagonal 0) : ℕ) : ℤ)
      = ((partitionFunction n : ℕ) : ℤ) := by
    rw [pentagonal_zero, Nat.sub_zero, Int.negOnePow_zero]
    simp
  have hAeq := signed_ite_sum n (Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)))
    (fun m => (m : ℤ)) (fun _ => rfl)
  have hBeq := signed_ite_sum n (Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)))
    (fun m => -(m : ℤ)) negOnePow_neg_coe
  have hRHS : ∑ m ∈ Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)),
        (((-1 : ℤ) ^ (m + 1) *
          (if pentagonal (m : ℤ) ≤ n
            then (partitionFunction (n - pentagonal (m : ℤ)) : ℤ)
            else 0)) +
          ((-1 : ℤ) ^ (m + 1) *
            (if pentagonal (-(m : ℤ)) ≤ n
              then (partitionFunction (n - pentagonal (-(m : ℤ))) : ℤ)
              else 0)))
      = (∑ m ∈ Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)),
        (((-1 : ℤ) ^ (m + 1)) *
          (if pentagonal (m : ℤ) ≤ n
            then (partitionFunction (n - pentagonal (m : ℤ)) : ℤ)
            else 0)))
        + (∑ m ∈ Finset.filter (fun m : ℕ => 1 ≤ m) (Finset.range (n + 1)),
        (((-1 : ℤ) ^ (m + 1)) *
          (if pentagonal (-(m : ℤ)) ≤ n
            then (partitionFunction (n - pentagonal (-(m : ℤ))) : ℤ)
            else 0))) :=
    Finset.sum_add_distrib
  rw [hRHS, hAeq, hBeq]
  omega

end MetaMathlibExt
end

section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


section
section
/-!
# Gaussian binomial coefficients and finite q-Pochhammer symbols

Shared finite q-series layer: the Gaussian binomial coefficient `gaussBinom`,
defined by the Pascal recursion in `M`, the finite q-Pochhammer symbol
`qPochFin`, and the product formula relating them.
-/

namespace MathlibExt

/-- **Gaussian binomial coefficient.** Let $R$ be a semiring and $Q \in R$. For natural numbers
$M$ and $k$, the Gaussian binomial coefficient $\binom{M}{k}_Q \in R$ is defined recursively by
$\binom{M}{0}_Q = 1$, $\binom{0}{k+1}_Q = 0$ and
$\binom{M+1}{k+1}_Q = \binom{M}{k}_Q + Q^{k+1} \binom{M}{k+1}_Q$. -/
def gaussBinom {R : Type*} [Semiring R] (Q : R) (M : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 =>
      match M with
      | 0 => 0
      | M + 1 => gaussBinom Q M k + Q ^ (k + 1) * gaussBinom Q M (k + 1)

/-- **Gaussian binomial coefficients with $k = 0$.** Let $R$ be a semiring and $Q \in R$. For
every natural number $M$, the Gaussian binomial coefficient $\binom{M}{0}_Q$ equals $1$. -/
@[simp]
theorem gaussBinom_zero_right {R : Type*} [Semiring R] (Q : R) (M : ℕ) :
    gaussBinom Q M 0 = 1 := by
  simp [gaussBinom]

/-- **Gaussian binomial coefficients with $M = 0$.** Let $R$ be a semiring and $Q \in R$. For
every natural number $k$, the Gaussian binomial coefficient $\binom{0}{k+1}_Q$ equals $0$. -/
@[simp]
theorem gaussBinom_zero_succ {R : Type*} [Semiring R] (Q : R) (k : ℕ) :
    gaussBinom Q 0 (k + 1) = 0 := by
  simp [gaussBinom]

/-- **$Q$-Pascal recursion for Gaussian binomial coefficients.** Let $R$ be a semiring and
$Q \in R$. For all natural numbers $M$ and $k$, the Gaussian binomial coefficients satisfy
$\binom{M+1}{k+1}_Q = \binom{M}{k}_Q + Q^{k+1} \binom{M}{k+1}_Q$. -/
theorem gaussBinom_succ_succ {R : Type*} [Semiring R] (Q : R)
    (M k : ℕ) :
    gaussBinom Q (M + 1) (k + 1)
      = gaussBinom Q M k + Q ^ (k + 1) * gaussBinom Q M (k + 1) := by
  simp [gaussBinom]

/-- **Gaussian binomial coefficients vanish when $k > M$.** Let $R$ be a semiring and $Q \in R$.
For natural numbers $M$ and $k$ with $M < k$, the Gaussian binomial coefficient $\binom{M}{k}_Q$
is $0$. -/
theorem gaussBinom_eq_zero_of_lt {R : Type*} [Semiring R] (Q : R)
    (M k : ℕ) (h : M < k) : gaussBinom Q M k = 0 := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => exact gaussBinom_zero_succ Q k
  | succ M ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [gaussBinom_succ_succ, ih k (by omega), ih (k + 1) (by omega)]
          simp

/-- **Diagonal Gaussian binomial coefficients.** Let $R$ be a semiring and $Q \in R$. For every
natural number $M$, the Gaussian binomial coefficient $\binom{M}{M}_Q$ equals $1$. -/
@[simp]
theorem gaussBinom_self {R : Type*} [Semiring R] (Q : R) (M : ℕ) :
    gaussBinom Q M M = 1 := by
  induction M with
  | zero => exact gaussBinom_zero_right Q 0
  | succ M ih =>
      rw [gaussBinom_succ_succ, ih,
        gaussBinom_eq_zero_of_lt Q M (M + 1) (Nat.lt_succ_self M)]
      simp

/-- **Finite $Q$-Pochhammer symbol.** Let $R$ be a commutative ring and $Q \in R$. For a natural
number $m$, the finite $Q$-Pochhammer symbol $P_Q(m) \in R$ is the product
$\prod_{i < m} (1 - Q^{i+1})$ of $1 - Q^{i+1}$ over the natural numbers $i < m$. -/
def qPochFin {R : Type*} [CommRing R] (Q : R) (m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - Q ^ (i + 1))

/-- **The finite $Q$-Pochhammer symbol at $0$.** Let $R$ be a commutative ring and $Q \in R$. The
finite $Q$-Pochhammer symbol $P_Q(m) = \prod_{i < m} (1 - Q^{i+1})$, the product running over the
natural numbers $i < m$, satisfies $P_Q(0) = 1$. -/
@[simp]
theorem qPochFin_zero {R : Type*} [CommRing R] (Q : R) :
    qPochFin Q 0 = 1 := by
  simp [qPochFin]

/-- **Recursion for the finite $Q$-Pochhammer symbol.** Let $R$ be a commutative ring and
$Q \in R$, and write $P_Q(m) = \prod_{i < m} (1 - Q^{i+1})$ for the finite $Q$-Pochhammer symbol,
the product running over the natural numbers $i < m$. For every natural number $m$,
$P_Q(m+1) = P_Q(m) \, (1 - Q^{m+1})$. -/
theorem qPochFin_succ {R : Type*} [CommRing R] (Q : R) (m : ℕ) :
    qPochFin Q (m + 1) = qPochFin Q m * (1 - Q ^ (m + 1)) := by
  simp [qPochFin, Finset.prod_range_succ]

/-- **Product formula for Gaussian binomial coefficients.** Let $R$ be a commutative ring and
$Q \in R$, and write $P_Q(m) = \prod_{i < m} (1 - Q^{i+1})$ for the finite $Q$-Pochhammer symbol,
the product running over the natural numbers $i < m$. For natural numbers $k \le M$, the Gaussian
binomial coefficient satisfies $\binom{M}{k}_Q \, P_Q(k) \, P_Q(M - k) = P_Q(M)$. -/
theorem gaussBinom_mul_qPochFin_mul_qPochFin {R : Type*}
    [CommRing R] (Q : R) (M k : ℕ) (h : k ≤ M) :
    gaussBinom Q M k * qPochFin Q k * qPochFin Q (M - k)
      = qPochFin Q M := by
  induction M generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      simp
  | succ M ih =>
      cases k with
      | zero =>
          simp
      | succ k =>
          by_cases hjk : k = M
          · rw [hjk]
            rw [gaussBinom_self]
            have hsub0 : M + 1 - (M + 1) = 0 := by omega
            rw [hsub0]
            simp
          · have h1 : k ≤ M := by omega
            have h2 : k + 1 ≤ M := by omega
            have hsub : M + 1 - (k + 1) = M - k := by omega
            rw [hsub, gaussBinom_succ_succ]
            have hPk : qPochFin Q (k + 1)
                = qPochFin Q k * (1 - Q ^ (k + 1)) :=
              qPochFin_succ Q k
            have hMj : M - k = (M - (k + 1)) + 1 := by omega
            have hMj' : (M - (k + 1)) + 1 = M - k := by omega
            have hPm : qPochFin Q (M - k)
                = qPochFin Q (M - (k + 1)) * (1 - Q ^ (M - k)) := by
              conv_lhs => rw [hMj]
              rw [qPochFin_succ, hMj']
            have hQ : Q ^ (M + 1) = Q ^ (k + 1) * Q ^ (M - k) := by
              rw [← pow_add]
              congr 1
              omega
            have ih1 := ih k h1
            have ih2 := ih (k + 1) h2
            have e1 : gaussBinom Q M k * qPochFin Q (k + 1)
                * qPochFin Q (M - k)
                = (1 - Q ^ (k + 1)) * qPochFin Q M := by
              rw [hPk]
              have hexp : gaussBinom Q M k
                    * (qPochFin Q k * (1 - Q ^ (k + 1)))
                    * qPochFin Q (M - k)
                  = (1 - Q ^ (k + 1))
                    * (gaussBinom Q M k * qPochFin Q k
                      * qPochFin Q (M - k)) := by
                ring
              rw [hexp, ih1]
            have e2 : gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                * qPochFin Q (M - k)
                = (1 - Q ^ (M - k)) * qPochFin Q M := by
              rw [hPm]
              have hexp : gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                    * (qPochFin Q (M - (k + 1)) * (1 - Q ^ (M - k)))
                  = (1 - Q ^ (M - k))
                    * (gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                      * qPochFin Q (M - (k + 1))) := by
                ring
              rw [hexp, ih2]
            have hPM : qPochFin Q (M + 1)
                = qPochFin Q M * (1 - Q ^ (M + 1)) :=
              qPochFin_succ Q M
            have hexpand : (gaussBinom Q M k + Q ^ (k + 1)
                  * gaussBinom Q M (k + 1)) * qPochFin Q (k + 1)
                  * qPochFin Q (M - k)
                = gaussBinom Q M k * qPochFin Q (k + 1)
                    * qPochFin Q (M - k)
                  + Q ^ (k + 1) * (gaussBinom Q M (k + 1)
                    * qPochFin Q (k + 1) * qPochFin Q (M - k)) := by
              ring
            rw [hexpand, e1, e2, hPM, hQ]
            ring

end MathlibExt

end
end

section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


section
section
/-!
# Ramanujan's partition congruences

Source: Hartosh Singh Bal and Gaurav Bhatnagar, "Glaisher's Divisors and
Infinite Products", Journal of Integer Sequences 27 (2024), Article 24.1.6,
proposition at lines 801–804.
Live TeX: https://cs.uwaterloo.ca/journals/JIS/VOL27/Bhatnagar/bhat4.tex

The source proposition is Ramanujan's partition congruence `p(5m + 4) ≡ 0`
(mod 5), where `p(n)` is the number of unordered integer partitions of `n`.
It holds also at `m = 0`, so quantifying over all `m : ℕ` is faithful.
It also proves the mod-7 congruence `p(7m + 5) ≡ 0` (mod 7), following
S. Ramanujan, "Some properties of p(n), the number of partitions of n",
Proceedings of the Cambridge Philosophical Society 19 (1919), 207–210.
-/

namespace MetaMathlibExt
open MathlibExt

private theorem map_gaussBinom {R S : Type*} [CommRing R] [CommRing S]
    (Q : R) (f : R →+* S) (M k : ℕ) :
    f (gaussBinom Q M k) = gaussBinom (f Q) M k := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => simp [map_one]
      | succ k => simp [map_zero]
  | succ M ih =>
      cases k with
      | zero => simp [map_one]
      | succ k =>
          rw [gaussBinom_succ_succ, gaussBinom_succ_succ, map_add, map_mul,
            map_pow, ih, ih]

/-- Rothe's finite q-binomial theorem. -/
private theorem prod_one_add_mul_pow_eq_sum_gaussBinom {R : Type*}
    [CommRing R] (Q x : R) (M : ℕ) :
    ∏ j ∈ Finset.range M, (1 + x * Q ^ j)
      = ∑ k ∈ Finset.range (M + 1),
        gaussBinom Q M k * Q ^ (k.choose 2) * x ^ k := by
  induction M generalizing x with
  | zero =>
      have hc0 : (0 : ℕ).choose 2 = 0 := by decide
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.prod_range_zero,
        Finset.sum_range_one, gaussBinom_zero_right, hc0]
      simp
  | succ M ih =>
      have hchoose : ∀ k : ℕ, k.choose 2 + k = (k + 1).choose 2 := by
        intro k
        have h := Nat.choose_succ_succ' k 1
        rw [Nat.choose_one_right] at h
        have h2 : (1 : ℕ) + 1 = 2 := rfl
        rw [h2] at h
        omega
      have hterm : ∀ k : ℕ, gaussBinom Q M k * Q ^ (k.choose 2)
            * (x * Q) ^ k
          = gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k := by
        intro k
        have hQQ : Q ^ (k.choose 2) * Q ^ k = Q ^ ((k + 1).choose 2) := by
          rw [← pow_add, hchoose k]
        calc gaussBinom Q M k * Q ^ (k.choose 2) * (x * Q) ^ k
            = (Q ^ (k.choose 2) * Q ^ k)
              * (gaussBinom Q M k * x ^ k) := by
                rw [mul_pow]
                ring
          _ = gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k := by
                rw [hQQ]
                ring
      have hterm2 : ∀ k : ℕ, gaussBinom Q (M + 1) (k + 1)
            * Q ^ ((k + 1).choose 2) * x ^ (k + 1)
          = x * (gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
            + gaussBinom Q M (k + 1) * Q ^ ((k + 1 + 1).choose 2)
              * x ^ (k + 1) := by
        intro k
        rw [gaussBinom_succ_succ]
        have hQQ2 : Q ^ (k + 1) * Q ^ ((k + 1).choose 2)
            = Q ^ ((k + 1 + 1).choose 2) := by
          rw [← pow_add]
          congr 1
          have h := hchoose (k + 1)
          omega
        rw [pow_succ' x k, ← hQQ2]
        ring
      set S : R := ∑ k ∈ Finset.range (M + 1),
        gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k with hS
      set T : R := ∑ k ∈ Finset.range (M + 1),
        gaussBinom Q M (k + 1) * Q ^ ((k + 1 + 1).choose 2) * x ^ (k + 1)
        with hT
      have hLHS : ∏ j ∈ Finset.range (M + 1), (1 + x * Q ^ j)
          = S * (1 + x) := by
        rw [Finset.prod_range_succ']
        have hprod : (∏ k ∈ Finset.range M, (1 + x * Q ^ (k + 1)))
            = ∑ k ∈ Finset.range (M + 1),
              gaussBinom Q M k * Q ^ (k.choose 2) * (x * Q) ^ k := by
          rw [← ih (x * Q)]
          apply Finset.prod_congr rfl
          intro j _
          rw [pow_succ']
          ring
        rw [hprod]
        have hsum : (∑ k ∈ Finset.range (M + 1),
            gaussBinom Q M k * Q ^ (k.choose 2) * (x * Q) ^ k) = S :=
          Finset.sum_congr rfl (fun k _ => hterm k)
        rw [hsum]
        simp
      have hRHS : ∑ k ∈ Finset.range (M + 1 + 1),
            gaussBinom Q (M + 1) k * Q ^ (k.choose 2) * x ^ k
          = (x * S + T) + 1 := by
        rw [Finset.sum_range_succ']
        have h0 : gaussBinom Q (M + 1) 0 * Q ^ ((0 : ℕ).choose 2)
            * x ^ (0 : ℕ) = 1 := by
          have hc0 : (0 : ℕ).choose 2 = 0 := by decide
          rw [gaussBinom_zero_right, hc0]
          simp
        have hrest : (∑ k ∈ Finset.range (M + 1),
            gaussBinom Q (M + 1) (k + 1) * Q ^ ((k + 1).choose 2)
              * x ^ (k + 1)) = x * S + T := by
          have hcongr : (∑ k ∈ Finset.range (M + 1),
              gaussBinom Q (M + 1) (k + 1) * Q ^ ((k + 1).choose 2)
                * x ^ (k + 1))
              = ∑ k ∈ Finset.range (M + 1),
                (x * (gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
                  + gaussBinom Q M (k + 1)
                    * Q ^ ((k + 1 + 1).choose 2) * x ^ (k + 1)) :=
            Finset.sum_congr rfl (fun k _ => hterm2 k)
          rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS,
            ← hT]
        rw [hrest, h0]
      have hTS : T + 1 = S := by
        have hU1 : (∑ k ∈ Finset.range (M + 1 + 1),
            gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
            = S + gaussBinom Q M (M + 1)
              * Q ^ ((M + 1 + 1).choose 2) * x ^ (M + 1) :=
          Finset.sum_range_succ _ _
        have hU2 : (∑ k ∈ Finset.range (M + 1 + 1),
            gaussBinom Q M k * Q ^ ((k + 1).choose 2) * x ^ k)
            = T + gaussBinom Q M 0 * Q ^ ((0 + 1).choose 2)
              * x ^ (0 : ℕ) :=
          Finset.sum_range_succ' _ _
        have hM1 : gaussBinom Q M (M + 1) * Q ^ ((M + 1 + 1).choose 2)
            * x ^ (M + 1) = 0 := by
          rw [gaussBinom_eq_zero_of_lt Q M (M + 1) (Nat.lt_succ_self M)]
          simp
        have h00 : gaussBinom Q M 0 * Q ^ ((0 + 1).choose 2)
            * x ^ (0 : ℕ) = 1 := by
          have hc1 : (0 + 1 : ℕ).choose 2 = 0 := by decide
          rw [gaussBinom_zero_right, hc1]
          simp
        rw [hM1] at hU1
        rw [h00] at hU2
        linear_combination hU1 - hU2
      calc ∏ j ∈ Finset.range (M + 1), (1 + x * Q ^ j)
          = S * (1 + x) := hLHS
        _ = (x * S + T) + 1 := by linear_combination -hTS
        _ = ∑ k ∈ Finset.range (M + 1 + 1),
              gaussBinom Q (M + 1) k * Q ^ (k.choose 2) * x ^ k :=
            hRHS.symm

/-- **Twice a triangular number.** For every natural number $a$, $2\binom{a+1}{2} = a(a+1)$. -/
theorem two_mul_choose_two_succ (a : ℕ) : 2 * (a + 1).choose 2 = a * (a + 1) := by
  have h := Nat.choose_two_right (a + 1)
  have hpred : (a + 1) - 1 = a := Nat.add_sub_cancel a 1
  rw [hpred] at h
  have hev : Even ((a + 1) * ((a + 1) - 1)) := Nat.even_mul_pred_self (a + 1)
  rw [hpred] at hev
  have heven : 2 ∣ (a + 1) * a := Even.two_dvd hev
  have hcancel : (a + 1) * a / 2 * 2 = (a + 1) * a := Nat.div_mul_cancel heven
  calc 2 * (a + 1).choose 2
      = 2 * ((a + 1) * a / 2) := by rw [h]
    _ = (a + 1) * a / 2 * 2 := Nat.mul_comm _ _
    _ = (a + 1) * a := hcancel
    _ = a * (a + 1) := Nat.mul_comm _ _

/-- **Twice a triangular number, cast to a semiring.** In every commutative semiring $R$, for every
natural number $t$, $2\binom{t+1}{2} = t(t+1)$. -/
private theorem two_mul_choose_two_succ_cast (R : Type*) [CommSemiring R] (t : ℕ) :
    (2 : R) * (((t + 1).choose 2 : ℕ) : R) = (t : R) * ((t : R) + 1) := by
  exact_mod_cast congrArg (Nat.cast : ℕ → R) (two_mul_choose_two_succ t)

private theorem five_dvd_two_mul_add_one_of_pentagonal_add_triangle
    (k : ℤ) (t : ℕ)
    (h : 5 ∣ pentagonal k + (t + 1).choose 2 + 1) :
    5 ∣ 2 * t + 1 := by
  have hcast : (((pentagonal k + (t + 1).choose 2 + 1 : ℕ)) : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 : (2 : ZMod 5) * (((pentagonal k + (t + 1).choose 2 + 1 : ℕ)) : ZMod 5) = 0 := by
    rw [hcast, mul_zero]
  push_cast at h2
  have hpent : (2 : ZMod 5) * (((pentagonal k : ℕ)) : ZMod 5)
      = ((k * (3 * k - 1) : ℤ) : ZMod 5) := by
    have hpk := two_mul_natCast_pentagonal k
    have hcc : (((2 * (pentagonal k : ℤ) : ℤ)) : ZMod 5) = (((k * (3 * k - 1) : ℤ)) : ZMod 5) := by
      rw [hpk]
    push_cast at hcc
    simpa using hcc
  have htri := two_mul_choose_two_succ_cast (ZMod 5) t
  have h2dist : (2 : ZMod 5) * ((pentagonal k : ℕ) : ZMod 5)
      + (2 : ZMod 5) * ((((t + 1).choose 2 : ℕ)) : ZMod 5) + 2 = 0 := by
    have h2copy := h2
    rw [mul_add, mul_add, mul_one] at h2copy
    exact h2copy
  rw [hpent, htri] at h2dist
  have key : ∀ x y : ZMod 5, x * (3 * x - 1) + y * (y + 1) + 2 = 0 → 2 * y + 1 = 0 := by
    decide
  have hcast2 : (((k * (3 * k - 1) : ℤ)) : ZMod 5)
      = (k : ZMod 5) * (3 * (k : ZMod 5) - 1) := by push_cast; ring
  rw [hcast2] at h2dist
  have hfin : (2 * (t : ZMod 5) + 1) = 0 := key _ _ h2dist
  have hzero : ((((2 * t + 1 : ℕ))) : ZMod 5) = 0 := by
    push_cast
    simpa using hfin
  rwa [ZMod.natCast_eq_zero_iff] at hzero

/-- **Jacobi's cube series.** Jacobi's cube series is the formal power series
$J(X) = \sum_{t \ge 0} (-1)^t (2t+1) X^{t(t+1)/2}$ in $\mathbb{Z}[[X]]$: for each natural
number $t$ its coefficient at the triangular number $t(t+1)/2$ is $(-1)^t (2t+1)$, and all its
other coefficients are $0$. -/
noncomputable def jacobiCubeSeries : PowerSeries ℤ :=
  PowerSeries.mk fun b =>
    ∑ t ∈ Finset.range (b + 1),
      (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * t + 1) else 0)

/-- **Coefficients of Jacobi's cube series at triangular numbers.** Let $J(X)$ be Jacobi's cube
series. For every natural number $t$, the coefficient of $X^{t(t+1)/2}$ in $J(X)$ is
$(-1)^t (2t+1)$. -/
theorem coeff_jacobiCubeSeries_triangle (t : ℕ) :
    PowerSeries.coeff ((t + 1).choose 2) jacobiCubeSeries = (-1 : ℤ) ^ t * (2 * t + 1) := by
  unfold jacobiCubeSeries
  rw [PowerSeries.coeff_mk]
  have hmono : StrictMono (fun t : ℕ => (t + 1).choose 2) := by
    intro a b hab
    simp only
    have h2a := two_mul_choose_two_succ a
    have h2b := two_mul_choose_two_succ b
    nlinarith [h2a, h2b]
  have hsum : (∑ s ∈ Finset.range ((t + 1).choose 2 + 1),
      (if (s + 1).choose 2 = (t + 1).choose 2 then (-1 : ℤ) ^ s * (2 * s + 1) else 0))
      = (if (t + 1).choose 2 = (t + 1).choose 2 then (-1 : ℤ) ^ t * (2 * t + 1) else 0) := by
    apply Finset.sum_eq_single t
    · intro s _ hst
      by_cases hss : (s + 1).choose 2 = (t + 1).choose 2
      · exfalso; exact hst (hmono.injective hss)
      · rw [ite_eq_right hss]
    · intro ht
      have hle : t ≤ (t + 1).choose 2 := by
        rcases Nat.eq_zero_or_pos t with rfl | hp
        · simp
        · have h2 := two_mul_choose_two_succ t
          nlinarith
      simp [Finset.mem_range] at ht
      omega
  rw [hsum, ite_eq_left rfl]

/-- **Vanishing coefficients of Jacobi's cube series.** Let $J(X)$ be Jacobi's cube series. If a
natural number $b$ is not of the form $t(t+1)/2$ for any natural number $t$, then the coefficient
of $X^b$ in $J(X)$ is $0$. -/
theorem coeff_jacobiCubeSeries_eq_zero {b : ℕ} (hb : ∀ t : ℕ, (t + 1).choose 2 ≠ b) :
    PowerSeries.coeff b jacobiCubeSeries = 0 := by
  unfold jacobiCubeSeries
  rw [PowerSeries.coeff_mk]
  apply Finset.sum_eq_zero
  intro t _
  rw [ite_eq_right (hb t)]

private theorem tri_ge (t : ℕ) : t ≤ (t + 1).choose 2 ∨ t = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | hp
  · exact Or.inr rfl
  · left
    have h2 := two_mul_choose_two_succ t
    nlinarith

private theorem X_pow_succ_dvd_jacobiCubeSeries_sub_sum (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣ (jacobiCubeSeries -
      ∑ t ∈ Finset.range (n + 1),
        PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
          * PowerSeries.X ^ ((t + 1).choose 2)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro b hb
  have hb_le : b ≤ n := Nat.lt_succ_iff.mp hb
  have hJ : PowerSeries.coeff b jacobiCubeSeries
      = ∑ t ∈ Finset.range (b + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0) := by
    unfold jacobiCubeSeries
    rw [PowerSeries.coeff_mk]
  have hP : PowerSeries.coeff b
        (∑ t ∈ Finset.range (n + 1),
          PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
            * PowerSeries.X ^ ((t + 1).choose 2))
      = ∑ t ∈ Finset.range (n + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [PowerSeries.coeff_C_mul_X_pow]
    by_cases htb : (t + 1).choose 2 = b
    · have h2 : b = (t + 1).choose 2 := htb.symm
      rw [ite_eq_left h2, ite_eq_left htb]
    · have h2 : ¬ (b = (t + 1).choose 2) := fun h => htb h.symm
      rw [ite_eq_right h2, ite_eq_right htb]
  have hsub : PowerSeries.coeff b
        (jacobiCubeSeries -
          ∑ t ∈ Finset.range (n + 1),
            PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
              * PowerSeries.X ^ ((t + 1).choose 2))
      = PowerSeries.coeff b jacobiCubeSeries
        - PowerSeries.coeff b
          (∑ t ∈ Finset.range (n + 1),
            PowerSeries.C ((-1 : ℤ) ^ t * (2 * (t : ℤ) + 1))
              * PowerSeries.X ^ ((t + 1).choose 2)) := by
    rw [map_sub]
  rw [hsub, hJ, hP]
  have hsub2 : Finset.range (b + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (by omega))
  have heq : (∑ t ∈ Finset.range (b + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0))
      = (∑ t ∈ Finset.range (n + 1),
        (if (t + 1).choose 2 = b then (-1 : ℤ) ^ t * (2 * (t : ℤ) + 1)
          else 0)) := by
    apply Finset.sum_subset hsub2
    intro t ht_mem ht_not
    have hlt : t < n + 1 := Finset.mem_range.mp ht_mem
    have hnb : ¬ t < b + 1 := fun h => ht_not (Finset.mem_range.mpr h)
    rw [ite_eq_right]
    intro hTb
    have hle : t ≤ (t + 1).choose 2 := by
      rcases tri_ge t with h | h
      · exact h
      · omega
    omega
  rw [heq, sub_self]

private theorem coeff_qPochFin_succ_sub (M : ℕ) :
    qPochFin (PowerSeries.X : PowerSeries ℤ) (M + 1)
      = qPochFin (PowerSeries.X : PowerSeries ℤ) M
        - PowerSeries.X ^ (M + 1)
          * qPochFin (PowerSeries.X : PowerSeries ℤ) M := by
  rw [qPochFin_succ]
  ring

private theorem coeff_qPochFin_stable_aux (d M k : ℕ) (hdM : d ≤ M) :
    PowerSeries.coeff d (qPochFin (PowerSeries.X : PowerSeries ℤ) (M + k))
      = PowerSeries.coeff d
        (qPochFin (PowerSeries.X : PowerSeries ℤ) M) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hMk : M + (k + 1) = (M + k) + 1 := by omega
      have hle : ¬ (M + k) + 1 ≤ d := by omega
      rw [hMk, coeff_qPochFin_succ_sub, map_sub,
        PowerSeries.coeff_X_pow_mul', ite_eq_right hle, sub_zero]
      exact ih

private theorem coeff_qPochFin_stable (d M M' : ℕ) (hdM : d ≤ M)
    (hMM' : M ≤ M') :
    PowerSeries.coeff d (qPochFin (PowerSeries.X : PowerSeries ℤ) M')
      = PowerSeries.coeff d
        (qPochFin (PowerSeries.X : PowerSeries ℤ) M) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMM'
  exact coeff_qPochFin_stable_aux d M k hdM

/-- Truncation: `X^(M+1)` divides `E - P_M` in `ℤ⟦X⟧`. -/
private theorem X_pow_succ_dvd_pentagonalSeries_sub_qPochFin (M : ℕ) :
    PowerSeries.X ^ (M + 1)
      ∣ (PowerSeries.pentagonalSeries ℤ
        - qPochFin (PowerSeries.X : PowerSeries ℤ) M) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro d hd
  have hdM : d ≤ M := by omega
  rw [map_sub]
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)).coeff d
        = (PowerSeries.pentagonalSeries ℤ).coeff d :=
    PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s0, hs0⟩ := hev
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s0
  have hsub : s0 ⊆ Finset.range (N + M) :=
    hN.trans (Finset.range_subset_range.mpr (Nat.le_add_right N M))
  have hcoeff := hs0 (Finset.range (N + M)) hsub
  have hstab := coeff_qPochFin_stable d M (N + M) hdM (Nat.le_add_left M N)
  have hPE : qPochFin (PowerSeries.X : PowerSeries ℤ) (N + M)
      = ∏ n ∈ Finset.range (N + M),
        (1 - PowerSeries.X ^ (n + 1)) := rfl
  rw [hPE] at hstab
  have heq : (PowerSeries.pentagonalSeries ℤ).coeff d
      = PowerSeries.coeff d
        (qPochFin (PowerSeries.X : PowerSeries ℤ) M) :=
    hcoeff.symm.trans hstab
  rw [heq, sub_self]

private theorem qPochFin_X_ne_zero (m : ℕ) :
    qPochFin (PowerSeries.X : PowerSeries ℤ) m ≠ 0 := by
  unfold qPochFin
  rw [Finset.prod_ne_zero_iff]
  intro i _ hcon
  have hX : PowerSeries.coeff 0
      ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) = 0 := by
    rw [PowerSeries.coeff_X_pow]
    exact ite_eq_right (by omega : ¬ (0 : ℕ) = i + 1)
  have h1 : PowerSeries.coeff 0
      (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ) = 1 := by
    rw [map_sub, hX, sub_zero, PowerSeries.coeff_one]
    exact ite_eq_left rfl
  rw [hcon] at h1
  simp at h1

private theorem gaussBinom_symm (M k : ℕ) (h : k ≤ M) :
    gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
      = gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k) := by
  have h1 := gaussBinom_mul_qPochFin_mul_qPochFin
    (PowerSeries.X : PowerSeries ℤ) M k h
  have hkM : M - (M - k) = k := Nat.sub_sub_self h
  have h2 := gaussBinom_mul_qPochFin_mul_qPochFin
    (PowerSeries.X : PowerSeries ℤ) M (M - k) (Nat.sub_le M k)
  rw [hkM] at h2
  have hW : qPochFin (PowerSeries.X : PowerSeries ℤ) k
      * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) ≠ 0 :=
    mul_ne_zero (qPochFin_X_ne_zero k) (qPochFin_X_ne_zero (M - k))
  have heq : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
      = gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
        * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)) := by
    have e1 : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
        = qPochFin (PowerSeries.X : PowerSeries ℤ) M := by
      have hexp : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
            * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
              * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
          = gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) := by
        ring
      rw [hexp, h1]
    have e2 : gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
          * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
        = qPochFin (PowerSeries.X : PowerSeries ℤ) M := by
      have hexp : gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
            * (qPochFin (PowerSeries.X : PowerSeries ℤ) k
              * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
          = gaussBinom (PowerSeries.X : PowerSeries ℤ) M (M - k)
            * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
            * qPochFin (PowerSeries.X : PowerSeries ℤ) k := by
        ring
      rw [hexp, h2]
    rw [e1, e2]
  exact mul_right_cancel₀ hW heq

private theorem gaussBinom_mul_qPochFin_eq_prod (M k : ℕ) (h : k ≤ M) :
    gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
      * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
      = ∏ i ∈ Finset.range (M - k),
        (1 - PowerSeries.X ^ (k + 1 + i)) := by
  have h1 := gaussBinom_mul_qPochFin_mul_qPochFin
    (PowerSeries.X : PowerSeries ℤ) M k h
  have hsplit : qPochFin (PowerSeries.X : PowerSeries ℤ) M
      = qPochFin (PowerSeries.X : PowerSeries ℤ) k
        * ∏ i ∈ Finset.range (M - k),
          (1 - PowerSeries.X ^ (k + 1 + i)) := by
    have hMk : M = k + (M - k) := (Nat.add_sub_cancel' h).symm
    unfold qPochFin
    conv_lhs => rw [hMk]
    rw [Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have he : (k + i) + 1 = k + 1 + i := by omega
    change (1 : PowerSeries ℤ) - PowerSeries.X ^ ((k + i) + 1)
      = 1 - PowerSeries.X ^ (k + 1 + i)
    rw [he]
  have key : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
        * qPochFin (PowerSeries.X : PowerSeries ℤ) k
      = (∏ i ∈ Finset.range (M - k),
          (1 - PowerSeries.X ^ (k + 1 + i)))
        * qPochFin (PowerSeries.X : PowerSeries ℤ) k := by
    have hcomm : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)
          * qPochFin (PowerSeries.X : PowerSeries ℤ) k
        = gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) := by
      ring
    rw [hcomm, h1, hsplit]
    ring
  exact mul_right_cancel₀ (qPochFin_X_ne_zero k) key

private theorem X_pow_succ_dvd_prod_sub_one (k K : ℕ) :
    PowerSeries.X ^ (k + 1)
      ∣ ((∏ i ∈ Finset.range K,
          (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ)) - 1) := by
  induction K with
  | zero =>
      rw [Finset.prod_range_zero, sub_self]
      exact dvd_zero _
  | succ K ih =>
      rw [Finset.prod_range_succ]
      have hexp : ∀ A t : PowerSeries ℤ, A * (1 - t) - 1
          = (A - 1) - A * t := by
        intro A t
        ring
      rw [hexp]
      have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (k + 1 + K)
          = PowerSeries.X ^ (k + 1) * PowerSeries.X ^ K := by
        rw [← pow_add]
      rw [hpow]
      have hdiv : PowerSeries.X ^ (k + 1)
          ∣ (∏ i ∈ Finset.range K,
              (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ))
            * (PowerSeries.X ^ (k + 1) * PowerSeries.X ^ K) := by
        have hrw : (∏ i ∈ Finset.range K,
                (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ))
              * (PowerSeries.X ^ (k + 1) * PowerSeries.X ^ K)
            = ((∏ i ∈ Finset.range K,
                (1 - PowerSeries.X ^ (k + 1 + i) : PowerSeries ℤ))
              * PowerSeries.X ^ K) * PowerSeries.X ^ (k + 1) := by
          ring
        rw [hrw]
        exact dvd_mul_left _ _
      exact dvd_sub ih hdiv

/-- Gaussian binomials tend to `1 / E`: if `2 * k ≤ M` then
`X^(k+1)` divides `G(M, k) * E - 1`. -/
private theorem X_pow_succ_dvd_gaussBinom_mul_pentagonalSeries_sub_one
    (M k : ℕ) (h : 2 * k ≤ M) :
    PowerSeries.X ^ (k + 1)
      ∣ (gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * PowerSeries.pentagonalSeries ℤ - 1) := by
  have hle : k ≤ M - k := by omega
  have hN4 := X_pow_succ_dvd_pentagonalSeries_sub_qPochFin (M - k)
  have hpow_le : k + 1 ≤ (M - k) + 1 := by omega
  have hfirst : PowerSeries.X ^ (k + 1)
      ∣ gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * (PowerSeries.pentagonalSeries ℤ
          - qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k)) :=
    (pow_dvd_pow _ hpow_le).trans (hN4.mul_left _)
  have hGP := gaussBinom_mul_qPochFin_eq_prod M k (by omega : k ≤ M)
  have hsecond : PowerSeries.X ^ (k + 1)
      ∣ (gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) - 1) := by
    rw [hGP]
    exact X_pow_succ_dvd_prod_sub_one k (M - k)
  have hdecomp : gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * PowerSeries.pentagonalSeries ℤ - 1
      = gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
        * (PowerSeries.pentagonalSeries ℤ
          - qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k))
        + (gaussBinom (PowerSeries.X : PowerSeries ℤ) M k
          * qPochFin (PowerSeries.X : PowerSeries ℤ) (M - k) - 1) := by
    ring
  rw [hdecomp]
  exact dvd_add hfirst hsecond

private noncomputable def finiteJacobiU (n : ℕ) :
    Polynomial (PowerSeries ℤ) :=
  ∏ i ∈ Finset.range n,
    ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
      * Polynomial.X)
      * (Polynomial.X
        - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))))

private noncomputable def finiteJacobiPoly (n : ℕ) :
    Polynomial (PowerSeries ℤ) :=
  (1 - Polynomial.X) * finiteJacobiU n

private theorem finiteJacobiPoly_comp_C_mul_X (n : ℕ) :
    (finiteJacobiPoly n).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n) * Polynomial.X)
      = Polynomial.C ((-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2))
        * ∏ j ∈ Finset.range (2 * n + 1),
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
            * Polynomial.X) := by
  set q : Polynomial (PowerSeries ℤ) :=
    Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n) * Polynomial.X
    with hq
  have hF1 : ∀ i : ℕ, ((1 - Polynomial.C
      ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) * Polynomial.X)).comp q
      = 1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
        * Polynomial.X := by
    intro i
    rw [hq, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)
          * (PowerSeries.X : PowerSeries ℤ) ^ n
        = (PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i) := by
      rw [← pow_add]
      congr 1
      omega
    have hC : Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
          * (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
            * Polynomial.X)
        = Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
          * Polynomial.X := by
      rw [← mul_assoc, ← Polynomial.C_mul, hpow]
    rw [hC]
  have hF2 : ∀ i : ℕ, i < n →
      ((Polynomial.X - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).comp q
      = -(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
        * (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
          * Polynomial.X) := by
    intro i hi
    rw [hq, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hpow : (PowerSeries.X : PowerSeries ℤ) ^ n
        = (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)
          * (PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, Polynomial.C_mul]
    ring
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i + 1)
      = (m + 1).choose 2 := by
    intro m
    induction m with
    | zero =>
        rw [Finset.sum_range_zero]
        decide
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h := Nat.choose_succ_succ' (m + 1) 1
        rw [Nat.choose_one_right] at h
        have h2 : (1 : ℕ) + 1 = 2 := rfl
        rw [h2] at h
        omega
  have hscalar : ∏ i ∈ Finset.range n,
        (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))))
      = Polynomial.C
        ((-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2)) := by
    have hC : ∀ i : ℕ, -(Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
        = Polynomial.C (-((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) := by
      intro i
      simp
    have hZ : ∏ i ∈ Finset.range n,
          (-((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
        = (-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2) := by
      have hneg : ∀ i : ℕ, (-((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
          = (-1) * (PowerSeries.X : PowerSeries ℤ) ^ (i + 1) := by
        intro i
        ring
      simp only [hneg, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, Finset.prod_pow_eq_pow_sum, hsum n]
    simp only [hC, ← map_prod]
    rw [hZ]
  have hreflect : ∏ i ∈ Finset.range n,
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
          * Polynomial.X)
      = ∏ i ∈ Finset.range n,
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ i)
          * Polynomial.X) := by
    have h := Finset.prod_range_reflect
      (fun j : ℕ => 1 - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ j) * Polynomial.X) n
    exact h
  have hsplit : ∏ j ∈ Finset.range (2 * n + 1),
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
          * Polynomial.X)
      = (∏ i ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ i)
            * Polynomial.X))
        * ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
            * Polynomial.X)
          * ∏ i ∈ Finset.range n,
            (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
              * Polynomial.X)) := by
    have h2n : 2 * n + 1 = n + (n + 1) := by omega
    rw [h2n, Finset.prod_range_add]
    congr 1
    rw [Finset.prod_range_succ']
    have hg0 : (1 - Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (n + 0)) * Polynomial.X)
        = 1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X := by
      rw [Nat.add_zero]
    have hcongr : (∏ j ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + (j + 1)))
            * Polynomial.X))
        = ∏ j ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + j))
            * Polynomial.X) := by
      apply Finset.prod_congr rfl
      intro j _
      have he : n + (j + 1) = n + 1 + j := by omega
      rw [he]
    rw [hcongr, hg0]
    ring
  unfold finiteJacobiPoly finiteJacobiU
  rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.prod_comp]
  have hinner : ∀ i ∈ Finset.range n,
      ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
        * Polynomial.X)
        * (Polynomial.X - Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).comp q
      = (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
          * Polynomial.X)
        * (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
          * (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
            * Polynomial.X)) := by
    intro i hi
    rw [Polynomial.mul_comp, hF1 i, hF2 i (Finset.mem_range.mp hi)]
  have hprod : (∏ i ∈ Finset.range n,
        ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
          * Polynomial.X)
          * (Polynomial.X - Polynomial.C
            ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).comp q)
      = ∏ i ∈ Finset.range n,
        ((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1 + i))
            * Polynomial.X)
          * (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
            * (1 - Polynomial.C
              ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
              * Polynomial.X))) :=
    Finset.prod_congr rfl hinner
  rw [hprod, Finset.prod_mul_distrib]
  have hF2split : (∏ i ∈ Finset.range n,
        (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))
          * (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
            * Polynomial.X)))
      = (∏ i ∈ Finset.range n,
          (-(Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))))
        * ∏ i ∈ Finset.range n,
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - i))
            * Polynomial.X) :=
    Finset.prod_mul_distrib
  rw [hF2split, hscalar, hreflect, hsplit, hq]
  ring

private def jacobiExponent (n k : ℕ) : ℕ :=
  (n + 1 - k).choose 2 + (k - n).choose 2

private theorem jacobiExponent_add_mul (n k : ℕ) :
    jacobiExponent n k + n * k
      = (n + 1).choose 2 + k.choose 2 := by
  have h2c : ∀ a : ℕ, 2 * a.choose 2 = a * (a - 1) := by
    intro a
    cases a with
    | zero => decide
    | succ a =>
        have h := two_mul_choose_two_succ a
        have hs : (a + 1) - 1 = a := Nat.add_sub_cancel a 1
        rw [hs, h]
        ring
  suffices h : 2 * ((n + 1 - k).choose 2) + 2 * ((k - n).choose 2)
      + 2 * (n * k)
      = 2 * ((n + 1).choose 2) + 2 * (k.choose 2) by
    unfold jacobiExponent
    omega
  rw [h2c, h2c, h2c, h2c]
  by_cases hkn : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    cases k with
    | zero =>
        have s1 : 0 + d + 1 - 0 = d + 1 := by omega
        have s2 : d + 1 - 1 = d := by omega
        have s3 : 0 - (0 + d) = 0 := by omega
        have s4 : (0 + d + 1) - 1 = 0 + d := by omega
        have s5 : (0 : ℕ) - 1 = 0 := by omega
        rw [s1, s2, s3, s4, s5]
        ring
    | succ k =>
        have t1 : k + 1 + d + 1 - (k + 1) = d + 1 := by omega
        have t2 : d + 1 - 1 = d := by omega
        have t3 : (k + 1) - (k + 1 + d) = 0 := by omega
        have t4 : (k + 1 + d + 1) - 1 = k + 1 + d := by omega
        have t5 : (k + 1) - 1 = k := by omega
        rw [t1, t2, t3, t4, t5]
        ring
  · have hnk : n + 1 ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have u1 : n + 1 - (n + 1 + d) = 0 := by omega
    have u2 : (n + 1 + d) - n = d + 1 := by omega
    have u3 : d + 1 - 1 = d := by omega
    have u4 : (n + 1) - 1 = n := by omega
    have u5 : (n + 1 + d) - 1 = n + d := by omega
    rw [u1, u2, u3, u4, u5]
    ring

private theorem jacobiExponent_symm (n k : ℕ) (h : k ≤ 2 * n + 1) :
    jacobiExponent n (2 * n + 1 - k) = jacobiExponent n k := by
  unfold jacobiExponent
  have e1 : n + 1 - (2 * n + 1 - k) = k - n := by omega
  have e2 : (2 * n + 1 - k) - n = n + 1 - k := by omega
  rw [e1, e2]
  exact add_comm _ _

private theorem jacobiExponent_sub (n m : ℕ) (h : m ≤ n) :
    jacobiExponent n (n - m) = (m + 1).choose 2 := by
  unfold jacobiExponent
  have e1 : n + 1 - (n - m) = m + 1 := by omega
  have e2 : (n - m) - n = 0 := by omega
  have hc0 : (0 : ℕ).choose 2 = 0 := by decide
  rw [e1, e2, hc0, add_zero]

private noncomputable def jacobiCoeff (n k : ℕ) : PowerSeries ℤ :=
  (-1) ^ (n + k) * PowerSeries.X ^ (jacobiExponent n k)
    * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) k

private theorem finiteJacobiPoly_eq_sum (n : ℕ) :
    finiteJacobiPoly n
      = ∑ k ∈ Finset.range (2 * n + 1 + 1),
        Polynomial.C (jacobiCoeff n k) * Polynomial.X ^ k := by
  have hr : (PowerSeries.X : PowerSeries ℤ) ^ n
      ∈ nonZeroDivisors (PowerSeries ℤ) :=
    mem_nonZeroDivisors_of_ne_zero
      (pow_ne_zero n PowerSeries.X_ne_zero)
  have hsign2 : ∀ k : ℕ, (-1 : PowerSeries ℤ) ^ n
        * (-1 : PowerSeries ℤ) ^ k = (-1 : PowerSeries ℤ) ^ (n + k) := by
    intro k
    rw [← pow_add]
  have hexp : ∀ k : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((n + 1).choose 2)
        * PowerSeries.X ^ (k.choose 2)
      = PowerSeries.X ^ (jacobiExponent n k)
        * PowerSeries.X ^ (n * k) := by
    intro k
    rw [← pow_add, ← pow_add, jacobiExponent_add_mul n k]
  have hSterm : ∀ k : ℕ, (Polynomial.C (jacobiCoeff n k)
        * Polynomial.X ^ k).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X)
      = Polynomial.C (jacobiCoeff n k
        * (PowerSeries.X : PowerSeries ℤ) ^ (n * k))
        * Polynomial.X ^ k := by
    intro k
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← pow_mul,
      ← mul_assoc, ← Polynomial.C_mul]
  have hRothe := prod_one_add_mul_pow_eq_sum_gaussBinom
    (Polynomial.C (PowerSeries.X : PowerSeries ℤ))
    (-Polynomial.X) (2 * n + 1)
  have hfactor : ∀ j : ℕ, (1 - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ j) * Polynomial.X)
      = 1 + (-Polynomial.X)
        * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ j := by
    intro j
    rw [← Polynomial.C_pow]
    ring
  have hprod : ∏ j ∈ Finset.range (2 * n + 1),
        (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
          * Polynomial.X)
      = ∑ k ∈ Finset.range (2 * n + 1 + 1),
        gaussBinom (Polynomial.C (PowerSeries.X : PowerSeries ℤ))
          (2 * n + 1) k
          * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ (k.choose 2)
          * (-Polynomial.X) ^ k := by
    have hcongr : (∏ j ∈ Finset.range (2 * n + 1),
          (1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ j)
            * Polynomial.X))
        = ∏ j ∈ Finset.range (2 * n + 1),
          (1 + (-Polynomial.X)
            * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ j) :=
      Finset.prod_congr rfl (fun j _ => hfactor j)
    rw [hcongr]
    exact hRothe
  have hGmap : ∀ k : ℕ, gaussBinom
        (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) (2 * n + 1) k
      = Polynomial.C (gaussBinom (PowerSeries.X : PowerSeries ℤ)
        (2 * n + 1) k) := by
    intro k
    exact (map_gaussBinom _ _ _ _).symm
  have htermV : ∀ k : ℕ, Polynomial.C
        ((-1) ^ n * PowerSeries.X ^ ((n + 1).choose 2))
        * (gaussBinom (Polynomial.C (PowerSeries.X : PowerSeries ℤ))
          (2 * n + 1) k
          * (Polynomial.C (PowerSeries.X : PowerSeries ℤ)) ^ (k.choose 2)
          * (-Polynomial.X) ^ k)
      = Polynomial.C (jacobiCoeff n k
        * (PowerSeries.X : PowerSeries ℤ) ^ (n * k))
        * Polynomial.X ^ k := by
    intro k
    rw [hGmap k, ← Polynomial.C_pow]
    have hneg : (-Polynomial.X) ^ k
        = ((-1 : Polynomial (PowerSeries ℤ))) ^ k * Polynomial.X ^ k := by
      have hbase : (-Polynomial.X : Polynomial (PowerSeries ℤ))
          = (-1) * Polynomial.X := by ring
      rw [hbase, mul_pow]
    rw [hneg]
    have hC1 : ((-1 : Polynomial (PowerSeries ℤ))) ^ k
        = Polynomial.C (((-1 : PowerSeries ℤ)) ^ k) := by
      have h1 : (-1 : Polynomial (PowerSeries ℤ))
          = Polynomial.C (-1 : PowerSeries ℤ) := by simp
      rw [h1, ← Polynomial.C_pow]
    rw [hC1, ← Polynomial.C_mul, ← mul_assoc, ← Polynomial.C_mul,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 1
    congr 1
    unfold jacobiCoeff
    have hsplit : (((-1 : PowerSeries ℤ) ^ n
          * PowerSeries.X ^ ((n + 1).choose 2))
          * (gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) k
            * PowerSeries.X ^ (k.choose 2)))
          * (-1 : PowerSeries ℤ) ^ k
        = (((-1 : PowerSeries ℤ) ^ n * (-1 : PowerSeries ℤ) ^ k)
          * (PowerSeries.X ^ ((n + 1).choose 2)
            * PowerSeries.X ^ (k.choose 2)))
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) k := by
      ring
    rw [hsplit, hsign2 k, hexp k]
    ring
  have hVS : (finiteJacobiPoly n).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X)
      = (∑ k ∈ Finset.range (2 * n + 1 + 1),
        Polynomial.C (jacobiCoeff n k) * Polynomial.X ^ k).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X) := by
    rw [finiteJacobiPoly_comp_C_mul_X n, hprod, Finset.mul_sum,
      Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [hSterm k]
    exact htermV k
  have hcomp : (finiteJacobiPoly n
        - ∑ k ∈ Finset.range (2 * n + 1 + 1),
          Polynomial.C (jacobiCoeff n k) * Polynomial.X ^ k).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ n)
          * Polynomial.X)
      = 0 := by
    rw [Polynomial.sub_comp, hVS, sub_self]
  have heq := (Polynomial.comp_C_mul_X_eq_zero_iff hr).mp hcomp
  exact sub_eq_zero.mp heq

private theorem neg_one_pow_succ_two_mul (t : ℕ) :
    (-1 : PowerSeries ℤ) ^ (2 * t + 1) = -1 := by
  have hsq : (-1 : PowerSeries ℤ) ^ 2 = 1 := by ring
  rw [pow_add, pow_mul, hsq, one_pow, pow_one, one_mul]

private theorem neg_one_pow_two_mul (t : ℕ) :
    (-1 : PowerSeries ℤ) ^ (2 * t) = 1 := by
  have hsq : (-1 : PowerSeries ℤ) ^ 2 = 1 := by ring
  rw [pow_mul, hsq, one_pow]

/-- Finite Jacobi identity: `P_n^2` as a weighted Gaussian binomial sum. -/
private theorem qPochFin_sq_eq_sum_gaussBinom (n : ℕ) :
    qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2
      = ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
          * PowerSeries.X ^ ((m + 1).choose 2)
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
            (n - m) := by
  have hfac : ∀ i : ℕ, (((1 - Polynomial.C
        ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) * Polynomial.X)
        * (Polynomial.X - Polynomial.C
          ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).eval 1)
      = (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
        * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1)) := by
    intro i
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_one]
  have hU1 : (finiteJacobiU n).eval 1
      = qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2 := by
    unfold finiteJacobiU
    rw [Polynomial.eval_prod]
    have hprod : (∏ i ∈ Finset.range n,
          (((1 - Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
            * Polynomial.X)
            * (Polynomial.X - Polynomial.C
              ((PowerSeries.X : PowerSeries ℤ) ^ (i + 1)))).eval 1))
        = ∏ i ∈ Finset.range n,
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))
            * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1))) :=
      Finset.prod_congr rfl (fun i _ => hfac i)
    rw [hprod, Finset.prod_mul_distrib]
    have hP : qPochFin (PowerSeries.X : PowerSeries ℤ) n
        = ∏ i ∈ Finset.range n, (1 - PowerSeries.X ^ (i + 1)) := rfl
    rw [hP, pow_two]
  have hVL : Polynomial.derivative (finiteJacobiPoly n)
      = Polynomial.derivative (1 - Polynomial.X) * finiteJacobiU n
        + (1 - Polynomial.X)
          * Polynomial.derivative (finiteJacobiU n) := by
    unfold finiteJacobiPoly
    rw [Polynomial.derivative_mul]
  have hVeval : (Polynomial.derivative (finiteJacobiPoly n)).eval 1
      = -(qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2) := by
    rw [hVL]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, hU1]
    simp
  have hVR : (Polynomial.derivative (finiteJacobiPoly n)).eval 1
      = ∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ) := by
    rw [finiteJacobiPoly_eq_sum n, Polynomial.derivative_sum,
      Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp
  have hkey : (∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ))
      = -(qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2) :=
    hVR.symm.trans hVeval
  have hsplit : ∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ)
      = (∑ i ∈ Finset.range (n + 1),
          jacobiCoeff n i * (i : PowerSeries ℤ))
        + ∑ i ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + i)
            * (((n + 1 + i : ℕ)) : PowerSeries ℤ) := by
    have h2n : 2 * n + 1 + 1 = (n + 1) + (n + 1) := by omega
    rw [h2n, Finset.sum_range_add]
  have hrefl : (∑ i ∈ Finset.range (n + 1),
        jacobiCoeff n (n + 1 + i)
          * (((n + 1 + i : ℕ)) : PowerSeries ℤ))
      = ∑ j ∈ Finset.range (n + 1),
        jacobiCoeff n (2 * n + 1 - j)
          * ((((2 * n + 1 - j : ℕ))) : PowerSeries ℤ) := by
    have h2 : (∑ j ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + (n + 1 - 1 - j))
            * ((((n + 1 + (n + 1 - 1 - j) : ℕ))) : PowerSeries ℤ))
        = ∑ j ∈ Finset.range (n + 1),
          jacobiCoeff n (2 * n + 1 - j)
            * ((((2 * n + 1 - j : ℕ))) : PowerSeries ℤ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have e1 : n + 1 + (n + 1 - 1 - j) = 2 * n + 1 - j := by omega
      rw [e1]
    have h3 : (∑ i ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + i)
            * ((((n + 1 + i : ℕ))) : PowerSeries ℤ))
        = ∑ j ∈ Finset.range (n + 1),
          jacobiCoeff n (n + 1 + (n + 1 - 1 - j))
            * ((((n + 1 + (n + 1 - 1 - j) : ℕ))) : PowerSeries ℤ) := by
      have h := Finset.sum_range_reflect
        (fun i : ℕ => jacobiCoeff n (n + 1 + i)
          * ((((n + 1 + i : ℕ))) : PowerSeries ℤ)) (n + 1)
      exact h.symm
    exact h3.trans h2
  have hpair : ∀ i : ℕ, i ≤ n →
      jacobiCoeff n i * (i : PowerSeries ℤ)
        + jacobiCoeff n (2 * n + 1 - i)
          * ((((2 * n + 1 - i : ℕ))) : PowerSeries ℤ)
      = -((((2 * (n - i) + 1 : ℕ)) : PowerSeries ℤ)
        * jacobiCoeff n i) := by
    intro i hi
    have hG : gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
          (2 * n + 1 - i)
        = gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1) i := by
      have h1 : 2 * n + 1 - i ≤ 2 * n + 1 := Nat.sub_le _ _
      have h2 := gaussBinom_symm (2 * n + 1) (2 * n + 1 - i) h1
      have h3 : 2 * n + 1 - (2 * n + 1 - i) = i := by omega
      rw [h3] at h2
      exact h2
    have he : jacobiExponent n (2 * n + 1 - i)
        = jacobiExponent n i :=
      jacobiExponent_symm n i (by omega : i ≤ 2 * n + 1)
    have hsignexp : n + (2 * n + 1 - i)
        = (n + i) + (2 * (n - i) + 1) := by omega
    have hsign : (-1 : PowerSeries ℤ) ^ (n + (2 * n + 1 - i))
        = -(-1 : PowerSeries ℤ) ^ (n + i) := by
      rw [hsignexp, pow_add, neg_one_pow_succ_two_mul, mul_neg, mul_one]
    have ha : jacobiCoeff n (2 * n + 1 - i)
        = -jacobiCoeff n i := by
      unfold jacobiCoeff
      rw [he, hG, hsign]
      ring
    rw [ha]
    have hNat : i + (2 * (n - i) + 1) = 2 * n + 1 - i := by omega
    have hAB : (i : PowerSeries ℤ)
          + ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
        = ((((2 * n + 1 - i : ℕ))) : PowerSeries ℤ) := by
      rw [← Nat.cast_add, hNat]
    linear_combination (jacobiCoeff n i) * hAB
  have hpair_sum : ∑ k ∈ Finset.range (2 * n + 1 + 1),
        jacobiCoeff n k * (k : PowerSeries ℤ)
      = -(∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i) := by
    rw [hsplit, hrefl, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i ≤ n := by
      have hlt : i < n + 1 := Finset.mem_range.mp hi
      omega
    exact hpair i hiN
  have hsum_eq : (∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i)
      = qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2 := by
    have h := hkey.symm.trans hpair_sum
    exact neg_injective h.symm
  have hrefl2 : (∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i)
      = ∑ m ∈ Finset.range (n + 1),
        ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n (n - m) := by
    have h2 : (∑ j ∈ Finset.range (n + 1),
          ((((2 * (n - (n - j)) + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n (n - j))
        = ∑ m ∈ Finset.range (n + 1),
          ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n (n - m) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have e : n - (n - j) = j := by omega
      rw [e]
    have h3 : (∑ i ∈ Finset.range (n + 1),
          ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n i)
        = ∑ j ∈ Finset.range (n + 1),
          ((((2 * (n - (n - j)) + 1 : ℕ))) : PowerSeries ℤ)
            * jacobiCoeff n (n - j) := by
      have h := Finset.sum_range_reflect
        (fun i : ℕ => ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i) (n + 1)
      have e : ∀ j : ℕ, n + 1 - 1 - j = n - j := fun j => by omega
      simp only [e] at h
      exact h.symm
    exact h3.trans h2
  have htermC : ∀ m : ℕ, m ≤ n →
      ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
        * jacobiCoeff n (n - m)
      = PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
        * PowerSeries.X ^ ((m + 1).choose 2)
        * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
          (n - m) := by
    intro m hm
    have hsign : (-1 : PowerSeries ℤ) ^ (n + (n - m))
        = (-1 : PowerSeries ℤ) ^ m := by
      have he : n + (n - m) = m + 2 * (n - m) := by omega
      rw [he, pow_add, neg_one_pow_two_mul, mul_one]
    have hexp : jacobiExponent n (n - m) = (m + 1).choose 2 :=
      jacobiExponent_sub n m hm
    have ha : jacobiCoeff n (n - m)
        = (-1 : PowerSeries ℤ) ^ m
          * PowerSeries.X ^ ((m + 1).choose 2)
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
            (n - m) := by
      unfold jacobiCoeff
      rw [hsign, hexp]
    rw [ha]
    have hCval : PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
        = ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
          * (-1 : PowerSeries ℤ) ^ m := by
      have e1 : PowerSeries.C (((-1 : ℤ) ^ m : ℤ))
          = (-1 : PowerSeries ℤ) ^ m := by
        have h1 : PowerSeries.C (-1 : ℤ)
            = (-1 : PowerSeries ℤ) := by simp
        rw [← h1, ← map_pow]
      have e2 : PowerSeries.C ((2 * (m : ℤ) + 1 : ℤ))
          = ((((2 * m + 1 : ℕ))) : PowerSeries ℤ) := by
        have h2 : ((2 * (m : ℤ) + 1 : ℤ))
            = ((((2 * m + 1 : ℕ))) : ℤ) := by
          push_cast
          ring
        rw [h2, map_natCast]
      have e3 := map_mul (PowerSeries.C)
        (((-1 : ℤ) ^ m : ℤ)) ((2 * (m : ℤ) + 1 : ℤ))
      rw [e3, e1, e2]
      ring
    rw [hCval]
    ring
  calc qPochFin (PowerSeries.X : PowerSeries ℤ) n ^ 2
      = ∑ i ∈ Finset.range (n + 1),
        ((((2 * (n - i) + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n i := hsum_eq.symm
    _ = ∑ m ∈ Finset.range (n + 1),
        ((((2 * m + 1 : ℕ))) : PowerSeries ℤ)
          * jacobiCoeff n (n - m) := hrefl2
    _ = ∑ m ∈ Finset.range (n + 1),
        PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
          * PowerSeries.X ^ ((m + 1).choose 2)
          * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * n + 1)
            (n - m) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact htermC m (by
          have hlt : m < n + 1 := Finset.mem_range.mp hm
          omega)

/-- **Jacobi's cube identity.** Let $E(X) = \sum_{k \in \mathbb{Z}} (-1)^k X^{k(3k-1)/2}$ be
Euler's pentagonal series and $J(X) = \sum_{t \ge 0} (-1)^t (2t+1) X^{t(t+1)/2}$ Jacobi's cube
series, both in $\mathbb{Z}[[X]]$. Then $E(X)^3 = J(X)$. -/
theorem pentagonalSeries_pow_three :
    PowerSeries.pentagonalSeries ℤ ^ 3 = jacobiCubeSeries := by
  ext d
  set S : PowerSeries ℤ := ∑ m ∈ Finset.range (d + 1),
    PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
      * PowerSeries.X ^ ((m + 1).choose 2) with hS
  have hdecomp : PowerSeries.pentagonalSeries ℤ ^ 3 - jacobiCubeSeries
      = PowerSeries.pentagonalSeries ℤ
          * (PowerSeries.pentagonalSeries ℤ ^ 2
            - qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2)
        + (PowerSeries.pentagonalSeries ℤ
            * qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2 - S)
        + (S - jacobiCubeSeries) := by
    ring
  have hterm1 : PowerSeries.X ^ (d + 1)
      ∣ PowerSeries.pentagonalSeries ℤ
        * (PowerSeries.pentagonalSeries ℤ ^ 2
          - qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2) := by
    have hsq : PowerSeries.pentagonalSeries ℤ ^ 2
          - qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2
        = (PowerSeries.pentagonalSeries ℤ
          - qPochFin (PowerSeries.X : PowerSeries ℤ) d)
          * (PowerSeries.pentagonalSeries ℤ
            + qPochFin (PowerSeries.X : PowerSeries ℤ) d) := by
      ring
    rw [hsq]
    have hN4 := X_pow_succ_dvd_pentagonalSeries_sub_qPochFin d
    exact (hN4.mul_right _).mul_left _
  have hterm2 : PowerSeries.X ^ (d + 1)
      ∣ (PowerSeries.pentagonalSeries ℤ
        * qPochFin (PowerSeries.X : PowerSeries ℤ) d ^ 2 - S) := by
    have hN8 := qPochFin_sq_eq_sum_gaussBinom d
    rw [hS, hN8, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro m hm
    have hmN : m ≤ d := by
      have hlt : m < d + 1 := Finset.mem_range.mp hm
      omega
    have hterm : PowerSeries.pentagonalSeries ℤ
          * (PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
            * PowerSeries.X ^ ((m + 1).choose 2)
            * gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * d + 1)
              (d - m))
          - PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
            * PowerSeries.X ^ ((m + 1).choose 2)
        = (PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
            * PowerSeries.X ^ ((m + 1).choose 2))
          * (gaussBinom (PowerSeries.X : PowerSeries ℤ) (2 * d + 1)
              (d - m)
            * PowerSeries.pentagonalSeries ℤ - 1) := by
      ring
    rw [hterm]
    have hNd := X_pow_succ_dvd_gaussBinom_mul_pentagonalSeries_sub_one
      (2 * d + 1) (d - m) (by omega : 2 * (d - m) ≤ 2 * d + 1)
    have hXpow : PowerSeries.X ^ ((m + 1).choose 2)
        ∣ PowerSeries.C (((-1 : ℤ) ^ m * (2 * (m : ℤ) + 1)))
          * PowerSeries.X ^ ((m + 1).choose 2) :=
      dvd_mul_left _ _
    have hmul := mul_dvd_mul hXpow hNd
    have htri : m ≤ (m + 1).choose 2 := by
      rcases tri_ge m with h | h
      · exact h
      · omega
    have hle : d + 1 ≤ ((m + 1).choose 2) + ((d - m) + 1) := by omega
    have hXle : (PowerSeries.X : PowerSeries ℤ) ^ (d + 1)
        ∣ PowerSeries.X ^ (((m + 1).choose 2) + ((d - m) + 1)) :=
      pow_dvd_pow _ hle
    have hpow : (PowerSeries.X : PowerSeries ℤ)
          ^ (((m + 1).choose 2) + ((d - m) + 1))
        = PowerSeries.X ^ ((m + 1).choose 2)
          * PowerSeries.X ^ ((d - m) + 1) := pow_add _ _ _
    rw [hpow] at hXle
    exact hXle.trans hmul
  have hterm3 : PowerSeries.X ^ (d + 1) ∣ (S - jacobiCubeSeries) := by
    have hN9 := X_pow_succ_dvd_jacobiCubeSeries_sub_sum d
    rw [← hS] at hN9
    have hneg : S - jacobiCubeSeries
        = -(jacobiCubeSeries - S) := by
      rw [neg_sub]
    rw [hneg]
    exact dvd_neg.mpr hN9
  have hdiv : PowerSeries.X ^ (d + 1)
      ∣ (PowerSeries.pentagonalSeries ℤ ^ 3 - jacobiCubeSeries) := by
    rw [hdecomp]
    exact dvd_add (dvd_add hterm1 hterm2) hterm3
  rw [PowerSeries.X_pow_dvd_iff] at hdiv
  have h0 := hdiv d (Nat.lt_succ_self d)
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Divisibility of a coefficient of Jacobi's cube series.** Let $J(X)$ be Jacobi's cube series,
and let $p$ and $b$ be natural numbers. If $p \mid 2t+1$ for every natural number $t$ with
$t(t+1)/2 = b$, then $p$ divides the coefficient of $X^b$ in $J(X)$. -/
private theorem dvd_coeff_jacobiCubeSeries (p b : ℕ)
    (h : ∀ t : ℕ, (t + 1).choose 2 = b → p ∣ 2 * t + 1) :
    (p : ℤ) ∣ PowerSeries.coeff b jacobiCubeSeries := by
  by_cases hb : ∃ t : ℕ, (t + 1).choose 2 = b
  · obtain ⟨t, rfl⟩ := hb
    rw [coeff_jacobiCubeSeries_triangle t]
    have hp : (p : ℤ) ∣ 2 * (t : ℤ) + 1 := by exact_mod_cast h t rfl
    exact hp.mul_left _
  · rw [coeff_jacobiCubeSeries_eq_zero (fun t ht => hb ⟨t, ht⟩)]
    exact dvd_zero _

private theorem five_dvd_coeff_pentagonalSeries_pow_four (m : ℕ) :
    (5 : ℤ) ∣ PowerSeries.coeff (5 * m + 4)
      (PowerSeries.pentagonalSeries ℤ ^ 4) := by
  have hE4 : PowerSeries.pentagonalSeries ℤ ^ 4
      = PowerSeries.pentagonalSeries ℤ * jacobiCubeSeries := by
    have h4 : (4 : ℕ) = 3 + 1 := rfl
    rw [h4, pow_succ', pentagonalSeries_pow_three]
  rw [hE4, PowerSeries.coeff_mul]
  apply Finset.dvd_sum
  intro ab hab
  obtain ⟨a, b⟩ := ab
  have hmem : a + b = 5 * m + 4 := Finset.mem_antidiagonal.mp hab
  by_cases ha : a ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := ha
    refine (dvd_coeff_jacobiCubeSeries 5 b fun t ht => ?_).mul_left _
    have h5 : 5 ∣ pentagonal k + (t + 1).choose 2 + 1 := by omega
    exact five_dvd_two_mul_add_one_of_pentagonal_add_triangle k t h5
  · have hE0 : PowerSeries.coeff a (PowerSeries.pentagonalSeries ℤ) = 0 :=
      PowerSeries.coeff_pentagonalSeries_eq_zero ℤ ha
    rw [hE0, zero_mul]
    exact dvd_zero _

/-- **Partition congruences from a power of Euler's series.** Let $p$ be a prime, let $r < p$ be
a natural number, and let $E(X) = \sum_{k \in \mathbb{Z}} (-1)^k X^{k(3k-1)/2}$ be Euler's
pentagonal series in $\mathbb{Z}[[X]]$. If $p$ divides the coefficient of $X^{pm+r}$ in
$E(X)^{p-1}$ for every natural number $m$, then $p$ divides the number of partitions of $pm + r$
for every natural number $m$. -/
theorem dvd_partitionFunction_of_dvd_coeff_pentagonalSeries_pow
    (p r : ℕ) [Fact (Nat.Prime p)] (hr : r < p)
    (hvan : ∀ m : ℕ, (p : ℤ)
      ∣ PowerSeries.coeff (p * m + r)
        (PowerSeries.pentagonalSeries ℤ ^ (p - 1))) (m : ℕ) :
    p ∣ Fintype.card (Nat.Partition (p * m + r)) := by
  have hprime : Nat.Prime p := Fact.out
  have hppos : 0 < p := hprime.pos
  have hp0 : p ≠ 0 := hppos.ne'
  set φ := PowerSeries.map (Int.castRingHom (ZMod p)) with hφ
  set Ebar : PowerSeries (ZMod p) :=
    φ (PowerSeries.pentagonalSeries ℤ) with hEbar
  set Pbar : PowerSeries (ZMod p) :=
    φ (PowerSeries.mk
      (fun n => (((partitionFunction n : ℕ)) : ℤ))) with hPbar
  have hPE := mk_partitionFunction_mul_pentagonalSeries
  have h1 : Pbar * Ebar = 1 := by
    rw [hPbar, hEbar, ← map_mul, hPE, map_one]
  have h2 : Ebar ^ p = Ebar.expand p hp0 := by
    have hF : PowerSeries.map (frobenius (ZMod p) p)
          (Ebar.expand p hp0) = Ebar ^ p :=
      PowerSeries.map_frobenius_expand _ _
    rw [ZMod.frobenius_zmod p, PowerSeries.map_id] at hF
    exact hF.symm
  have h3 : (Pbar.expand p hp0) * (Ebar.expand p hp0) = 1 := by
    rw [← map_mul, h1, map_one]
  have hEpow : Ebar ^ p * Pbar.expand p hp0 = 1 := by
    rw [h2, mul_comm]
    exact h3
  have h4 : Pbar = Ebar ^ (p - 1) * Pbar.expand p hp0 := by
    have step1 : Pbar = Pbar * (Ebar ^ p * Pbar.expand p hp0) := by
      rw [hEpow, mul_one]
    have hpsucc : Ebar ^ p = Ebar ^ (p - 1) * Ebar := by
      have hgen : ∀ a : PowerSeries (ZMod p), ∀ q : ℕ, 1 ≤ q →
          a ^ q = a ^ (q - 1) * a := by
        intro a q hq
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
        rw [show k.succ - 1 = k by omega, show k.succ = k + 1 from rfl,
          pow_succ]
      exact hgen Ebar p hppos
    have step2 : Pbar * (Ebar ^ p * Pbar.expand p hp0)
        = (Pbar * Ebar) * (Ebar ^ (p - 1) * Pbar.expand p hp0) := by
      rw [hpsucc]
      ring
    nth_rewrite 1 [step1]
    rw [step2, h1, one_mul]
  have h5 : ∀ m : ℕ, PowerSeries.coeff (p * m + r) (Ebar ^ (p - 1))
      = 0 := by
    intro m
    have hmap : Ebar ^ (p - 1)
        = φ (PowerSeries.pentagonalSeries ℤ ^ (p - 1)) := by
      rw [hEbar, ← map_pow]
    rw [hmap, hφ, PowerSeries.coeff_map]
    have hdv := hvan m
    have h0 : ((PowerSeries.coeff (p * m + r)
        (PowerSeries.pentagonalSeries ℤ ^ (p - 1)) : ℤ) : ZMod p)
        = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdv
    exact h0
  have h6 : ∀ m : ℕ, PowerSeries.coeff (p * m + r)
        (Ebar ^ (p - 1) * Pbar.expand p hp0) = 0 := by
    intro m
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    obtain ⟨a, b⟩ := ab
    have hmem : a + b = p * m + r := Finset.mem_antidiagonal.mp hab
    by_cases hdiv : p ∣ b
    · obtain ⟨j, rfl⟩ := hdiv
      have hle : p * j ≤ p * m + r := by omega
      have hlt : p * j < p * (m + 1) := by
        have hmp : p * m + r < p * (m + 1) := by
          have hpm : p * (m + 1) = p * m + p := by ring
          omega
        omega
      have hjm : j < m + 1 := by
        by_contra hcon
        push Not at hcon
        have hle2 : p * (m + 1) ≤ p * j :=
          mul_le_mul_of_nonneg_left hcon (Nat.zero_le p)
        omega
      have hjm' : j ≤ m := by omega
      have hsplit : p * m = p * j + p * (m - j) := by
        have hmj : m = j + (m - j) := (Nat.add_sub_cancel' hjm').symm
        conv_lhs => rw [hmj]
        rw [mul_add]
      have ha : a = p * (m - j) + r := by omega
      have hF0 : PowerSeries.coeff a (Ebar ^ (p - 1)) = 0 := by
        rw [ha]
        exact h5 (m - j)
      rw [hF0, zero_mul]
    · have hG0 : PowerSeries.coeff b (Pbar.expand p hp0) = 0 :=
        PowerSeries.coeff_expand_of_not_dvd p hp0 _ hdiv
      rw [hG0, mul_zero]
  have hcoeff : PowerSeries.coeff (p * m + r) Pbar
      = (((partitionFunction (p * m + r) : ℕ)) : ZMod p) := by
    rw [hPbar, hφ, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact map_natCast _ _
  have hP0 : PowerSeries.coeff (p * m + r) Pbar = 0 := by
    rw [h4]
    exact h6 m
  rw [hcoeff] at hP0
  simpa [partitionFunction] using (ZMod.natCast_eq_zero_iff _ _).mp hP0

/-- **Ramanujan's congruence modulo 5.** For every natural number $m$, the number of partitions
of $5m + 4$ is divisible by $5$.

Proves `Wanted` entry `ramanujan_partition_congruence_mod_five`.

Source: Hartosh Singh Bal and Gaurav Bhatnagar, JIS 27 (2024), Art. 24.1.6, lines 801–804.
Live source: https://cs.uwaterloo.ca/journals/JIS/VOL27/Bhatnagar/bhat4.tex
-/
theorem ramanujan_partition_congruence_mod_five (m : ℕ) :
    Fintype.card (Nat.Partition (5 * m + 4)) ≡ 0 [MOD 5] := by
  have hfact : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h5 := @dvd_partitionFunction_of_dvd_coeff_pentagonalSeries_pow
    5 4 hfact (by omega : 4 < 5)
    (fun m => by
      have h41 : (5 : ℕ) - 1 = 4 := rfl
      rw [h41]
      exact five_dvd_coeff_pentagonalSeries_pow_four m) m
  rw [Nat.modEq_zero_iff_dvd]
  exact h5


end MetaMathlibExt
end
end

theorem partition_mod_five_zero_unbounded (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (Fintype.card (Nat.Partition n)) % 5 = 0 := by
  refine ⟨5*N+4, by omega, ?_⟩
  simpa [Nat.ModEq] using MetaMathlibExt.ramanujan_partition_congruence_mod_five N


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ramanujan's Partition Modulo-5 Congruence (p(5n + 4) ≡ 0 mod 5 for All n ∈ ℕ) (`lemma-ramanujan-partition-mod5-congruence`): Ramanujan's 1919 modular-form / Dyson rank-5 congruence proving 5 divides p(5n + 4) for every n ∈ ℕ, immediately closing the (M = 5, r = 0) infinite family of Newman's Conjecture. -/
def lemma_ramanujan_partition_mod5_congruence_spec : Prop :=
  ∀ n : ℕ, (Fintype.card (Nat.Partition (5 * n + 4))) % 5 = 0

theorem target_lemma : lemma_ramanujan_partition_mod5_congruence_spec := by
  intro n
  have h := MetaMathlibExt.ramanujan_partition_congruence_mod_five n
  simpa [Nat.ModEq] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
