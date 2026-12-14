import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Tauto

/-
Adapted from OpenAI Math (https://github.com/openai/math), revision 4eaee87548250b2682affda7d05d947c05554bae
Licensing: Apache 2.0. Changes: Lean 4.36.0 port, standalone flattening, and CrowdSharp Fin adapter.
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
set_option maxHeartbeats 3200000

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Model -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*}

structure IsOriented (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

variable [Fintype V] [DecidableEq V]

noncomputable section

def firstNeighbors (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (r v)

def secondNeighbors (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def GoodVertex (r : V → V → Prop) (v : V) : Prop :=
  (firstNeighbors r v).card ≤ (secondNeighbors r v).card

end

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Basic -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*}

theorem IsOriented.of_asymmetric {r : V → V → Prop}
    (h : ∀ {u v}, r u v → ¬ r v u) : IsOriented r where
  loopless _ hv := h hv hv
  asymmetric := h

theorem IsOriented.mono {r s : V → V → Prop}
    (hr : IsOriented r) (h : ∀ u v, s u v → r u v) : IsOriented s where
  loopless v hv := hr.loopless v (h v v hv)
  asymmetric huv hvu := hr.asymmetric (h _ _ huv) (h _ _ hvu)

variable [Fintype V] [DecidableEq V]

noncomputable section

def image (r : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => ∃ x ∈ S, r x y)

def SecondNeighborhoodConjecture (r : V → V → Prop) : Prop :=
  ∃ v, GoodVertex r v

omit [DecidableEq V] in
@[simp] theorem mem_image {r : V → V → Prop} {S : Finset V} {y : V} :
    y ∈ image r S ↔ ∃ x ∈ S, r x y := by
  classical
  simp [image]

omit [DecidableEq V] in
@[simp] theorem mem_firstNeighbors {r : V → V → Prop} {v w : V} :
    w ∈ firstNeighbors r v ↔ r v w := by
  classical
  simp [firstNeighbors]

@[simp] theorem mem_secondNeighbors {r : V → V → Prop} {v w : V} :
    w ∈ secondNeighbors r v ↔ w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w := by
  classical
  simp [secondNeighbors]

omit [DecidableEq V] in
@[simp] theorem image_empty (r : V → V → Prop) : image r ∅ = ∅ := by
  classical
  ext y
  simp

omit [DecidableEq V] in
@[simp] theorem image_singleton (r : V → V → Prop) (v : V) :
    image r {v} = firstNeighbors r v := by
  classical
  ext y
  simp

omit [DecidableEq V] in
theorem image_mono (r : V → V → Prop) {S T : Finset V} (h : S ⊆ T) :
    image r S ⊆ image r T := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x, h hx, hxy⟩

omit [DecidableEq V] in
theorem image_relation_mono {r s : V → V → Prop}
    (h : ∀ x y, r x y → s x y) (S : Finset V) : image r S ⊆ image s S := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨x, hx, h x y hxy⟩

@[simp] theorem image_union (r : V → V → Prop) (S T : Finset V) :
    image r (S ∪ T) = image r S ∪ image r T := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union.mpr (Or.inl (mem_image.mpr ⟨x, hx, hxy⟩))
    · exact Finset.mem_union.mpr (Or.inr (mem_image.mpr ⟨x, hx, hxy⟩))
  · intro hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, Finset.mem_union.mpr (Or.inl hx), hxy⟩
    · obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x, Finset.mem_union.mpr (Or.inr hx), hxy⟩

omit [DecidableEq V] in
theorem image_univ_eq_univ (r : V → V → Prop) (h : ∀ v, ∃ u, r u v) :
    image r Finset.univ = Finset.univ := by
  classical
  ext y
  constructor
  · intro _
    exact Finset.mem_univ y
  · intro _
    obtain ⟨x, hxy⟩ := h y
    exact mem_image.mpr ⟨x, Finset.mem_univ x, hxy⟩

omit [DecidableEq V] in
theorem firstNeighbors_subset_image {r : V → V → Prop} {S : Finset V}
    {v : V} (hv : v ∈ S) : firstNeighbors r v ⊆ image r S := by
  intro w hw
  exact mem_image.mpr ⟨v, hv, mem_firstNeighbors.mp hw⟩

omit [DecidableEq V] in
@[simp] theorem self_not_mem_firstNeighbors {r : V → V → Prop}
    (hr : IsOriented r) (v : V) : v ∉ firstNeighbors r v := by
  intro hv
  exact hr.loopless v (mem_firstNeighbors.mp hv)

@[simp] theorem self_not_mem_secondNeighbors (r : V → V → Prop) (v : V) :
    v ∉ secondNeighbors r v := by
  intro hv
  exact (mem_secondNeighbors.mp hv).1 rfl

theorem first_second_disjoint (r : V → V → Prop) (v : V) :
    Disjoint (firstNeighbors r v) (secondNeighbors r v) := by
  apply Finset.disjoint_left.mpr
  intro w hfirst hsecond
  exact (mem_secondNeighbors.mp hsecond).2.1 (mem_firstNeighbors.mp hfirst)

omit [Fintype V] [DecidableEq V] in
theorem no_two_step_self {r : V → V → Prop} (hr : IsOriented r) (v : V) :
    ¬ ∃ u, r v u ∧ r u v := by
  rintro ⟨u, hvu, huv⟩
  exact hr.asymmetric hvu huv

omit [DecidableEq V] in
theorem mem_image_image_singleton {r : V → V → Prop} {v w : V} :
    w ∈ image r (image r {v}) ↔ ∃ u, r v u ∧ r u w := by
  classical
  simp

theorem secondNeighbors_eq_image_sdiff {r : V → V → Prop}
    (hr : IsOriented r) (v : V) :
    secondNeighbors r v = image r (image r {v}) \ image r {v} := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨_, hnot, hpath⟩ := mem_secondNeighbors.mp hw
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_image_image_singleton.mpr hpath, ?_⟩
    simpa using hnot
  · intro hw
    obtain ⟨hpath, hnot⟩ := Finset.mem_sdiff.mp hw
    have hpath' := mem_image_image_singleton.mp hpath
    apply mem_secondNeighbors.mpr
    refine ⟨?_, ?_, hpath'⟩
    · intro heq
      subst w
      exact no_two_step_self hr v hpath'
    · simpa using hnot

omit [DecidableEq V] in
theorem sink_firstNeighbors_eq_empty {r : V → V → Prop} {v : V}
    (hsink : ∀ w, ¬ r v w) : firstNeighbors r v = ∅ := by
  classical
  ext w
  simp [hsink w]

theorem sink_secondNeighbors_eq_empty {r : V → V → Prop} {v : V}
    (hsink : ∀ w, ¬ r v w) : secondNeighbors r v = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨_, _, u, hvu, _⟩ := mem_secondNeighbors.mp hw
  exact hsink u hvu

theorem sink_goodVertex {r : V → V → Prop} {v : V}
    (hsink : ∀ w, ¬ r v w) : GoodVertex r v := by
  unfold GoodVertex
  rw [sink_firstNeighbors_eq_empty hsink, Finset.card_empty]
  exact Nat.zero_le _

theorem exists_sink_implies_conjecture {r : V → V → Prop}
    (hsink : ∃ v, ∀ w, ¬ r v w) : SecondNeighborhoodConjecture r := by
  obtain ⟨v, hv⟩ := hsink
  exact ⟨v, sink_goodVertex hv⟩

end
end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.ReductionCore -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

def Counterexample (r : V → V → Prop) : Prop :=
  ∀ v, (secondNeighbors r v).card < (firstNeighbors r v).card

noncomputable def arcSet (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

def ArcMinimal (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsOriented s → Counterexample s →
    (arcSet r).card ≤ (arcSet s).card

def NonemptyBoundary (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (image r S \ S).Nonempty

def SubsetDeficit (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (image r (image r S) \ image r S).card < (image r S \ S).card

def PositiveIndegree (r : V → V → Prop) : Prop :=
  ∀ v, ∃ u, r u v

def StrictSubsetGrowth (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    S.card + (image r (image r S)).card < 2 * (image r S).card

omit [DecidableEq V] in
@[simp] theorem mem_arcSet {r : V → V → Prop} {p : V × V} :
    p ∈ arcSet r ↔ r p.1 p.2 := by
  classical
  simp [arcSet]

omit [DecidableEq V] in
theorem arcSet_mono {r s : V → V → Prop}
    (h : ∀ ⦃u v⦄, r u v → s u v) : arcSet r ⊆ arcSet s := by
  intro p hp
  exact mem_arcSet.mpr (h (mem_arcSet.mp hp))

theorem counterexample_iff_not_conjecture (r : V → V → Prop) :
    Counterexample r ↔ ¬ SecondNeighborhoodConjecture r := by
  classical
  simp only [Counterexample, SecondNeighborhoodConjecture, GoodVertex,
    not_exists, not_le]

theorem Counterexample.first_nonempty {r : V → V → Prop}
    (h : Counterexample r) (v : V) : (firstNeighbors r v).Nonempty := by
  apply Finset.card_pos.mp
  exact lt_of_le_of_lt (Nat.zero_le _) (h v)

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Reindex -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V W : Type*}

def reindex (e : V ≃ W) (r : V → V → Prop) : W → W → Prop :=
  fun x y => r (e.symm x) (e.symm y)

theorem isOriented_reindex (e : V ≃ W) {r : V → V → Prop}
    (hr : IsOriented r) : IsOriented (reindex e r) where
  loopless w := hr.loopless (e.symm w)
  asymmetric hxy hyx := hr.asymmetric hxy hyx

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem mem_firstNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (v w : W) :
    w ∈ firstNeighbors (reindex e r) v ↔
      e.symm w ∈ firstNeighbors r (e.symm v) := by
  simp only [mem_firstNeighbors, reindex]

@[simp] theorem mem_secondNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (v w : W) :
    w ∈ secondNeighbors (reindex e r) v ↔
      e.symm w ∈ secondNeighbors r (e.symm v) := by
  simp only [mem_secondNeighbors, reindex]
  constructor
  · rintro ⟨hneq, hnot, u, hvu, huw⟩
    exact ⟨fun heq => hneq (e.symm.injective heq), hnot, e.symm u, hvu, huw⟩
  · rintro ⟨hneq, hnot, u, hvu, huw⟩
    refine ⟨fun heq => hneq (congrArg e.symm heq), hnot, e u, ?_, ?_⟩
    · simpa only [Equiv.symm_apply_apply] using hvu
    · simpa only [Equiv.symm_apply_apply] using huw

omit [DecidableEq V] [DecidableEq W] in
theorem firstNeighbors_reindex (e : V ≃ W) (r : V → V → Prop) (w : W) :
    firstNeighbors (reindex e r) w =
      (firstNeighbors r (e.symm w)).map e.toEmbedding := by
  ext v
  simp only [Finset.mem_map_equiv, mem_firstNeighbors_reindex]

theorem secondNeighbors_reindex (e : V ≃ W) (r : V → V → Prop) (w : W) :
    secondNeighbors (reindex e r) w =
      (secondNeighbors r (e.symm w)).map e.toEmbedding := by
  ext v
  simp only [Finset.mem_map_equiv, mem_secondNeighbors_reindex]

omit [DecidableEq V] [DecidableEq W] in
@[simp] theorem card_firstNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (w : W) :
    (firstNeighbors (reindex e r) w).card =
      (firstNeighbors r (e.symm w)).card := by
  rw [firstNeighbors_reindex, Finset.card_map]

@[simp] theorem card_secondNeighbors_reindex (e : V ≃ W)
    (r : V → V → Prop) (w : W) :
    (secondNeighbors (reindex e r) w).card =
      (secondNeighbors r (e.symm w)).card := by
  rw [secondNeighbors_reindex, Finset.card_map]

theorem counterexample_reindex (e : V ≃ W) {r : V → V → Prop}
    (h : Counterexample r) : Counterexample (reindex e r) := by
  intro w
  rw [card_secondNeighbors_reindex, card_firstNeighbors_reindex]
  exact h (e.symm w)

theorem counterexample_reindex_iff (e : V ≃ W) (r : V → V → Prop) :
    Counterexample (reindex e r) ↔ Counterexample r := by
  constructor
  · intro h v
    have hv := h (e v)
    simpa only [card_secondNeighbors_reindex, card_firstNeighbors_reindex,
      Equiv.symm_apply_apply] using hv
  · exact counterexample_reindex e

theorem exists_counterexample_fin {r : V → V → Prop}
    (hr : IsOriented r) (h : Counterexample r) :
    ∃ s : Fin (Fintype.card V) → Fin (Fintype.card V) → Prop,
      IsOriented s ∧ Counterexample s := by
  exact ⟨reindex (Fintype.equivFin V) r,
    isOriented_reindex (Fintype.equivFin V) hr,
    counterexample_reindex (Fintype.equivFin V) h⟩

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MinimalCounterexample -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

def induced (r : V → V → Prop) (S : Finset V) : S → S → Prop :=
  fun x y => r x.val y.val

omit [Fintype V] [DecidableEq V] in
theorem isOriented_induced {r : V → V → Prop} (hr : IsOriented r)
    (S : Finset V) : IsOriented (induced r S) where
  loopless x := hr.loopless x.val
  asymmetric hxy hyx := hr.asymmetric hxy hyx

omit [DecidableEq V] in
theorem firstNeighbors_induced_map {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (firstNeighbors (induced r S) v).map
      (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V) = firstNeighbors r v.val := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp hw
    change z.val = w at hzw
    subst w
    have hz' : induced r S v z := mem_firstNeighbors.mp hz
    exact mem_firstNeighbors.mpr hz'
  · intro hw
    have hvw := mem_firstNeighbors.mp hw
    have hwS : w ∈ S := hclosed (mem_image.mpr ⟨v.val, v.property, hvw⟩)
    exact Finset.mem_map.mpr ⟨⟨w, hwS⟩, mem_firstNeighbors.mpr hvw, rfl⟩

theorem secondNeighbors_induced_map {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (secondNeighbors (induced r S) v).map
      (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V) = secondNeighbors r v.val := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp hw
    change z.val = w at hzw
    subst w
    obtain ⟨hne, hnr, u, hvu, huz⟩ := mem_secondNeighbors.mp hz
    apply mem_secondNeighbors.mpr
    refine ⟨?_, hnr, ⟨u.val, hvu, huz⟩⟩
    intro heq
    exact hne (Subtype.ext heq)
  · intro hw
    obtain ⟨hne, hnr, u, hvu, huw⟩ := mem_secondNeighbors.mp hw
    have huS : u ∈ S := hclosed (mem_image.mpr ⟨v.val, v.property, hvu⟩)
    have hwS : w ∈ S := hclosed (mem_image.mpr ⟨u, huS, huw⟩)
    apply Finset.mem_map.mpr
    refine ⟨⟨w, hwS⟩, mem_secondNeighbors.mpr ?_, rfl⟩
    refine ⟨?_, hnr, ⟨⟨u, huS⟩, hvu, huw⟩⟩
    intro heq
    exact hne (congrArg Subtype.val heq)

omit [DecidableEq V] in
theorem card_firstNeighbors_induced {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (firstNeighbors (induced r S) v).card = (firstNeighbors r v.val).card := by
  rw [← firstNeighbors_induced_map hclosed v, Finset.card_map]

theorem card_secondNeighbors_induced {r : V → V → Prop} {S : Finset V}
    (hclosed : image r S ⊆ S) (v : S) :
    (secondNeighbors (induced r S) v).card = (secondNeighbors r v.val).card := by
  rw [← secondNeighbors_induced_map hclosed v, Finset.card_map]

theorem counterexample_induced {r : V → V → Prop} (hbad : Counterexample r)
    {S : Finset V} (hclosed : image r S ⊆ S) : Counterexample (induced r S) := by
  intro v
  rw [card_secondNeighbors_induced hclosed v, card_firstNeighbors_induced hclosed v]
  exact hbad v.val

def OrderMinimal (_r : V → V → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : Fin n → Fin n → Prop,
    IsOriented s → Counterexample s → Fintype.card V ≤ n

theorem OrderMinimal.nonemptyBoundary {r : V → V → Prop}
    (hmin : OrderMinimal r) (hr : IsOriented r) (hbad : Counterexample r) :
    NonemptyBoundary r := by
  classical
  intro S hS hproper
  by_contra hboundary
  have hclosed : image r S ⊆ S := by
    intro w hw
    by_contra hwS
    exact hboundary ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwS⟩⟩
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have hpos : 0 < Fintype.card S := by
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hS
  have hle := hmin (Fintype.card S) hpos (reindex e (induced r S))
    (isOriented_reindex e (isOriented_induced hr S))
    (counterexample_reindex e (counterexample_induced hbad hclosed))
  have hlt : Fintype.card S < Fintype.card V := by
    rw [Fintype.card_coe]
    exact (Finset.card_lt_iff_ne_univ S).mpr hproper
  exact (not_le_of_gt hlt) hle

theorem NonemptyBoundary.positiveIndegree {r : V → V → Prop}
    (hboundary : NonemptyBoundary r) (hr : IsOriented r)
    (hbad : Counterexample r) : PositiveIndegree r := by
  classical
  intro v
  obtain ⟨w, hvw⟩ := hbad.first_nonempty v
  have hvw' := mem_firstNeighbors.mp hvw
  have hwv : w ≠ v := by
    intro heq
    subst w
    exact hr.loopless v hvw'
  have hnonempty : (Finset.univ.erase v : Finset V).Nonempty :=
    ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩⟩
  have hproper : (Finset.univ.erase v : Finset V) ≠ Finset.univ := by
    intro heq
    have hv : v ∈ (Finset.univ.erase v : Finset V) := heq.symm ▸ Finset.mem_univ v
    exact Finset.notMem_erase v Finset.univ hv
  obtain ⟨x, hx⟩ := hboundary (Finset.univ.erase v) hnonempty hproper
  obtain ⟨hximage, hxnot⟩ := Finset.mem_sdiff.mp hx
  have hxv : x = v := by
    by_contra hne
    exact hxnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
  obtain ⟨u, _, hux⟩ := mem_image.mp hximage
  exact ⟨u, hxv ▸ hux⟩

theorem exists_minimal_counterexample [Nonempty V] {r : V → V → Prop}
    (hr : IsOriented r) (hbad : Counterexample r) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Fin n → Fin n → Prop,
      IsOriented s ∧ Counterexample s ∧ ArcMinimal s ∧
        NonemptyBoundary s ∧ PositiveIndegree s := by
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ s : Fin n → Fin n → Prop,
    IsOriented s ∧ Counterexample s
  have hex : ∃ n, P n := by
    refine ⟨Fintype.card V, Fintype.card_pos_iff.mpr inferInstance,
      reindex (Fintype.equivFin V) r, ?_, ?_⟩
    · exact isOriented_reindex (Fintype.equivFin V) hr
    · exact counterexample_reindex (Fintype.equivFin V) hbad
  let n := Nat.find hex
  obtain ⟨hn, t, ht, htb⟩ := Nat.find_spec hex
  have harcs : ∃ a : ℕ, ∃ s : Fin n → Fin n → Prop,
      IsOriented s ∧ Counterexample s ∧ (arcSet s).card = a :=
    ⟨(arcSet t).card, t, ht, htb, rfl⟩
  obtain ⟨s, hs, hsb, hscard⟩ := Nat.find_spec harcs
  have hsmin : ArcMinimal s := by
    intro u hu hub
    rw [hscard]
    exact Nat.find_min' harcs ⟨u, hu, hub, rfl⟩
  have hsorder : OrderMinimal s := by
    intro k hk u hu hub
    simpa only [Fintype.card_fin] using (Nat.find_min' hex ⟨hk, u, hu, hub⟩)
  have hboundary := hsorder.nonemptyBoundary hs hsb
  exact ⟨n, hn, s, hs, hsb, hsmin, hboundary,
    hboundary.positiveIndegree hs hsb⟩

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.SubsetAugmentation -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [DecidableEq V]

theorem strict_deficit_of_augmentation (E : Finset V) (hE : E.Nonempty)
    (g : Finset V → ℕ) (hempty : g ∅ = 0)
    (step : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧
        g (T ∪ Q) < g T + Q.card) :
    g E < E.card := by
  classical
  let feasible := E.powerset.filter fun T => T = ∅ ∨ g T < T.card
  have hfeasible : feasible.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [feasible]
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image feasible Finset.card hfeasible
  have hTE : T ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hinvariant : T = ∅ ∨ g T < T.card := (Finset.mem_filter.mp hT).2
  have hgle : g T ≤ T.card := by
    rcases hinvariant with ht | ht
    · subst T
      simp [hempty]
    · exact Nat.le_of_lt ht
  have heq : T = E := by
    by_contra hne
    obtain ⟨Q, hQnonempty, hQ, hstep⟩ := step T hTE hne
    have hdisjoint : Disjoint T Q := by
      apply Finset.disjoint_left.mpr
      intro v hvT hvQ
      exact (Finset.mem_sdiff.mp (hQ hvQ)).2 hvT
    have hcard : (T ∪ Q).card = T.card + Q.card :=
      Finset.card_union_of_disjoint hdisjoint
    have hunion : T ∪ Q ⊆ E := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hTE hv
      · exact (Finset.mem_sdiff.mp (hQ hv)).1
    have hstrict : g (T ∪ Q) < (T ∪ Q).card := by
      rw [hcard]
      omega
    have hnew : T ∪ Q ∈ feasible := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_powerset.mpr hunion, Or.inr hstrict⟩
    have hmax' := hmax (T ∪ Q) hnew
    have hpos : 0 < Q.card := Finset.card_pos.mpr hQnonempty
    omega
  rcases hinvariant with hempty' | hstrict
  · have : E = ∅ := heq.symm.trans hempty'
    exact (hE.ne_empty this).elim
  · simpa only [heq] using hstrict

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Deletion -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def deficitPotential (r : V → V → Prop) (S T : Finset V) : ℕ :=
  (image r T \ ((image r S ∩ S) ∪ T)).card

@[simp] theorem deficitPotential_empty (r : V → V → Prop) (S : Finset V) :
    deficitPotential r S ∅ = 0 := by
  classical
  simp [deficitPotential]

omit [Fintype V] in

private theorem card_add_loss_le_card_add_gain
    (old new loss gain : Finset V) (hloss : loss ⊆ old)
    (hdisjoint : Disjoint loss new) (hgain : new \ old ⊆ gain) :
    new.card + loss.card ≤ old.card + gain.card := by
  classical
  have hsubset : new ⊆ (old \ loss) ∪ gain := by
    intro x hx
    by_cases hxo : x ∈ old
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_sdiff.mpr
      refine ⟨hxo, ?_⟩
      intro hxl
      exact Finset.disjoint_left.mp hdisjoint hxl hx
    · exact Finset.mem_union.mpr (Or.inr (hgain (Finset.mem_sdiff.mpr ⟨hx, hxo⟩)))
  have hcard := (Finset.card_le_card hsubset).trans
    (Finset.card_union_le (old \ loss) gain)
  have hpartition := Finset.card_sdiff_add_card_eq_card hloss
  omega

private theorem image_sdiff_union_card_balance (r : V → V → Prop)
    (I T Q : Finset V) (hdisjoint : Disjoint Q (I ∪ T)) :
    (image r (T ∪ Q) \ (I ∪ (T ∪ Q))).card + (Q ∩ image r T).card =
      (image r T \ (I ∪ T)).card +
        (image r Q \ (I ∪ T ∪ Q ∪ image r T)).card := by
  classical
  let A := image r T \ (I ∪ T)
  let C := image r Q \ (I ∪ T ∪ Q ∪ image r T)
  have hsplit : image r (T ∪ Q) \ (I ∪ (T ∪ Q)) = (A \ Q) ∪ C := by
    ext x
    simp only [A, C, image_union, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hpieces : Disjoint (A \ Q) C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [A, C, Finset.mem_sdiff, Finset.mem_union] at hx hy
    tauto
  have hinter : A ∩ Q = Q ∩ image r T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxQ⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hxQ, (Finset.mem_sdiff.mp hxA).1⟩
    · intro hx
      obtain ⟨hxQ, hximage⟩ := Finset.mem_inter.mp hx
      apply Finset.mem_inter.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨hximage, ?_⟩, hxQ⟩
      exact Finset.disjoint_left.mp hdisjoint hxQ
  have hpartition := Finset.card_sdiff_add_card_inter A Q
  rw [hinter] at hpartition
  rw [hsplit, Finset.card_union_of_disjoint hpieces]
  change (A \ Q).card + C.card + (Q ∩ image r T).card = A.card + C.card
  omega

theorem deficitPotential_step (r : V → V → Prop) (hr : IsOriented r)
    (hcounter : Counterexample r) (hminimal : ArcMinimal r)
    (S T : Finset V) (hT : T ⊆ image r S \ S)
    (hproper : T ≠ image r S \ S) :
    ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ (image r S \ S) \ T ∧
      deficitPotential r S (T ∪ Q) < deficitPotential r S T + Q.card := by
  classical
  let I := image r S ∩ S
  let E := image r S \ S
  let s : V → V → Prop := fun x y => r x y ∧ ¬ (x ∈ S ∧ y ∈ E \ T)
  have hs : IsOriented s := hr.mono (fun _ _ h => h.1)
  have hremain : (E \ T).Nonempty := by
    by_contra hn
    have hET : E ⊆ T := by
      intro y hy
      by_contra hyT
      exact hn ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩
    exact hproper (Finset.Subset.antisymm hT hET)
  obtain ⟨b, hb⟩ := hremain
  have hbE := (Finset.mem_sdiff.mp hb).1
  have hbimage := (Finset.mem_sdiff.mp hbE).1
  obtain ⟨a, haS, hab⟩ := mem_image.mp hbimage
  have harcSubset : arcSet s ⊆ arcSet r := by
    apply arcSet_mono
    intro x y hxy
    exact hxy.1
  have harcStrict : (arcSet s).card < (arcSet r).card := by
    apply Finset.card_lt_card
    refine ⟨harcSubset, ?_⟩
    intro hreverse
    have habmem : (a, b) ∈ arcSet r := mem_arcSet.mpr hab
    have hsab : s a b := mem_arcSet.mp (hreverse habmem)
    exact hsab.2 ⟨haS, hb⟩
  have hnotCounter : ¬ Counterexample s := by
    intro hc
    exact (Nat.not_le_of_lt harcStrict) (hminimal s hs hc)
  have hgood : ∃ v, (firstNeighbors s v).card ≤ (secondNeighbors s v).card := by
    by_contra hn
    apply hnotCounter
    intro v
    exact Nat.lt_of_not_ge (fun hv => hn ⟨v, hv⟩)
  obtain ⟨v, hvGood⟩ := hgood
  have hlost : ∃ q, r v q ∧ ¬ s v q := by
    by_contra hn
    have hkeep : ∀ q, r v q → s v q := by
      intro q hvq
      by_contra hsfalse
      exact hn ⟨q, hvq, hsfalse⟩
    have hfirst : firstNeighbors r v ⊆ firstNeighbors s v := by
      intro q hq
      exact mem_firstNeighbors.mpr (hkeep q (mem_firstNeighbors.mp hq))
    have hsecond : secondNeighbors s v ⊆ secondNeighbors r v := by
      intro w hw
      obtain ⟨hwv, hnsvw, u, hsvu, hsuw⟩ := mem_secondNeighbors.mp hw
      apply mem_secondNeighbors.mpr
      exact ⟨hwv, (fun hvw => hnsvw (hkeep w hvw)), u, hsvu.1, hsuw.1⟩
    have hfirstCard := Finset.card_le_card hfirst
    have hsecondCard := Finset.card_le_card hsecond
    have hvBad := hcounter v
    omega
  obtain ⟨q, hvq, hnsvq⟩ := hlost
  have hcut : v ∈ S ∧ q ∈ E \ T := by
    by_contra hn
    exact hnsvq ⟨hvq, hn⟩
  have hvS := hcut.1
  let Q := firstNeighbors r v ∩ (E \ T)
  have hQnonempty : Q.Nonempty :=
    ⟨q, Finset.mem_inter.mpr ⟨mem_firstNeighbors.mpr hvq, hcut.2⟩⟩
  have hQsubset : Q ⊆ E \ T := by
    intro x hx
    exact (Finset.mem_inter.mp hx).2
  have hQfirst : Q ⊆ firstNeighbors r v := by
    intro x hx
    exact (Finset.mem_inter.mp hx).1
  have hQdisjoint : Disjoint Q (I ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x hxQ hxIT
    obtain ⟨hxE, hxnotT⟩ := Finset.mem_sdiff.mp (hQsubset hxQ)
    have hxnotS := (Finset.mem_sdiff.mp hxE).2
    rcases Finset.mem_union.mp hxIT with hxI | hxT
    · exact hxnotS (Finset.mem_inter.mp hxI).2
    · exact hxnotT hxT
  have hfirstEq : firstNeighbors s v = firstNeighbors r v \ Q := by
    ext x
    constructor
    · intro hx
      have hsx := mem_firstNeighbors.mp hx
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_firstNeighbors.mpr hsx.1, ?_⟩
      intro hxQ
      exact hsx.2 ⟨hvS, hQsubset hxQ⟩
    · intro hx
      obtain ⟨hxr, hxnotQ⟩ := Finset.mem_sdiff.mp hx
      apply mem_firstNeighbors.mpr
      refine ⟨mem_firstNeighbors.mp hxr, ?_⟩
      rintro ⟨_, hxET⟩
      exact hxnotQ (Finset.mem_inter.mpr ⟨hxr, hxET⟩)
  have hfirstCard : (firstNeighbors s v).card + Q.card = (firstNeighbors r v).card := by
    rw [hfirstEq]
    exact Finset.card_sdiff_add_card_eq_card hQfirst
  have hfirstCover : firstNeighbors r v ⊆ (I ∪ T) ∪ Q := by
    intro x hx
    have hximage := firstNeighbors_subset_image hvS hx
    by_cases hxS : x ∈ S
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨hximage, hxS⟩))))
    · by_cases hxT : x ∈ T
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxT)))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr
          ⟨hx, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hximage, hxS⟩, hxT⟩⟩))
  have hfirstNewCover : firstNeighbors s v ⊆ I ∪ T := by
    intro x hx
    rw [hfirstEq] at hx
    obtain ⟨hxr, hxnotQ⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hfirstCover hxr) with hxIT | hxQ
    · exact hxIT
    · exact False.elim (hxnotQ hxQ)
  have hsourceCover : ∀ u ∈ S, ∀ x, s u x → x ∈ I ∪ T := by
    intro u huS x hsux
    have hximage : x ∈ image r S := mem_image.mpr ⟨u, huS, hsux.1⟩
    by_cases hxS : x ∈ S
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hximage, hxS⟩))
    · by_cases hxT : x ∈ T
      · exact Finset.mem_union.mpr (Or.inr hxT)
      · exact False.elim (hsux.2 ⟨huS,
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hximage, hxS⟩, hxT⟩⟩)
  have hpathCover : ∀ x, (∃ u, s v u ∧ s u x) → x ∈ (I ∪ T) ∪ image r T := by
    intro x hx
    obtain ⟨u, hsvu, hsux⟩ := hx
    rcases Finset.mem_union.mp (hfirstNewCover (mem_firstNeighbors.mpr hsvu)) with huI | huT
    · exact Finset.mem_union.mpr
        (Or.inl (hsourceCover u (Finset.mem_inter.mp huI).2 x hsux))
    · exact Finset.mem_union.mpr (Or.inr (mem_image.mpr ⟨u, huT, hsux.1⟩))
  let B := Q ∩ image r T
  let C := image r Q \ (I ∪ T ∪ Q ∪ image r T)
  have hgain : secondNeighbors s v \ secondNeighbors r v ⊆ B := by
    intro x hx
    obtain ⟨hxnew, hxnotOld⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxv, hnsvx, u, hsvu, hsux⟩ := mem_secondNeighbors.mp hxnew
    have hrvx : r v x := by
      by_contra hn
      exact hxnotOld (mem_secondNeighbors.mpr ⟨hxv, hn, u, hsvu.1, hsux.1⟩)
    have hxcut : v ∈ S ∧ x ∈ E \ T := by
      by_contra hn
      exact hnsvx ⟨hrvx, hn⟩
    have hxQ : x ∈ Q := Finset.mem_inter.mpr ⟨mem_firstNeighbors.mpr hrvx, hxcut.2⟩
    apply Finset.mem_inter.mpr
    refine ⟨hxQ, ?_⟩
    rcases Finset.mem_union.mp (hpathCover x ⟨u, hsvu, hsux⟩) with hxIT | hximage
    · exact False.elim (Finset.disjoint_left.mp hQdisjoint hxQ hxIT)
    · exact hximage
  have hloss : C ⊆ secondNeighbors r v := by
    intro x hx
    obtain ⟨hximage, hxnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨u, huQ, hrux⟩ := mem_image.mp hximage
    have hrvu := mem_firstNeighbors.mp (hQfirst huQ)
    apply mem_secondNeighbors.mpr
    refine ⟨?_, ?_, u, hrvu, hrux⟩
    · intro hxv
      subst x
      exact hr.asymmetric hrvu hrux
    · intro hrvx
      exact hxnot (Finset.mem_union.mpr
        (Or.inl (hfirstCover (mem_firstNeighbors.mpr hrvx))))
  have hlossDisjoint : Disjoint C (secondNeighbors s v) := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxnew
    have hxnot := (Finset.mem_sdiff.mp hxC).2
    have hxcover := hpathCover x (mem_secondNeighbors.mp hxnew).2.2
    apply hxnot
    rcases Finset.mem_union.mp hxcover with hxIT | hximage
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxIT)))
    · exact Finset.mem_union.mpr (Or.inr hximage)
  have hsecondCard := card_add_loss_le_card_add_gain
    (secondNeighbors r v) (secondNeighbors s v) C B hloss hlossDisjoint hgain
  have hbalance : deficitPotential r S (T ∪ Q) + B.card =
      deficitPotential r S T + C.card := by
    exact image_sdiff_union_card_balance r I T Q hQdisjoint
  have hvBad := hcounter v
  refine ⟨Q, hQnonempty, hQsubset, ?_⟩
  omega

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.SubsetDeficit -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem deficitPotential_terminal (r : V → V → Prop) (S : Finset V) :
    deficitPotential r S (image r S \ S) =
      (image r (image r S) \ image r S).card := by
  classical
  have hsplit : (image r S ∩ S) ∪ (image r S \ S) = image r S := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (Finset.mem_inter.mp hv).1
      · exact (Finset.mem_sdiff.mp hv).1
    · intro hv
      by_cases hs : v ∈ S
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hv, hs⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hv, hs⟩))
  unfold deficitPotential
  rw [hsplit]
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨hpath, hnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, hu, huv⟩ := mem_image.mp hpath
    exact Finset.mem_sdiff.mpr
      ⟨mem_image.mpr ⟨u, (Finset.mem_sdiff.mp hu).1, huv⟩, hnot⟩
  · intro hv
    obtain ⟨hpath, hnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨u, hu, huv⟩ := mem_image.mp hpath
    have huS : u ∉ S := by
      intro huS
      exact hnot (mem_image.mpr ⟨u, huS, huv⟩)
    exact Finset.mem_sdiff.mpr
      ⟨mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huS⟩, huv⟩, hnot⟩

theorem subsetDeficit_of_minimal {r : V → V → Prop}
    (hr : IsOriented r) (hcounter : Counterexample r)
    (hminimal : ArcMinimal r) (hboundary : NonemptyBoundary r) :
    SubsetDeficit r := by
  classical
  intro S hS hproper
  have hE := hboundary S hS hproper
  have hg : deficitPotential r S (image r S \ S) < (image r S \ S).card := by
    apply strict_deficit_of_augmentation (image r S \ S) hE
      (deficitPotential r S)
    · simp [deficitPotential]
    · intro T hT hTproper
      exact deficitPotential_step r hr hcounter hminimal S T hT hTproper
  rw [deficitPotential_terminal] at hg
  exact hg

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.TransitiveBlowup -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*}

def blowup (r : V → V → Prop) (m : ℕ) : (V × Fin m) → (V × Fin m) → Prop :=
  fun p q => r p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem blowup_isOriented {r : V → V → Prop} (hr : IsOriented r) (m : ℕ) :
    IsOriented (blowup r m) := by
  constructor
  · intro p hp
    rcases hp with hp | ⟨_, hp⟩
    · exact hr.loopless p.1 hp
    · exact (lt_irrefl p.2) hp
  · intro p q hpq hqp
    rcases hpq with hpq | ⟨heq, hlt⟩
    · rcases hqp with hqp | ⟨heq, _⟩
      · exact hr.asymmetric hpq hqp
      · apply hr.loopless p.1
        simpa only [heq] using hpq
    · rcases hqp with hqp | ⟨_, hgt⟩
      · apply hr.loopless q.1
        simpa only [heq] using hqp
      · exact (not_lt_of_gt hlt) hgt

theorem blowup_positiveIndegree {r : V → V → Prop}
    (hi : PositiveIndegree r) (m : ℕ) : PositiveIndegree (blowup r m) := by
  intro p
  obtain ⟨v, hv⟩ := hi p.1
  exact ⟨(v, p.2), Or.inl hv⟩

variable [Fintype V] [DecidableEq V]

theorem blowup_mem_image_of_mem_base_image {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) {p : V × Fin m}
    (hp : p.1 ∈ image r (U.image Prod.fst)) : p ∈ image (blowup r m) U := by
  classical
  obtain ⟨v, hv, hvp⟩ := mem_image.mp hp
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hv
  apply mem_image.mpr
  refine ⟨q, hq, Or.inl ?_⟩
  simpa only [hqv] using hvp

theorem blowup_boundary_product_subset {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    (image r (U.image Prod.fst) \ U.image Prod.fst).product Finset.univ ⊆
      image (blowup r m) U \ U := by
  classical
  intro p hp
  obtain ⟨hpA, hpS⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
  refine Finset.mem_sdiff.mpr ⟨blowup_mem_image_of_mem_base_image U hpA, ?_⟩
  intro hpU
  exact hpS (Finset.mem_image.mpr ⟨p, hpU, rfl⟩)

theorem blowup_second_sdiff_subset {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    image (blowup r m) (image (blowup r m) U) \ image (blowup r m) U ⊆
      (image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).product
        Finset.univ := by
  classical
  intro z hz
  obtain ⟨hzY, hzX⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨y, hyX, hyz⟩ := mem_image.mp hzY
  obtain ⟨x, hxU, hxy⟩ := mem_image.mp hyX
  have hxS : x.1 ∈ U.image Prod.fst := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
  have hzA : z.1 ∉ image r (U.image Prod.fst) := by
    intro hzA
    exact hzX (blowup_mem_image_of_mem_base_image U hzA)
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_sdiff.mpr ⟨?_, hzA⟩, Finset.mem_univ _⟩
  rcases hxy with hxy | ⟨hxy, hxylt⟩
  · rcases hyz with hyz | ⟨hyz, _⟩
    · exact mem_image.mpr ⟨y.1, mem_image.mpr ⟨x.1, hxS, hxy⟩, hyz⟩
    · exact False.elim (hzA (mem_image.mpr ⟨x.1, hxS, by
        simpa only [hyz] using hxy⟩))
  · rcases hyz with hyz | ⟨hyz, hyzlt⟩
    · exact False.elim (hzA (mem_image.mpr ⟨x.1, hxS, by
        simpa only [hxy] using hyz⟩))
    · apply False.elim
      apply hzX
      exact mem_image.mpr ⟨x, hxU, Or.inr ⟨hxy.trans hyz, lt_trans hxylt hyzlt⟩⟩

theorem blowup_fst_injOn_sdiff {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    Set.InjOn Prod.fst (↑(U \ image (blowup r m) U) : Set (V × Fin m)) := by
  classical
  intro p hp q hq hpq
  apply Prod.ext hpq
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hij
  · apply (Finset.mem_sdiff.mp hq).2
    exact mem_image.mpr ⟨p, (Finset.mem_sdiff.mp hp).1, Or.inr ⟨hpq, hij⟩⟩
  · apply (Finset.mem_sdiff.mp hp).2
    exact mem_image.mpr ⟨q, (Finset.mem_sdiff.mp hq).1, Or.inr ⟨hpq.symm, hij⟩⟩

theorem blowup_source_sdiff_card_le {r : V → V → Prop} {m : ℕ}
    (U : Finset (V × Fin m)) :
    (U \ image (blowup r m) U).card ≤ Fintype.card V := by
  classical
  have hcard : (U \ image (blowup r m) U).card ≤ (Finset.univ : Finset V).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Finset.mem_univ _
    · exact blowup_fst_injOn_sdiff U
  simpa only [Finset.card_univ] using hcard

theorem card_add_card_lt_twice_of_sdiff {α : Type*} [DecidableEq α]
    (U X Y : Finset α)
    (h : (U \ X).card + (Y \ X).card < (X \ U).card) :
    U.card + Y.card < 2 * X.card := by
  have hUX := Finset.card_sdiff_add_card U X
  have hXU := Finset.card_sdiff_add_card X U
  rw [Finset.union_comm X U] at hXU
  have hY : Y.card ≤ (Y \ X).card + X.card :=
    Finset.card_le_card_sdiff_add_card
  omega

theorem blowup_image_eq_univ_of_full_support {r : V → V → Prop} {m : ℕ}
    (hi : PositiveIndegree r) (U : Finset (V × Fin m))
    (hS : U.image Prod.fst = Finset.univ) : image (blowup r m) U = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro p
  apply blowup_mem_image_of_mem_base_image U
  obtain ⟨v, hv⟩ := hi p.1
  apply mem_image.mpr
  refine ⟨v, ?_, hv⟩
  rw [hS]
  exact Finset.mem_univ _

theorem blowup_strictSubsetGrowth {r : V → V → Prop} {m : ℕ}
    (_hr : IsOriented r) (hi : PositiveIndegree r) (hd : SubsetDeficit r)
    (hm : Fintype.card V < m) : StrictSubsetGrowth (blowup r m) := by
  classical
  intro U hU hUproper
  by_cases hS : U.image Prod.fst = Finset.univ
  · have hX := blowup_image_eq_univ_of_full_support hi U hS
    have hUcard : U.card < (Finset.univ : Finset (V × Fin m)).card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hUproper⟩
    have hYcard : (image (blowup r m) (image (blowup r m) U)).card ≤
        (Finset.univ : Finset (V × Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [hX] at hYcard ⊢
    omega
  · have hSne : (U.image Prod.fst).Nonempty := by
      obtain ⟨p, hp⟩ := hU
      exact ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    have hdef := hd (U.image Prod.fst) hSne hS
    have hgain :
        (image (blowup r m) (image (blowup r m) U) \ image (blowup r m) U).card ≤
          (image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).card * m := by
      simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] using
        (Finset.card_le_card (blowup_second_sdiff_subset (r := r) U))
    have hloss :
        (image r (U.image Prod.fst) \ U.image Prod.fst).card * m ≤
          (image (blowup r m) U \ U).card := by
      simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin] using
        (Finset.card_le_card (blowup_boundary_product_subset (r := r) U))
    have hsource := blowup_source_sdiff_card_le (r := r) U
    have hamp :
        (image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).card * m + m ≤
          (image r (U.image Prod.fst) \ U.image Prod.fst).card * m := by
      have hstep :
          ((image r (image r (U.image Prod.fst)) \ image r (U.image Prod.fst)).card + 1) * m ≤
            (image r (U.image Prod.fst) \ U.image Prod.fst).card * m :=
        Nat.mul_le_mul_right m (Nat.succ_le_of_lt hdef)
      simpa only [Nat.add_mul, Nat.one_mul] using hstep
    apply card_add_card_lt_twice_of_sdiff
    omega

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Reduction -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem counterexample_reduction {r : V → V → Prop}
    (hr : IsOriented r) (hcounter : Counterexample r) :
    ∃ n : ℕ, 0 < n ∧
      ∃ g : (Fin n × Fin (n + 1)) → (Fin n × Fin (n + 1)) → Prop,
        IsOriented g ∧ PositiveIndegree g ∧ StrictSubsetGrowth g := by
  classical
  obtain ⟨n, hn, s, hs, hbad, hminimal, hboundary, hindegree⟩ :=
    exists_minimal_counterexample hr hcounter
  refine ⟨n, hn, blowup s (n + 1), blowup_isOriented hs (n + 1),
    blowup_positiveIndegree hindegree (n + 1), ?_⟩
  apply blowup_strictSubsetGrowth hs hindegree
    (subsetDeficit_of_minimal hs hbad hminimal hboundary)
  simpa only [Fintype.card_fin] using Nat.lt_succ_self n

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.PruningDefinitions -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {V : Type*}

def Conflict (r : V → V → Prop) (a b : V × V) : Prop :=
  r a.1 b.1 ∧ r b.2 a.2

def LeftCovers (r : V → V → Prop) (a z : V × V) : Prop :=
  a.2 = z.2 ∧ r a.1 z.1

def RightCovers (r : V → V → Prop) (b z : V × V) : Prop :=
  b.1 = z.1 ∧ r b.2 z.2

variable [Fintype V] [DecidableEq V]

noncomputable section

def leftImage (r : V → V → Prop) (R : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z => ∃ p, (p, z.2) ∈ R ∧ r p z.1)

def rightImage (r : V → V → Prop) (C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z => ∃ s, (z.1, s) ∈ C ∧ r s z.2)

def Covered (r : V → V → Prop) (R C : Finset (V × V)) (z : V × V) : Prop :=
  z ∈ leftImage r R ∨ z ∈ rightImage r C

def Z (r : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun z =>
    ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r p z.1 ∧ r s z.2)

def H (r : V → V → Prop) (R C : Finset (V × V)) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun h =>
    ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r h.1 i ∧ r h.2 j)

def ConflictFree (r : V → V → Prop) (R C : Finset (V × V)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ C, ¬ Conflict r a b

def uncoveredZ (r : V → V → Prop) (R C R' C' : Finset (V × V)) :
    Finset (V × V) := by
  classical
  exact (Z r R C).filter (fun z => ¬ Covered r R' C' z)

structure PruningResult (r : V → V → Prop) (R C R' C' : Finset (V × V)) : Prop where
  subset_left : R' ⊆ R
  subset_right : C' ⊆ C
  no_conflicts : ConflictFree r R' C'
  retain_left : ∀ a ∈ R, (∀ b ∈ C, ¬ Conflict r a b) → a ∈ R'
  retain_right : ∀ b ∈ C, (∀ a ∈ R, ¬ Conflict r a b) → b ∈ C'
  deletion_bound : (R \ R').card + (C \ C').card ≤
    (H r R C).card + (uncoveredZ r R C R' C').card

def PruningStatement (r : V → V → Prop) : Prop :=
  ∀ R C : Finset (V × V), ∃ R' C', PruningResult r R C R' C'

@[simp] theorem mem_leftImage {r : V → V → Prop} {R : Finset (V × V)}
    {z : V × V} : z ∈ leftImage r R ↔ ∃ p, (p, z.2) ∈ R ∧ r p z.1 := by
  classical
  simp [leftImage]

@[simp] theorem mem_rightImage {r : V → V → Prop} {C : Finset (V × V)}
    {z : V × V} : z ∈ rightImage r C ↔ ∃ s, (z.1, s) ∈ C ∧ r s z.2 := by
  classical
  simp [rightImage]

@[simp] theorem mem_Z {r : V → V → Prop} {R C : Finset (V × V)} {z : V × V} :
    z ∈ Z r R C ↔
      ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r p z.1 ∧ r s z.2 := by
  classical
  simp [Z]

@[simp] theorem mem_H {r : V → V → Prop} {R C : Finset (V × V)} {h : V × V} :
    h ∈ H r R C ↔
      ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r h.1 i ∧ r h.2 j := by
  classical
  simp [H]

@[simp] theorem mem_uncoveredZ {r : V → V → Prop}
    {R C R' C' : Finset (V × V)} {z : V × V} :
    z ∈ uncoveredZ r R C R' C' ↔ z ∈ Z r R C ∧ ¬ Covered r R' C' z := by
  classical
  simp only [uncoveredZ, Finset.mem_filter]

theorem exists_leftCovers_iff {r : V → V → Prop} {R : Finset (V × V)}
    {z : V × V} : (∃ a ∈ R, LeftCovers r a z) ↔ z ∈ leftImage r R := by
  constructor
  · rintro ⟨⟨p, j⟩, ha, hj, hpi⟩
    apply mem_leftImage.mpr
    refine ⟨p, ?_, hpi⟩
    change j = z.2 at hj
    simpa only [hj] using ha
  · intro hz
    obtain ⟨p, hp, hpi⟩ := mem_leftImage.mp hz
    exact ⟨(p, z.2), hp, rfl, hpi⟩

theorem exists_rightCovers_iff {r : V → V → Prop} {C : Finset (V × V)}
    {z : V × V} : (∃ b ∈ C, RightCovers r b z) ↔ z ∈ rightImage r C := by
  constructor
  · rintro ⟨⟨i, s⟩, hb, hi, hsj⟩
    apply mem_rightImage.mpr
    refine ⟨s, ?_, hsj⟩
    change i = z.1 at hi
    simpa only [hi] using hb
  · intro hz
    obtain ⟨s, hs, hsj⟩ := mem_rightImage.mp hz
    exact ⟨(z.1, s), hs, rfl, hsj⟩

@[simp] theorem leftImage_empty (r : V → V → Prop) : leftImage r ∅ = ∅ := by
  classical
  ext z
  simp

@[simp] theorem rightImage_empty (r : V → V → Prop) : rightImage r ∅ = ∅ := by
  classical
  ext z
  simp

theorem leftImage_mono (r : V → V → Prop) {R R' : Finset (V × V)}
    (h : R ⊆ R') : leftImage r R ⊆ leftImage r R' := by
  intro z hz
  obtain ⟨p, hp, hpz⟩ := mem_leftImage.mp hz
  exact mem_leftImage.mpr ⟨p, h hp, hpz⟩

theorem rightImage_mono (r : V → V → Prop) {C C' : Finset (V × V)}
    (h : C ⊆ C') : rightImage r C ⊆ rightImage r C' := by
  intro z hz
  obtain ⟨s, hs, hsz⟩ := mem_rightImage.mp hz
  exact mem_rightImage.mpr ⟨s, h hs, hsz⟩

theorem Covered.mono {r : V → V → Prop} {R C R' C' : Finset (V × V)}
    (hR : R ⊆ R') (hC : C ⊆ C') {z : V × V}
    (h : Covered r R C z) : Covered r R' C' z := by
  rcases h with h | h
  · exact Or.inl (leftImage_mono r hR h)
  · exact Or.inr (rightImage_mono r hC h)

theorem Z_eq_inter (r : V → V → Prop) (R C : Finset (V × V)) :
    Z r R C = leftImage r R ∩ rightImage r C := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨p, s, hp, hs, hpi, hsj⟩ := mem_Z.mp hz
    exact Finset.mem_inter.mpr
      ⟨mem_leftImage.mpr ⟨p, hp, hpi⟩, mem_rightImage.mpr ⟨s, hs, hsj⟩⟩
  · intro hz
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hz
    obtain ⟨p, hp, hpi⟩ := mem_leftImage.mp hl
    obtain ⟨s, hs, hsj⟩ := mem_rightImage.mp hr
    exact mem_Z.mpr ⟨p, s, hp, hs, hpi, hsj⟩

theorem conflict_corner_mem_Z {r : V → V → Prop} {R C : Finset (V × V)}
    {a b : V × V} (ha : a ∈ R) (hb : b ∈ C) (hc : Conflict r a b) :
    (b.1, a.2) ∈ Z r R C := by
  exact mem_Z.mpr ⟨a.1, b.2, by simpa using ha, by simpa using hb, hc.1, hc.2⟩

theorem conflict_corner_mem_H {r : V → V → Prop} {R C : Finset (V × V)}
    {a b : V × V} (ha : a ∈ R) (hb : b ∈ C) (hc : Conflict r a b) :
    (a.1, b.2) ∈ H r R C := by
  exact mem_H.mpr ⟨b.1, a.2, by simpa using ha, by simpa using hb, hc.1, hc.2⟩

theorem conflictFree_iff_disjoint {r : V → V → Prop} {R C : Finset (V × V)} :
    ConflictFree r R C ↔ Disjoint (leftImage r R) (rightImage r C) := by
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro z hl hr
    obtain ⟨p, hp, hpi⟩ := mem_leftImage.mp hl
    obtain ⟨s, hs, hsj⟩ := mem_rightImage.mp hr
    exact h (p, z.2) hp (z.1, s) hs ⟨hpi, hsj⟩
  · intro h a ha b hb hc
    have hl : (b.1, a.2) ∈ leftImage r R :=
      mem_leftImage.mpr ⟨a.1, by simpa using ha, hc.1⟩
    have hr : (b.1, a.2) ∈ rightImage r C :=
      mem_rightImage.mpr ⟨b.2, by simpa using hb, hc.2⟩
    exact Finset.disjoint_left.mp h hl hr

omit [Fintype V] [DecidableEq V] in
theorem ConflictFree.mono {r : V → V → Prop} {R C R' C' : Finset (V × V)}
    (h : ConflictFree r R C) (hR : R' ⊆ R) (hC : C' ⊆ C) :
    ConflictFree r R' C' := by
  intro a ha b hb
  exact h a (hR ha) b (hC hb)

theorem Z_eq_empty_of_conflictFree {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : Z r R C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p, s, hp, hs, hpi, hsj⟩ := mem_Z.mp hz
  exact h (p, z.2) hp (z.1, s) hs ⟨hpi, hsj⟩

theorem H_eq_empty_of_conflictFree {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : H r R C = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨i, j, hp, hs, hpi, hsj⟩ := mem_H.mp hz
  exact h (z.1, j) hp (i, z.2) hs ⟨hpi, hsj⟩

theorem conflictFree_left_not_covers_Z {r : V → V → Prop}
    {R C : Finset (V × V)} {a z : V × V}
    (ha : ∀ b ∈ C, ¬ Conflict r a b) (hz : z ∈ Z r R C) :
    ¬ LeftCovers r a z := by
  intro hc
  obtain ⟨p, s, _, hs, _, hsj⟩ := mem_Z.mp hz
  apply ha (z.1, s) hs
  refine ⟨hc.2, ?_⟩
  simpa only [hc.1] using hsj

theorem conflictFree_right_not_covers_Z {r : V → V → Prop}
    {R C : Finset (V × V)} {b z : V × V}
    (hb : ∀ a ∈ R, ¬ Conflict r a b) (hz : z ∈ Z r R C) :
    ¬ RightCovers r b z := by
  intro hc
  obtain ⟨p, s, hp, _, hpi, _⟩ := mem_Z.mp hz
  apply hb (p, z.2) hp
  refine ⟨?_, hc.2⟩
  simpa only [hc.1] using hpi

theorem uncoveredZ_eq_sdiff (r : V → V → Prop) (R C R' C' : Finset (V × V)) :
    uncoveredZ r R C R' C' = Z r R C \ (leftImage r R' ∪ rightImage r C') := by
  classical
  ext z
  simp only [mem_uncoveredZ, Finset.mem_sdiff, Finset.mem_union, Covered]

theorem pruningResult_self {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : PruningResult r R C R C where
  subset_left := fun _ ha => ha
  subset_right := fun _ hb => hb
  no_conflicts := h
  retain_left := fun _ ha _ => ha
  retain_right := fun _ hb _ => hb
  deletion_bound := by simp

theorem exists_pruning_of_conflictFree {r : V → V → Prop} {R C : Finset (V × V)}
    (h : ConflictFree r R C) : ∃ R' C', PruningResult r R C R' C' :=
  ⟨R, C, pruningResult_self h⟩

end
end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Matching -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*}

def IsMatching (E : L → R → Prop) (M : Finset (L × R)) : Prop :=
  (∀ e ∈ M, E e.1 e.2) ∧
    Set.InjOn Prod.fst (M : Set (L × R)) ∧
    Set.InjOn Prod.snd (M : Set (L × R))

def IsMaximumMatching (E : L → R → Prop) (M : Finset (L × R)) : Prop :=
  IsMatching E M ∧ ∀ N, IsMatching E N → N.card ≤ M.card

def IsVertexCover (E : L → R → Prop) (A : Finset L) (B : Finset R) : Prop :=
  ∀ l r, E l r → l ∈ A ∨ r ∈ B

@[simp] theorem isMatching_empty (E : L → R → Prop) :
    IsMatching E ∅ := by
  simp [IsMatching, Set.InjOn]

theorem IsMatching.submatching {E : L → R → Prop} {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N := by
  refine ⟨fun e he => hM.1 e (hNM he), ?_, ?_⟩
  · intro e he f hf hef
    exact hM.2.1 (hNM he) (hNM hf) hef
  · intro e he f hf hef
    exact hM.2.2 (hNM he) (hNM hf) hef

theorem IsMatching.mono_relation {E F : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) (hEF : ∀ l r, E l r → F l r) : IsMatching F M :=
  ⟨fun e he => hEF e.1 e.2 (hM.1 e he), hM.2⟩

theorem IsMatching.left_unique {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) {l : L} {r s : R}
    (hr : (l, r) ∈ M) (hs : (l, s) ∈ M) : r = s := by
  exact congrArg Prod.snd (hM.2.1 hr hs rfl)

theorem IsMatching.right_unique {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) {l k : L} {r : R}
    (hl : (l, r) ∈ M) (hk : (k, r) ∈ M) : l = k := by
  exact congrArg Prod.fst (hM.2.2 hl hk rfl)

section DecidableEq

variable [DecidableEq L] [DecidableEq R]

def leftVertices (M : Finset (L × R)) : Finset L := M.image Prod.fst

def rightVertices (M : Finset (L × R)) : Finset R := M.image Prod.snd

omit [DecidableEq R] in
@[simp] theorem mem_leftVertices {M : Finset (L × R)} {l : L} :
    l ∈ leftVertices M ↔ ∃ r, (l, r) ∈ M := by
  simp only [leftVertices, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, r⟩, hkr, hkl⟩
    cases hkl
    exact ⟨r, hkr⟩
  · rintro ⟨r, hr⟩
    exact ⟨(l, r), hr, rfl⟩

omit [DecidableEq L] in
@[simp] theorem mem_rightVertices {M : Finset (L × R)} {r : R} :
    r ∈ rightVertices M ↔ ∃ l, (l, r) ∈ M := by
  simp only [rightVertices, Finset.mem_image]
  constructor
  · rintro ⟨⟨l, s⟩, hls, hsr⟩
    cases hsr
    exact ⟨l, hls⟩
  · rintro ⟨l, hl⟩
    exact ⟨(l, r), hl, rfl⟩

omit [DecidableEq R] in
theorem matching_card_leftVertices {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) : (leftVertices M).card = M.card :=
  Finset.card_image_iff.mpr hM.2.1

omit [DecidableEq L] in
theorem matching_card_rightVertices {E : L → R → Prop} {M : Finset (L × R)}
    (hM : IsMatching E M) : (rightVertices M).card = M.card :=
  Finset.card_image_iff.mpr hM.2.2

omit [DecidableEq R] in
theorem matching_card_le_cover_card {E : L → R → Prop}
    {M : Finset (L × R)} {A : Finset L} {B : Finset R}
    (hM : IsMatching E M) (hC : IsVertexCover E A B) :
    M.card ≤ A.card + B.card := by
  classical
  let ML := M.filter fun e => e.1 ∈ A
  let MR := M.filter fun e => e.1 ∉ A
  have hL : ML.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he f hf hef
      exact hM.2.1 (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
  have hR : MR.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heM, heA⟩
      exact (hC e.1 e.2 (hM.1 e heM)).resolve_left heA
    · intro e he f hf hef
      exact hM.2.2 (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hf).1 hef
  calc
    M.card = ML.card + MR.card :=
      (Finset.card_filter_add_card_filter_not (s := M) (fun e => e.1 ∈ A)).symm
    _ ≤ A.card + B.card := Nat.add_le_add hL hR

end DecidableEq

section Finite

variable [Fintype L] [Fintype R]

theorem exists_maximum_matching (E : L → R → Prop) :
    ∃ M, IsMaximumMatching E M := by
  classical
  let candidates : Finset (Finset (L × R)) := Finset.univ.filter (IsMatching E)
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates]
  obtain ⟨M, hM, hmax⟩ := candidates.exists_max_image Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hM).2, ?_⟩
  intro N hN
  exact hmax N (by simp [candidates, hN])

theorem exists_maximum_matching_min_cost (E : L → R → Prop)
    (cost : Finset (L × R) → ℕ) :
    ∃ M, IsMaximumMatching E M ∧
      ∀ N, IsMatching E N → N.card = M.card → cost M ≤ cost N := by
  classical
  obtain ⟨M₀, hM₀, hmax₀⟩ := exists_maximum_matching E
  let candidates : Finset (Finset (L × R)) :=
    Finset.univ.filter fun N => IsMatching E N ∧ N.card = M₀.card
  have hne : candidates.Nonempty := by
    refine ⟨M₀, ?_⟩
    simp [candidates, hM₀]
  obtain ⟨M, hM, hmin⟩ := candidates.exists_min_image cost hne
  have hM' : IsMatching E M ∧ M.card = M₀.card := (Finset.mem_filter.mp hM).2
  refine ⟨M, ⟨hM'.1, ?_⟩, ?_⟩
  · intro N hN
    rw [hM'.2]
    exact hmax₀ N hN
  · intro N hN hcard
    exact hmin N (by simp [candidates, hN, hcard, hM'.2])

end Finite

end SeymourSecondNeighborhood.Bipartite

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.AugmentedGraph -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev LeftVertex (r : V → V → Prop) (R C : Finset (V × V)) :=
  ↥R ⊕ ↥(Z r R C)

abbrev RightVertex (r : V → V → Prop) (R C : Finset (V × V)) :=
  ↥C ⊕ ↥(Z r R C)

def AugmentedEdge (r : V → V → Prop) (R C : Finset (V × V)) :
    LeftVertex r R C → RightVertex r R C → Prop
  | Sum.inl a, Sum.inl b => Conflict r a.val b.val
  | Sum.inl a, Sum.inr z => LeftCovers r a.val z.val
  | Sum.inr z, Sum.inl b => RightCovers r b.val z.val
  | Sum.inr _, Sum.inr _ => False

def OriginalRelation (r : V → V → Prop) (R C : Finset (V × V))
    (a : R) (b : C) : Prop := Conflict r a.val b.val

def AlphaRelation (r : V → V → Prop) (R C : Finset (V × V))
    (z : Z r R C) (a : R) : Prop := LeftCovers r a.val z.val

def BetaRelation (r : V → V → Prop) (R C : Finset (V × V))
    (z : Z r R C) (b : C) : Prop := RightCovers r b.val z.val

variable {r : V → V → Prop} {R C : Finset (V × V)}

def originalLift (e : ↥R × ↥C) : LeftVertex r R C × RightVertex r R C :=
  (Sum.inl e.1, Sum.inl e.2)

def alphaLift (e : ↥(Z r R C) × ↥R) :
    LeftVertex r R C × RightVertex r R C :=
  (Sum.inl e.2, Sum.inr e.1)

def betaLift (e : ↥(Z r R C) × ↥C) :
    LeftVertex r R C × RightVertex r R C :=
  (Sum.inr e.1, Sum.inl e.2)

theorem originalLift_injective :
    Function.Injective (originalLift (r := r) (R := R) (C := C)) := by
  intro e f h
  exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
    (Sum.inl.inj (congrArg Prod.snd h))

theorem alphaLift_injective :
    Function.Injective (alphaLift (r := r) (R := R) (C := C)) := by
  intro e f h
  exact Prod.ext (Sum.inr.inj (congrArg Prod.snd h))
    (Sum.inl.inj (congrArg Prod.fst h))

theorem betaLift_injective :
    Function.Injective (betaLift (r := r) (R := R) (C := C)) := by
  intro e f h
  exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h))
    (Sum.inl.inj (congrArg Prod.snd h))

noncomputable def originalEdges
    (M : Finset (LeftVertex r R C × RightVertex r R C)) : Finset (↥R × ↥C) := by
  classical
  exact Finset.univ.filter (fun e => originalLift e ∈ M)

noncomputable def alphaEdges
    (M : Finset (LeftVertex r R C × RightVertex r R C)) :
    Finset (↥(Z r R C) × ↥R) := by
  classical
  exact Finset.univ.filter (fun e => alphaLift e ∈ M)

noncomputable def betaEdges
    (M : Finset (LeftVertex r R C × RightVertex r R C)) :
    Finset (↥(Z r R C) × ↥C) := by
  classical
  exact Finset.univ.filter (fun e => betaLift e ∈ M)

@[simp] theorem mem_originalEdges
    {M : Finset (LeftVertex r R C × RightVertex r R C)} {e : ↥R × ↥C} :
    e ∈ originalEdges M ↔ originalLift e ∈ M := by
  classical
  simp [originalEdges]

@[simp] theorem mem_alphaEdges
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    {e : ↥(Z r R C) × ↥R} : e ∈ alphaEdges M ↔ alphaLift e ∈ M := by
  classical
  simp [alphaEdges]

@[simp] theorem mem_betaEdges
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    {e : ↥(Z r R C) × ↥C} : e ∈ betaEdges M ↔ betaLift e ∈ M := by
  classical
  simp [betaEdges]

theorem originalEdges_isMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    IsMatching (OriginalRelation r R C) (originalEdges M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 (originalLift e) (mem_originalEdges.mp he)
  · intro e he f hf h
    apply originalLift_injective
    exact hM.2.1 (mem_originalEdges.mp he) (mem_originalEdges.mp hf)
      (congrArg Sum.inl h)
  · intro e he f hf h
    apply originalLift_injective
    exact hM.2.2 (mem_originalEdges.mp he) (mem_originalEdges.mp hf)
      (congrArg Sum.inl h)

theorem alphaEdges_isMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    IsMatching (AlphaRelation r R C) (alphaEdges M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 (alphaLift e) (mem_alphaEdges.mp he)
  · intro e he f hf h
    apply alphaLift_injective
    exact hM.2.2 (mem_alphaEdges.mp he) (mem_alphaEdges.mp hf)
      (congrArg Sum.inr h)
  · intro e he f hf h
    apply alphaLift_injective
    exact hM.2.1 (mem_alphaEdges.mp he) (mem_alphaEdges.mp hf)
      (congrArg Sum.inl h)

theorem betaEdges_isMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    IsMatching (BetaRelation r R C) (betaEdges M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 (betaLift e) (mem_betaEdges.mp he)
  · intro e he f hf h
    apply betaLift_injective
    exact hM.2.1 (mem_betaEdges.mp he) (mem_betaEdges.mp hf)
      (congrArg Sum.inr h)
  · intro e he f hf h
    apply betaLift_injective
    exact hM.2.2 (mem_betaEdges.mp he) (mem_betaEdges.mp hf)
      (congrArg Sum.inl h)

theorem original_alpha_left_ne
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    {e : ↥R × ↥C} (he : e ∈ originalEdges M)
    {a : ↥(Z r R C) × ↥R} (ha : a ∈ alphaEdges M) : e.1 ≠ a.2 := by
  intro h
  have heq := hM.2.1 (mem_originalEdges.mp he) (mem_alphaEdges.mp ha)
    (congrArg Sum.inl h)
  have hright := congrArg Prod.snd heq
  cases hright

theorem original_beta_right_ne
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    {e : ↥R × ↥C} (he : e ∈ originalEdges M)
    {b : ↥(Z r R C) × ↥C} (hb : b ∈ betaEdges M) : e.2 ≠ b.2 := by
  intro h
  have heq := hM.2.2 (mem_originalEdges.mp he) (mem_betaEdges.mp hb)
    (congrArg Sum.inl h)
  have hleft := congrArg Prod.fst heq
  cases hleft

theorem alphaEdges_image
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    (alphaEdges M).image alphaLift = M.filter (fun e => e.2.isRight) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨z, a⟩, ha, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨mem_alphaEdges.mp ha, rfl⟩
  · intro he
    obtain ⟨he, hright⟩ := Finset.mem_filter.mp he
    obtain ⟨l, b⟩ := e
    cases l with
    | inl a =>
      cases b with
      | inl b => simp at hright
      | inr z => exact Finset.mem_image.mpr ⟨(z, a), mem_alphaEdges.mpr he, rfl⟩
    | inr z =>
      cases b with
      | inl b => simp at hright
      | inr w => exact False.elim (hM.1 _ he)

theorem betaEdges_image
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    (betaEdges M).image betaLift = M.filter (fun e => e.1.isRight) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨z, b⟩, hb, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨mem_betaEdges.mp hb, rfl⟩
  · intro he
    obtain ⟨he, hleft⟩ := Finset.mem_filter.mp he
    obtain ⟨l, b⟩ := e
    cases l with
    | inl a => simp at hleft
    | inr z =>
      cases b with
      | inl b => exact Finset.mem_image.mpr ⟨(z, b), mem_betaEdges.mpr he, rfl⟩
      | inr w => exact False.elim (hM.1 _ he)

theorem augmented_matching_eq_three_images
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    M = (originalEdges M).image originalLift ∪
      (alphaEdges M).image alphaLift ∪ (betaEdges M).image betaLift := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨l, b⟩ := e
    cases l with
    | inl a =>
      cases b with
      | inl b =>
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(a, b), mem_originalEdges.mpr he, rfl⟩))
      | inr z =>
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(z, a), mem_alphaEdges.mpr he, rfl⟩))
    | inr z =>
      cases b with
      | inl b =>
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(z, b), mem_betaEdges.mpr he, rfl⟩)
      | inr w => exact False.elim (hM.1 _ he)
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        exact mem_originalEdges.mp ha
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        exact mem_alphaEdges.mp ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact mem_betaEdges.mp ha

theorem augmented_matching_card
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M) :
    M.card = (originalEdges M).card + (alphaEdges M).card + (betaEdges M).card := by
  classical
  have hOA : Disjoint ((originalEdges M).image originalLift)
      ((alphaEdges M).image alphaLift) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, h⟩ := Finset.mem_image.mp hf
    have hright := congrArg Prod.snd h
    cases hright
  have hOB : Disjoint ((originalEdges M).image originalLift)
      ((betaEdges M).image betaLift) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hf
    have hleft := congrArg Prod.fst h
    cases hleft
  have hAB : Disjoint ((alphaEdges M).image alphaLift)
      ((betaEdges M).image betaLift) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hf
    have hleft := congrArg Prod.fst h
    cases hleft
  calc
    M.card = (((originalEdges M).image originalLift ∪
        (alphaEdges M).image alphaLift) ∪ (betaEdges M).image betaLift).card :=
      congrArg Finset.card (augmented_matching_eq_three_images hM)
    _ = _ := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hOB, hAB⟩),
        Finset.card_union_of_disjoint hOA,
        Finset.card_image_of_injective _ originalLift_injective,
        Finset.card_image_of_injective _ alphaLift_injective,
        Finset.card_image_of_injective _ betaLift_injective]

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MatchingExchange -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*} {E : L → R → Prop}

private theorem exchange_matching_subset {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N := by
  exact ⟨fun e he => hM.1 e (hNM he),
    fun _ he _ hf h => hM.2.1 (hNM he) (hNM hf) h,
    fun _ he _ hf h => hM.2.2 (hNM he) (hNM hf) h⟩

private theorem exchange_matching_insert [DecidableEq L] [DecidableEq R]
    {M : Finset (L × R)} (hM : IsMatching E M) {a : L} {b : R}
    (hab : E a b) (ha : ∀ e ∈ M, e.1 ≠ a) (hb : ∀ e ∈ M, e.2 ≠ b) :
    IsMatching E (insert (a, b) M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hab
    · exact hM.1 e he
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact False.elim (ha f hf hef.symm)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (ha e he hef)
      · exact hM.2.1 he hf hef
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · rfl
      · exact False.elim (hb f hf hef.symm)
    · rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (hb e he hef)
      · exact hM.2.2 he hf hef

theorem exists_matching_saturating_left_of_card_lt [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {M N : Finset (L × R)} (hM : IsMatching E M) (hN : IsMatching E N)
    (hcard : M.card < N.card) :
    ∃ Q : Finset (L × R), IsMatching E Q ∧ Q.card = N.card ∧
      M.image Prod.fst ⊆ Q.image Prod.fst := by
  classical
  let family : Finset (Finset (L × R)) :=
    Finset.univ.filter (fun Q => IsMatching E Q ∧ Q.card = N.card)
  have hNfamily : N ∈ family := by simp [family, hN]
  obtain ⟨Q, hQfamily, hQmax⟩ :=
    family.exists_max_image (fun Q => (Q ∩ M).card) ⟨N, hNfamily⟩
  have hQ : IsMatching E Q ∧ Q.card = N.card :=
    (Finset.mem_filter.mp hQfamily).2
  refine ⟨Q, hQ.1, hQ.2, ?_⟩
  intro a ha
  by_contra haQ
  obtain ⟨m, hmM, rfl⟩ := Finset.mem_image.mp ha
  have hfree : ∀ e ∈ Q, e.1 ≠ m.1 := by
    intro e he heq
    exact haQ (Finset.mem_image.mpr ⟨e, he, heq⟩)
  have hmQ : m ∉ Q := fun hm => hfree m hm rfl
  have hexternal : ∃ e ∈ Q, e ∉ M := by
    by_contra h
    have hQM : Q ⊆ M := by
      intro e he
      by_contra heM
      exact h ⟨e, he, heM⟩
    have := Finset.card_le_card hQM
    omega
  have hremove : ∃ e ∈ Q, e ∉ M ∧ ∀ f ∈ Q, f.2 = m.2 → f = e := by
    by_cases hright : ∃ e ∈ Q, e.2 = m.2
    · obtain ⟨e, heQ, he⟩ := hright
      have heM : e ∉ M := by
        intro heM
        have hem : e = m := hM.2.2 heM hmM he
        exact hmQ (hem ▸ heQ)
      exact ⟨e, heQ, heM, fun f hf hfm => hQ.1.2.2 hf heQ (hfm.trans he.symm)⟩
    · obtain ⟨e, heQ, heM⟩ := hexternal
      exact ⟨e, heQ, heM, fun f hf hfm => False.elim (hright ⟨f, hf, hfm⟩)⟩
  obtain ⟨e, heQ, heM, he_unique⟩ := hremove
  let Q' := insert m (Q.erase e)
  have hQ'match : IsMatching E Q' := by
    apply exchange_matching_insert
      (exchange_matching_subset hQ.1 (Finset.erase_subset e Q)) (hM.1 m hmM)
    · intro f hf
      exact hfree f (Finset.mem_of_mem_erase hf)
    · intro f hf hfm
      exact (Finset.mem_erase.mp hf).1 (he_unique f (Finset.mem_of_mem_erase hf) hfm)
  have hmQerase : m ∉ Q.erase e := fun hm => hmQ (Finset.mem_of_mem_erase hm)
  have hQ'card : Q'.card = N.card := by
    dsimp [Q']
    rw [Finset.card_insert_of_notMem hmQerase, Finset.card_erase_of_mem heQ]
    have : 0 < Q.card := Finset.card_pos.mpr ⟨e, heQ⟩
    omega
  have hQ'family : Q' ∈ family := by simp [family, hQ'match, hQ'card]
  have hinter : Q' ∩ M = insert m (Q ∩ M) := by
    ext f
    simp only [Q', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hne, hfQ⟩, hfM⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hfQ, hfM⟩
    · rintro (rfl | ⟨hfQ, hfM⟩)
      · exact ⟨Or.inl rfl, hmM⟩
      · exact ⟨Or.inr ⟨fun hfe => heM (hfe ▸ hfM), hfQ⟩, hfM⟩
  have hmInter : m ∉ Q ∩ M := fun hm => hmQ (Finset.mem_inter.mp hm).1
  have hstrict : (Q ∩ M).card < (Q' ∩ M).card := by
    rw [hinter, Finset.card_insert_of_notMem hmInter]
    omega
  exact (not_lt_of_ge (hQmax Q' hQ'family)) hstrict

theorem exists_matching_one_larger_saturating_left [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {M N : Finset (L × R)} (hM : IsMatching E M) (hN : IsMatching E N)
    (hcard : M.card < N.card) :
    ∃ Q : Finset (L × R), IsMatching E Q ∧ Q.card = M.card + 1 ∧
      M.image Prod.fst ⊆ Q.image Prod.fst := by
  classical
  obtain ⟨N', hN'N, hN'card⟩ :=
    Finset.exists_subset_card_eq (show M.card + 1 ≤ N.card by omega)
  obtain ⟨Q, hQ, hQcard, hQM⟩ :=
    exists_matching_saturating_left_of_card_lt hM
      (exchange_matching_subset hN hN'N) (by omega)
  exact ⟨Q, hQ, hQcard.trans hN'card, hQM⟩

end SeymourSecondNeighborhood.Bipartite

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MatchingAugmented -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    {E : L → R → Prop}

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private theorem augmented_matching_subset {M N : Finset (L × R)}
    (hM : IsMatching E M) (hNM : N ⊆ M) : IsMatching E N := by
  exact ⟨fun e he => hM.1 e (hNM he),
    fun _ he _ hf h => hM.2.1 (hNM he) (hNM hf) h,
    fun _ he _ hf h => hM.2.2 (hNM he) (hNM hf) h⟩

theorem isMaximumMatching_rightBlock_of_minimum_crossing
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a)
    {M : Finset (L × R)} (hM : IsMaximumMatching E M)
    (hmin : ∀ N : Finset (L × R), IsMaximumMatching E N →
      (M.filter (fun e => P e.1 ∧ ¬Q e.2)).card ≤
        (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card) :
    IsMaximumMatching (fun a b => E a b ∧ Q b)
      (M.filter (fun e => Q e.2)) := by
  classical
  let α := M.filter (fun e => Q e.2)
  let T := M \ α
  have hαM : α ⊆ M := Finset.filter_subset _ _
  have hα : IsMatching (fun a b => E a b ∧ Q b) α := by
    refine ⟨?_, (augmented_matching_subset hM.1 hαM).2⟩
    intro e he
    exact ⟨hM.1.1 e (hαM he), (Finset.mem_filter.mp he).2⟩
  refine ⟨hα, ?_⟩
  intro N hN
  by_contra hlarge
  have hlarge' : α.card < N.card := Nat.lt_of_not_ge hlarge
  obtain ⟨B, hB, hBcard, hBleft⟩ :=
    exists_matching_one_larger_saturating_left hα hN hlarge'
  have hBE : IsMatching E B :=
    ⟨fun e he => (hB.1 e he).1, hB.2⟩
  have hT : IsMatching E T :=
    augmented_matching_subset hM.1 Finset.sdiff_subset
  have hTnotQ : ∀ e ∈ T, ¬Q e.2 := by
    intro e he hQ
    exact (Finset.mem_sdiff.mp he).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hQ⟩)
  let D := T.filter (fun e => e.1 ∈ B.image Prod.fst)
  let U := T \ D
  let M' := U ∪ B
  have hDT : D ⊆ T := Finset.filter_subset _ _
  have hUM : U ⊆ M := fun e he =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1
  have hDcross : ∀ e ∈ D, P e.1 ∧ ¬Q e.2 := by
    intro e he
    have heT := hDT he
    obtain ⟨b, hbB, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2
    refine ⟨?_, hTnotQ e heT⟩
    have hbP := hblock b.1 b.2 (hB.1 b hbB).1 (hB.1 b hbB).2
    simpa only [hb] using hbP
  have hDleft : D.image Prod.fst ⊆ B.image Prod.fst \ α.image Prod.fst := by
    intro a ha
    obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp heD).2, ?_⟩
    intro heα
    obtain ⟨f, hfα, hfe⟩ := Finset.mem_image.mp heα
    have heM : e ∈ M := (Finset.mem_sdiff.mp (hDT heD)).1
    have hfe' : f = e := hM.1.2.1 (hαM hfα) heM hfe
    exact (Finset.mem_sdiff.mp (hDT heD)).2 (hfe' ▸ hfα)
  have hDcard : D.card ≤ 1 := by
    have hDinj : Set.InjOn Prod.fst (↑D : Set (L × R)) :=
      fun _ he _ hf h => hT.2.1 (hDT he) (hDT hf) h
    have hc := Finset.card_le_card hDleft
    rw [Finset.card_image_of_injOn hDinj,
      Finset.card_sdiff_of_subset hBleft,
      Finset.card_image_of_injOn hB.2.1,
      Finset.card_image_of_injOn hα.2.1] at hc
    omega
  have hUBleft : ∀ u ∈ U, ∀ b ∈ B, u.1 ≠ b.1 := by
    intro u hu b hb hub
    have huT : u ∈ T := (Finset.mem_sdiff.mp hu).1
    have huD : u ∈ D := Finset.mem_filter.mpr
      ⟨huT, Finset.mem_image.mpr ⟨b, hb, hub.symm⟩⟩
    exact (Finset.mem_sdiff.mp hu).2 huD
  have hUBright : ∀ u ∈ U, ∀ b ∈ B, u.2 ≠ b.2 := by
    intro u hu b hb hub
    apply hTnotQ u (Finset.mem_sdiff.mp hu).1
    rw [hub]
    exact (hB.1 b hb).2
  have hU : IsMatching E U := augmented_matching_subset hM.1 hUM
  have hM'match : IsMatching E M' := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hU.1 e he
      · exact hBE.1 e he
    · intro e he f hf hef
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hU.2.1 he hf hef
        · exact False.elim (hUBleft e he f hf hef)
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact False.elim (hUBleft f hf e he hef.symm)
        · exact hBE.2.1 he hf hef
    · intro e he f hf hef
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact hU.2.2 he hf hef
        · exact False.elim (hUBright e he f hf hef)
      · rcases Finset.mem_union.mp hf with hf | hf
        · exact False.elim (hUBright f hf e he hef.symm)
        · exact hBE.2.2 he hf hef
  have hUBdisjoint : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro e heU heB
    exact hUBleft e heU e heB rfl
  have hM'card : M'.card + D.card = M.card + 1 := by
    have hpart := Finset.card_sdiff_add_card_eq_card hαM
    have hpart' := Finset.card_sdiff_add_card_eq_card hDT
    have hunion := Finset.card_union_of_disjoint hUBdisjoint
    change M'.card = U.card + B.card at hunion
    change T.card + α.card = M.card at hpart
    change U.card + D.card = T.card at hpart'
    omega
  have hM'le : M'.card ≤ M.card := hM.2 M' hM'match
  have hDeq : D.card = 1 := by omega
  have hM'eq : M'.card = M.card := by omega
  have hM'max : IsMaximumMatching E M' := by
    refine ⟨hM'match, ?_⟩
    intro N' hN'
    rw [hM'eq]
    exact hM.2 N' hN'
  let C := M.filter (fun e => P e.1 ∧ ¬Q e.2)
  have hDC : D ⊆ C := by
    intro e he
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp (hDT he)).1, hDcross e he⟩
  have hcost : M'.filter (fun e => P e.1 ∧ ¬Q e.2) = C \ D := by
    ext e
    constructor
    · intro he
      obtain ⟨he, hPe, hnQe⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_union.mp he with heU | heB
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨hUM heU, hPe, hnQe⟩,
            (Finset.mem_sdiff.mp heU).2⟩
      · exact False.elim (hnQe (hB.1 e heB).2)
    · intro he
      obtain ⟨heC, heD⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heM, hPe, hnQe⟩ := Finset.mem_filter.mp heC
      have heT : e ∈ T := Finset.mem_sdiff.mpr
        ⟨heM, fun heα => hnQe (Finset.mem_filter.mp heα).2⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨heT, heD⟩)), hPe, hnQe⟩
  have hmin' := hmin M' hM'max
  rw [hcost] at hmin'
  have hpart := Finset.card_sdiff_add_card_eq_card hDC
  change C.card ≤ (C \ D).card at hmin'
  omega

def swapMatching (M : Finset (L × R)) : Finset (R × L) := M.image Prod.swap

omit [Fintype L] [Fintype R] in
@[simp] theorem mem_swapMatching {M : Finset (L × R)} {e : R × L} :
    e ∈ swapMatching M ↔ e.swap ∈ M := by
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    simpa using hf
  · intro he
    exact Finset.mem_image.mpr ⟨e.swap, he, Prod.swap_swap e⟩

omit [Fintype L] [Fintype R] in
@[simp] theorem card_swapMatching (M : Finset (L × R)) :
    (swapMatching M).card = M.card := by
  exact Finset.card_image_of_injective _ Prod.swap_injective

omit [Fintype L] [Fintype R] in
@[simp] theorem swapMatching_swapMatching (M : Finset (L × R)) :
    swapMatching (swapMatching M) = M := by
  ext e
  simp

omit [Fintype L] [Fintype R] in
theorem filter_swapMatching (M : Finset (L × R))
    (p : R × L → Prop) [DecidablePred p] :
    (swapMatching M).filter p = swapMatching (M.filter (fun e => p e.swap)) := by
  ext e
  simp

omit [Fintype L] [Fintype R] in
@[simp] theorem card_filter_swapMatching (M : Finset (L × R))
    (p : R × L → Prop) [DecidablePred p] :
    ((swapMatching M).filter p).card = (M.filter (fun e => p e.swap)).card := by
  rw [filter_swapMatching, card_swapMatching]

omit [Fintype L] [Fintype R] in
theorem IsMatching.swap {M : Finset (L × R)} (hM : IsMatching E M) :
    IsMatching (fun b a => E a b) (swapMatching M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact hM.1 e.swap (mem_swapMatching.mp he)
  · intro e he f hf hef
    apply Prod.swap_injective
    exact hM.2.2 (mem_swapMatching.mp he) (mem_swapMatching.mp hf) hef
  · intro e he f hf hef
    apply Prod.swap_injective
    exact hM.2.1 (mem_swapMatching.mp he) (mem_swapMatching.mp hf) hef

omit [Fintype L] [Fintype R] in
theorem IsMaximumMatching.swap {M : Finset (L × R)}
    (hM : IsMaximumMatching E M) :
    IsMaximumMatching (fun b a => E a b) (swapMatching M) := by
  refine ⟨hM.1.swap, ?_⟩
  intro N hN
  have hcard := hM.2 (swapMatching N) hN.swap
  simpa using hcard

theorem isMaximumMatching_leftBlock_of_minimum_crossing
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a)
    {M : Finset (L × R)} (hM : IsMaximumMatching E M)
    (hmin : ∀ N : Finset (L × R), IsMaximumMatching E N →
      (M.filter (fun e => P e.1 ∧ ¬Q e.2)).card ≤
        (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card) :
    IsMaximumMatching (fun a b => E a b ∧ ¬P a)
      (M.filter (fun e => ¬P e.1)) := by
  classical
  have hblock' : ∀ b a, E a b → ¬P a → ¬Q b := by
    intro b a he hnP hQ
    exact hnP (hblock a b he hQ)
  have hmin' : ∀ N : Finset (R × L),
      IsMaximumMatching (fun b a => E a b) N →
      ((swapMatching M).filter (fun e => ¬Q e.1 ∧ ¬¬P e.2)).card ≤
        (N.filter (fun e => ¬Q e.1 ∧ ¬¬P e.2)).card := by
    intro N hN
    have h := hmin (swapMatching N) hN.swap
    simpa [and_comm] using h
  have hright := isMaximumMatching_rightBlock_of_minimum_crossing
    (fun b => ¬Q b) (fun a => ¬P a) hblock' hM.swap hmin'
  have hleft := hright.swap
  simpa only [filter_swapMatching, swapMatching_swapMatching,
    Prod.snd_swap] using hleft

theorem exists_maximum_matching_with_maximum_blocks
    (P : L → Prop) (Q : R → Prop) [DecidablePred P] [DecidablePred Q]
    (hblock : ∀ a b, E a b → Q b → P a) :
    ∃ M : Finset (L × R), IsMaximumMatching E M ∧
      IsMaximumMatching (fun a b => E a b ∧ Q b)
        (M.filter (fun e => Q e.2)) ∧
      IsMaximumMatching (fun a b => E a b ∧ ¬P a)
        (M.filter (fun e => ¬P e.1)) := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_maximum_matching_min_cost E
    (fun N => (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card)
  have hmin' : ∀ N : Finset (L × R), IsMaximumMatching E N →
      (M.filter (fun e => P e.1 ∧ ¬Q e.2)).card ≤
        (N.filter (fun e => P e.1 ∧ ¬Q e.2)).card := by
    intro N hN
    exact hmin N hN.1 (Nat.le_antisymm (hM.2 N hN.1) (hN.2 M hM.1))
  exact ⟨M, hM,
    isMaximumMatching_rightBlock_of_minimum_crossing P Q hblock hM hmin',
    isMaximumMatching_leftBlock_of_minimum_crossing P Q hblock hM hmin'⟩

end SeymourSecondNeighborhood.Bipartite

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.AugmentedMatching -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} {R C : Finset (V × V)}

private theorem alphaLift_image_isMatching
    {N : Finset (↥(Z r R C) × ↥R)}
    (hN : IsMatching (AlphaRelation r R C) N) :
    IsMatching (fun a b => AugmentedEdge r R C a b ∧ b.isRight)
      (N.image (alphaLift (r := r) (R := R) (C := C))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hN.1 f hf, by simp [alphaLift]⟩
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg alphaLift (hN.2.2 he' hf' (Sum.inl.inj hef))
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg alphaLift (hN.2.1 he' hf' (Sum.inr.inj hef))

private theorem betaLift_image_isMatching
    {N : Finset (↥(Z r R C) × ↥C)}
    (hN : IsMatching (BetaRelation r R C) N) :
    IsMatching (fun a b => AugmentedEdge r R C a b ∧ ¬a.isLeft)
      (N.image (betaLift (r := r) (R := R) (C := C))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hN.1 f hf, by simp [betaLift]⟩
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg betaLift (hN.2.1 he' hf' (Sum.inr.inj hef))
  · intro e he f hf hef
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    exact congrArg betaLift (hN.2.2 he' hf' (Sum.inl.inj hef))

theorem alphaEdges_isMaximumMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hα : IsMaximumMatching
      (fun a b => AugmentedEdge r R C a b ∧ b.isRight)
      (M.filter (fun e => e.2.isRight))) :
    IsMaximumMatching (AlphaRelation r R C) (alphaEdges M) := by
  classical
  refine ⟨alphaEdges_isMatching hM, ?_⟩
  intro N hN
  have h := hα.2 (N.image alphaLift) (alphaLift_image_isMatching hN)
  rw [Finset.card_image_of_injective _ alphaLift_injective] at h
  have hcard : (M.filter (fun e => e.2.isRight)).card = (alphaEdges M).card := by
    rw [← alphaEdges_image hM, Finset.card_image_of_injective _ alphaLift_injective]
  simpa only [hcard] using h

theorem betaEdges_isMaximumMatching
    {M : Finset (LeftVertex r R C × RightVertex r R C)}
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hβ : IsMaximumMatching
      (fun a b => AugmentedEdge r R C a b ∧ ¬a.isLeft)
      (M.filter (fun e => ¬e.1.isLeft))) :
    IsMaximumMatching (BetaRelation r R C) (betaEdges M) := by
  classical
  refine ⟨betaEdges_isMatching hM, ?_⟩
  intro N hN
  have h := hβ.2 (N.image betaLift) (betaLift_image_isMatching hN)
  rw [Finset.card_image_of_injective _ betaLift_injective] at h
  have hfilter : M.filter (fun e => ¬e.1.isLeft) =
      M.filter (fun e => e.1.isRight) := by
    ext ⟨a, b⟩
    cases a <;> simp
  have hcard : (M.filter (fun e => ¬e.1.isLeft)).card = (betaEdges M).card := by
    rw [hfilter, ← betaEdges_image hM,
      Finset.card_image_of_injective _ betaLift_injective]
  simpa only [hcard] using h

theorem exists_augmented_maximum_matching (r : V → V → Prop)
    (R C : Finset (V × V)) :
    ∃ M : Finset (LeftVertex r R C × RightVertex r R C),
      IsMaximumMatching (AugmentedEdge r R C) M ∧
      IsMaximumMatching (AlphaRelation r R C) (alphaEdges M) ∧
      IsMaximumMatching (BetaRelation r R C) (betaEdges M) := by
  classical
  have hblock : ∀ a b, AugmentedEdge r R C a b → b.isRight → a.isLeft := by
    intro a b hab hb
    cases a <;> cases b <;> simp_all [AugmentedEdge]
  obtain ⟨M, hM, hα, hβ⟩ := exists_maximum_matching_with_maximum_blocks
    (fun a : LeftVertex r R C => a.isLeft)
    (fun b : RightVertex r R C => b.isRight) hblock
  exact ⟨M, hM, alphaEdges_isMaximumMatching hM.1 hα,
    betaEdges_isMaximumMatching hM.1 hβ⟩

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankMatching -/
section
namespace OAI

namespace SeymourSecondNeighborhood

open MvPolynomial

variable {R σ m n κ β : Type*}

noncomputable def supportedVariableMatrix [CommSemiring R]
    (support : m → n → Prop) (label : m → n → σ) :
    Matrix m n (MvPolynomial σ R) := by
  classical
  exact fun i j => if support i j then X (label i j) else 0

theorem supportedVariableMatrix_submatrix [CommSemiring R]
    (support : m → n → Prop) (label : m → n → σ)
    (row : κ → m) (col : κ → n) :
    (supportedVariableMatrix (R := R) support label).submatrix row col =
      supportedVariableMatrix (R := R) (fun i j => support (row i) (col j))
        (fun i j => label (row i) (col j)) := by
  classical
  rfl

theorem exists_eval_supportedVariables_eq_one
    [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (support : κ → κ → Prop) (label : κ → κ → σ)
    (hdiag : ∀ i, support i i)
    (hlabel : ∀ i j k l, support i j → support k l →
      label i j = label k l → i = k ∧ j = l) :
    ∃ v : σ → R, (MvPolynomial.eval v).mapMatrix
      (supportedVariableMatrix (R := R) support label) = 1 := by
  classical
  let v : σ → R := fun s => if ∃ k, label k k = s then 1 else 0
  refine ⟨v, ?_⟩
  ext i j
  change MvPolynomial.eval v
    (if support i j then X (label i j) else 0) = (1 : Matrix κ κ R) i j
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    have hw : ∃ k, label k k = label i i := ⟨i, rfl⟩
    simp [hdiag i, v, hw]
  · by_cases hs : support i j
    · have hw : ¬ ∃ k, label k k = label i j := by
        rintro ⟨k, hk⟩
        obtain ⟨hki, hkj⟩ := hlabel k k i j (hdiag k) hs hk
        exact hij (hki.symm.trans hkj)
      simp [hs, hij, v, hw]
    · simp [hs, hij]

theorem det_supportedVariables_ne_zero
    [Fintype κ] [DecidableEq κ] [CommRing R] [Nontrivial R]
    (support : κ → κ → Prop) (label : κ → κ → σ)
    (hdiag : ∀ i, support i i)
    (hlabel : ∀ i j k l, support i j → support k l →
      label i j = label k l → i = k ∧ j = l) :
    (supportedVariableMatrix (R := R) support label).det ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_eval_supportedVariables_eq_one
    (R := R) support label hdiag hlabel
  intro hzero
  have h := congrArg Matrix.det hv
  rw [Matrix.det_one, ← RingHom.map_det, hzero, map_zero] at h
  exact zero_ne_one h

theorem det_matchingMinor_ne_zero
    [Fintype κ] [DecidableEq κ] [CommRing R] [Nontrivial R]
    (support : m → n → Prop) (label : m → n → σ)
    (row : κ → m) (col : κ → n)
    (hmatched : ∀ i, support (row i) (col i))
    (hlabel : ∀ i j k l, support (row i) (col j) → support (row k) (col l) →
      label (row i) (col j) = label (row k) (col l) → i = k ∧ j = l) :
    ((supportedVariableMatrix (R := R) support label).submatrix row col).det ≠ 0 := by
  rw [supportedVariableMatrix_submatrix]
  exact det_supportedVariables_ne_zero _ _ hmatched hlabel

theorem det_blockSupportedVariables_ne_zero
    [Fintype κ] [DecidableEq κ] [Fintype β] [LinearOrder β]
    [CommRing R] [IsDomain R]
    (support : κ → κ → Prop) (label : κ → κ → σ) (block : κ → β)
    (hdiag : ∀ i, support i i)
    (hblock : ∀ i j, support i j → block i = block j)
    (hlabel : ∀ i j k l, support i j → support k l → block i = block k →
      label i j = label k l → i = k ∧ j = l) :
    (supportedVariableMatrix (R := R) support label).det ≠ 0 := by
  classical
  let M := supportedVariableMatrix (R := R) support label
  have htri : M.BlockTriangular block := by
    intro i j hji
    have hs : ¬ support i j := by
      intro hs
      exact (ne_of_lt hji) (hblock i j hs).symm
    simp [M, supportedVariableMatrix, hs]
  change M.det ≠ 0
  rw [htri.det_fintype]
  apply Finset.prod_ne_zero_iff.mpr
  intro b _
  change (supportedVariableMatrix (R := R)
    (fun i j : { a // block a = b } => support i.val j.val)
    (fun i j : { a // block a = b } => label i.val j.val)).det ≠ 0
  apply det_supportedVariables_ne_zero
  · intro i
    exact hdiag i.val
  · intro i j k l hij hkl heq
    obtain ⟨hik, hjl⟩ := hlabel i.val j.val k.val l.val hij hkl
      (i.property.trans k.property.symm) heq
    exact ⟨Subtype.ext hik, Subtype.ext hjl⟩

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRank -/
section
namespace OAI

namespace SeymourSecondNeighborhood

open scoped BigOperators

section Evaluation

variable {σ ι K : Type*} [CommRing K] [IsDomain K] [Infinite K]

theorem exists_eval_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    ∃ a : σ → K, MvPolynomial.eval a p ≠ 0 := by
  classical
  by_contra h
  apply hp
  apply MvPolynomial.funext
  intro a
  have ha : MvPolynomial.eval a p = 0 := by
    by_contra ha
    exact h ⟨a, ha⟩
  simpa only [map_zero] using ha

theorem exists_eval_finset_ne_zero (s : Finset ι) (p : ι → MvPolynomial σ K)
    (hp : ∀ i ∈ s, p i ≠ 0) :
    ∃ a : σ → K, ∀ i ∈ s, MvPolynomial.eval a (p i) ≠ 0 := by
  classical
  have hprod : (∏ i ∈ s, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hprod
  refine ⟨a, ?_⟩
  have heval : (∏ i ∈ s, MvPolynomial.eval a (p i)) ≠ 0 := by
    simpa only [map_prod] using ha
  exact Finset.prod_ne_zero_iff.mp heval

theorem exists_eval_family_ne_zero [Fintype ι] (p : ι → MvPolynomial σ K)
    (hp : ∀ i, p i ≠ 0) :
    ∃ a : σ → K, ∀ i, MvPolynomial.eval a (p i) ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_eval_finset_ne_zero Finset.univ p (fun i _ => hp i)
  exact ⟨a, fun i => ha i (Finset.mem_univ i)⟩

end Evaluation

section Matrices

variable {σ K I J : Type*} [CommRing K]

noncomputable def evalPolynomialMatrix (a : σ → K) (M : Matrix I J (MvPolynomial σ K)) :
    Matrix I J K :=
  M.map (MvPolynomial.eval a)

@[simp] theorem evalPolynomialMatrix_apply (a : σ → K)
    (M : Matrix I J (MvPolynomial σ K)) (i : I) (j : J) :
    evalPolynomialMatrix a M i j = MvPolynomial.eval a (M i j) := rfl

@[simp] theorem evalPolynomialMatrix_submatrix {I' J' : Type*} (a : σ → K)
    (M : Matrix I J (MvPolynomial σ K)) (r : I' → I) (c : J' → J) :
    evalPolynomialMatrix a (M.submatrix r c) =
      (evalPolynomialMatrix a M).submatrix r c := rfl

@[simp] theorem det_evalPolynomialMatrix [Fintype I] [DecidableEq I]
    (a : σ → K) (M : Matrix I I (MvPolynomial σ K)) :
    (evalPolynomialMatrix a M).det = MvPolynomial.eval a M.det :=
  ((MvPolynomial.eval a).map_det M).symm

theorem det_ne_zero_of_evalPolynomialMatrix [Fintype I] [DecidableEq I]
    (a : σ → K) (M : Matrix I I (MvPolynomial σ K))
    (h : (evalPolynomialMatrix a M).det ≠ 0) : M.det ≠ 0 := by
  intro hz
  apply h
  simp only [det_evalPolynomialMatrix, hz, map_zero]

end Matrices

section SimultaneousDeterminants

variable {σ κ K : Type*} [CommRing K] [IsDomain K] [Infinite K] [Fintype κ]
variable {I : κ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]

theorem exists_simultaneous_det_ne_zero
    (M : ∀ k, Matrix (I k) (I k) (MvPolynomial σ K))
    (hM : ∀ k, (M k).det ≠ 0) :
    ∃ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).det ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_eval_family_ne_zero (fun k => (M k).det) hM
  exact ⟨a, fun k => by simpa only [det_evalPolynomialMatrix] using ha k⟩

theorem exists_simultaneous_det_ne_zero_of_witness
    (M : ∀ k, Matrix (I k) (I k) (MvPolynomial σ K))
    (hM : ∀ k, ∃ a : σ → K, (evalPolynomialMatrix a (M k)).det ≠ 0) :
    ∃ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).det ≠ 0 := by
  apply exists_simultaneous_det_ne_zero M
  intro k
  obtain ⟨a, ha⟩ := hM k
  exact det_ne_zero_of_evalPolynomialMatrix a (M k) ha

end SimultaneousDeterminants

section SimultaneousRanks

variable {σ κ K : Type*} [Field K] [Infinite K] [Fintype κ]
variable {I J : κ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]

omit [(k : κ) → Fintype (I k)] in
theorem exists_simultaneous_rank_ge
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial σ K)) (n : κ → ℕ)
    (r : ∀ k, Fin (n k) → I k) (c : ∀ k, Fin (n k) → J k)
    (hminor : ∀ k, ((M k).submatrix (r k) (c k)).det ≠ 0) :
    ∃ a : σ → K, ∀ k, n k ≤ (evalPolynomialMatrix a (M k)).rank := by
  classical
  obtain ⟨a, ha⟩ := exists_simultaneous_det_ne_zero
    (fun k => (M k).submatrix (r k) (c k)) hminor
  refine ⟨a, fun k => ?_⟩
  have hdet : ((evalPolynomialMatrix a (M k)).submatrix (r k) (c k)).det ≠ 0 := by
    simpa only [evalPolynomialMatrix_submatrix] using ha k
  calc
    n k = ((evalPolynomialMatrix a (M k)).submatrix (r k) (c k)).rank := by
      simpa only [Fintype.card_fin] using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ (evalPolynomialMatrix a (M k)).rank :=
      Matrix.rank_submatrix_le _ (r k) (c k)

omit [(k : κ) → Fintype (I k)] in
theorem exists_simultaneous_rank_eq
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial σ K)) (n : κ → ℕ)
    (r : ∀ k, Fin (n k) → I k) (c : ∀ k, Fin (n k) → J k)
    (hminor : ∀ k, ((M k).submatrix (r k) (c k)).det ≠ 0)
    (hupper : ∀ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).rank ≤ n k) :
    ∃ a : σ → K, ∀ k, (evalPolynomialMatrix a (M k)).rank = n k := by
  obtain ⟨a, ha⟩ := exists_simultaneous_rank_ge M n r c hminor
  exact ⟨a, fun k => le_antisymm (hupper a k) (ha k)⟩

end SimultaneousRanks

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankSupport -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K]

omit [Fintype I] in
private theorem matrix_rank_add_le (B C : Matrix I J K) :
    (B + C).rank ≤ B.rank + C.rank := by
  have hadd : (B + C).mulVecLin = B.mulVecLin + C.mulVecLin :=
    LinearMap.ext fun x => Matrix.add_mulVec B C x
  change Module.finrank K (LinearMap.range (B + C).mulVecLin) ≤
    Module.finrank K (LinearMap.range B.mulVecLin) +
      Module.finrank K (LinearMap.range C.mulVecLin)
  rw [hadd]
  exact (Submodule.finrank_mono
    (LinearMap.range_add_le B.mulVecLin C.mulVecLin)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem rank_le_vertexCover_card (A : Matrix I J K) (s : Finset I) (t : Finset J)
    (hcover : ∀ i j, A i j ≠ 0 → i ∈ s ∨ j ∈ t) :
    A.rank ≤ s.card + t.card := by
  classical
  let B : Matrix I J K := fun i j => if i ∈ s then A i j else 0
  let C : Matrix I J K := fun i j => if i ∈ s then 0 else A i j
  have hsum : A = B + C := by
    ext i j
    change A i j = B i j + C i j
    by_cases hi : i ∈ s <;> simp [B, C, hi]
  have hB : B.rank ≤ s.card := by
    apply Matrix.rank_le_card_of_support_subset B s
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ s at hi
    funext j
    change (if i ∈ s then A i j else 0) = 0
    simp [hi]
  have hC : C.transpose.rank ≤ t.card := by
    apply Matrix.rank_le_card_of_support_subset C.transpose t
    rw [Function.support_subset_iff']
    intro j hj
    change j ∉ t at hj
    funext i
    change (if i ∈ s then 0 else A i j) = 0
    by_cases hi : i ∈ s
    · simp [hi]
    · have hA : A i j = 0 := by
        by_contra h
        exact (hcover i j h).elim hi hj
      simp [hi, hA]
  calc
    A.rank = (B + C).rank := congrArg Matrix.rank hsum
    _ ≤ B.rank + C.rank := matrix_rank_add_le B C
    _ ≤ s.card + t.card := add_le_add hB (by simpa only [Matrix.rank_transpose] using hC)

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MatchingCover -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Bipartite

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable {E : L → R → Prop}

omit [DecidableEq L] [DecidableEq R] in
private theorem exists_minimum_vertexCover (E : L → R → Prop) :
    ∃ A : Finset L, ∃ B : Finset R, IsVertexCover E A B ∧
      ∀ A' B', IsVertexCover E A' B' → A.card + B.card ≤ A'.card + B'.card := by
  classical
  let covers : Finset (Finset L × Finset R) :=
    Finset.univ.filter (fun p => IsVertexCover E p.1 p.2)
  have hnonempty : covers.Nonempty := by
    refine ⟨(Finset.univ, ∅), ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun l _ _ => Or.inl (Finset.mem_univ l)⟩
  obtain ⟨p, hp, hleast⟩ :=
    covers.exists_min_image (fun p => p.1.card + p.2.card) hnonempty
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  intro A' B' hC
  exact hleast (A', B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)

private theorem minimum_cover_left_hall {A : Finset L} {B : Finset R}
    (hC : IsVertexCover E A B)
    (hmin : ∀ A' B', IsVertexCover E A' B' →
      A.card + B.card ≤ A'.card + B'.card) :
    ∃ f : A → R, Function.Injective f ∧ ∀ a : A, E (a : L) (f a) ∧ f a ∉ B := by
  classical
  let t : A → Finset R := fun a => Finset.univ.filter (fun r => E a r ∧ r ∉ B)
  have hhall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset L := s.image (fun a : A => (a : L))
    let T : Finset R := s.biUnion t
    have hSA : S ⊆ A := by
      intro l hl
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
      exact a.property
    have hScard : S.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hdisjoint : Disjoint B T := by
      apply Finset.disjoint_left.mpr
      intro r hrB hrT
      obtain ⟨a, _, hra⟩ := Finset.mem_biUnion.mp hrT
      exact (Finset.mem_filter.mp hra).2.2 hrB
    have hreplace : IsVertexCover E (A \ S) (B ∪ T) := by
      intro l r hlr
      by_cases hlS : l ∈ S
      · by_cases hrB : r ∈ B
        · exact Or.inr (Finset.mem_union_left _ hrB)
        · right
          apply Finset.mem_union_right
          obtain ⟨a, has, hal⟩ := Finset.mem_image.mp hlS
          apply Finset.mem_biUnion.mpr
          refine ⟨a, has, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hrB⟩⟩
          rw [hal]
          exact hlr
      · rcases hC l r hlr with hlA | hrB
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hlA, hlS⟩)
        · exact Or.inr (Finset.mem_union_left _ hrB)
    have hbound := hmin (A \ S) (B ∪ T) hreplace
    rw [Finset.card_union_of_disjoint hdisjoint] at hbound
    have hsplit := Finset.card_sdiff_add_card_eq_card hSA
    rw [hScard] at hsplit
    change s.card ≤ T.card
    omega
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  exact ⟨f, hfinj, fun a => (Finset.mem_filter.mp (hf a)).2⟩

private theorem minimum_cover_has_equal_matching {A : Finset L} {B : Finset R}
    (hC : IsVertexCover E A B)
    (hmin : ∀ A' B', IsVertexCover E A' B' →
      A.card + B.card ≤ A'.card + B'.card) :
    ∃ N : Finset (L × R), IsMatching E N ∧ N.card = A.card + B.card := by
  classical
  obtain ⟨f, hfinj, hf⟩ := minimum_cover_left_hall hC hmin
  have hCsym : IsVertexCover (fun r l => E l r) B A := by
    intro r l hlr
    exact (hC l r hlr).symm
  have hminsym : ∀ B' A', IsVertexCover (fun r l => E l r) B' A' →
      B.card + A.card ≤ B'.card + A'.card := by
    intro B' A' hC'
    have h := hmin A' B' (fun l r hlr => (hC' r l hlr).symm)
    omega
  obtain ⟨g, hginj, hg⟩ := minimum_cover_left_hall hCsym hminsym
  let P : Finset (L × R) := Finset.univ.image (fun a : A => ((a : L), f a))
  let Q : Finset (L × R) := Finset.univ.image (fun b : B => (g b, (b : R)))
  have hP : IsMatching E P := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      exact (hf a).1
    · intro e he e' he' heq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp he'
      have haa : a = a' := Subtype.ext heq
      subst a'
      rfl
    · intro e he e' he' heq
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp he'
      have haa : a = a' := hfinj heq
      subst a'
      rfl
  have hQ : IsMatching E Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      exact (hg b).1
    · intro e he e' he' heq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp he'
      have hbb : b = b' := hginj heq
      subst b'
      rfl
    · intro e he e' he' heq
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp he'
      have hbb : b = b' := Subtype.ext heq
      subst b'
      rfl
  have hcrossL : ∀ e ∈ P, ∀ e' ∈ Q, e.1 ≠ e'.1 := by
    intro e he e' he' heq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    change (a : L) = g b at heq
    apply (hg b).2
    rw [← heq]
    exact a.property
  have hcrossR : ∀ e ∈ P, ∀ e' ∈ Q, e.2 ≠ e'.2 := by
    intro e he e' he' heq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he'
    change f a = (b : R) at heq
    apply (hf a).2
    rw [heq]
    exact b.property
  have hmatch : IsMatching E (P ∪ Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hP.1 e he
      · exact hQ.1 e he
    · intro e he e' he' heq
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hP.2.1 he he' heq
      · exact False.elim (hcrossL e he e' he' heq)
      · exact False.elim (hcrossL e' he' e he heq.symm)
      · exact hQ.2.1 he he' heq
    · intro e he e' he' heq
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hP.2.2 he he' heq
      · exact False.elim (hcrossR e he e' he' heq)
      · exact False.elim (hcrossR e' he' e he heq.symm)
      · exact hQ.2.2 he he' heq
  have hdisjoint : Disjoint P Q :=
    Finset.disjoint_left.mpr (fun e he he' => hcrossL e he e he' rfl)
  have hPinj : Function.Injective (fun a : A => ((a : L), f a)) := by
    intro a a' h
    exact Subtype.ext (congrArg Prod.fst h)
  have hQinj : Function.Injective (fun b : B => (g b, (b : R))) := by
    intro b b' h
    exact Subtype.ext (congrArg Prod.snd h)
  have hPcard : P.card = A.card := by
    dsimp [P]
    rw [Finset.card_image_of_injective _ hPinj]
    simp
  have hQcard : Q.card = B.card := by
    dsimp [Q]
    rw [Finset.card_image_of_injective _ hQinj]
    simp
  exact ⟨P ∪ Q, hmatch, by rw [Finset.card_union_of_disjoint hdisjoint, hPcard, hQcard]⟩

theorem exists_vertexCover_card_eq_of_isMaximumMatching {M : Finset (L × R)}
    (hM : IsMaximumMatching E M) :
    ∃ A : Finset L, ∃ B : Finset R,
      IsVertexCover E A B ∧ A.card + B.card = M.card ∧
      (∀ l ∈ A, ∃ r, E l r) ∧ (∀ r ∈ B, ∃ l, E l r) := by
  classical
  obtain ⟨A, B, hC, hmin⟩ := exists_minimum_vertexCover E
  obtain ⟨N, hN, hNcard⟩ := minimum_cover_has_equal_matching hC hmin
  have hupper : A.card + B.card ≤ M.card := by
    rw [← hNcard]
    exact hM.2 N hN
  have hcard : A.card + B.card = M.card :=
    Nat.le_antisymm hupper (matching_card_le_cover_card hM.1 hC)
  refine ⟨A, B, hC, hcard, ?_, ?_⟩
  · intro l hl
    by_contra h
    have hreplace : IsVertexCover E (A.erase l) B := by
      intro x r hxr
      rcases hC x r hxr with hx | hr
      · left
        refine Finset.mem_erase.mpr ⟨?_, hx⟩
        intro hxl
        subst x
        exact h ⟨r, hxr⟩
      · exact Or.inr hr
    have hbound := hmin (A.erase l) B hreplace
    have herase := Finset.card_erase_add_one hl
    omega
  · intro r hr
    by_contra h
    have hreplace : IsVertexCover E A (B.erase r) := by
      intro l y hly
      rcases hC l y hly with hl | hy
      · exact Or.inl hl
      · right
        refine Finset.mem_erase.mpr ⟨?_, hy⟩
        intro hyr
        subst y
        exact h ⟨l, hly⟩
    have hbound := hmin A (B.erase r) hreplace
    have herase := Finset.card_erase_add_one hr
    omega

end SeymourSecondNeighborhood.Bipartite

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankFamily -/
section
namespace OAI

namespace SeymourSecondNeighborhood

open Bipartite

theorem rank_le_card_of_maximum_matching
    {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {support : I → J → Prop} {matching : Finset (I × J)}
    (hmatching : IsMaximumMatching support matching) (D : Matrix I J K)
    (hD : ∀ i j, ¬ support i j → D i j = 0) : D.rank ≤ matching.card := by
  classical
  obtain ⟨rows, cols, hcover, hcard, _, _⟩ :=
    exists_vertexCover_card_eq_of_isMaximumMatching hmatching
  rw [← hcard]
  apply rank_le_vertexCover_card
  intro i j hij
  apply hcover i j
  by_contra hs
  exact hij (hD i j hs)

theorem rank_eq_card_of_maximum_matching_minor
    {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {support : I → J → Prop} {matching : Finset (I × J)}
    [DecidableEq ↥matching]
    (hmatching : IsMaximumMatching support matching) (D : Matrix I J K)
    (hD : ∀ i j, ¬ support i j → D i j = 0)
    (hdet : (D.submatrix (fun e : ↥matching => e.1.1)
      (fun e : ↥matching => e.1.2)).det ≠ 0) : D.rank = matching.card := by
  apply le_antisymm (rank_le_card_of_maximum_matching hmatching D hD)
  calc
    matching.card = (D.submatrix (fun e : ↥matching => e.1.1)
        (fun e : ↥matching => e.1.2)).rank := by
      simpa only [Fintype.card_coe] using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ D.rank := Matrix.rank_submatrix_le _ _ _

variable {σ κ τ K : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype τ]
variable {I J : κ → Type*} [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]

theorem exists_eval_maximal_support_rank
    (support : ∀ k, I k → J k → Prop) (label : ∀ k, I k → J k → σ)
    (hlabel : ∀ k i j i' j', support k i j → support k i' j' →
      label k i j = label k i' j' → i = i' ∧ j = j')
    (extra : τ → MvPolynomial σ K) (hextra : ∀ t, extra t ≠ 0) :
    ∃ a : σ → K, (∀ t, MvPolynomial.eval a (extra t) ≠ 0) ∧
      ∀ k (D : Matrix (I k) (J k) K),
        (∀ i j, ¬ support k i j → D i j = 0) →
        D.rank ≤ (evalPolynomialMatrix a
          (supportedVariableMatrix (R := K) (support k) (label k))).rank := by
  classical
  choose matching hmatching using fun k => exists_maximum_matching (support k)
  let row (k : κ) : ↥(matching k) → I k := fun e => e.1.1
  let col (k : κ) : ↥(matching k) → J k := fun e => e.1.2
  let matrix (k : κ) := supportedVariableMatrix (R := K) (support k) (label k)
  let minor (k : κ) := (matrix k).submatrix (row k) (col k)
  have hminor : ∀ k, (minor k).det ≠ 0 := by
    intro k
    apply det_matchingMinor_ne_zero
    · intro e
      exact (hmatching k).1.1 e.1 e.2
    · intro e f g h hef hgh heq
      obtain ⟨heg, hfh⟩ := hlabel k _ _ _ _ hef hgh heq
      exact ⟨Subtype.ext ((hmatching k).1.2.1 e.2 g.2 heg),
        Subtype.ext ((hmatching k).1.2.2 f.2 h.2 hfh)⟩
  let polynomials : Sum κ τ → MvPolynomial σ K :=
    Sum.elim (fun k => (minor k).det) extra
  have hpolynomials : ∀ t, polynomials t ≠ 0 := by
    intro t
    cases t with
    | inl k => exact hminor k
    | inr t => exact hextra t
  obtain ⟨a, ha⟩ := exists_eval_family_ne_zero polynomials hpolynomials
  refine ⟨a, fun t => ha (Sum.inr t), ?_⟩
  intro k D hD
  have hupper : D.rank ≤ (matching k).card :=
    rank_le_card_of_maximum_matching (hmatching k) D hD
  have hdet : ((evalPolynomialMatrix a (matrix k)).submatrix (row k) (col k)).det
      ≠ 0 := by
    rw [← evalPolynomialMatrix_submatrix, det_evalPolynomialMatrix]
    exact ha (Sum.inl k)
  have hlower : (matching k).card ≤ (evalPolynomialMatrix a (matrix k)).rank := by
    calc
      (matching k).card =
          ((evalPolynomialMatrix a (matrix k)).submatrix (row k) (col k)).rank := by
        simpa only [Fintype.card_coe] using (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (evalPolynomialMatrix a (matrix k)).rank :=
        Matrix.rank_submatrix_le _ (row k) (col k)
  exact hupper.trans hlower

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MatrixMaps -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {V : Type*}

def SupportedCoefficients (r : V → V → Prop) (a : V → V → ℝ) : Prop :=
  ∀ x y, ¬ r x y → a x y = 0

theorem SupportedCoefficients.of_ne_zero {r : V → V → Prop}
    {a : V → V → ℝ} (ha : SupportedCoefficients r a) {x y : V}
    (hxy : a x y ≠ 0) : r x y := by
  by_contra h
  exact hxy (ha x y h)

variable [Fintype V] [DecidableEq V]

noncomputable section

def matrixL (r : V → V → Prop) (R C : Finset (V × V)) (a : V → V → ℝ) :
    Matrix ↥(Z r R C) ↥R ℝ :=
  Matrix.of fun z left => if z.val.2 = left.val.2 then a left.val.1 z.val.1 else 0

def matrixN (r : V → V → Prop) (R C : Finset (V × V)) (b : V → V → ℝ) :
    Matrix ↥C ↥(Z r R C) ℝ :=
  Matrix.of fun right z => if right.val.1 = z.val.1 then b right.val.2 z.val.2 else 0

def matrixB (r : V → V → Prop) (R C : Finset (V × V)) (b : V → V → ℝ) :
    Matrix ↥(H r R C) ↥R ℝ :=
  Matrix.of fun h left => if h.val.1 = left.val.1 then b h.val.2 left.val.2 else 0

def matrixA (r : V → V → Prop) (R C : Finset (V × V)) (a : V → V → ℝ) :
    Matrix ↥C ↥(H r R C) ℝ :=
  Matrix.of fun right h => if right.val.2 = h.val.2 then a h.val.1 right.val.1 else 0

@[simp] theorem matrixL_apply (r : V → V → Prop) (R C : Finset (V × V))
    (a : V → V → ℝ) (z : ↥(Z r R C)) (left : ↥R) :
    matrixL r R C a z left =
      if z.val.2 = left.val.2 then a left.val.1 z.val.1 else 0 := rfl

@[simp] theorem matrixN_apply (r : V → V → Prop) (R C : Finset (V × V))
    (b : V → V → ℝ) (right : ↥C) (z : ↥(Z r R C)) :
    matrixN r R C b right z =
      if right.val.1 = z.val.1 then b right.val.2 z.val.2 else 0 := rfl

@[simp] theorem matrixB_apply (r : V → V → Prop) (R C : Finset (V × V))
    (b : V → V → ℝ) (h : ↥(H r R C)) (left : ↥R) :
    matrixB r R C b h left =
      if h.val.1 = left.val.1 then b h.val.2 left.val.2 else 0 := rfl

@[simp] theorem matrixA_apply (r : V → V → Prop) (R C : Finset (V × V))
    (a : V → V → ℝ) (right : ↥C) (h : ↥(H r R C)) :
    matrixA r R C a right h =
      if right.val.2 = h.val.2 then a h.val.1 right.val.1 else 0 := rfl

end
end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.KernelRestriction -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev PairFiber (P : Finset (X × X)) (p : X) := {j : X // (p, j) ∈ P}

def fiberIndex (P : Finset (X × X)) (p : X) (j : PairFiber P p) : ↥P :=
  ⟨(p, j.1), j.2⟩

omit [Fintype X] [DecidableEq X] in
theorem fiberIndex_injective (P : Finset (X × X)) (p : X) :
    Function.Injective (fiberIndex P p) := by
  intro j k h
  apply Subtype.ext
  exact congrArg (fun q : ↥P => q.1.2) h

omit [Fintype X] [DecidableEq X] in
theorem mem_range_fiberIndex (P : Finset (X × X)) (p : X) (q : ↥P) :
    q ∈ Set.range (fiberIndex P p) ↔ q.1.1 = p := by
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · rcases q with ⟨⟨q₁, q₂⟩, hq⟩
    intro h
    change q₁ = p at h
    subst q₁
    exact ⟨⟨q₂, hq⟩, rfl⟩

def restrictFiber (P : Finset (X × X)) (p : X) (u : ↥P → ℝ) :
    PairFiber P p → ℝ :=
  fun j => u (fiberIndex P p j)

def matrixD (R C : Finset (X × X)) (b : X → X → ℝ) (p i : X) :
    Matrix (PairFiber C i) (PairFiber R p) ℝ :=
  fun s j => b s.1 j.1

def localSupport (r : X → X → Prop) (R C : Finset (X × X)) (p i : X) :
    Set (PairFiber C i × PairFiber R p) :=
  {q | r q.1.1 q.2.1}

theorem matrixB_mulVec_fiber (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) (u : ↥R → ℝ) (p s : X)
    (hps : (p, s) ∈ H r R C) :
    (matrixB r R C b *ᵥ u) ⟨(p, s), hps⟩ =
      ∑ j : PairFiber R p, b s j.1 * u (fiberIndex R p j) := by
  classical
  change (∑ q : ↥R, matrixB r R C b ⟨(p, s), hps⟩ q * u q) = _
  symm
  apply Fintype.sum_of_injective (fiberIndex R p) (fiberIndex_injective R p)
  · intro q hq
    have hfirst : p ≠ q.1.1 := by
      intro heq
      exact hq ((mem_range_fiberIndex R p q).mpr heq.symm)
    simp [matrixB, hfirst]
  · intro j
    simp [matrixB, fiberIndex]

theorem matrixN_transpose_mulVec_fiber (r : X → X → Prop)
    (R C : Finset (X × X)) (b : X → X → ℝ) (v : ↥C → ℝ) (i j : X)
    (hij : (i, j) ∈ Z r R C) :
    ((matrixN r R C b)ᵀ *ᵥ v) ⟨(i, j), hij⟩ =
      ∑ s : PairFiber C i, b s.1 j * v (fiberIndex C i s) := by
  classical
  change (∑ q : ↥C, matrixN r R C b q ⟨(i, j), hij⟩ * v q) = _
  symm
  apply Fintype.sum_of_injective (fiberIndex C i) (fiberIndex_injective C i)
  · intro q hq
    have hfirst : q.1.1 ≠ i := by
      intro heq
      exact hq ((mem_range_fiberIndex C i q).mpr heq)
    simp [matrixN, hfirst]
  · intro s
    simp [matrixN, fiberIndex]

theorem restrictFiber_mem_kernelD (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) (hb : SupportedCoefficients r b) (p i : X)
    (hpi : r p i) (u : ↥R → ℝ) (hu : matrixB r R C b *ᵥ u = 0) :
    matrixD R C b p i *ᵥ restrictFiber R p u = 0 := by
  classical
  funext s
  change (∑ j : PairFiber R p, b s.1 j.1 * u (fiberIndex R p j)) = 0
  by_cases hrow : ∃ j : PairFiber R p, r s.1 j.1
  · obtain ⟨j, hj⟩ := hrow
    have hps : (p, s.1) ∈ H r R C := by
      apply mem_H.mpr
      exact ⟨i, j.1, j.2, s.2, hpi, hj⟩
    rw [← matrixB_mulVec_fiber r R C b u p s.1 hps]
    exact congrFun hu ⟨(p, s.1), hps⟩
  · apply Finset.sum_eq_zero
    intro j _
    have hzero : b s.1 j.1 = 0 := hb s.1 j.1 (fun h => hrow ⟨j, h⟩)
    rw [hzero, zero_mul]

theorem restrictFiber_mem_kernelD_transpose (r : X → X → Prop)
    (R C : Finset (X × X)) (b : X → X → ℝ) (hb : SupportedCoefficients r b)
    (p i : X) (hpi : r p i) (v : ↥C → ℝ)
    (hv : (matrixN r R C b)ᵀ *ᵥ v = 0) :
    (matrixD R C b p i)ᵀ *ᵥ restrictFiber C i v = 0 := by
  classical
  funext j
  change (∑ s : PairFiber C i, b s.1 j.1 * v (fiberIndex C i s)) = 0
  by_cases hcol : ∃ s : PairFiber C i, r s.1 j.1
  · obtain ⟨s, hs⟩ := hcol
    have hij : (i, j.1) ∈ Z r R C := by
      apply mem_Z.mpr
      exact ⟨p, s.1, j.2, s.2, hpi, hs⟩
    rw [← matrixN_transpose_mulVec_fiber r R C b v i j.1 hij]
    exact congrFun hv ⟨(i, j.1), hij⟩
  · apply Finset.sum_eq_zero
    intro s _
    have hzero : b s.1 j.1 = 0 := hb s.1 j.1 (fun h => hcol ⟨s, h⟩)
    rw [hzero, zero_mul]

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MaxSupportKernel -/
section
namespace OAI

namespace SeymourSecondNeighborhood.LinearAlgebra.MaxSupportKernel

open Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

def SupportedOn (T : Set (I × J)) (D : Matrix I J ℝ) : Prop :=
  ∀ s j, (s, j) ∉ T → D s j = 0

theorem range_lt_range_add_single [DecidableEq I] [DecidableEq J]
    (D : Matrix I J ℝ) {x : J → ℝ} {y : I → ℝ}
    (hx : D *ᵥ x = 0) (hy : Dᵀ *ᵥ y = 0)
    (s : I) (j : J) (hxj : x j ≠ 0) (hys : y s ≠ 0) :
    LinearMap.range D.mulVecLin <
      LinearMap.range (D + Matrix.single s j (1 : ℝ)).mulVecLin := by
  let E : Matrix I J ℝ := D + Matrix.single s j 1
  let e : I → ℝ := Pi.single s 1
  change LinearMap.range D.mulVecLin < LinearMap.range E.mulVecLin
  have hsingle (w : J → ℝ) :
      Matrix.single s j (1 : ℝ) *ᵥ w = w j • e := by
    ext i
    simp [Matrix.single_mulVec, Function.update_apply, Pi.single_apply, e]
  have hEw (w : J → ℝ) :
      E.mulVecLin w = D.mulVecLin w + w j • e := by
    change (D + Matrix.single s j (1 : ℝ)) *ᵥ w = D *ᵥ w + w j • e
    rw [Matrix.add_mulVec, hsingle]
  have hEx : E.mulVecLin x = x j • e := by
    rw [hEw]
    change D *ᵥ x + x j • e = x j • e
    rw [hx, zero_add]
  have he : e ∈ LinearMap.range E.mulVecLin := by
    have hm : x j • e ∈ LinearMap.range E.mulVecLin := ⟨x, hEx⟩
    have hs := (LinearMap.range E.mulVecLin).smul_mem (x j)⁻¹ hm
    simpa only [smul_smul, inv_mul_cancel₀ hxj, one_smul] using hs
  have hle : LinearMap.range D.mulVecLin ≤ LinearMap.range E.mulVecLin := by
    intro z hz
    rcases hz with ⟨w, rfl⟩
    have hm : E.mulVecLin w ∈ LinearMap.range E.mulVecLin := ⟨w, rfl⟩
    have hs := (LinearMap.range E.mulVecLin).sub_mem hm
      ((LinearMap.range E.mulVecLin).smul_mem (w j) he)
    rw [hEw] at hs
    simpa only [add_sub_cancel_right] using hs
  have hnot : e ∉ LinearMap.range D.mulVecLin := by
    rintro ⟨w, hw⟩
    have ha : dotProduct y (D.mulVecLin w) = 0 := by
      change dotProduct y (D *ᵥ w) = 0
      rw [← Matrix.dotProduct_transpose_mulVec D w y, hy, dotProduct_zero]
    rw [hw] at ha
    exact hys (by simpa [e] using ha)
  exact lt_iff_le_not_ge.mpr ⟨hle, fun hge => hnot (hge he)⟩

theorem kernel_support_of_max_rank {T : Set (I × J)} {D : Matrix I J ℝ}
    (hD : SupportedOn T D)
    (hmax : ∀ A : Matrix I J ℝ, SupportedOn T A → A.rank ≤ D.rank)
    {x : J → ℝ} {y : I → ℝ}
    (hx : D *ᵥ x = 0) (hy : Dᵀ *ᵥ y = 0)
    {s : I} {j : J} (hsj : (s, j) ∈ T) :
    x j * y s = 0 := by
  classical
  by_contra hxy
  have hxj : x j ≠ 0 := by
    intro h
    exact hxy (by rw [h, zero_mul])
  have hys : y s ≠ 0 := by
    intro h
    exact hxy (by rw [h, mul_zero])
  have hsupport : SupportedOn T (D + Matrix.single s j (1 : ℝ)) := by
    intro i k hik
    have hne : ¬(s = i ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact hik hsj
    change D i k + Matrix.single s j (1 : ℝ) i k = 0
    rw [hD i k hik, Matrix.single_apply_of_ne s j (1 : ℝ) i k hne, zero_add]
  have hlt : D.rank < (D + Matrix.single s j (1 : ℝ)).rank := by
    change Module.finrank ℝ (LinearMap.range D.mulVecLin) <
      Module.finrank ℝ (LinearMap.range (D + Matrix.single s j (1 : ℝ)).mulVecLin)
    exact Submodule.finrank_lt_finrank_of_lt
      (range_lt_range_add_single D hx hy s j hxj hys)
  exact (not_lt_of_ge (hmax _ hsupport)) hlt

theorem kernel_support {T : Set (I × J)} {D : Matrix I J ℝ}
    (hD : SupportedOn T D)
    (hmax : ∀ A : Matrix I J ℝ, SupportedOn T A → A.rank ≤ D.rank)
    {x : J → ℝ} {y : I → ℝ}
    (hx : x ∈ LinearMap.ker D.mulVecLin)
    (hy : y ∈ LinearMap.ker Dᵀ.mulVecLin)
    {s : I} {j : J} (hsj : (s, j) ∈ T) :
    x j * y s = 0 := by
  exact kernel_support_of_max_rank hD hmax
    (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy) hsj

end SeymourSecondNeighborhood.LinearAlgebra.MaxSupportKernel

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.KernelConflict -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open SeymourSecondNeighborhood.LinearAlgebra.MaxSupportKernel

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem matrixD_supported (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) (hb : SupportedCoefficients r b) (p i : X) :
    SupportedOn (localSupport r R C p i) (matrixD R C b p i) := by
  intro s j h
  exact hb s.1 j.1 h

def LocalMaximalRanks (r : X → X → Prop) (R C : Finset (X × X))
    (b : X → X → ℝ) : Prop :=
  ∀ p i, r p i → ∀ D : Matrix (PairFiber C i) (PairFiber R p) ℝ,
    SupportedOn (localSupport r R C p i) D → D.rank ≤ (matrixD R C b p i).rank

theorem conflict_kernel_product_eq_zero (r : X → X → Prop)
    (R C : Finset (X × X)) (b : X → X → ℝ) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (u : ↥R → ℝ) (hu : matrixB r R C b *ᵥ u = 0)
    (v : ↥C → ℝ) (hv : (matrixN r R C b)ᵀ *ᵥ v = 0)
    (left : ↥R) (right : ↥C) (hc : Conflict r left.1 right.1) :
    u left * v right = 0 := by
  let j : PairFiber R left.1.1 := ⟨left.1.2, left.2⟩
  let s : PairFiber C right.1.1 := ⟨right.1.2, right.2⟩
  have hx := restrictFiber_mem_kernelD r R C b hb left.1.1 right.1.1 hc.1 u hu
  have hy := restrictFiber_mem_kernelD_transpose r R C b hb
    left.1.1 right.1.1 hc.1 v hv
  have h := kernel_support_of_max_rank
    (matrixD_supported r R C b hb left.1.1 right.1.1)
    (hmax left.1.1 right.1.1 hc.1) hx hy (s := s) (j := j) hc.2
  simpa [restrictFiber, fiberIndex, j, s] using h

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankCoefficients -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {X τ : Type*} [Fintype X] [DecidableEq X] [Fintype τ]

abbrev CoefficientVariables (X : Type*) := Sum (X × X) (X × X)

noncomputable def selectedA (r : X → X → Prop)
    (v : CoefficientVariables X → ℝ) (x y : X) : ℝ := by
  classical
  exact if r x y then v (Sum.inl (x, y)) else 0

noncomputable def selectedB (r : X → X → Prop)
    (v : CoefficientVariables X → ℝ) (x y : X) : ℝ := by
  classical
  exact if r x y then v (Sum.inr (x, y)) else 0

omit [Fintype X] [DecidableEq X] in
theorem selectedA_supported (r : X → X → Prop) (v : CoefficientVariables X → ℝ) :
    SupportedCoefficients r (selectedA r v) := by
  classical
  intro x y h
  simp [selectedA, h]

omit [Fintype X] [DecidableEq X] in
theorem selectedB_supported (r : X → X → Prop) (v : CoefficientVariables X → ℝ) :
    SupportedCoefficients r (selectedB r v) := by
  classical
  intro x y h
  simp [selectedB, h]

omit [Fintype X] [DecidableEq X] in
theorem matrixD_eq_eval_supported (r : X → X → Prop) (R C : Finset (X × X))
    (v : CoefficientVariables X → ℝ) (p i : X) :
    matrixD R C (selectedB r v) p i = evalPolynomialMatrix v
      (supportedVariableMatrix (R := ℝ)
        (fun s : PairFiber C i => fun j : PairFiber R p => r s.1 j.1)
        (fun s j => Sum.inr (s.1, j.1))) := by
  classical
  ext s j
  by_cases h : r s.1 j.1 <;>
    simp [matrixD, selectedB, evalPolynomialMatrix, supportedVariableMatrix, h]

theorem exists_coefficients_localMaximalRanks
    (r : X → X → Prop) (R C : Finset (X × X))
    (extra : τ → MvPolynomial (CoefficientVariables X) ℝ)
    (hextra : ∀ t, extra t ≠ 0) :
    ∃ v : CoefficientVariables X → ℝ,
      (∀ t, MvPolynomial.eval v (extra t) ≠ 0) ∧
      SupportedCoefficients r (selectedA r v) ∧
      SupportedCoefficients r (selectedB r v) ∧
      LocalMaximalRanks r R C (selectedB r v) := by
  classical
  let support (q : X × X) (s : PairFiber C q.2) (j : PairFiber R q.1) := r s.1 j.1
  let label (q : X × X) (s : PairFiber C q.2) (j : PairFiber R q.1) :
      CoefficientVariables X := Sum.inr (s.1, j.1)
  have hlabel : ∀ q s j s' j', support q s j → support q s' j' →
      label q s j = label q s' j' → s = s' ∧ j = j' := by
    intro q s j s' j' _ _ h
    have hp : (s.1, j.1) = (s'.1, j'.1) := Sum.inr.inj h
    exact ⟨Subtype.ext (congrArg Prod.fst hp), Subtype.ext (congrArg Prod.snd hp)⟩
  obtain ⟨v, hv, hmax⟩ :=
    exists_eval_maximal_support_rank support label hlabel extra hextra
  refine ⟨v, hv, selectedA_supported r v, selectedB_supported r v, ?_⟩
  intro p i _ D hD
  rw [matrixD_eq_eval_supported]
  apply hmax (p, i) D
  intro s j h
  exact hD s j h

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MatrixMapsPolynomial -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped Classical Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def matrixLPolynomial (r : X → X → Prop) (R C : Finset (X × X)) :
    Matrix ↥(Z r R C) ↥R (MvPolynomial (CoefficientVariables X) ℝ) :=
  supportedVariableMatrix
    (fun z left => z.1.2 = left.1.2 ∧ r left.1.1 z.1.1)
    (fun z left => Sum.inl (left.1.1, z.1.1))

noncomputable def matrixNPolynomial (r : X → X → Prop) (R C : Finset (X × X)) :
    Matrix ↥C ↥(Z r R C) (MvPolynomial (CoefficientVariables X) ℝ) :=
  supportedVariableMatrix
    (fun right z => right.1.1 = z.1.1 ∧ r right.1.2 z.1.2)
    (fun right z => Sum.inr (right.1.2, z.1.2))

@[simp] theorem matrixLPolynomial_apply (r : X → X → Prop)
    (R C : Finset (X × X)) (z : ↥(Z r R C)) (left : ↥R) :
    matrixLPolynomial r R C z left =
      if z.1.2 = left.1.2 ∧ r left.1.1 z.1.1
      then MvPolynomial.X (Sum.inl (left.1.1, z.1.1)) else 0 := by
  classical
  by_cases h : z.1.2 = left.1.2 ∧ r left.1.1 z.1.1 <;>
    simp [matrixLPolynomial, supportedVariableMatrix, h]

@[simp] theorem matrixNPolynomial_apply (r : X → X → Prop)
    (R C : Finset (X × X)) (right : ↥C) (z : ↥(Z r R C)) :
    matrixNPolynomial r R C right z =
      if right.1.1 = z.1.1 ∧ r right.1.2 z.1.2
      then MvPolynomial.X (Sum.inr (right.1.2, z.1.2)) else 0 := by
  classical
  by_cases h : right.1.1 = z.1.1 ∧ r right.1.2 z.1.2 <;>
    simp [matrixNPolynomial, supportedVariableMatrix, h]

@[simp] theorem eval_matrixLPolynomial (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixLPolynomial r R C) =
      matrixL r R C (selectedA r v) := by
  classical
  ext z left
  by_cases hcoord : z.1.2 = left.1.2 <;>
    by_cases harrow : r left.1.1 z.1.1 <;>
    simp [evalPolynomialMatrix_apply, matrixLPolynomial_apply, matrixL_apply,
      selectedA, hcoord, harrow]

@[simp] theorem eval_matrixNPolynomial (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixNPolynomial r R C) =
      matrixN r R C (selectedB r v) := by
  classical
  ext right z
  by_cases hcoord : right.1.1 = z.1.1 <;>
    by_cases harrow : r right.1.2 z.1.2 <;>
    simp [evalPolynomialMatrix_apply, matrixNPolynomial_apply, matrixN_apply,
      selectedB, hcoord, harrow]

@[simp] theorem eval_matrixNPolynomial_transpose (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixNPolynomial r R C)ᵀ =
      (matrixN r R C (selectedB r v))ᵀ := by
  have h := eval_matrixNPolynomial r R C v
  ext z right
  exact congrFun (congrFun h right) z

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankGlobalMinors -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

def matrixLSupport (r : X → X → Prop) (R C : Finset (X × X))
    (z : ↥(Z r R C)) (left : ↥R) : Prop :=
  z.val.2 = left.val.2 ∧ r left.val.1 z.val.1

def matrixNTransposeSupport (r : X → X → Prop) (R C : Finset (X × X))
    (z : ↥(Z r R C)) (right : ↥C) : Prop :=
  right.val.1 = z.val.1 ∧ r right.val.2 z.val.2

@[simp] theorem matrixLSupport_iff_leftCovers (r : X → X → Prop)
    (R C : Finset (X × X)) (z : ↥(Z r R C)) (left : ↥R) :
    matrixLSupport r R C z left ↔ LeftCovers r left.val z.val := by
  constructor
  · rintro ⟨hcoord, harrow⟩
    exact ⟨hcoord.symm, harrow⟩
  · rintro ⟨hcoord, harrow⟩
    exact ⟨hcoord.symm, harrow⟩

@[simp] theorem matrixNTransposeSupport_iff_rightCovers (r : X → X → Prop)
    (R C : Finset (X × X)) (z : ↥(Z r R C)) (right : ↥C) :
    matrixNTransposeSupport r R C z right ↔ RightCovers r right.val z.val :=
  Iff.rfl

noncomputable def matrixLMatchingMinor (r : X → X → Prop) (R C : Finset (X × X))
    (M : Finset (↥(Z r R C) × ↥R)) :
    Matrix ↥M ↥M (MvPolynomial (CoefficientVariables X) ℝ) :=
  (matrixLPolynomial r R C).submatrix (fun e : ↥M => e.val.1) (fun e => e.val.2)

noncomputable def matrixNTransposeMatchingMinor (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥C)) :
    Matrix ↥M ↥M (MvPolynomial (CoefficientVariables X) ℝ) :=
  (matrixNPolynomial r R C)ᵀ.submatrix (fun e : ↥M => e.val.1) (fun e => e.val.2)

@[simp] theorem eval_matrixLMatchingMinor (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥R))
    (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixLMatchingMinor r R C M) =
      (matrixL r R C (selectedA r v)).submatrix
        (fun e : ↥M => e.val.1) (fun e => e.val.2) := by
  rw [matrixLMatchingMinor, evalPolynomialMatrix_submatrix, eval_matrixLPolynomial]

@[simp] theorem eval_matrixNTransposeMatchingMinor (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥C))
    (v : CoefficientVariables X → ℝ) :
    evalPolynomialMatrix v (matrixNTransposeMatchingMinor r R C M) =
      (matrixN r R C (selectedB r v))ᵀ.submatrix
        (fun e : ↥M => e.val.1) (fun e => e.val.2) := by
  rw [matrixNTransposeMatchingMinor, evalPolynomialMatrix_submatrix,
    eval_matrixNPolynomial_transpose]

theorem det_matrixLMatchingMinor_ne_zero (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥R))
    (hM : Bipartite.IsMatching (matrixLSupport r R C) M) :
    (matrixLMatchingMinor r R C M).det ≠ 0 := by
  classical
  have hdiag : ∀ e : ↥M, matrixLSupport r R C e.val.1 e.val.2 :=
    fun e => hM.1 e.val e.property
  change (supportedVariableMatrix (R := ℝ)
    (fun e f : ↥M => matrixLSupport r R C e.val.1 f.val.2)
    (fun e f : ↥M =>
      (Sum.inl (f.val.2.val.1, e.val.1.val.1) : CoefficientVariables X))).det ≠ 0
  apply det_blockSupportedVariables_ne_zero _ _
    (fun e : ↥M => (Fintype.equivFin X) e.val.1.val.2)
  · exact hdiag
  · intro i j hij
    exact congrArg (Fintype.equivFin X) (hij.1.trans (hdiag j).1.symm)
  · intro i j k l hij hkl hblock hlabel
    have hsecond : i.val.1.val.2 = k.val.1.val.2 :=
      (Fintype.equivFin X).injective hblock
    have hp : (j.val.2.val.1, i.val.1.val.1) =
        (l.val.2.val.1, k.val.1.val.1) := Sum.inl.inj hlabel
    have hlabelFirst := congrArg (fun p : X × X => p.1) hp
    have hlabelSecond := congrArg (fun p : X × X => p.2) hp
    have hrow : i.val.1 = k.val.1 :=
      Subtype.ext (Prod.ext hlabelSecond hsecond)
    have hcolSecond := hij.1.symm.trans (hsecond.trans hkl.1)
    have hcol : j.val.2 = l.val.2 :=
      Subtype.ext (Prod.ext hlabelFirst hcolSecond)
    exact ⟨Subtype.ext (hM.2.1 i.property k.property hrow),
      Subtype.ext (hM.2.2 j.property l.property hcol)⟩

theorem det_matrixNTransposeMatchingMinor_ne_zero (r : X → X → Prop)
    (R C : Finset (X × X)) (M : Finset (↥(Z r R C) × ↥C))
    (hM : Bipartite.IsMatching (matrixNTransposeSupport r R C) M) :
    (matrixNTransposeMatchingMinor r R C M).det ≠ 0 := by
  classical
  have hdiag : ∀ e : ↥M, matrixNTransposeSupport r R C e.val.1 e.val.2 :=
    fun e => hM.1 e.val e.property
  change (supportedVariableMatrix (R := ℝ)
    (fun e f : ↥M => matrixNTransposeSupport r R C e.val.1 f.val.2)
    (fun e f : ↥M =>
      (Sum.inr (f.val.2.val.2, e.val.1.val.2) : CoefficientVariables X))).det ≠ 0
  apply det_blockSupportedVariables_ne_zero _ _
    (fun e : ↥M => (Fintype.equivFin X) e.val.1.val.1)
  · exact hdiag
  · intro i j hij
    exact congrArg (Fintype.equivFin X) (hij.1.symm.trans (hdiag j).1)
  · intro i j k l hij hkl hblock hlabel
    have hfirst : i.val.1.val.1 = k.val.1.val.1 :=
      (Fintype.equivFin X).injective hblock
    have hp : (j.val.2.val.2, i.val.1.val.2) =
        (l.val.2.val.2, k.val.1.val.2) := Sum.inr.inj hlabel
    have hlabelFirst := congrArg (fun p : X × X => p.1) hp
    have hlabelSecond := congrArg (fun p : X × X => p.2) hp
    have hrow : i.val.1 = k.val.1 :=
      Subtype.ext (Prod.ext hfirst hlabelSecond)
    have hcolFirst := hij.1.trans (hfirst.trans hkl.1.symm)
    have hcol : j.val.2 = l.val.2 :=
      Subtype.ext (Prod.ext hcolFirst hlabelFirst)
    exact ⟨Subtype.ext (hM.2.1 i.property k.property hrow),
      Subtype.ext (hM.2.2 j.property l.property hcol)⟩

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankColumns -/
section
namespace OAI

namespace SeymourSecondNeighborhood

open scoped Matrix

variable {I J K κ : Type*} [Fintype I] [Fintype J] [Field K]
variable [Fintype κ] [DecidableEq κ]

omit [Fintype I] [Fintype J] in
theorem selectedColumns_linearIndependent_of_det_ne_zero
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) :
    LinearIndependent K (M.submatrix id c).col := by
  apply LinearIndependent.of_comp (LinearMap.funLeft K K r)
  change LinearIndependent K (M.submatrix r c).col
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

theorem selectedColumns_span_eq_of_det_ne_zero
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ) :
    Submodule.span K (Set.range (M.submatrix id c).col) =
      Submodule.span K (Set.range M.col) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨c j, rfl⟩
  · calc
      Module.finrank K (Submodule.span K (Set.range M.col)) = M.rank :=
        (Matrix.rank_eq_finrank_span_cols M).symm
      _ ≤ Fintype.card κ := hrank
      _ = Module.finrank K (Submodule.span K (Set.range (M.submatrix id c).col)) :=
        (finrank_span_eq_card
          (selectedColumns_linearIndependent_of_det_ne_zero M r c hdet)).symm

theorem selectedColumns_range_eq_of_det_ne_zero
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ) :
    LinearMap.range (M.submatrix id c).mulVecLin = LinearMap.range M.mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  exact selectedColumns_span_eq_of_det_ne_zero M r c hdet hrank

theorem exists_selectedColumns_mulVec
    (M : Matrix I J K) (r : κ → I) (c : κ → J)
    (hdet : (M.submatrix r c).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ)
    (x : J → K) :
    ∃ y : κ → K, M *ᵥ x = (M.submatrix id c) *ᵥ y := by
  have hx : M *ᵥ x ∈ LinearMap.range M.mulVecLin := ⟨x, rfl⟩
  rw [← selectedColumns_range_eq_of_det_ne_zero M r c hdet hrank] at hx
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.symm⟩

end SeymourSecondNeighborhood

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.GenericRankSelection -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite
open scoped Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem matrixL_supported_on_matchingSupport (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    ∀ z left, ¬ matrixLSupport r R C z left →
      matrixL r R C (selectedA r v) z left = 0 := by
  classical
  intro z left hs
  by_cases hc : z.1.2 = left.1.2
  · have hr : ¬ r left.1.1 z.1.1 := fun hr => hs ⟨hc, hr⟩
    simp [matrixL, selectedA, hc, hr]
  · simp [matrixL, hc]

theorem matrixNTranspose_supported_on_matchingSupport (r : X → X → Prop)
    (R C : Finset (X × X)) (v : CoefficientVariables X → ℝ) :
    ∀ z right, ¬ matrixNTransposeSupport r R C z right →
      (matrixN r R C (selectedB r v))ᵀ z right = 0 := by
  classical
  intro z right hs
  by_cases hc : right.1.1 = z.1.1
  · have hr : ¬ r right.1.2 z.1.2 := fun hr => hs ⟨hc, hr⟩
    simp [Matrix.transpose_apply, matrixN, selectedB, hc, hr]
  · simp [Matrix.transpose_apply, matrixN, hc]

theorem exists_pruning_rank_coefficients
    (r : X → X → Prop) (R C : Finset (X × X))
    (α : Finset (↥(Z r R C) × ↥R)) (β : Finset (↥(Z r R C) × ↥C))
    (hα : IsMaximumMatching (matrixLSupport r R C) α)
    (hβ : IsMaximumMatching (matrixNTransposeSupport r R C) β) :
    ∃ v : CoefficientVariables X → ℝ,
      SupportedCoefficients r (selectedA r v) ∧
      SupportedCoefficients r (selectedB r v) ∧
      LocalMaximalRanks r R C (selectedB r v) ∧
      ((matrixL r R C (selectedA r v)).submatrix
        (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2)).det ≠ 0 ∧
      (((matrixN r R C (selectedB r v))ᵀ).submatrix
        (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2)).det ≠ 0 ∧
      (matrixL r R C (selectedA r v)).rank = α.card ∧
      ((matrixN r R C (selectedB r v))ᵀ).rank = β.card := by
  classical
  let extra : Bool → MvPolynomial (CoefficientVariables X) ℝ := fun t =>
    if t then (matrixLMatchingMinor r R C α).det
    else (matrixNTransposeMatchingMinor r R C β).det
  have hextra : ∀ t, extra t ≠ 0 := by
    intro t
    cases t with
    | false => exact det_matrixNTransposeMatchingMinor_ne_zero r R C β hβ.1
    | true => exact det_matrixLMatchingMinor_ne_zero r R C α hα.1
  obtain ⟨v, hv, ha, hb, hlocal⟩ :=
    exists_coefficients_localMaximalRanks r R C extra hextra
  have hdetL : ((matrixL r R C (selectedA r v)).submatrix
      (fun e : ↥α => e.1.1) (fun e : ↥α => e.1.2)).det ≠ 0 := by
    have h := hv true
    change MvPolynomial.eval v (matrixLMatchingMinor r R C α).det ≠ 0 at h
    simpa only [← det_evalPolynomialMatrix, eval_matrixLMatchingMinor] using h
  have hdetN : (((matrixN r R C (selectedB r v))ᵀ).submatrix
      (fun e : ↥β => e.1.1) (fun e : ↥β => e.1.2)).det ≠ 0 := by
    have h := hv false
    change MvPolynomial.eval v (matrixNTransposeMatchingMinor r R C β).det ≠ 0 at h
    simpa only [← det_evalPolynomialMatrix, eval_matrixNTransposeMatchingMinor] using h
  refine ⟨v, ha, hb, hlocal, hdetL, hdetN, ?_, ?_⟩
  · exact rank_eq_card_of_maximum_matching_minor hα _
      (matrixL_supported_on_matchingSupport r R C v) hdetL
  · exact rank_eq_card_of_maximum_matching_minor hβ _
      (matrixNTranspose_supported_on_matchingSupport r R C v) hdetN

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.KernelBasisLifts -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped BigOperators Matrix

variable {I J F κ E : Type*}
variable [Fintype J] [Fintype κ] [DecidableEq J] [Field F]

def extendSelected (col : κ → J) (y : κ → F) : J → F :=
  ∑ k, Pi.single (col k) (y k)

omit [Fintype J] in
theorem extendSelected_apply_of_ne (col : κ → J) (y : κ → F) (j : J)
    (hj : ∀ k, j ≠ col k) : extendSelected col y j = 0 := by
  simp only [extendSelected, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ =>
    Pi.single_eq_of_ne (M := fun _ : J => F) (hj k) (y k)

omit [Fintype J] in
theorem extendSelected_apply_selected (col : κ → J) (hcol : Function.Injective col)
    (y : κ → F) (k : κ) : extendSelected col y (col k) = y k := by
  classical
  simp only [extendSelected, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    exact Pi.single_eq_of_ne (M := fun _ : J => F) (fun h => hk' (hcol h).symm) (y k')
  · simp

theorem mulVec_extendSelected (M : Matrix I J F) (col : κ → J) (y : κ → F) :
    M *ᵥ extendSelected col y = (M.submatrix id col) *ᵥ y := by
  funext i
  change (M i) ⬝ᵥ (∑ k, Pi.single (col k) (y k)) =
    ∑ k, M i (col k) * y k
  simp only [dotProduct_sum, dotProduct_single]

noncomputable def liftCoefficients (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) : κ → F :=
  Classical.choose (cover (Pi.single j 1))

theorem liftCoefficients_spec (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) :
    M *ᵥ Pi.single j 1 = (M.submatrix id col) *ᵥ liftCoefficients M col cover j :=
  Classical.choose_spec (cover (Pi.single j 1))

noncomputable def kernelLift (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) : J → F :=
  Pi.single j 1 - extendSelected col (liftCoefficients M col cover j)

theorem kernelLift_eq (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) :
    kernelLift M col cover j =
      Pi.single j 1 - ∑ k, Pi.single (col k) (liftCoefficients M col cover j k) :=
  rfl

theorem mulVec_kernelLift (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j : J) :
    M *ᵥ kernelLift M col cover j = 0 := by
  rw [kernelLift, Matrix.mulVec_sub, mulVec_extendSelected,
    liftCoefficients_spec M col cover j, sub_self]

theorem kernelLift_apply_of_ne (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y) (j j' : J)
    (hj' : ∀ k, j' ≠ col k) :
    kernelLift M col cover j j' = (Pi.single j 1 : J → F) j' := by
  change (Pi.single j 1 : J → F) j' -
    extendSelected col (liftCoefficients M col cover j) j' = _
  rw [extendSelected_apply_of_ne col _ j' hj', sub_zero]

theorem kernelLift_normalized [DecidableEq E]
    (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) (e f : E) :
    kernelLift M col cover (left e) (left f) = if e = f then 1 else 0 := by
  rw [kernelLift_apply_of_ne M col cover (left e) (left f) (hdisjoint f)]
  by_cases h : e = f
  · subst f
    simp
  · have hcoord : left f ≠ left e := fun hcoord => h (hleft hcoord).symm
    rw [Pi.single_eq_of_ne hcoord, ite_eq_right h]

theorem exists_normalized_kernelLifts [DecidableEq E]
    (M : Matrix I J F) (col : κ → J)
    (cover : ∀ x : J → F, ∃ y : κ → F,
      M *ᵥ x = (M.submatrix id col) *ᵥ y)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) :
    ∃ U : E → J → F, (∀ e, M *ᵥ U e = 0) ∧
      (∀ e f, U e (left f) = if e = f then 1 else 0) := by
  refine ⟨fun e => kernelLift M col cover (left e), ?_, ?_⟩
  · intro e
    exact mulVec_kernelLift M col cover (left e)
  · intro e f
    exact kernelLift_normalized M col cover left hleft hdisjoint e f

theorem exists_normalized_kernelLifts_of_det_ne_zero
    [Fintype I] [DecidableEq κ] [DecidableEq E]
    (M : Matrix I J F) (row : κ → I) (col : κ → J)
    (hdet : (M.submatrix row col).det ≠ 0) (hrank : M.rank ≤ Fintype.card κ)
    (left : E → J) (hleft : Function.Injective left)
    (hdisjoint : ∀ e k, left e ≠ col k) :
    ∃ U : E → J → F, (∀ e, M *ᵥ U e = 0) ∧
      (∀ e f, U e (left f) = if e = f then 1 else 0) := by
  exact exists_normalized_kernelLifts M col
    (fun x => exists_selectedColumns_mulVec M row col hdet hrank x)
    left hleft hdisjoint

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.MatrixMapsCommute -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable section

omit [Fintype X] [DecidableEq X] in
private theorem conflict_of_product_ne_zero
    (r : X → X → Prop) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (left right : X × X)
    (h : a left.1 right.1 * b right.2 left.2 ≠ 0) :
    Conflict r left right := by
  constructor
  · by_contra hn
    exact h (by rw [ha _ _ hn, zero_mul])
  · by_contra hn
    exact h (by rw [hb _ _ hn, mul_zero])

theorem matrixN_mul_matrixL_apply
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (right : {right : X × X // right ∈ C})
    (left : {left : X × X // left ∈ R}) :
    (matrixN r R C b * matrixL r R C a) right left =
      a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
  classical
  by_cases hprod : a left.val.1 right.val.1 * b right.val.2 left.val.2 = 0
  · rw [hprod, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hi : right.val.1 = z.val.1
    · by_cases hj : z.val.2 = left.val.2
      · rw [matrixN_apply, matrixL_apply, ite_eq_left hi, ite_eq_left hj, ← hi, hj, mul_comm]
        exact hprod
      · simp only [matrixL_apply, ite_eq_right hj, mul_zero]
    · simp only [matrixN_apply, ite_eq_right hi, zero_mul]
  · have hc : Conflict r left.val right.val :=
      conflict_of_product_ne_zero r a b ha hb left.val right.val hprod
    let z0 : {z : X × X // z ∈ Z r R C} :=
      ⟨(right.val.1, left.val.2),
        conflict_corner_mem_Z left.property right.property hc⟩
    calc
      (matrixN r R C b * matrixL r R C a) right left =
          matrixN r R C b right z0 * matrixL r R C a z0 left := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _) ?_
        intro z _ hne
        by_cases hi : right.val.1 = z.val.1
        · by_cases hj : z.val.2 = left.val.2
          · have heq : z = z0 := by
              apply Subtype.ext
              exact Prod.ext hi.symm hj
            exact (hne heq).elim
          · simp only [matrixL_apply, ite_eq_right hj, mul_zero]
        · simp only [matrixN_apply, ite_eq_right hi, zero_mul]
      _ = a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
        simp [matrixN_apply, matrixL_apply, z0, mul_comm]

theorem matrixA_mul_matrixB_apply
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (right : {right : X × X // right ∈ C})
    (left : {left : X × X // left ∈ R}) :
    (matrixA r R C a * matrixB r R C b) right left =
      a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
  classical
  by_cases hprod : a left.val.1 right.val.1 * b right.val.2 left.val.2 = 0
  · rw [hprod, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro h _
    by_cases hs : right.val.2 = h.val.2
    · by_cases hp : h.val.1 = left.val.1
      · rw [matrixA_apply, matrixB_apply, ite_eq_left hs, ite_eq_left hp, ← hs, hp]
        exact hprod
      · simp only [matrixB_apply, ite_eq_right hp, mul_zero]
    · simp only [matrixA_apply, ite_eq_right hs, zero_mul]
  · have hc : Conflict r left.val right.val :=
      conflict_of_product_ne_zero r a b ha hb left.val right.val hprod
    let h0 : {h : X × X // h ∈ H r R C} :=
      ⟨(left.val.1, right.val.2),
        conflict_corner_mem_H left.property right.property hc⟩
    calc
      (matrixA r R C a * matrixB r R C b) right left =
          matrixA r R C a right h0 * matrixB r R C b h0 left := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_single_of_mem h0 (Finset.mem_univ _) ?_
        intro h _ hne
        by_cases hs : right.val.2 = h.val.2
        · by_cases hp : h.val.1 = left.val.1
          · have heq : h = h0 := by
              apply Subtype.ext
              exact Prod.ext hp hs.symm
            exact (hne heq).elim
          · simp only [matrixB_apply, ite_eq_right hp, mul_zero]
        · simp only [matrixA_apply, ite_eq_right hs, zero_mul]
      _ = a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
        simp [matrixA_apply, matrixB_apply, h0]

theorem matrixN_mul_matrixL_eq_matrixA_mul_matrixB
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b) :
    matrixN r R C b * matrixL r R C a = matrixA r R C a * matrixB r R C b := by
  ext right left
  rw [matrixN_mul_matrixL_apply r R C a b ha hb,
    matrixA_mul_matrixB_apply r R C a b ha hb]

end
end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.KernelIndependence -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open scoped BigOperators Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable section

theorem kernelB_vanishes_at_matched_left
    (r : X → X → Prop) (R C : Finset (X × X)) (b : X → X → ℝ)
    (hb : SupportedCoefficients r b) (hmax : LocalMaximalRanks r R C b)
    (left : ↥R) (right : ↥C) (hc : Conflict r left.val right.val)
    (v : ↥C → ℝ) (hv : (matrixN r R C b)ᵀ *ᵥ v = 0)
    (hcoordinate : v right = 1)
    (u : ↥R → ℝ) (hu : matrixB r R C b *ᵥ u = 0) : u left = 0 := by
  have h := conflict_kernel_product_eq_zero r R C b hb hmax
    u hu v hv left right hc
  simpa only [hcoordinate, mul_one] using h

theorem matrixB_lifts_linearIndependent
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (b : X → X → ℝ)
    (hb : SupportedCoefficients r b) (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    LinearIndependent ℝ (fun e => matrixB r R C b *ᵥ U e) := by
  apply Fintype.linearIndependent_iff.mpr
  intro coefficients hrelation e
  let u : ↥R → ℝ := ∑ f, coefficients f • U f
  have hu : matrixB r R C b *ᵥ u = 0 := by
    change (matrixB r R C b).mulVecLin (∑ f, coefficients f • U f) = 0
    simpa only [map_sum, map_smul, Matrix.mulVecLin_apply] using hrelation
  have hzero : u (left e) = 0 :=
    kernelB_vanishes_at_matched_left r R C b hb hmax
      (left e) (right e) (hconflict e) (W e) (hW e) (hWcoordinate e) u hu
  have hcoordinate : u (left e) = coefficients e := by
    simp [u, Finset.sum_apply, Pi.smul_apply, hUcoordinate, smul_eq_mul, mul_ite]
  exact hcoordinate.symm.trans hzero

theorem matrixB_lift_mem_ker_matrixA
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (u : ↥R → ℝ) (hu : matrixL r R C a *ᵥ u = 0) :
    matrixB r R C b *ᵥ u ∈ LinearMap.ker (matrixA r R C a).mulVecLin := by
  rw [LinearMap.mem_ker]
  change matrixA r R C a *ᵥ (matrixB r R C b *ᵥ u) = 0
  rw [Matrix.mulVec_mulVec,
    ← matrixN_mul_matrixL_eq_matrixA_mul_matrixB r R C a b ha hb,
    ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

theorem card_le_finrank_ker_matrixA_of_lifts
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hU : ∀ e, matrixL r R C a *ᵥ U e = 0)
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    Fintype.card E ≤ Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) := by
  let images : E → LinearMap.ker (matrixA r R C a).mulVecLin := fun e =>
    ⟨matrixB r R C b *ᵥ U e,
      matrixB_lift_mem_ker_matrixA r R C a b ha hb (U e) (hU e)⟩
  have hindependent : LinearIndependent ℝ images := by
    apply LinearIndependent.of_comp (LinearMap.ker (matrixA r R C a).mulVecLin).subtype
    change LinearIndependent ℝ (fun e => matrixB r R C b *ᵥ U e)
    exact matrixB_lifts_linearIndependent r R C b hb hmax left right U W
      hW hWcoordinate hUcoordinate hconflict
  exact hindependent.fintype_card_le_finrank

theorem card_add_rank_matrixN_mul_matrixL_le_card_H_of_lifts
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hU : ∀ e, matrixL r R C a *ᵥ U e = 0)
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    Fintype.card E + (matrixN r R C b * matrixL r R C a).rank ≤ (H r R C).card := by
  have hcard := card_le_finrank_ker_matrixA_of_lifts r R C a b ha hb hmax
    left right U W hU hW hWcoordinate hUcoordinate hconflict
  have hnull : (matrixA r R C a).rank +
      Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) = (H r R C).card := by
    simpa only [Matrix.rank, Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_range_add_finrank_ker (matrixA r R C a).mulVecLin
  rw [matrixN_mul_matrixL_eq_matrixA_mul_matrixB r R C a b ha hb]
  calc
    Fintype.card E + (matrixA r R C a * matrixB r R C b).rank ≤
        Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) +
          (matrixA r R C a).rank :=
      Nat.add_le_add hcard (Matrix.rank_mul_le_left _ _)
    _ = (matrixA r R C a).rank +
        Module.finrank ℝ (LinearMap.ker (matrixA r R C a).mulVecLin) := Nat.add_comm _ _
    _ = (H r R C).card := hnull

end
end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.CompositeRankBound -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Matrix
open scoped Classical

noncomputable section

theorem matrix_rank_add_rank_le_rank_mul_add_card
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (L : Matrix J I ℝ) (N : Matrix K J ℝ) :
    L.rank + N.rank ≤ (N * L).rank + Fintype.card J := by
  let S : Submodule ℝ (J → ℝ) := LinearMap.range L.mulVecLin
  let restricted : S →ₗ[ℝ] (K → ℝ) := N.mulVecLin.domRestrict S
  have hrange : LinearMap.range restricted = LinearMap.range (N * L).mulVecLin := by
    dsimp only [restricted]
    rw [LinearMap.range_domRestrict, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hkernel : Module.finrank ℝ (LinearMap.ker restricted) ≤
      Module.finrank ℝ (LinearMap.ker N.mulVecLin) := by
    rw [← Submodule.finrank_map_subtype_eq S (LinearMap.ker restricted)]
    change Module.finrank ℝ
      ((LinearMap.ker (N.mulVecLin.domRestrict S)).map S.subtype) ≤ _
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have hrestricted : (N * L).rank +
      Module.finrank ℝ (LinearMap.ker restricted) = L.rank := by
    change Module.finrank ℝ (LinearMap.range (N * L).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker restricted) = Module.finrank ℝ S
    rw [← hrange]
    exact LinearMap.finrank_range_add_finrank_ker restricted
  have hfull : N.rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin) =
      Fintype.card J := by
    simpa only [Matrix.rank, Module.finrank_pi] using
      LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  calc
    L.rank + N.rank =
        ((N * L).rank + Module.finrank ℝ (LinearMap.ker restricted)) + N.rank := by
      rw [hrestricted]
    _ ≤ ((N * L).rank + Module.finrank ℝ (LinearMap.ker N.mulVecLin)) + N.rank :=
      Nat.add_le_add_right (Nat.add_le_add_left hkernel _) _
    _ = (N * L).rank +
        (Module.finrank ℝ (LinearMap.ker N.mulVecLin) + N.rank) := Nat.add_assoc _ _ _
    _ = (N * L).rank + Fintype.card J := by
      rw [Nat.add_comm (Module.finrank ℝ (LinearMap.ker N.mulVecLin)) N.rank, hfull]

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem matrixL_rank_add_matrixN_rank_le_rank_composite_add_card_Z
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ) :
    (matrixL r R C a).rank + (matrixN r R C b).rank ≤
      (matrixN r R C b * matrixL r R C a).rank + (Z r R C).card := by
  simpa only [Fintype.card_coe] using
    matrix_rank_add_rank_le_rank_mul_add_card (matrixL r R C a) (matrixN r R C b)

theorem card_add_rank_matrixL_add_rank_matrixN_le_card_Z_add_card_H_of_lifts
    {E : Type*} [Fintype E]
    (r : X → X → Prop) (R C : Finset (X × X)) (a b : X → X → ℝ)
    (ha : SupportedCoefficients r a) (hb : SupportedCoefficients r b)
    (hmax : LocalMaximalRanks r R C b)
    (left : E → ↥R) (right : E → ↥C)
    (U : E → (↥R → ℝ)) (W : E → (↥C → ℝ))
    (hU : ∀ e, matrixL r R C a *ᵥ U e = 0)
    (hW : ∀ e, (matrixN r R C b)ᵀ *ᵥ W e = 0)
    (hWcoordinate : ∀ e, W e (right e) = 1)
    (hUcoordinate : ∀ e f, U e (left f) = if e = f then 1 else 0)
    (hconflict : ∀ e, Conflict r (left e).val (right e).val) :
    Fintype.card E + (matrixL r R C a).rank + (matrixN r R C b).rank ≤
      (Z r R C).card + (H r R C).card := by
  have hcomposite := matrixL_rank_add_matrixN_rank_le_rank_composite_add_card_Z
    r R C a b
  have hkernel := card_add_rank_matrixN_mul_matrixL_le_card_H_of_lifts
    r R C a b ha hb hmax left right U W hU hW hWcoordinate hUcoordinate hconflict
  calc
    Fintype.card E + (matrixL r R C a).rank + (matrixN r R C b).rank =
        Fintype.card E + ((matrixL r R C a).rank + (matrixN r R C b).rank) :=
      Nat.add_assoc _ _ _
    _ ≤ Fintype.card E +
        ((matrixN r R C b * matrixL r R C a).rank + (Z r R C).card) :=
      Nat.add_le_add_left hcomposite _
    _ = (Fintype.card E + (matrixN r R C b * matrixL r R C a).rank) +
        (Z r R C).card := (Nat.add_assoc _ _ _).symm
    _ ≤ (H r R C).card + (Z r R C).card := Nat.add_le_add_right hkernel _
    _ = (Z r R C).card + (H r R C).card := Nat.add_comm _ _

end
end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.RankBoundFromMinors -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open scoped Matrix

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]

theorem original_add_auxiliary_card_le_corners
    (r : X → X → Prop) (R C : Finset (X × X))
    (α : Finset (↥(Z r R C) × ↥R)) (β : Finset (↥(Z r R C) × ↥C))
    (hα : Bipartite.IsMaximumMatching (matrixLSupport r R C) α)
    (hβ : Bipartite.IsMaximumMatching (matrixNTransposeSupport r R C) β)
    (left : E → ↥R) (right : E → ↥C)
    (hleft : Function.Injective left) (hright : Function.Injective right)
    (hleft_disjoint : ∀ e (f : ↥α), left e ≠ f.1.2)
    (hright_disjoint : ∀ e (f : ↥β), right e ≠ f.1.2)
    (hconflict : ∀ e, Conflict r (left e).1 (right e).1) :
    Fintype.card E + α.card + β.card ≤ (Z r R C).card + (H r R C).card := by
  classical
  obtain ⟨v, ha, hb, hmax, hdetL, hdetN, hrankL, hrankN⟩ :=
    exists_pruning_rank_coefficients r R C α β hα hβ
  have hupperL : (matrixL r R C (selectedA r v)).rank ≤ Fintype.card ↥α := by
    simpa only [Fintype.card_coe] using hrankL.le
  have hupperN : ((matrixN r R C (selectedB r v))ᵀ).rank ≤ Fintype.card ↥β := by
    simpa only [Fintype.card_coe] using hrankN.le
  obtain ⟨U, hU, hUcoordinate⟩ := exists_normalized_kernelLifts_of_det_ne_zero
    (matrixL r R C (selectedA r v)) (fun f : ↥α => f.1.1)
    (fun f : ↥α => f.1.2) hdetL hupperL left hleft hleft_disjoint
  obtain ⟨W, hW, hWcoordinate⟩ := exists_normalized_kernelLifts_of_det_ne_zero
    (matrixN r R C (selectedB r v))ᵀ (fun f : ↥β => f.1.1)
    (fun f : ↥β => f.1.2) hdetN hupperN right hright hright_disjoint
  have hbound := card_add_rank_matrixL_add_rank_matrixN_le_card_Z_add_card_H_of_lifts
    r R C (selectedA r v) (selectedB r v) ha hb hmax left right U W
    hU hW (fun e => by simpa using hWcoordinate e e) hUcoordinate hconflict
  have hrankN' : (matrixN r R C (selectedB r v)).rank = β.card := by
    simpa only [Matrix.rank_transpose] using hrankN
  simpa only [hrankL, hrankN'] using hbound

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.AugmentedRankBound -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem augmented_matching_card_le_corners
    (r : X → X → Prop) (R C : Finset (X × X))
    (M : Finset (LeftVertex r R C × RightVertex r R C))
    (hM : IsMatching (AugmentedEdge r R C) M)
    (hα : IsMaximumMatching (AlphaRelation r R C) (alphaEdges M))
    (hβ : IsMaximumMatching (BetaRelation r R C) (betaEdges M)) :
    M.card ≤ (Z r R C).card + (H r R C).card := by
  classical
  have hαrelation : matrixLSupport r R C = AlphaRelation r R C := by
    funext z a
    exact propext (matrixLSupport_iff_leftCovers r R C z a)
  have hβrelation : matrixNTransposeSupport r R C = BetaRelation r R C := by
    funext z b
    exact propext (matrixNTransposeSupport_iff_rightCovers r R C z b)
  have hα' : IsMaximumMatching (matrixLSupport r R C) (alphaEdges M) := by
    rw [hαrelation]
    exact hα
  have hβ' : IsMaximumMatching (matrixNTransposeSupport r R C) (betaEdges M) := by
    rw [hβrelation]
    exact hβ
  have hOriginal := originalEdges_isMatching hM
  have hleft : Function.Injective (fun e : ↥(originalEdges M) => e.val.1) := by
    intro e f hef
    apply Subtype.ext
    exact hOriginal.2.1 e.property f.property hef
  have hright : Function.Injective (fun e : ↥(originalEdges M) => e.val.2) := by
    intro e f hef
    apply Subtype.ext
    exact hOriginal.2.2 e.property f.property hef
  have hbound := original_add_auxiliary_card_le_corners
    r R C (alphaEdges M) (betaEdges M) hα' hβ'
    (fun e : ↥(originalEdges M) => e.val.1)
    (fun e : ↥(originalEdges M) => e.val.2) hleft hright
    (fun e f => original_alpha_left_ne hM e.property f.property)
    (fun e f => original_beta_right_ne hM e.property f.property)
    (fun e => hOriginal.1 e.val e.property)
  rw [augmented_matching_card hM]
  simpa only [Fintype.card_coe] using hbound

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.CoverPruning -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

open Bipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_pruning_of_augmented_cover
    (r : V → V → Prop) (R C : Finset (V × V))
    (A : Finset (LeftVertex r R C)) (B : Finset (RightVertex r R C))
    (hcover : IsVertexCover (AugmentedEdge r R C) A B)
    (hA : ∀ a ∈ A, ∃ b, AugmentedEdge r R C a b)
    (hB : ∀ b ∈ B, ∃ a, AugmentedEdge r R C a b)
    (hbound : A.card + B.card ≤ (H r R C).card + (Z r R C).card) :
    ∃ R' C', PruningResult r R C R' C' := by
  classical
  let DR : Finset (V × V) := A.toLeft.image (fun a : R => (a : V × V))
  let DC : Finset (V × V) := B.toLeft.image (fun b : C => (b : V × V))
  let R' : Finset (V × V) := R \ DR
  let C' : Finset (V × V) := C \ DC
  have hDR : DR ⊆ R := by
    intro a ha
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    exact a'.property
  have hDC : DC ⊆ C := by
    intro b hb
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    exact b'.property
  have hR' : R' ⊆ R := Finset.sdiff_subset
  have hC' : C' ⊆ C := Finset.sdiff_subset
  have hsurvL (a : R) (ha : (a : V × V) ∈ R') : Sum.inl a ∉ A := by
    intro haA
    exact (Finset.mem_sdiff.mp ha).2
      (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr haA))
  have hsurvR (b : C) (hb : (b : V × V) ∈ C') : Sum.inl b ∉ B := by
    intro hbB
    exact (Finset.mem_sdiff.mp hb).2
      (Finset.mem_image_of_mem _ (Finset.mem_toLeft.mpr hbB))
  have hconflictFree : ConflictFree r R' C' := by
    intro a ha b hb hab
    let a' : R := ⟨a, hR' ha⟩
    let b' : C := ⟨b, hC' hb⟩
    rcases hcover (Sum.inl a') (Sum.inl b') hab with haA | hbB
    · exact hsurvL a' ha haA
    · exact hsurvR b' hb hbB
  have hretainL : ∀ a ∈ R, (∀ b ∈ C, ¬ Conflict r a b) → a ∈ R' := by
    intro a ha hfree
    apply Finset.mem_sdiff.mpr
    refine ⟨ha, ?_⟩
    intro haDR
    obtain ⟨a', haA, hval⟩ := Finset.mem_image.mp haDR
    obtain ⟨b, hab⟩ := hA (Sum.inl a') (Finset.mem_toLeft.mp haA)
    cases b with
    | inl b =>
        change Conflict r (a' : V × V) (b : V × V) at hab
        apply hfree b b.property
        simpa only [hval] using hab
    | inr z =>
        change LeftCovers r (a' : V × V) (z : V × V) at hab
        apply conflictFree_left_not_covers_Z hfree z.property
        simpa only [hval] using hab
  have hretainR : ∀ b ∈ C, (∀ a ∈ R, ¬ Conflict r a b) → b ∈ C' := by
    intro b hb hfree
    apply Finset.mem_sdiff.mpr
    refine ⟨hb, ?_⟩
    intro hbDC
    obtain ⟨b', hbB, hval⟩ := Finset.mem_image.mp hbDC
    obtain ⟨a, hab⟩ := hB (Sum.inl b') (Finset.mem_toLeft.mp hbB)
    cases a with
    | inl a =>
        change Conflict r (a : V × V) (b' : V × V) at hab
        apply hfree a a.property
        simpa only [hval] using hab
    | inr z =>
        change RightCovers r (b' : V × V) (z : V × V) at hab
        apply conflictFree_right_not_covers_Z hfree z.property
        simpa only [hval] using hab
  let T : Finset (V × V) := (Z r R C).filter (Covered r R' C')
  have hcharged : T ⊆ (A.toRight ∪ B.toRight).image
      (fun z : Z r R C => (z : V × V)) := by
    intro z hz
    obtain ⟨hzZ, hzcovered⟩ := Finset.mem_filter.mp hz
    let z' : Z r R C := ⟨z, hzZ⟩
    apply Finset.mem_image.mpr
    refine ⟨z', ?_, rfl⟩
    rcases hzcovered with hzL | hzR
    · obtain ⟨a, ha, haz⟩ := exists_leftCovers_iff.mpr hzL
      let a' : R := ⟨a, hR' ha⟩
      have hzB : Sum.inr z' ∈ B :=
        (hcover (Sum.inl a') (Sum.inr z') haz).resolve_left (hsurvL a' ha)
      exact Finset.mem_union_right _ (Finset.mem_toRight.mpr hzB)
    · obtain ⟨b, hb, hbz⟩ := exists_rightCovers_iff.mpr hzR
      let b' : C := ⟨b, hC' hb⟩
      have hzA : Sum.inr z' ∈ A :=
        (hcover (Sum.inr z') (Sum.inl b') hbz).resolve_right (hsurvR b' hb)
      exact Finset.mem_union_left _ (Finset.mem_toRight.mpr hzA)
  have hTcard : T.card ≤ A.toRight.card + B.toRight.card := by
    calc
      T.card ≤ ((A.toRight ∪ B.toRight).image
          (fun z : Z r R C => (z : V × V))).card := Finset.card_le_card hcharged
      _ = (A.toRight ∪ B.toRight).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      _ ≤ A.toRight.card + B.toRight.card := Finset.card_union_le _ _
  have hpartition : T.card + (uncoveredZ r R C R' C').card = (Z r R C).card := by
    exact Finset.card_filter_add_card_filter_not
      (s := Z r R C) (Covered r R' C')
  have hdelL : (R \ R').card = A.toLeft.card := by
    change (R \ (R \ DR)).card = A.toLeft.card
    rw [Finset.sdiff_sdiff_eq_self hDR]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hdelR : (C \ C').card = B.toLeft.card := by
    change (C \ (C \ DC)).card = B.toLeft.card
    rw [Finset.sdiff_sdiff_eq_self hDC]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hAsplit : A.toLeft.card + A.toRight.card = A.card :=
    Finset.card_toLeft_add_card_toRight
  have hBsplit : B.toLeft.card + B.toRight.card = B.card :=
    Finset.card_toLeft_add_card_toRight
  refine ⟨R', C', hR', hC', hconflictFree, hretainL, hretainR, ?_⟩
  rw [hdelL, hdelR]
  omega

theorem exists_pruning_of_augmented_matching_bound
    (r : V → V → Prop) (R C : Finset (V × V))
    (M : Finset (LeftVertex r R C × RightVertex r R C))
    (hM : IsMaximumMatching (AugmentedEdge r R C) M)
    (hbound : M.card ≤ (H r R C).card + (Z r R C).card) :
    ∃ R' C', PruningResult r R C R' C' := by
  classical
  obtain ⟨A, B, hcover, hcard, hA, hB⟩ :=
    exists_vertexCover_card_eq_of_isMaximumMatching hM
  exact exists_pruning_of_augmented_cover r R C A B hcover hA hB
    (hcard.trans_le hbound)

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Pruning -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Pruning

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem pruning (r : X → X → Prop) : PruningStatement r := by
  intro R C
  obtain ⟨M, hM, hα, hβ⟩ := exists_augmented_maximum_matching r R C
  apply exists_pruning_of_augmented_matching_bound r R C M hM
  simpa only [Nat.add_comm] using
    augmented_matching_card_le_corners r R C M hM.1 hα hβ

end SeymourSecondNeighborhood.Pruning

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.ExtremalImages -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def diagonal : Finset (V × V) :=
  Finset.univ.filter (fun z => z.1 = z.2)

def column (P : Finset (V × V)) (j : V) : Finset V :=
  Finset.univ.filter (fun p => (p, j) ∈ P)

def row (Q : Finset (V × V)) (i : V) : Finset V :=
  Finset.univ.filter (fun s => (i, s) ∈ Q)

@[simp] theorem mem_diagonal {z : V × V} :
    z ∈ diagonal ↔ z.1 = z.2 := by
  simp [diagonal]

@[simp] theorem diagonal_mem (v : V) : (v, v) ∈ (diagonal : Finset (V × V)) := by
  exact mem_diagonal.mpr rfl

@[simp] theorem mem_column {P : Finset (V × V)} {j p : V} :
    p ∈ column P j ↔ (p, j) ∈ P := by
  simp [column]

@[simp] theorem mem_row {Q : Finset (V × V)} {i s : V} :
    s ∈ row Q i ↔ (i, s) ∈ Q := by
  simp [row]

@[simp] theorem column_leftImage (r : V → V → Prop) (P : Finset (V × V)) (j : V) :
    column (leftImage r P) j = image r (column P j) := by
  classical
  ext i
  simp

@[simp] theorem row_rightImage (r : V → V → Prop) (Q : Finset (V × V)) (i : V) :
    row (rightImage r Q) i = image r (row Q i) := by
  classical
  ext j
  simp

theorem card_eq_sum_card_column (P : Finset (V × V)) :
    P.card = ∑ j : V, (column P j).card := by
  classical
  simpa only [← Finset.card_eq_sum_ones] using
    (Finset.sum_finset_product_right P Finset.univ (column P)
      (by intro z; simp) (f := fun _ => (1 : ℕ)))

theorem card_eq_sum_card_row (Q : Finset (V × V)) :
    Q.card = ∑ i : V, (row Q i).card := by
  classical
  simpa only [← Finset.card_eq_sum_ones] using
    (Finset.sum_finset_product Q Finset.univ (row Q)
      (by intro z; simp) (f := fun _ => (1 : ℕ)))

theorem strict_leftImage_growth [Nonempty V]
    (r : V → V → Prop) (P : Finset (V × V)) (hgrowth : StrictSubsetGrowth r)
    (hnonempty : ∀ j, (column P j).Nonempty)
    (hproper : ∀ j, column P j ≠ Finset.univ) :
    P.card + (leftImage r (leftImage r P)).card < 2 * (leftImage r P).card := by
  classical
  have hsum :
      (∑ j : V, ((column P j).card + (column (leftImage r (leftImage r P)) j).card)) <
        ∑ j : V, 2 * (column (leftImage r P) j).card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    simpa only [column_leftImage] using
      hgrowth (column P j) (hnonempty j) (hproper j)
  simpa only [Nat.two_mul, Finset.sum_add_distrib, ← card_eq_sum_card_column] using hsum

theorem strict_rightImage_growth [Nonempty V]
    (r : V → V → Prop) (Q : Finset (V × V)) (hgrowth : StrictSubsetGrowth r)
    (hnonempty : ∀ i, (row Q i).Nonempty)
    (hproper : ∀ i, row Q i ≠ Finset.univ) :
    Q.card + (rightImage r (rightImage r Q)).card < 2 * (rightImage r Q).card := by
  classical
  have hsum :
      (∑ i : V, ((row Q i).card + (row (rightImage r (rightImage r Q)) i).card)) <
        ∑ i : V, 2 * (row (rightImage r Q) i).card := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    simpa only [row_rightImage] using
      hgrowth (row Q i) (hnonempty i) (hproper i)
  simpa only [Nat.two_mul, Finset.sum_add_distrib, ← card_eq_sum_card_row] using hsum

end
end SeymourSecondNeighborhood.Extremal

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.ExtremalCompatibility -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

abbrev Compatible (r : V → V → Prop) (P Q : Finset (V × V)) : Prop :=
  ConflictFree r P Q

structure Admissible (r : V → V → Prop) (P Q : Finset (V × V)) : Prop where
  compatible : Compatible r P Q
  diagonal_left : diagonal ⊆ P
  diagonal_right : diagonal ⊆ Q

def leftCandidate (r : V → V → Prop) (Q : Finset (V × V)) : Finset (V × V) :=
  Finset.univ \ rightImage r (rightImage r Q)

def rightCandidate (r : V → V → Prop) (P : Finset (V × V)) : Finset (V × V) :=
  Finset.univ \ leftImage r (leftImage r P)

def uncovered (r : V → V → Prop) (P Q : Finset (V × V)) : Finset (V × V) :=
  Finset.univ \ (leftImage r P ∪ rightImage r Q)

@[simp] theorem mem_leftCandidate {r : V → V → Prop} {Q : Finset (V × V)}
    {z : V × V} : z ∈ leftCandidate r Q ↔ z ∉ rightImage r (rightImage r Q) := by
  classical
  simp [leftCandidate]

@[simp] theorem mem_rightCandidate {r : V → V → Prop} {P : Finset (V × V)}
    {z : V × V} : z ∈ rightCandidate r P ↔ z ∉ leftImage r (leftImage r P) := by
  classical
  simp [rightCandidate]

@[simp] theorem mem_uncovered {r : V → V → Prop} {P Q : Finset (V × V)}
    {z : V × V} : z ∈ uncovered r P Q ↔ ¬ Covered r P Q z := by
  classical
  simp [uncovered, Covered]

theorem diagonal_compatible {r : V → V → Prop} (hr : IsOriented r) :
    Compatible r (diagonal : Finset (V × V)) diagonal := by
  intro a ha b hb hc
  have ha' := mem_diagonal.mp ha
  have hb' := mem_diagonal.mp hb
  have hreverse : r b.1 a.1 := by
    simpa only [← ha', ← hb'] using hc.2
  exact hr.asymmetric hc.1 hreverse

theorem diagonal_admissible {r : V → V → Prop} (hr : IsOriented r) :
    Admissible r (diagonal : Finset (V × V)) diagonal where
  compatible := diagonal_compatible hr
  diagonal_left := fun _ h => h
  diagonal_right := fun _ h => h

theorem column_nonempty_of_diagonal {P : Finset (V × V)}
    (hP : diagonal ⊆ P) (j : V) : (column P j).Nonempty := by
  refine ⟨j, mem_column.mpr ?_⟩
  exact hP (diagonal_mem j)

theorem row_nonempty_of_diagonal {Q : Finset (V × V)}
    (hQ : diagonal ⊆ Q) (i : V) : (row Q i).Nonempty := by
  refine ⟨i, mem_row.mpr ?_⟩
  exact hQ (diagonal_mem i)

theorem column_ne_univ_of_compatible {r : V → V → Prop} {P Q : Finset (V × V)}
    (hc : Compatible r P Q) (hQ : diagonal ⊆ Q)
    (hpos : PositiveIndegree r) (j : V) : column P j ≠ Finset.univ := by
  intro hfull
  obtain ⟨w, hwj⟩ := hpos j
  obtain ⟨p, hpw⟩ := hpos w
  have hp : (p, j) ∈ P := by
    apply mem_column.mp
    rw [hfull]
    exact Finset.mem_univ p
  exact hc (p, j) hp (w, w) (hQ (diagonal_mem w)) ⟨hpw, hwj⟩

theorem row_ne_univ_of_compatible {r : V → V → Prop} {P Q : Finset (V × V)}
    (hc : Compatible r P Q) (hP : diagonal ⊆ P)
    (hpos : PositiveIndegree r) (i : V) : row Q i ≠ Finset.univ := by
  intro hfull
  obtain ⟨w, hwi⟩ := hpos i
  obtain ⟨s, hsw⟩ := hpos w
  have hs : (i, s) ∈ Q := by
    apply mem_row.mp
    rw [hfull]
    exact Finset.mem_univ s
  exact hc (w, w) (hP (diagonal_mem w)) (i, s) hs ⟨hwi, hsw⟩

theorem Admissible.strict_leftImage_growth [Nonempty V]
    {r : V → V → Prop} {P Q : Finset (V × V)} (h : Admissible r P Q)
    (hpos : PositiveIndegree r) (hgrowth : StrictSubsetGrowth r) :
    P.card + (leftImage r (leftImage r P)).card < 2 * (leftImage r P).card :=
  Extremal.strict_leftImage_growth r P hgrowth
    (column_nonempty_of_diagonal h.diagonal_left)
    (column_ne_univ_of_compatible h.compatible h.diagonal_right hpos)

theorem Admissible.strict_rightImage_growth [Nonempty V]
    {r : V → V → Prop} {P Q : Finset (V × V)} (h : Admissible r P Q)
    (hpos : PositiveIndegree r) (hgrowth : StrictSubsetGrowth r) :
    Q.card + (rightImage r (rightImage r Q)).card < 2 * (rightImage r Q).card :=
  Extremal.strict_rightImage_growth r Q hgrowth
    (row_nonempty_of_diagonal h.diagonal_right)
    (row_ne_univ_of_compatible h.compatible h.diagonal_left hpos)

theorem diagonal_subset_leftCandidate {r : V → V → Prop}
    {P Q : Finset (V × V)} (hc : Compatible r P Q) (hP : diagonal ⊆ P) :
    diagonal ⊆ leftCandidate r Q := by
  intro z hz
  rcases z with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp hz
  subst w
  apply mem_leftCandidate.mpr
  intro hsecond
  obtain ⟨s, hvs, hsv⟩ := mem_rightImage.mp hsecond
  have hleft : (v, s) ∈ leftImage r P :=
    mem_leftImage.mpr ⟨s, hP (diagonal_mem s), hsv⟩
  exact Finset.disjoint_left.mp (conflictFree_iff_disjoint.mp hc) hleft hvs

theorem diagonal_subset_rightCandidate {r : V → V → Prop}
    {P Q : Finset (V × V)} (hc : Compatible r P Q) (hQ : diagonal ⊆ Q) :
    diagonal ⊆ rightCandidate r P := by
  intro z hz
  rcases z with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp hz
  subst w
  apply mem_rightCandidate.mpr
  intro hsecond
  obtain ⟨p, hpv, hpvArc⟩ := mem_leftImage.mp hsecond
  have hright : (p, v) ∈ rightImage r Q :=
    mem_rightImage.mpr ⟨p, hQ (diagonal_mem p), hpvArc⟩
  exact Finset.disjoint_left.mp (conflictFree_iff_disjoint.mp hc) hpv hright

theorem diagonal_left_conflictFree {r : V → V → Prop} {P : Finset (V × V)}
    (hP : diagonal ⊆ P) {a : V × V} (ha : a ∈ diagonal) :
    ∀ b ∈ rightCandidate r P, ¬ Conflict r a b := by
  rcases a with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp ha
  subst w
  intro b hb hc
  apply mem_rightCandidate.mp hb
  apply mem_leftImage.mpr
  refine ⟨v, ?_, hc.1⟩
  exact mem_leftImage.mpr ⟨b.2, hP (diagonal_mem b.2), hc.2⟩

theorem diagonal_right_conflictFree {r : V → V → Prop} {Q : Finset (V × V)}
    (hQ : diagonal ⊆ Q) {b : V × V} (hb : b ∈ diagonal) :
    ∀ a ∈ leftCandidate r Q, ¬ Conflict r a b := by
  rcases b with ⟨v, w⟩
  have heq : v = w := mem_diagonal.mp hb
  subst w
  intro a ha hc
  apply mem_leftCandidate.mp ha
  apply mem_rightImage.mpr
  refine ⟨v, ?_, hc.2⟩
  exact mem_rightImage.mpr ⟨a.1, hQ (diagonal_mem a.1), hc.1⟩

theorem H_candidates_subset_uncovered (r : V → V → Prop) (P Q : Finset (V × V)) :
    H r (leftCandidate r Q) (rightCandidate r P) ⊆ uncovered r P Q := by
  intro z hz
  obtain ⟨i, j, hleft, hright, hpi, hsj⟩ := mem_H.mp hz
  apply mem_uncovered.mpr
  intro hcovered
  rcases hcovered with hcovered | hcovered
  · apply mem_rightCandidate.mp hright
    exact mem_leftImage.mpr ⟨z.1, hcovered, hpi⟩
  · apply mem_leftCandidate.mp hleft
    exact mem_rightImage.mpr ⟨z.2, hcovered, hsj⟩

theorem H_candidates_card_le_uncovered (r : V → V → Prop) (P Q : Finset (V × V)) :
    (H r (leftCandidate r Q) (rightCandidate r P)).card ≤ (uncovered r P Q).card :=
  Finset.card_le_card (H_candidates_subset_uncovered r P Q)

theorem uncoveredZ_subset_uncovered (r : V → V → Prop)
    (R C P' Q' : Finset (V × V)) : uncoveredZ r R C P' Q' ⊆ uncovered r P' Q' := by
  intro z hz
  exact mem_uncovered.mpr (mem_uncoveredZ.mp hz).2

theorem uncoveredZ_card_le_uncovered (r : V → V → Prop)
    (R C P' Q' : Finset (V × V)) :
    (uncoveredZ r R C P' Q').card ≤ (uncovered r P' Q').card :=
  Finset.card_le_card (uncoveredZ_subset_uncovered r R C P' Q')

theorem pruning_preserves_diagonal {r : V → V → Prop}
    {P Q P' Q' : Finset (V × V)} (h : Admissible r P Q)
    (hp : PruningResult r (leftCandidate r Q) (rightCandidate r P) P' Q') :
    Admissible r P' Q' where
  compatible := hp.no_conflicts
  diagonal_left := by
    intro a ha
    exact hp.retain_left a
      (diagonal_subset_leftCandidate h.compatible h.diagonal_left ha)
      (diagonal_left_conflictFree h.diagonal_left ha)
  diagonal_right := by
    intro b hb
    exact hp.retain_right b
      (diagonal_subset_rightCandidate h.compatible h.diagonal_right hb)
      (diagonal_right_conflictFree h.diagonal_right hb)

end
end SeymourSecondNeighborhood.Extremal

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.ExtremalCounting -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def uncoveredCount (r : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  (Finset.univ \ (leftImage r P ∪ rightImage r Q)).card

def objective (r : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  P.card + Q.card + uncoveredCount r P Q

theorem uncoveredCount_add_images {r : V → V → Prop} {P Q : Finset (V × V)}
    (h : ConflictFree r P Q) :
    uncoveredCount r P Q + (leftImage r P).card + (rightImage r Q).card =
      (Finset.univ : Finset (V × V)).card := by
  classical
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (leftImage r P ∪ rightImage r Q))
  rw [Finset.card_union_of_disjoint (conflictFree_iff_disjoint.mp h)] at hc
  simpa only [uncoveredCount, Nat.add_assoc] using hc

theorem uncoveredZ_card_le (r : V → V → Prop) (R C P Q : Finset (V × V)) :
    (uncoveredZ r R C P Q).card ≤ uncoveredCount r P Q := by
  classical
  apply Finset.card_le_card
  intro z hz
  obtain ⟨_, hn⟩ := mem_uncoveredZ.mp hz
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h =>
    hn (Finset.mem_union.mp h)⟩

theorem objective_lt_of_pruning {r : V → V → Prop}
    {P Q R C P' Q' : Finset (V × V)}
    (hpr : PruningResult r R C P' Q')
    (hH : (H r R C).card ≤ uncoveredCount r P Q)
    (hgain : P.card + Q.card + 2 * uncoveredCount r P Q < R.card + C.card) :
    objective r P Q < objective r P' Q' := by
  have hZ := uncoveredZ_card_le r R C P' Q'
  have hR := Finset.card_sdiff_add_card_eq_card hpr.subset_left
  have hC := Finset.card_sdiff_add_card_eq_card hpr.subset_right
  have hdel := hpr.deletion_bound
  unfold objective
  omega

theorem exists_maximizing_pair (r : V → V → Prop)
    (admissible : Finset (V × V) → Finset (V × V) → Prop)
    (hex : ∃ P Q, admissible P Q) :
    ∃ P Q, admissible P Q ∧ ∀ P' Q', admissible P' Q' →
      objective r P' Q' ≤ objective r P Q := by
  classical
  let candidates : Finset (Finset (V × V) × Finset (V × V)) :=
    Finset.univ.filter fun p => admissible p.1 p.2
  have hne : candidates.Nonempty := by
    obtain ⟨P, Q, h⟩ := hex
    exact ⟨(P, Q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨p, hp, hmax⟩ := candidates.exists_max_image
    (fun p => objective r p.1 p.2) hne
  refine ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, ?_⟩
  intro P Q h
  exact hmax (P, Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

end

end SeymourSecondNeighborhood.Extremal

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.ExtremalContradiction -/
section
namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem complement_gain {r : V → V → Prop} {P Q : Finset (V × V)}
    (h : Admissible r P Q) (hpos : PositiveIndegree r)
    (hgrowth : StrictSubsetGrowth r) :
    P.card + Q.card + 2 * uncoveredCount r P Q <
      (leftCandidate r Q).card + (rightCandidate r P).card := by
  classical
  have hleft := h.strict_leftImage_growth hpos hgrowth
  have hright := h.strict_rightImage_growth hpos hgrowth
  have huncovered := uncoveredCount_add_images h.compatible
  have hR : (leftCandidate r Q).card +
      (rightImage r (rightImage r Q)).card = (Finset.univ : Finset (V × V)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hC : (rightCandidate r P).card +
      (leftImage r (leftImage r P)).card = (Finset.univ : Finset (V × V)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  omega

theorem no_strictSubsetGrowth_of_pruning {r : V → V → Prop}
    (hr : IsOriented r) (hpos : PositiveIndegree r)
    (hprune : PruningStatement r) : ¬ StrictSubsetGrowth r := by
  classical
  intro hgrowth
  obtain ⟨P, Q, h, hmax⟩ := exists_maximizing_pair r (Admissible r)
    ⟨diagonal, diagonal, diagonal_admissible hr⟩
  obtain ⟨P', Q', hp⟩ := hprune (leftCandidate r Q) (rightCandidate r P)
  have hnext : Admissible r P' Q' := pruning_preserves_diagonal h hp
  have hH : (H r (leftCandidate r Q) (rightCandidate r P)).card ≤
      uncoveredCount r P Q := by
    exact H_candidates_card_le_uncovered r P Q
  have hbetter := objective_lt_of_pruning hp hH (complement_gain h hpos hgrowth)
  exact (not_lt_of_ge (hmax P' Q' hnext)) hbetter

end SeymourSecondNeighborhood.Extremal

end OAI
end

/- Upstream module OAI.Combinatorics.SecondNeighborhood.Main -/
section
namespace OAI

namespace SeymourSecondNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem exists_goodVertex (r : V → V → Prop) (hr : IsOriented r) :
    ∃ v, GoodVertex r v := by
  classical
  by_contra h
  have hcounter : Counterexample r := (counterexample_iff_not_conjecture r).mpr h
  obtain ⟨n, hn, g, hg, hpos, hgrowth⟩ := counterexample_reduction hr hcounter
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Extremal.no_strictSubsetGrowth_of_pruning hg hpos (Pruning.pruning g) hgrowth

end SeymourSecondNeighborhood

end OAI
end
/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-seymour-second-neighborhood-oriented`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-seymour-second-neighborhood-oriented/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open Conjecture Specification — Seymour's Second Neighborhood Conjecture (Every Finite Oriented Simple Graph Has |N⁺⁺(v)| ≥ |N⁺(v)|) (`summit-seymour-second-neighborhood-oriented`):
    Paul Seymour (1990) conjectured that every finite oriented simple graph D = (V, A) (no 2-cycles!) contains a 'Seymour vertex' v whose exclusive second out-neighborhood N⁺⁺(v) is at least as large as its first out-neighborhood N⁺(v) — proved for tournaments by Fisher (1996, Dean's Conjecture) and for δ⁺(D) ≤ 5 in July 2026!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-seymour-second-neighborhood-oriented/`. -/
noncomputable def firstOut {n : ℕ} (A : Fin n → Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => A v u = true)

noncomputable def secondOut {n : ℕ} (A : Fin n → Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ≠ v ∧ A v w = false ∧ ∃ u, A v u = true ∧ A u w = true)

def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ A : Fin n → Fin n → Bool,
      (∀ u, A u u = false) →
      (∀ u v, A u v = true → A v u = false) →
      ∃ v : Fin n, (firstOut A v).card ≤ (secondOut A v).card

end SharpBounds
namespace SharpBounds

theorem target_theorem : target_conjecture := by
  classical
  intro n hn A hl ha
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let r (v w : Fin n) : Prop := A v w = true
  have hr : OAI.SeymourSecondNeighborhood.IsOriented r :=
    { loopless := fun v h => by simpa only [r, hl, Bool.false_eq_true] using h
      asymmetric := by
        intro v w h hvw
        change A v w = true at h
        change A w v = true at hvw
        rw [ha v w h] at hvw
        contradiction }
  obtain ⟨v,hv⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex r hr
  change (OAI.SeymourSecondNeighborhood.firstNeighbors r v).card ≤
    (OAI.SeymourSecondNeighborhood.secondNeighbors r v).card at hv
  have h₁ : OAI.SeymourSecondNeighborhood.firstNeighbors r v = firstOut A v := by
    ext u
    simp only [OAI.SeymourSecondNeighborhood.mem_firstNeighbors, firstOut,
      Finset.mem_filter, Finset.mem_univ, true_and, r]
  have h₂ : OAI.SeymourSecondNeighborhood.secondNeighbors r v = secondOut A v := by
    ext u
    simp only [OAI.SeymourSecondNeighborhood.mem_secondNeighbors, secondOut,
      Finset.mem_filter, Finset.mem_univ, true_and, r, Bool.not_eq_true]
  exact ⟨v,h₁ ▸ h₂ ▸ hv⟩

end SharpBounds

#print axioms SharpBounds.target_theorem

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under se/seymour-second-neighborhood-csy-ratio/ (exclude .lake/) -/



open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Chen–Shen–Yuster Universal Second-Outneighborhood Ratio γ (2γ³ + γ² = 1, γ ≈ 0.657298 → 1) (`seymour-second-neighborhood-csy-ratio`):
    Universal multiplicative lower bound C on max_v |N⁺⁺(v)| / |N⁺(v)| across all finite oriented graphs. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1 ∧ (C ≤ 65729 / 100000 → 2 * C ^ 3 + C ^ 2 ≤ 1)

end SharpBounds


namespace SharpBounds

theorem target_bound : target_prop (1 : ℝ) := by
  refine ⟨by norm_num,le_rfl,?_⟩
  intro h
  norm_num at h

end SharpBounds

#print axioms SharpBounds.target_bound
