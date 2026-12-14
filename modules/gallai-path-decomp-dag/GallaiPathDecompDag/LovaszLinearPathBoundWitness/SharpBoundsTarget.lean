import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import GallaiPathDecompDag.Specs

/-
Adapted from Idris Ali Shaik, gallai-two-exception, commit
5f4130a2e14b836cfaa86cad6ae59beb9768b9ea. Changes: bundled into
one source with module boundaries represented by Lean sections.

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

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Nonempty simple paths and edge partitions

This project-local representation uses Mathlib walks and unordered edges.
Decompositions have finitely many indexed paths and cover each graph edge
exactly once. Isolated vertices contribute no path.
-/

namespace Gallai

universe u

variable {V : Type u} (G : SimpleGraph V)

/-- A simple graph path containing at least one edge. -/
structure NonemptyPath where
  /-- Initial vertex of the chosen orientation. -/
  start : V
  /-- Final vertex of the chosen orientation. -/
  finish : V
  /-- Underlying Mathlib walk. -/
  walk : G.Walk start finish
  /-- No vertex repeats along the walk. -/
  isPath : walk.IsPath
  /-- At least one edge is traversed. -/
  nonempty : ¬ walk.Nil

/-- A nonempty simple path cannot have equal endpoints. -/
theorem NonemptyPath.start_ne_finish (P : NonemptyPath G) : P.start ≠ P.finish := by
  intro h
  exact P.nonempty (P.isPath.nil_iff_eq.mpr h)

/-- An indexed edge partition into nonempty simple paths. -/
structure Decomposition where
  /-- Number of nonempty paths. -/
  size : ℕ
  /-- Indexed family of paths. -/
  path : Fin size → NonemptyPath G
  /-- Every graph edge occurs on exactly one indexed path. -/
  covers : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (path i).walk.edges

/-- The edgeless graph has a decomposition with no paths. -/
def Decomposition.empty : Decomposition (⊥ : SimpleGraph V) where
  size := 0
  path := Fin.elim0
  covers := by simp

/-- The empty decomposition uses zero paths. -/
@[simp] theorem Decomposition.empty_size :
    (Decomposition.empty : Decomposition (⊥ : SimpleGraph V)).size = 0 := rfl

/-- Existence of a decomposition within a budget, without choosing a minimum. -/
def HasPathBudget (k : ℕ) : Prop := ∃ D : Decomposition G, D.size ≤ k

/-- Zero paths suffice for the edgeless graph on any vertex type. -/
theorem empty_hasPathBudget : HasPathBudget (⊥ : SimpleGraph V) 0 :=
  ⟨Decomposition.empty, Nat.le_refl 0⟩

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Transport of nonempty paths

Changing the ambient graph requires every used edge to remain available.
Changing vertices requires injectivity: a graph homomorphism alone can
identify two vertices of a simple path.
-/

namespace Gallai.NonemptyPath

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Transfer a path to a graph on the same vertices containing all its edges. -/
def transfer (P : NonemptyPath G) (K : SimpleGraph V)
    (h : ∀ e ∈ P.walk.edges, e ∈ K.edgeSet) : NonemptyPath K where
  start := P.start
  finish := P.finish
  walk := P.walk.transfer K h
  isPath := P.isPath.transfer h
  nonempty := SimpleGraph.Walk.not_nil_of_ne (P.start_ne_finish G)

/-- Ambient transfer does not alter the ordered edge list. -/
@[simp] theorem transfer_edges (P : NonemptyPath G) (K : SimpleGraph V)
    (h : ∀ e ∈ P.walk.edges, e ∈ K.edgeSet) :
    (P.transfer K h).walk.edges = P.walk.edges := P.walk.edges_transfer h

/-- Ambient transfer does not alter the ordered vertex list. -/
@[simp] theorem transfer_support (P : NonemptyPath G) (K : SimpleGraph V)
    (h : ∀ e ∈ P.walk.edges, e ∈ K.edgeSet) :
    (P.transfer K h).walk.support = P.walk.support := P.walk.support_transfer h

/-- Injectively map a nonempty simple path through a graph homomorphism. -/
def map (P : NonemptyPath G) (f : G →g H) (hf : Function.Injective f) : NonemptyPath H where
  start := f P.start
  finish := f P.finish
  walk := P.walk.map f
  isPath := P.isPath.map hf
  nonempty := SimpleGraph.Walk.not_nil_of_ne (fun h => P.start_ne_finish G (hf h))

/-- An injective graph map acts on each unordered path edge. -/
@[simp] theorem map_edges (P : NonemptyPath G) (f : G →g H) (hf : Function.Injective f) :
    (P.map f hf).walk.edges = P.walk.edges.map (Sym2.map f) := P.walk.edges_map f

/-- An injective graph map acts on each support vertex. -/
@[simp] theorem map_support (P : NonemptyPath G) (f : G →g H) (hf : Function.Injective f) :
    (P.map f hf).walk.support = P.walk.support.map f := P.walk.support_map f

/-- Reverse the orientation without changing the underlying simple path. -/
def reverse (P : NonemptyPath G) : NonemptyPath G where
  start := P.finish
  finish := P.start
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  nonempty := SimpleGraph.Walk.not_nil_of_ne (P.start_ne_finish G).symm

/-- Reversal reverses the edge list and changes no unordered edges. -/
@[simp] theorem reverse_edges (P : NonemptyPath G) :
    P.reverse.walk.edges = P.walk.edges.reverse := P.walk.edges_reverse

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Removing the first edge of a simple path

A longer path has a nonempty remainder in the edge-deleted graph. A
single-edge carrier instead disappears; it must not become a counted nil walk.
-/

namespace Gallai.NonemptyPath

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The first edge followed by the tail edges recovers the whole path. -/
theorem firstEdge_cons_tail_edges (P : NonemptyPath G) :
    s(P.start, P.walk.snd) :: P.walk.tail.edges = P.walk.edges := by
  have h := congrArg SimpleGraph.Walk.edges (P.walk.cons_tail_eq P.nonempty)
  simpa only [SimpleGraph.Walk.edges_cons] using h

/-- Simplicity prevents the first edge from occurring again in the tail. -/
theorem firstEdge_notMem_tail_edges (P : NonemptyPath G) :
    s(P.start, P.walk.snd) ∉ P.walk.tail.edges := by
  have hn := P.isPath.isTrail.edges_nodup
  rw [← P.firstEdge_cons_tail_edges] at hn
  exact (List.nodup_cons.mp hn).1

/-- A path has a nil tail exactly when it contains one edge. -/
theorem tail_nil_iff_length_one (P : NonemptyPath G) :
    P.walk.tail.Nil ↔ P.walk.length = 1 := by
  have hpos := SimpleGraph.Walk.not_nil_iff_lt_length.mp P.nonempty
  rw [← SimpleGraph.Walk.length_eq_zero_iff, SimpleGraph.Walk.length_tail]
  omega

/-- Trim the first edge of a longer path and transport to the edge-deleted graph. -/
def trimFirst (P : NonemptyPath G) (hlong : 1 < P.walk.length) :
    NonemptyPath (G.deleteEdges {s(P.start, P.walk.snd)}) where
  start := P.walk.snd
  finish := P.finish
  walk := P.walk.tail.toDeleteEdge _ P.firstEdge_notMem_tail_edges
  isPath := P.isPath.tail.transfer _
  nonempty := by
    intro hn
    have hlen := hn.length_eq_zero
    simp only [SimpleGraph.Walk.toDeleteEdge, SimpleGraph.Walk.toDeleteEdges,
      SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_tail] at hlen
    omega

/-- The trimmed path consists exactly of the old tail edges. -/
@[simp] theorem trimFirst_edges (P : NonemptyPath G) (hlong : 1 < P.walk.length) :
    (P.trimFirst hlong).walk.edges = P.walk.tail.edges :=
  P.walk.tail.edges_transfer _

/-- The old first vertex no longer occurs anywhere on the trimmed carrier. -/
theorem start_notMem_trimFirst_support (P : NonemptyPath G) (hlong : 1 < P.walk.length) :
    P.start ∉ (P.trimFirst hlong).walk.support := by
  change P.start ∉ (P.walk.tail.toDeleteEdge _ P.firstEdge_notMem_tail_edges).support
  rw [SimpleGraph.Walk.support_transfer, P.walk.support_tail_of_not_nil P.nonempty]
  have hn := P.isPath.support_nodup
  rw [← P.walk.cons_tail_support] at hn
  exact (List.nodup_cons.mp hn).1

/-- Trimming exchanges the initial endpoint for the second vertex. -/
theorem trimFirst_endpoint_contribution [DecidableEq V]
    (P : NonemptyPath G) (hlong : 1 < P.walk.length) (w : V) :
    ((if (P.trimFirst hlong).start = w then 1 else 0) +
      (if (P.trimFirst hlong).finish = w then 1 else 0)) +
        (if P.start = w then 1 else 0 : ℕ) =
    ((if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0)) +
      (if P.walk.snd = w then 1 else 0) := by
  change ((if P.walk.snd = w then 1 else 0 : ℕ) + (if P.finish = w then 1 else 0)) +
    (if P.start = w then 1 else 0) = _
  omega

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Endpoint counting

The sum formula counts the two ends of each nonempty path. The degree-parity
identity is derived separately in Gallai.Foundations.Parity, not assumed here.
-/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Number of paths of the decomposition ending at a vertex. -/
def Decomposition.endpointCount (D : Decomposition G) (v : V) : ℕ :=
  ∑ i : Fin D.size,
    ((if (D.path i).start = v then 1 else 0) +
     (if (D.path i).finish = v then 1 else 0))

/-- Each path contributes exactly two endpoint incidences. -/
theorem Decomposition.sum_endpointCount [Fintype V] (D : Decomposition G) :
    ∑ v : V, D.endpointCount v = 2 * D.size := by
  simp only [endpointCount]
  rw [Finset.sum_comm]
  simp [Finset.sum_add_distrib, eq_comm, Nat.mul_comm]

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Erasing a carrier and exactly its edges -/

namespace Gallai.Decomposition

universe u v

variable {V : Type u} {G : SimpleGraph V}

/-- Reindex any exact finite path family by the standard finite index type. -/
noncomputable def ofFamily {I : Type v} [Fintype I] (paths : I → NonemptyPath G)
    (hcover : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (paths i).walk.edges) : Decomposition G where
  size := Fintype.card I
  path := fun i => paths ((Fintype.equivFin I).symm i)
  covers := by
    intro e he
    obtain ⟨i, hi, hu⟩ := hcover e he
    refine ⟨Fintype.equivFin I i, ?_, ?_⟩
    · have hp : paths ((Fintype.equivFin I).symm (Fintype.equivFin I i)) = paths i :=
        congrArg paths ((Fintype.equivFin I).symm_apply_apply i)
      exact (congrArg (fun P : NonemptyPath G => e ∈ P.walk.edges) hp).mpr hi
    intro j hj
    apply (Fintype.equivFin I).symm.injective
    simpa using hu ((Fintype.equivFin I).symm j) hj

/-- Finite reindexing preserves the exact number of paths. -/
@[simp] theorem ofFamily_size {I : Type v} [Fintype I] (paths : I → NonemptyPath G)
    (hcover : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (paths i).walk.edges) :
    (ofFamily paths hcover).size = Fintype.card I := rfl

/-- Endpoint counting commutes with finite reindexing. -/
theorem ofFamily_endpointCount [DecidableEq V] {I : Type v} [Fintype I]
    (paths : I → NonemptyPath G)
    (hcover : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (paths i).walk.edges) (w : V) :
    (ofFamily paths hcover).endpointCount w =
      ∑ i, ((if (paths i).start = w then 1 else 0) + (if (paths i).finish = w then 1 else 0)) := by
  let ends (i : I) :=
    (if (paths i).start = w then 1 else 0) + (if (paths i).finish = w then 1 else 0 : ℕ)
  change (∑ j : Fin (Fintype.card I), ends ((Fintype.equivFin I).symm j)) = ∑ i, ends i
  exact (Fintype.equivFin I).symm.sum_comp ends

def eraseFamily (D : Decomposition G) (i : Fin D.size)
    (j : {j : Fin D.size // j ≠ i}) :
    NonemptyPath (G.deleteEdges {e | e ∈ (D.path i).walk.edges}) :=
  (D.path j.val).transfer _ (fun e he => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨(D.path j.val).walk.edges_subset_edgeSet he, ?_⟩
    intro hi
    obtain ⟨k, _, hu⟩ := D.covers e ((D.path j.val).walk.edges_subset_edgeSet he)
    exact j.property ((hu j.val he).trans (hu i hi).symm))

theorem eraseFamily_covers (D : Decomposition G) (i : Fin D.size) :
    ∀ e ∈ (G.deleteEdges {e | e ∈ (D.path i).walk.edges}).edgeSet,
      ∃! j, e ∈ (eraseFamily D i j).walk.edges := by
  intro e he
  rw [SimpleGraph.edgeSet_deleteEdges] at he
  obtain ⟨j, hj, hu⟩ := D.covers e he.1
  have hji : j ≠ i := fun h => he.2 (h ▸ hj)
  refine ⟨⟨j, hji⟩, ?_, ?_⟩
  · simpa only [eraseFamily, NonemptyPath.transfer_edges] using hj
  · intro k hk
    apply Subtype.ext
    exact hu k.val (by simpa only [eraseFamily, NonemptyPath.transfer_edges] using hk)

/-- Delete a whole carrier and its edge set, retaining every other carrier. -/
noncomputable def eraseCarrier (D : Decomposition G) (i : Fin D.size) :
    Decomposition (G.deleteEdges {e | e ∈ (D.path i).walk.edges}) :=
  ofFamily (eraseFamily D i) (eraseFamily_covers D i)

/-- Exactly one carrier disappears, including when it is the only carrier. -/
@[simp] theorem eraseCarrier_size (D : Decomposition G) (i : Fin D.size) :
    (D.eraseCarrier i).size = D.size - 1 := by
  change Fintype.card {j : Fin D.size // j ≠ i} = _
  rw [Fintype.card_subtype_compl]
  simp

/-- Erasing a carrier removes precisely its two endpoint incidences. -/
theorem eraseCarrier_endpointCount [DecidableEq V] (D : Decomposition G)
    (i : Fin D.size) (w : V) :
    (D.eraseCarrier i).endpointCount w +
      ((if (D.path i).start = w then 1 else 0) + (if (D.path i).finish = w then 1 else 0)) =
      D.endpointCount w := by
  let ends (j : Fin D.size) :=
    (if (D.path j).start = w then 1 else 0) + (if (D.path j).finish = w then 1 else 0 : ℕ)
  rw [eraseCarrier, ofFamily_endpointCount]
  change (∑ j : {j : Fin D.size // j ≠ i}, ends j.val) + ends i = ∑ j, ends j
  have h := Fintype.sum_subtype_add_sum_subtype (fun j : Fin D.size => j = i) ends
  have hd : (default : {j : Fin D.size // j = i}).val = i :=
    (default : {j : Fin D.size // j = i}).property
  simpa [hd, add_comm] using h

/-- Erasing a carrier leaves the endpoint count at a vertex unchanged when
that carrier has neither endpoint there.  This is the endpoint-preservation
interface used when a local reconstruction replaces a different carrier. -/
theorem eraseCarrier_endpointCount_of_not_endpoint [DecidableEq V]
    (D : Decomposition G) (i : Fin D.size) (w : V)
    (hstart : (D.path i).start ≠ w) (hfinish : (D.path i).finish ≠ w) :
    (D.eraseCarrier i).endpointCount w = D.endpointCount w := by
  have h := D.eraseCarrier_endpointCount i w
  simp [hstart, hfinish] at h
  exact h

/-- For a single-edge carrier its entire edge set is exactly its first edge. -/
theorem singleCarrier_edgeSet (D : Decomposition G) (i : Fin D.size)
    (hone : (D.path i).walk.length = 1) :
    {e | e ∈ (D.path i).walk.edges} = {s((D.path i).start, (D.path i).walk.snd)} := by
  have hnil := ((D.path i).tail_nil_iff_length_one).mpr hone
  have htail : (D.path i).walk.tail.edges = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [SimpleGraph.Walk.length_edges] using hnil.length_eq_zero
  ext e
  rw [← (D.path i).firstEdge_cons_tail_edges, htail]
  simp

/-- Deleting a single-edge carrier has the required one-edge-deleted graph as target. -/
theorem singleCarrier_deletedGraph (D : Decomposition G) (i : Fin D.size)
    (hone : (D.path i).walk.length = 1) :
    G.deleteEdges {e | e ∈ (D.path i).walk.edges} =
      G.deleteEdges {s((D.path i).start, (D.path i).walk.snd)} := by
  rw [D.singleCarrier_edgeSet i hone]

def eraseManyFamily (D : Decomposition G) (S : Finset (Fin D.size))
    (j : {j : Fin D.size // j ∉ S}) :
    NonemptyPath (G.deleteEdges {e | ∃ i ∈ S, e ∈ (D.path i).walk.edges}) :=
  (D.path j.val).transfer _ (fun e he => by
    rw [SimpleGraph.edgeSet_deleteEdges]
    refine ⟨(D.path j.val).walk.edges_subset_edgeSet he, ?_⟩
    rintro ⟨i, hi, he'⟩
    obtain ⟨k, _, hu⟩ := D.covers e ((D.path j.val).walk.edges_subset_edgeSet he)
    have hji : j.val = i := (hu j.val he).trans (hu i he').symm
    exact j.property (hji ▸ hi))

theorem eraseManyFamily_covers (D : Decomposition G) (S : Finset (Fin D.size)) :
    ∀ e ∈ (G.deleteEdges {e | ∃ i ∈ S, e ∈ (D.path i).walk.edges}).edgeSet,
      ∃! j, e ∈ (eraseManyFamily D S j).walk.edges := by
  intro e he
  rw [SimpleGraph.edgeSet_deleteEdges] at he
  obtain ⟨j, hj, hu⟩ := D.covers e he.1
  have hjs : j ∉ S := fun hs => he.2 ⟨j, hs, hj⟩
  refine ⟨⟨j, hjs⟩, by simpa [eraseManyFamily] using hj, ?_⟩
  intro k hk
  apply Subtype.ext
  exact hu k.val (by simpa [eraseManyFamily] using hk)

/-- Remove an arbitrary finite set of carriers and exactly their edges. -/
noncomputable def eraseCarriers (D : Decomposition G) (S : Finset (Fin D.size)) :
    Decomposition (G.deleteEdges {e | ∃ i ∈ S, e ∈ (D.path i).walk.edges}) :=
  ofFamily (eraseManyFamily D S) (eraseManyFamily_covers D S)

/-- The exact size of the retained carrier family. -/
@[simp] theorem eraseCarriers_size (D : Decomposition G) (S : Finset (Fin D.size)) :
    (D.eraseCarriers S).size = D.size - S.card := by
  change Fintype.card {j : Fin D.size // j ∉ S} = _
  rw [Fintype.card_subtype_compl]
  simp

/-- Removing a finite carrier family removes exactly the endpoint incidences
of those carriers.  This is the multi-carrier analogue of
`eraseCarrier_endpointCount`. -/
theorem eraseCarriers_endpointCount [DecidableEq V] (D : Decomposition G)
    (S : Finset (Fin D.size)) (w : V) :
    (D.eraseCarriers S).endpointCount w +
      ∑ i ∈ S, ((if (D.path i).start = w then 1 else 0) +
        (if (D.path i).finish = w then 1 else 0)) = D.endpointCount w := by
  let ends (j : Fin D.size) :=
    (if (D.path j).start = w then 1 else 0) +
      (if (D.path j).finish = w then 1 else 0 : ℕ)
  classical
  rw [eraseCarriers, ofFamily_endpointCount]
  simp only [eraseManyFamily, NonemptyPath.transfer]
  simp only [Decomposition.endpointCount]
  change (∑ j : {j : Fin D.size // j ∉ S}, ends j.val) + ∑ j ∈ S, ends j =
    ∑ j, ends j
  have hcomp : (∑ j : {j : Fin D.size // j ∉ S}, ends j.val) =
      ∑ j ∈ Sᶜ, ends j := by
    exact (Finset.sum_subtype Sᶜ (by intro j; simp) ends).symm
  calc
    _ = (∑ j ∈ Sᶜ, ends j) + ∑ j ∈ S, ends j := by rw [hcomp]
    _ = _ := Finset.sum_compl_add_sum S ends

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# The attained path number of a finite graph

Every edge can be used as a singleton path. Thus a finite graph has a
decomposition, and its least attainable path budget is a genuine minimum.
Isolated vertices contribute nothing, including when the vertex type is empty.
-/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Each graph edge is the exact edge list of a nonempty simple path. -/
theorem exists_singleEdgePath (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ P : NonemptyPath G, P.walk.edges = [e] := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    refine ⟨⟨a, b, .cons hab .nil, ?_, ?_⟩, by simp⟩
    · simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne]
    · simp

/-- A finite graph admits a path decomposition, by taking each edge separately. -/
theorem exists_pathBudget [Fintype V] (G : SimpleGraph V) :
    ∃ k, HasPathBudget G k := by
  classical
  let paths (e : G.edgeSet) : NonemptyPath G :=
    (exists_singleEdgePath (G := G) e.val e.property).choose
  have hedges (e : G.edgeSet) : (paths e).walk.edges = [e.val] :=
    (exists_singleEdgePath (G := G) e.val e.property).choose_spec
  have hcover : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (paths i).walk.edges := by
    intro e he
    refine ⟨⟨e, he⟩, ?_, ?_⟩
    · simp [hedges]
    · intro i hi
      simp only [hedges, List.mem_singleton] at hi
      exact Subtype.ext hi.symm
  let D := Decomposition.ofFamily paths hcover
  exact ⟨D.size, D, le_rfl⟩

/-- The minimum number of nonempty simple paths partitioning all graph edges. -/
noncomputable def pathNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_pathBudget G)

/-- The minimum path budget is itself attained as a budget. -/
theorem pathNumber_hasPathBudget [Fintype V] (G : SimpleGraph V) :
    HasPathBudget G (pathNumber G) := by
  classical
  exact Nat.find_spec (exists_pathBudget G)

/-- Every decomposition has at least the minimum number of paths. -/
theorem pathNumber_le_size [Fintype V] (D : Decomposition G) :
    pathNumber G ≤ D.size := by
  classical
  exact Nat.find_min' (exists_pathBudget G) ⟨D, le_rfl⟩

/-- A finite graph has a decomposition whose size is exactly its path number. -/
theorem exists_minimumDecomposition [Fintype V] (G : SimpleGraph V) :
    ∃ D : Decomposition G, D.size = pathNumber G := by
  obtain ⟨D, hD⟩ := pathNumber_hasPathBudget G
  exact ⟨D, le_antisymm hD (pathNumber_le_size D)⟩

/-- A budget suffices exactly when it is at least the minimum path number. -/
theorem hasPathBudget_iff_pathNumber_le [Fintype V] (k : ℕ) :
    HasPathBudget G k ↔ pathNumber G ≤ k := by
  constructor
  · rintro ⟨D, hD⟩
    exact (pathNumber_le_size D).trans hD
  · intro h
    obtain ⟨D, hD⟩ := pathNumber_hasPathBudget G
    exact ⟨D, hD.trans h⟩

/-- Edgeless finite graphs have path number zero, regardless of isolated vertices. -/
@[simp] theorem pathNumber_bot [Fintype V] : pathNumber (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero ((hasPathBudget_iff_pathNumber_le 0).mp empty_hasPathBudget)

/-- A graph with an edge has positive path number. -/
theorem pathNumber_pos_of_adj [Fintype V] {a b : V} (hab : G.Adj a b) :
    0 < pathNumber G := by
  obtain ⟨D, hD⟩ := exists_minimumDecomposition G
  obtain ⟨i, _, _⟩ := D.covers s(a, b) hab
  have hi := i.isLt
  omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Endpoint parity from edge incidence

The local parity law is inherited from Mathlib's trail theorem, with
nonemptiness excluding coincident endpoints. Global parity must use the
decomposition's unique edge coverage; it is not a field of the representation.
-/

namespace Gallai

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- A path's incident-edge count has the parity of its endpoint indicators. -/
theorem NonemptyPath.incident_mod_two (P : NonemptyPath G) (v : V) :
    (P.walk.edges.countP fun e => v ∈ e) % 2 =
      ((if P.start = v then 1 else 0) + (if P.finish = v then 1 else 0)) % 2 := by
  have hdistinct := P.start_ne_finish G
  have hparity : (P.walk.edges.countP fun e => v ∈ e) % 2 = 0 ↔
      v ≠ P.start ∧ v ≠ P.finish := by
    have hbase := P.isPath.isTrail.even_countP_edges_iff v
    rw [Nat.even_iff] at hbase
    exact ⟨fun h => hbase.mp h hdistinct, fun h => hbase.mpr (fun _ => h)⟩
  by_cases hs : P.start = v
  · have ht : P.finish ≠ v := fun h => hdistinct (hs.trans h.symm)
    have hodd : (P.walk.edges.countP fun e => v ∈ e) % 2 ≠ 0 :=
      fun h => (hparity.mp h).1 hs.symm
    simp only [if_pos hs, if_neg ht]
    omega
  · by_cases ht : P.finish = v
    · have hodd : (P.walk.edges.countP fun e => v ∈ e) % 2 ≠ 0 :=
        fun h => (hparity.mp h).2 ht.symm
      simp only [if_neg hs, if_pos ht]
      omega
    · have heven := hparity.mpr ⟨Ne.symm hs, Ne.symm ht⟩
      simp only [if_neg hs, if_neg ht]
      omega

/-- Filtering the edge finset of a path counts its incident edges. -/
theorem NonemptyPath.card_incident_edges (P : NonemptyPath G) (v : V) :
    #(P.isPath.isTrail.edgesFinset.filter (v ∈ ·)) =
      P.walk.edges.countP (fun e => v ∈ e) := by
  change Multiset.card ((P.isPath.isTrail.edgesFinset.val).filter (v ∈ ·)) = _
  rw [← Multiset.countP_eq_card_filter]
  rfl

omit [DecidableEq V] in
/-- Distinct decomposition paths cannot share an edge. -/
theorem Decomposition.disjoint_path_edges (D : Decomposition G)
    {i j : Fin D.size} (hne : i ≠ j) :
    Disjoint (D.path i).isPath.isTrail.edgesFinset
      (D.path j).isPath.isTrail.edgesFinset := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  have hei : e ∈ (D.path i).walk.edges := hi
  have hej : e ∈ (D.path j).walk.edges := hj
  obtain ⟨k, _, hu⟩ := D.covers e ((D.path i).walk.edges_subset_edgeSet hei)
  exact hne ((hu i hei).trans (hu j hej).symm)

variable [Fintype V] [DecidableRel G.Adj]

/-- Unique edge coverage partitions the edges incident at each vertex. -/
theorem Decomposition.incidence_partition (D : Decomposition G) (v : V) :
    G.incidenceFinset v = Finset.univ.biUnion (fun i : Fin D.size =>
      (D.path i).isPath.isTrail.edgesFinset.filter (v ∈ ·)) := by
  ext e
  simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter]
  constructor
  · rintro ⟨he, hv⟩
    obtain ⟨i, hi, _⟩ := D.covers e he
    exact ⟨i, hi, hv⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨(D.path i).walk.edges_subset_edgeSet hi, hv⟩

/-- Vertex degree is the sum of the incident-edge counts of the paths. -/
theorem Decomposition.degree_eq_sum_incident (D : Decomposition G) (v : V) :
    G.degree v = ∑ i : Fin D.size, (D.path i).walk.edges.countP (fun e => v ∈ e) := by
  rw [← G.card_incidenceFinset_eq_degree v, D.incidence_partition v]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => (D.path i).card_incident_edges v)
  · intro i _ j _ hne
    exact (D.disjoint_path_edges hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Endpoint multiplicity and ordinary graph degree have the same parity. -/
theorem Decomposition.endpointCount_mod_two (D : Decomposition G) (v : V) :
    D.endpointCount v % 2 = G.degree v % 2 := by
  rw [D.degree_eq_sum_incident v]
  unfold Decomposition.endpointCount
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => ((D.path i).incident_mod_two v).symm)

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# The induced even-vertex graph and its external boundary

Evenness always refers to degree in the original graph. The induced graph
uses the subtype of all even vertices, including isolates. Its components
cannot have even external neighbours in the original graph. This supplies
the odd-anchor condition for whole-bowtie removal, without a degree cap.
-/

namespace Gallai

open scoped Finset

universe u

variable {V : Type u} [Fintype V]

/-- Vertices having even degree in the original graph, including isolated vertices. -/
abbrev evenVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {v | Even (G.degree v)}

/-- The actual induced graph on the subtype of even-degree vertices. -/
abbrev evenSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (evenVertices G) :=
  G.induce (evenVertices G)

/-- The canonical inclusion of the induced even-vertex graph into the
ambient graph.  It lets shortest even-subgraph walks be used as ordinary
walks without changing their vertices or length. -/
def evenSubgraphInclusion (G : SimpleGraph V) [DecidableRel G.Adj] :
    evenSubgraph G →g G where
  toFun := Subtype.val
  map_rel' := by
    intro u v huv
    exact huv

@[simp] theorem evenSubgraphInclusion_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : evenVertices G) :
    evenSubgraphInclusion G v = (v : V) := rfl

/-- Original neighbours whose original degree is even. -/
def evenNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w => Even (G.degree w)

/-- Number of even neighbours; at even vertices this is the induced even-graph degree. -/
def eDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  #(evenNeighbors G v)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Membership retains both the original adjacency and the neighbour's original parity. -/
@[simp] theorem mem_evenNeighbors (v w : V) :
    w ∈ evenNeighbors G v ↔ G.Adj v w ∧ Even (G.degree w) := by
  simp [evenNeighbors]

/-- The neighbour-count definition is exactly the degree in the induced even graph. -/
theorem eDegree_eq_induced_degree [DecidableEq V] (v : evenVertices G) :
    eDegree G v = (evenSubgraph G).degree v := by
  have h := congrArg Finset.card (G.map_neighborFinset_induce (s := evenVertices G) v)
  have hset : G.neighborFinset v ∩ (evenVertices G).toFinset = evenNeighbors G v := by
    ext w
    simp [evenNeighbors]
  rw [hset] at h
  simpa [eDegree] using h.symm

/-- The even-neighbour count cannot exceed the ordinary degree. -/
theorem eDegree_le_degree (v : V) : eDegree G v ≤ G.degree v := by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (G.card_neighborFinset_eq_degree v)

/-- Passing to a subgraph cannot increase the even-neighbour count provided
every vertex that remains even was already even in the ambient graph.  The
parity hypothesis is deliberately pointwise: puncture consumers establish it
only for their literal surviving-even profile. -/
theorem eDegree_le_of_subgraph_of_even_preservation
    {J : SimpleGraph V} [DecidableRel J.Adj] (hsub : J ≤ G)
    (hEven : ∀ w : V, Even (J.degree w) → Even (G.degree w)) (v : V) :
    eDegree J v ≤ eDegree G v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hvw, hwEven⟩ := (mem_evenNeighbors (G := J) v w).mp hw
  exact (mem_evenNeighbors (G := G) v w).mpr ⟨hsub hvw, hEven w hwEven⟩

/-- A vertex with two retained even neighbours and two distinct additional
ambient even neighbours has ambient E-degree at least four.  This is the
cardinality transfer used when a SET triangle in an auxiliary graph is viewed
inside the original graph: its two internal even neighbours are disjoint from
two affected vertices that were originally even but became odd. -/
theorem eDegree_ge_four_of_two_extra_evenNeighbors [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj] (v x y : V)
    (hsub : evenNeighbors J v ⊆ evenNeighbors G v)
    (hJ : (evenNeighbors J v).card = 2)
    (hx : x ∈ evenNeighbors G v) (hy : y ∈ evenNeighbors G v)
    (hxJ : x ∉ evenNeighbors J v) (hyJ : y ∉ evenNeighbors J v)
    (hxy : x ≠ y) :
    4 ≤ eDegree G v := by
  let S := evenNeighbors J v
  let T := evenNeighbors G v
  have hpair : ({x, y} : Finset V) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzx | hzy
    · subst z
      exact hx
    · subst z
      exact hy
  have hdisjoint : Disjoint S ({x, y} : Finset V) := by
    rw [Finset.disjoint_left]
    intro z hzS hzpair
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzpair
    rcases hzpair with hzx | hzy
    · exact hxJ (hzx ▸ hzS)
    · exact hyJ (hzy ▸ hzS)
  have hunion : S ∪ ({x, y} : Finset V) ⊆ T :=
    Finset.union_subset hsub hpair
  have hcard : 4 ≤ T.card := by
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisjoint, hJ] at hle
    have hp : ({x, y} : Finset V).card = 2 := by simp [hxy]
    omega
  exact hcard

/-- Four pairwise distinct even-neighbour witnesses force E-degree at least
four.  This direct witness form is convenient when the first two neighbours
come from an induced SET component and the latter two are affected vertices
of the original graph. -/
theorem eDegree_ge_four_of_four_distinct_evenNeighbors [DecidableEq V]
    (v w₁ w₂ x y : V)
    (hw₁ : w₁ ∈ evenNeighbors G v) (hw₂ : w₂ ∈ evenNeighbors G v)
    (hx : x ∈ evenNeighbors G v) (hy : y ∈ evenNeighbors G v)
    (hw₁w₂ : w₁ ≠ w₂) (hw₁x : w₁ ≠ x) (hw₁y : w₁ ≠ y)
    (hw₂x : w₂ ≠ x) (hw₂y : w₂ ≠ y) (hxy : x ≠ y) :
    4 ≤ eDegree G v := by
  let S : Finset V := insert w₁ (insert w₂ (insert x {y}))
  have hS : S ⊆ evenNeighbors G v := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzw₁ | hzw₂ | hzx | hzy
    · simpa [hzw₁] using hw₁
    · simpa [hzw₂] using hw₂
    · simpa [hzx] using hx
    · simpa [hzy] using hy
  have hcardS : S.card = 4 := by
    simp only [S, Finset.card_insert_of_notMem]
    simp [hw₁w₂, hw₁x, hw₁y, hw₂x, hw₂y, hxy]
  change 4 ≤ (evenNeighbors G v).card
  rw [← hcardS]
  exact Finset.card_le_card hS

/-- Vertices of an even-graph component, regarded in the original vertex type. -/
def evenComponentVertices (K : (evenSubgraph G).ConnectedComponent) : Set V :=
  Subtype.val '' K.supp

/-- Every vertex of an even component has even degree in the original graph. -/
theorem even_of_mem_evenComponent (K : (evenSubgraph G).ConnectedComponent)
    {v : V} (hv : v ∈ evenComponentVertices K) : Even (G.degree v) := by
  obtain ⟨w, _, rfl⟩ := hv
  exact w.property

/-- A whole even component absorbs every even original neighbour of its vertices. -/
theorem mem_evenComponent_of_adj (K : (evenSubgraph G).ConnectedComponent)
    {v w : V} (hv : v ∈ evenComponentVertices K) (hvw : G.Adj v w)
    (hw : Even (G.degree w)) : w ∈ evenComponentVertices K := by
  obtain ⟨v, hv, rfl⟩ := hv
  exact ⟨⟨w, hw⟩, (K.mem_supp_congr_adj (show (evenSubgraph G).Adj v ⟨w, hw⟩
    from hvw)).mp hv, rfl⟩

/-- External anchors of a whole even component are odd in the original graph. -/
theorem odd_of_adj_evenComponent (K : (evenSubgraph G).ConnectedComponent)
    {v w : V} (hv : v ∈ evenComponentVertices K) (hvw : G.Adj v w)
    (hw : w ∉ evenComponentVertices K) : Odd (G.degree w) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  exact hw (mem_evenComponent_of_adj K hv hvw he)

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Endpoint supply and degree-four profiles

These are consequences of the edge-partition parity theorem, not additional
assumptions on a decomposition. Positive even degree does not by itself force
positive endpoint multiplicity.
-/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Each endpoint of a nonempty path requires an incident edge. -/
theorem NonemptyPath.endpointIndicator_le_incident (P : NonemptyPath G) (v : V) :
    (if P.start = v then 1 else 0) + (if P.finish = v then 1 else 0) ≤
      P.walk.edges.countP (fun e => v ∈ e) := by
  have hparity := P.incident_mod_two v
  have hdistinct := P.start_ne_finish G
  by_cases hs : P.start = v
  · have ht : P.finish ≠ v := fun h => hdistinct (hs.trans h.symm)
    simp only [if_pos hs, if_neg ht] at hparity ⊢
    omega
  · by_cases ht : P.finish = v
    · simp only [if_neg hs, if_pos ht] at hparity ⊢
      omega
    · simp only [if_neg hs, if_neg ht]
      omega

variable [Fintype V] [DecidableRel G.Adj]

/-- Endpoint multiplicity cannot exceed ordinary graph degree. -/
theorem Decomposition.endpointCount_le_degree (D : Decomposition G) (v : V) :
    D.endpointCount v ≤ G.degree v := by
  rw [D.degree_eq_sum_incident v]
  exact Finset.sum_le_sum (fun i _ => (D.path i).endpointIndicator_le_incident v)

/-- An odd-degree vertex is an endpoint of at least one decomposition path. -/
theorem Decomposition.endpointCount_pos_of_odd_degree (D : Decomposition G) (v : V)
    (hodd : Odd (G.degree v)) : 0 < D.endpointCount v := by
  have hparity := D.endpointCount_mod_two v
  rw [Nat.odd_iff] at hodd
  omega

/-- If an E-degree-zero vertex is adjacent to `v`, then `v` is odd and hence
is an endpoint of every path decomposition.  This turns an auxiliary
E-degree-zero certificate into the positivity premise of a strict edge
addition without choosing any path carrier. -/
theorem Decomposition.endpointCount_pos_of_neighbor_of_eDegree_zero
    (D : Decomposition G) (u v : V) (huv : G.Adj u v)
    (hzero : eDegree G u = 0) :
    0 < D.endpointCount v := by
  apply D.endpointCount_pos_of_odd_degree v
  apply Nat.not_even_iff_odd.mp
  intro hveven
  have hv : v ∈ evenNeighbors G u := (mem_evenNeighbors u v).mpr ⟨huv, hveven⟩
  have hpos : 0 < eDegree G u := by
    rw [eDegree]
    exact Finset.card_pos.mpr ⟨v, hv⟩
  omega

/-- Positive exposure at an even-degree vertex supplies at least two endpoints. -/
theorem Decomposition.two_le_endpointCount_of_even_degree (D : Decomposition G) (v : V)
    (heven : Even (G.degree v)) (hpos : 0 < D.endpointCount v) :
    2 ≤ D.endpointCount v := by
  have hparity := D.endpointCount_mod_two v
  rw [Nat.even_iff] at heven
  omega

/-- Exposure at least two at an odd-degree vertex actually supplies three endpoints. -/
theorem Decomposition.three_le_endpointCount_of_odd_degree (D : Decomposition G) (v : V)
    (hodd : Odd (G.degree v)) (htwo : 2 ≤ D.endpointCount v) :
    3 ≤ D.endpointCount v := by
  have hparity := D.endpointCount_mod_two v
  rw [Nat.odd_iff] at hodd
  omega

/-- An isolated vertex has no endpoint occurrences. -/
theorem Decomposition.endpointCount_eq_zero_of_degree_zero (D : Decomposition G) (v : V)
    (hdegree : G.degree v = 0) : D.endpointCount v = 0 := by
  have hbound := D.endpointCount_le_degree v
  omega

/-- The three endpoint profiles needed when releasing a degree-four star. -/
theorem Decomposition.degree_four_endpoint_profiles (D : Decomposition G) (v : V)
    (hdegree : G.degree v = 4) :
    D.endpointCount v = 0 ∨ D.endpointCount v = 2 ∨ D.endpointCount v = 4 := by
  have hparity := D.endpointCount_mod_two v
  have hbound := D.endpointCount_le_degree v
  omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Exact degree changes under deletion of one edge -/

namespace Gallai

open scoped Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the first endpoint, deleting an edge erases exactly its other endpoint. -/
theorem neighborFinset_delete_edge (x y : V) :
    (G.deleteEdges {s(x, y)}).neighborFinset x = (G.neighborFinset x).erase y := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨fun hv => hn (Or.inl ⟨True.intro, hv⟩), h⟩
  · rintro ⟨hn, h⟩
    refine ⟨h, ?_⟩
    rintro (⟨_, hv⟩ | ⟨hx, hv⟩)
    · exact hn hv
    · exact h.ne hv.symm

/-- Deleting an existing edge decreases either incident degree by exactly one. -/
theorem degree_delete_edge_add_one (x y : V) (hxy : G.Adj x y) :
    (G.deleteEdges {s(x, y)}).degree x + 1 = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_delete_edge G, ← G.card_neighborFinset_eq_degree x]
  exact Finset.card_erase_add_one ((G.mem_neighborFinset x y).mpr hxy)

/-- At the other named endpoint, deleting an existing edge also decreases the
degree by exactly one.  This avoids rewriting dependent degree expressions by
the symmetry of an unordered edge. -/
theorem neighborFinset_delete_edge_other (x y : V) :
    (G.deleteEdges {s(x, y)}).neighborFinset y = (G.neighborFinset y).erase x := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase,
    SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨?_, h⟩
    intro hv
    exact hn (Or.inr ⟨True.intro, hv⟩)
  · rintro ⟨hv, h⟩
    refine ⟨h, ?_⟩
    rintro (⟨_, hvy⟩ | ⟨_, hvx⟩)
    · exact h.ne hvy.symm
    · exact hv hvx

/-- The degree formula at the second named endpoint of a deleted edge. -/
theorem degree_delete_edge_add_one_other (x y : V) (hxy : G.Adj x y) :
    (G.deleteEdges {s(x, y)}).degree y + 1 = G.degree y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_delete_edge_other G, ← G.card_neighborFinset_eq_degree y]
  exact Finset.card_erase_add_one ((G.mem_neighborFinset y x).mpr hxy.symm)

/-- Off the two ends, deletion preserves degree. -/
theorem degree_delete_edge_of_ne (x y v : V) (hx : v ≠ x) (hy : v ≠ y) :
    (G.deleteEdges {s(x, y)}).degree v = G.degree v := by
  have hn : (G.deleteEdges {s(x, y)}).neighborFinset v = G.neighborFinset v := by
    ext w
    simp [SimpleGraph.deleteEdges_adj, hx, hy]
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card hn

omit [Fintype V] [DecidableRel G.Adj] in
/-- Deleting and restoring an existing edge gives the original graph. -/
theorem delete_edge_sup_edge (x y : V) (hxy : G.Adj x y) :
    G.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge x y = G := by
  ext u v
  simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, SimpleGraph.edge_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
  · intro h
    by_cases he : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · exact Or.inr ⟨he, h.ne⟩
    · exact Or.inl ⟨h, he⟩

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # The leaf-transfer auxiliary for the all-odd reduction -/

namespace Gallai
open scoped Finset
universe u
variable {V : Type u}

/-- Replace xy by an edge from a new leaf to y; old vertices are embedded by inl. -/
abbrev leafTransfer (G : SimpleGraph V) (x y : V) : SimpleGraph (V ⊕ Unit) :=
  (G.deleteEdges {s(x,y)}).map (Function.Embedding.inl : V ↪ V ⊕ Unit) ⊔
    SimpleGraph.edge (Sum.inr ()) (Sum.inl y)

/-- Edges between old vertices are precisely the original puncture. -/
theorem leafTransfer_adj_old (G : SimpleGraph V) (x y a b : V) :
    (leafTransfer G x y).Adj (.inl a) (.inl b) ↔
      (G.deleteEdges {s(x,y)}).Adj a b := by
  simp [leafTransfer, SimpleGraph.edge_adj]

/-- The new vertex has exactly the one prescribed neighbour. -/
theorem leafTransfer_adj_new (G : SimpleGraph V) (x y : V) (v : V ⊕ Unit) :
    (leafTransfer G x y).Adj (.inr ()) v ↔ v = .inl y := by
  cases v <;> simp [leafTransfer, SimpleGraph.map_adj, SimpleGraph.edge_adj, eq_comm]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local classical adjacency decision for finite degree statements. -/
noncomputable local instance (x y : V) : DecidableRel (leafTransfer G x y).Adj :=
  fun _ _ => Classical.propDecidable _

/-- Degree at an old vertex is the punctured degree plus its new-leaf incidence. -/
theorem leafTransfer_degree_old (x y v : V) :
    (leafTransfer G x y).degree (.inl v) =
      (G.deleteEdges {s(x,y)}).degree v + if v = y then 1 else 0 := by
  classical
  have hset : (leafTransfer G x y).neighborFinset (.inl v) =
      ((G.deleteEdges {s(x,y)}).neighborFinset v).map Function.Embedding.inl ∪
        (if v = y then {Sum.inr ()} else ∅) := by
    ext w
    cases w with
    | inl w => by_cases h : v = y <;> simp [leafTransfer, SimpleGraph.edge_adj, h]
    | inr w =>
      cases w
      by_cases h : v = y
      · subst v
        simp [leafTransfer, SimpleGraph.edge_adj]
      · simp [leafTransfer, SimpleGraph.edge_adj, h]
  have hdis : Disjoint
      (((G.deleteEdges {s(x,y)}).neighborFinset v).map
        (Function.Embedding.inl : V ↪ V ⊕ Unit))
      (if v = y then {Sum.inr ()} else ∅) := by
    split <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdis]
  simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  split <;> simp_all

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The new vertex is a leaf. -/
theorem leafTransfer_degree_new (x y : V) :
    (leafTransfer G x y).degree (.inr ()) = 1 := by
  have hs : (leafTransfer G x y).neighborFinset (.inr ()) = {Sum.inl y} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, leafTransfer_adj_new, Finset.mem_singleton]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hs, Finset.card_singleton]

/-- The donor loses one incident edge. -/
theorem leafTransfer_degree_donor (x y : V) (hxy : G.Adj x y) :
    (leafTransfer G x y).degree (.inl x) + 1 = G.degree x := by
  rw [leafTransfer_degree_old]
  simpa [hxy.ne] using degree_delete_edge_add_one G x y hxy

/-- All old vertices other than the donor keep their degrees. -/
theorem leafTransfer_degree_other (x y v : V) (hxy : G.Adj x y) (hv : v ≠ x) :
    (leafTransfer G x y).degree (.inl v) = G.degree v := by
  rw [leafTransfer_degree_old]
  by_cases hy : v = y
  · subst v
    have hd := degree_delete_edge_add_one G y x hxy.symm
    have he : s(y, x) = s(x, y) := Sym2.eq_swap
    rw [he] at hd
    simpa using hd
  · simp [hy, degree_delete_edge_of_ne G x y v hv hy]

/-- Transferring an edge from an odd donor of degree at least three creates
exactly one positive even vertex; isolated old vertices cause no exception. -/
theorem leafTransfer_unique_positive_even (x y : V) (hxy : G.Adj x y)
    (hx : 3 ≤ G.degree x) (hodd : ∀ v, 0 < G.degree v → Odd (G.degree v)) :
    0 < (leafTransfer G x y).degree (.inl x) ∧
      Even ((leafTransfer G x y).degree (.inl x)) ∧
      ∀ v, 0 < (leafTransfer G x y).degree v →
        Even ((leafTransfer G x y).degree v) → v = .inl x := by
  have hd := leafTransfer_degree_donor G x y hxy
  have ho := hodd x (by omega)
  rw [Nat.odd_iff] at ho
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.even_iff]
    omega
  · intro v hp he
    cases v with
    | inl v =>
      by_cases hv : v = x
      · subst v
        rfl
      · rw [leafTransfer_degree_other G x y v hxy hv] at hp he
        exact (Nat.not_even_iff_odd.mpr (hodd v hp) he).elim
    | inr v =>
      cases v
      rw [leafTransfer_degree_new G x y, Nat.even_iff] at he
      omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # A decreasing measure for the direct Lovasz induction -/

namespace Gallai

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree excess above one, with isolated vertices contributing zero. -/
def degreeExcess : ℕ := ∑ v, (G.degree v - 1)

omit [DecidableEq V] in
/-- The zero-measure graphs are precisely matchings together with isolates. -/
theorem degreeExcess_eq_zero_iff : degreeExcess G = 0 ↔ ∀ v, G.degree v ≤ 1 := by
  simp [degreeExcess, Finset.sum_eq_zero_iff, Nat.sub_eq_zero_iff_le]

/-- Edge deletion at a vertex of degree at least two strictly decreases excess. -/
theorem degreeExcess_delete_lt (x y : V) (hxy : G.Adj x y) (hx : 2 ≤ G.degree x) :
    degreeExcess (G.deleteEdges {s(x, y)}) < degreeExcess G := by
  apply Finset.sum_lt_sum
  · intro v _
    have hd := SimpleGraph.degree_le_of_le (v := v)
      (show G.deleteEdges {s(x, y)} ≤ G from fun _ _ h => h.1)
    omega
  · refine ⟨x, Finset.mem_univ x, ?_⟩
    have hd := degree_delete_edge_add_one G x y hxy
    omega

/-- Local adjacency decision, preserving the standard neighbour Fintype. -/
noncomputable local instance (x y : V) : DecidableRel (leafTransfer G x y).Adj :=
  fun _ _ => Classical.propDecidable _

/-- Replacing an edge by a new leaf edge strictly decreases the same measure. -/
theorem degreeExcess_leafTransfer_lt (x y : V) (hxy : G.Adj x y)
    (hx : 2 ≤ G.degree x) : degreeExcess (leafTransfer G x y) < degreeExcess G := by
  unfold degreeExcess
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  change (∑ v, ((leafTransfer G x y).degree (.inl v) - 1)) +
    ((leafTransfer G x y).degree (.inr ()) - 1) < ∑ v, (G.degree v - 1)
  rw [leafTransfer_degree_new, Nat.sub_self, Nat.add_zero]
  apply Finset.sum_lt_sum
  · intro v _
    by_cases hv : v = x
    · subst v
      have hd := leafTransfer_degree_donor G x y hxy
      omega
    · rw [leafTransfer_degree_other G x y v hxy hv]
  · refine ⟨x, Finset.mem_univ x, ?_⟩
    have hd := leafTransfer_degree_donor G x y hxy
    omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Matching base and normalized endpoint budget for the Lovasz induction -/

namespace Gallai

open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Maximum degree one forces the exact normalized endpoint vector. -/
theorem Decomposition.endpointCount_eq_mod_two_of_degree_le_one
    (D : Decomposition G) (hdeg : ∀ v, G.degree v ≤ 1) (v : V) :
    D.endpointCount v = G.degree v % 2 := by
  have hb := D.endpointCount_le_degree v
  have hp := D.endpointCount_mod_two v
  have hd := hdeg v
  omega

/-- Zero excess admits an actual decomposition with no surplus endpoints. -/
theorem exists_normalized_of_degreeExcess_zero (hz : degreeExcess G = 0) :
    ∃ D : Decomposition G, ∀ v, D.endpointCount v = G.degree v % 2 := by
  obtain ⟨k, D, _⟩ := exists_pathBudget G
  exact ⟨D, D.endpointCount_eq_mod_two_of_degree_le_one
    ((degreeExcess_eq_zero_iff G).mp hz)⟩

/-- An exact parity endpoint vector supplies the floor path budget. -/
theorem Decomposition.size_le_half_of_normalized (D : Decomposition G)
    (hn : ∀ v, D.endpointCount v = G.degree v % 2) :
    D.size ≤ Fintype.card V / 2 := by
  have hs : ∑ v, D.endpointCount v ≤ Fintype.card V := by
    calc
      ∑ v, D.endpointCount v ≤ ∑ _v : V, 1 := by
        apply Finset.sum_le_sum
        intro v _
        rw [hn v]
        omega
      _ = Fintype.card V := by simp
  rw [D.sum_endpointCount] at hs
  omega

/-- The zero-measure induction base includes its path-count conclusion. -/
theorem exists_normalized_budget_of_degreeExcess_zero (hz : degreeExcess G = 0) :
    ∃ D : Decomposition G, D.size ≤ Fintype.card V / 2 ∧
      ∀ v, D.endpointCount v = G.degree v % 2 := by
  obtain ⟨D, hn⟩ := exists_normalized_of_degreeExcess_zero hz
  exact ⟨D, D.size_le_half_of_normalized hn, hn⟩

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Exact terminal and through-carrier counts

Endpoint parity alone does not classify the number of local runs. Unique
edge coverage and simplicity give the stronger degree identity: every
terminal carrier uses one spoke and every through carrier uses two.
-/

namespace Gallai

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Each visit of a walk accounts for two incidences, except at its two ends. -/
theorem walk_incident_balance {a b : V} (P : G.Walk a b) (x : V) :
    P.edges.countP (fun e => x ∈ e) +
      (if a = x then 1 else 0) + (if b = x then 1 else 0) =
      2 * P.support.count x := by
  induction P with
  | @nil a =>
    by_cases h : a = x
    · subst a
      simp
    · simp [h]
  | @cons a b c hab P ih =>
    have habne := hab.ne
    by_cases ha : a = x <;> by_cases hb : b = x
    all_goals
      have ha' : x = a ↔ a = x := eq_comm
      have hb' : x = b ↔ b = x := eq_comm
      simp_all [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons,
        Sym2.mem_iff] <;> omega

/-- A simple nonempty path uses one incident edge at an end and two internally. -/
theorem NonemptyPath.incident_eq_endpoint_add_internal (P : NonemptyPath G) (x : V) :
    P.walk.edges.countP (fun e => x ∈ e) =
      ((if P.start = x then 1 else 0) + (if P.finish = x then 1 else 0)) +
      2 * (if x ∈ P.walk.support ∧ P.start ≠ x ∧ P.finish ≠ x then 1 else 0) := by
  have h := walk_incident_balance P.walk x
  have hne := P.start_ne_finish G
  by_cases hx : x ∈ P.walk.support
  · have hc := List.count_eq_one_of_mem P.isPath.support_nodup hx
    rw [hc] at h
    by_cases hs : P.start = x <;> by_cases ht : P.finish = x <;>
      simp_all
  · have hc := List.count_eq_zero_of_not_mem hx
    rw [hc] at h
    have hs : P.start ≠ x := fun heq => hx (heq ▸ P.walk.start_mem_support)
    have ht : P.finish ≠ x := fun heq => hx (heq ▸ P.walk.end_mem_support)
    simp only [hx, hs, ht, if_false, false_and] at h ⊢
    omega

/-- Number of decomposition paths containing a vertex internally. -/
def Decomposition.throughCount (D : Decomposition G) (x : V) : ℕ :=
  ∑ i : Fin D.size, if x ∈ (D.path i).walk.support ∧
    (D.path i).start ≠ x ∧ (D.path i).finish ≠ x then 1 else 0

/-- Actual indices of the carriers ending at a given vertex. -/
def Decomposition.terminalCarriers (D : Decomposition G) (x : V) : Finset (Fin D.size) :=
  Finset.univ.filter (fun i => (D.path i).start = x ∨ (D.path i).finish = x)

/-- Actual indices of the carriers passing internally through a given vertex. -/
def Decomposition.throughCarriers (D : Decomposition G) (x : V) : Finset (Fin D.size) :=
  Finset.univ.filter (fun i => x ∈ (D.path i).walk.support ∧
    (D.path i).start ≠ x ∧ (D.path i).finish ≠ x)

/-- Since a nonempty path has distinct ends, endpoint multiplicity counts carriers. -/
theorem Decomposition.card_terminalCarriers (D : Decomposition G) (x : V) :
    #(D.terminalCarriers x) = D.endpointCount x := by
  rw [terminalCarriers, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hne := (D.path i).start_ne_finish G
  by_cases hs : (D.path i).start = x <;> by_cases ht : (D.path i).finish = x <;>
    simp_all

/-- The through count is the cardinality of the actual through-carrier index set. -/
theorem Decomposition.card_throughCarriers (D : Decomposition G) (x : V) :
    #(D.throughCarriers x) = D.throughCount x := by
  rw [throughCarriers, Finset.card_filter]
  rfl

/-- A carrier cannot both end at a vertex and pass internally through it. -/
theorem Decomposition.disjoint_terminal_through (D : Decomposition G) (x : V) :
    Disjoint (D.terminalCarriers x) (D.throughCarriers x) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  simp only [terminalCarriers, throughCarriers, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi hj
  exact hi.elim hj.2.1 hj.2.2

/-- The two index sets exhaust precisely the carriers containing the vertex. -/
theorem Decomposition.mem_support_iff_terminal_or_through (D : Decomposition G)
    (x : V) (i : Fin D.size) :
    x ∈ (D.path i).walk.support ↔
      i ∈ D.terminalCarriers x ∨ i ∈ D.throughCarriers x := by
  simp only [terminalCarriers, throughCarriers, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hx
    by_cases hs : (D.path i).start = x
    · exact Or.inl (Or.inl hs)
    by_cases ht : (D.path i).finish = x
    · exact Or.inl (Or.inr ht)
    exact Or.inr ⟨hx, hs, ht⟩
  · rintro ((hs | ht) | hthrough)
    · exact hs ▸ (D.path i).walk.start_mem_support
    · exact ht ▸ (D.path i).walk.end_mem_support
    · exact hthrough.1

variable [Fintype V] [DecidableRel G.Adj]

/-- Terminal and through carriers account for every incident edge exactly once. -/
theorem Decomposition.degree_eq_endpoint_add_twice_through (D : Decomposition G) (x : V) :
    G.degree x = D.endpointCount x + 2 * D.throughCount x := by
  rw [D.degree_eq_sum_incident x]
  simp_rw [NonemptyPath.incident_eq_endpoint_add_internal]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rfl

/-- A degree-four hub has exactly one of the three terminal/through profiles. -/
theorem Decomposition.degree_four_carrier_profiles (D : Decomposition G) (x : V)
    (hdegree : G.degree x = 4) :
    (D.endpointCount x = 0 ∧ D.throughCount x = 2) ∨
    (D.endpointCount x = 2 ∧ D.throughCount x = 1) ∨
    (D.endpointCount x = 4 ∧ D.throughCount x = 0) := by
  have h := D.degree_eq_endpoint_add_twice_through x
  omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Splitting a nonempty simple path

The cut is internal, so both pieces remain nonempty. Mathlib supplies the
walk splitting and simplicity proofs; this module records exact edge and
endpoint contracts for decomposition repair and carrier transport.
-/

namespace Gallai.NonemptyPath

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- The nonempty prefix ending at a supported vertex other than the start. -/
def takeTo (P : NonemptyPath G) (v : V) (hv : v ∈ P.walk.support)
    (hs : P.start ≠ v) : NonemptyPath G where
  start := P.start
  finish := v
  walk := P.walk.takeUntil v hv
  isPath := P.isPath.takeUntil hv
  nonempty := SimpleGraph.Walk.not_nil_of_ne hs

/-- The nonempty suffix starting at a supported vertex other than the finish. -/
def dropFrom (P : NonemptyPath G) (v : V) (hv : v ∈ P.walk.support)
    (ht : v ≠ P.finish) : NonemptyPath G where
  start := v
  finish := P.finish
  walk := P.walk.dropUntil v hv
  isPath := P.isPath.dropUntil hv
  nonempty := SimpleGraph.Walk.not_nil_of_ne ht

/-- Concatenating the two pieces recovers the original walk. -/
theorem prefix_append_suffix (P : NonemptyPath G) (v : V)
    (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish) :
    (P.takeTo v hv hs).walk.append (P.dropFrom v hv ht).walk = P.walk :=
  P.walk.take_spec hv

/-- The ordered edge lists of the pieces partition the original edge list. -/
theorem prefix_edges_append_suffix_edges (P : NonemptyPath G) (v : V)
    (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish) :
    (P.takeTo v hv hs).walk.edges ++ (P.dropFrom v hv ht).walk.edges = P.walk.edges := by
  exact (SimpleGraph.Walk.edges_append (P.takeTo v hv hs).walk
    (P.dropFrom v hv ht).walk).symm.trans
      (congrArg SimpleGraph.Walk.edges (P.prefix_append_suffix v hv hs ht))

/-- No edge belongs to both pieces of the split. -/
theorem disjoint_prefix_suffix_edges (P : NonemptyPath G) (v : V)
    (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish) :
    (P.takeTo v hv hs).walk.edges.Disjoint (P.dropFrom v hv ht).walk.edges :=
  P.isPath.isTrail.disjoint_edges_takeUntil_dropUntil hv

/-- The two supports meet exactly at the cut vertex. -/
theorem mem_prefix_support_and_suffix_support_iff (P : NonemptyPath G) (v : V)
    (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish) (w : V) :
    (w ∈ (P.takeTo v hv hs).walk.support ∧ w ∈ (P.dropFrom v hv ht).walk.support) ↔
      w = v := by
  constructor
  · rintro ⟨hleft, hright⟩
    by_contra hne
    have hpath : ((P.takeTo v hv hs).walk.append (P.dropFrom v hv ht).walk).IsPath := by
      rw [P.prefix_append_suffix v hv hs ht]
      exact P.isPath
    exact hpath.ne_of_mem_support_of_append hne hleft hright rfl
  · intro hw
    subst w
    exact ⟨(P.takeTo v hv hs).walk.end_mem_support,
      (P.dropFrom v hv ht).walk.start_mem_support⟩

/-- Splitting adds two endpoint incidences at the cut and none elsewhere. -/
theorem split_endpoint_contribution (P : NonemptyPath G) (v : V)
    (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish) (w : V) :
    ((if (P.takeTo v hv hs).start = w then 1 else 0) +
      (if (P.takeTo v hv hs).finish = w then 1 else 0)) +
    ((if (P.dropFrom v hv ht).start = w then 1 else 0) +
      (if (P.dropFrom v hv ht).finish = w then 1 else 0)) =
    ((if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0)) +
      (if v = w then 2 else 0 : ℕ) := by
  change ((if P.start = w then 1 else 0 : ℕ) + (if v = w then 1 else 0)) +
    ((if v = w then 1 else 0) + (if P.finish = w then 1 else 0)) = _
  by_cases h : v = w <;> simp only [h, if_true, if_false] <;> omega

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Releasing the two spokes of an internal hub occurrence

Removing the local run through a hub leaves two possibly nil old pieces.
They avoid the hub and have disjoint supports, even when the original carrier
visits other anchors. These facts supply, rather than assume, the old-piece
conditions needed for local star replacement.
-/

namespace Gallai.NonemptyPath

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The first vertex is absent from the raw tail, including a nil tail. -/
theorem start_notMem_tail_support (P : NonemptyPath G) :
    P.start ∉ P.walk.tail.support := by
  rw [P.walk.support_tail_of_not_nil P.nonempty]
  have hn := P.isPath.support_nodup
  rw [← P.walk.cons_tail_support] at hn
  exact (List.nodup_cons.mp hn).1

/-- Trimming the first edge retains only old support vertices. -/
theorem tail_support_subset (P : NonemptyPath G) :
    P.walk.tail.support ⊆ P.walk.support := by
  rw [P.walk.support_tail_of_not_nil P.nonempty]
  exact List.tail_subset _

/-- Removing the last spoke and then appending that spoke recovers the edge list. -/
theorem reverse_tail_edges_append_spoke (P : NonemptyPath G) :
    P.walk.reverse.tail.reverse.edges ++ [s(P.finish, P.walk.reverse.snd)] =
      P.walk.edges := by
  have h := congrArg List.reverse P.reverse.firstEdge_cons_tail_edges
  simpa only [reverse, List.reverse_cons, SimpleGraph.Walk.edges_reverse,
    List.reverse_reverse] using h

variable [DecidableEq V]

/-- The old left piece after removing the spoke immediately before the hub. -/
def releaseLeft (P : NonemptyPath G) (x : V) (hx : x ∈ P.walk.support)
    (hs : P.start ≠ x) : G.Walk P.start (P.takeTo x hx hs).walk.reverse.snd :=
  (P.takeTo x hx hs).walk.reverse.tail.reverse

/-- The old right piece after removing the spoke immediately after the hub. -/
def releaseRight (P : NonemptyPath G) (x : V) (hx : x ∈ P.walk.support)
    (ht : x ≠ P.finish) : G.Walk (P.dropFrom x hx ht).walk.snd P.finish :=
  (P.dropFrom x hx ht).walk.tail

/-- The released left piece remains simple; it is allowed to have no edges. -/
theorem releaseLeft_isPath (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) :
    (P.releaseLeft x hx hs).IsPath :=
  (P.takeTo x hx hs).isPath.reverse.tail.reverse

/-- The released right piece remains simple; it is allowed to have no edges. -/
theorem releaseRight_isPath (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (ht : x ≠ P.finish) :
    (P.releaseRight x hx ht).IsPath := (P.dropFrom x hx ht).isPath.tail

/-- The hub is absent from the released left piece. -/
theorem hub_notMem_releaseLeft (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) :
    x ∉ (P.releaseLeft x hx hs).support := by
  change x ∉ (P.takeTo x hx hs).walk.reverse.tail.reverse.support
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
  exact (P.takeTo x hx hs).reverse.start_notMem_tail_support

/-- The hub is absent from the released right piece. -/
theorem hub_notMem_releaseRight (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (ht : x ≠ P.finish) :
    x ∉ (P.releaseRight x hx ht).support :=
  (P.dropFrom x hx ht).start_notMem_tail_support

/-- Left release retains only vertices from the original prefix. -/
theorem releaseLeft_support_subset (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) :
    (P.releaseLeft x hx hs).support ⊆ (P.takeTo x hx hs).walk.support := by
  intro w hw
  have h := (P.takeTo x hx hs).reverse.tail_support_subset
  have hw' : w ∈ (P.takeTo x hx hs).reverse.walk.tail.support := by
    change w ∈ (P.takeTo x hx hs).walk.reverse.tail.reverse.support at hw
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    exact hw
  simpa only [reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse] using h hw'

/-- The two released pieces of one simple carrier have disjoint supports. -/
theorem release_supports_disjoint (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) (ht : x ≠ P.finish) :
    (P.releaseLeft x hx hs).support.Disjoint (P.releaseRight x hx ht).support := by
  intro w hwL hwR
  have heq := (P.mem_prefix_support_and_suffix_support_iff x hx hs ht w).mp
    ⟨P.releaseLeft_support_subset x hx hs hwL,
      (P.dropFrom x hx ht).tail_support_subset hwR⟩
  exact P.hub_notMem_releaseLeft x hx hs (heq ▸ hwL)

/-- The released pieces and the two removed spokes partition the original edges. -/
theorem release_edges (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) (ht : x ≠ P.finish) :
    (P.releaseLeft x hx hs).edges ++
      [s(x, (P.takeTo x hx hs).walk.reverse.snd), s(x, (P.dropFrom x hx ht).walk.snd)] ++
      (P.releaseRight x hx ht).edges = P.walk.edges := by
  have hL := (P.takeTo x hx hs).reverse_tail_edges_append_spoke
  have hR := (P.dropFrom x hx ht).firstEdge_cons_tail_edges
  have h := P.prefix_edges_append_suffix_edges x hx hs ht
  rw [← hL, ← hR] at h
  simpa only [releaseLeft, releaseRight, takeTo, dropFrom, List.append_assoc,
    List.cons_append, List.nil_append] using h

/-- The two attachment vertices of a through run are distinct. -/
theorem release_attachments_ne (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) (ht : x ≠ P.finish) :
    (P.takeTo x hx hs).walk.reverse.snd ≠ (P.dropFrom x hx ht).walk.snd := by
  intro heq
  have hwR : (P.takeTo x hx hs).walk.reverse.snd ∈ (P.releaseRight x hx ht).support := by
    rw [heq]
    exact (P.releaseRight x hx ht).start_mem_support
  exact P.release_supports_disjoint x hx hs ht
    (P.releaseLeft x hx hs).end_mem_support
    hwR

/-- Both attachment vertices are neighbours of the released hub. -/
theorem release_attachments_adj (P : NonemptyPath G) (x : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) (ht : x ≠ P.finish) :
    G.Adj x (P.takeTo x hx hs).walk.reverse.snd ∧
      G.Adj x (P.dropFrom x hx ht).walk.snd :=
  ⟨(P.takeTo x hx hs).reverse.walk.adj_snd (P.takeTo x hx hs).reverse.nonempty,
    (P.dropFrom x hx ht).walk.adj_snd (P.dropFrom x hx ht).nonempty⟩

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Orienting every terminal carrier toward a hub

Reversal changes no edge owner or endpoint count. All carriers starting at
the hub are reversed; all other carriers, including through carriers, stay
unchanged. This supplies a uniform normalization without a favourable choice.
-/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Reverse a path exactly when its initial vertex is the designated vertex. -/
def NonemptyPath.toward (P : NonemptyPath G) (x : V) : NonemptyPath G :=
  if P.start = x then P.reverse else P

/-- A path starting at the designated vertex is reversed. -/
theorem NonemptyPath.toward_of_start_eq (P : NonemptyPath G) (x : V)
    (hs : P.start = x) : P.toward x = P.reverse := if_pos hs

/-- A carrier not starting at the designated vertex is left unchanged. -/
theorem NonemptyPath.toward_of_start_ne (P : NonemptyPath G) (x : V)
    (hs : P.start ≠ x) : P.toward x = P := if_neg hs

/-- Orientation changes no unordered edge membership. -/
theorem NonemptyPath.mem_toward_edges (P : NonemptyPath G) (x : V) (e : Sym2 V) :
    e ∈ (P.toward x).walk.edges ↔ e ∈ P.walk.edges := by
  by_cases hs : P.start = x
  · have h := congrArg (fun Q : NonemptyPath G => Q.walk.edges) (P.toward_of_start_eq x hs)
    rw [h, reverse_edges, List.mem_reverse]
  · have h := congrArg (fun Q : NonemptyPath G => Q.walk.edges) (P.toward_of_start_ne x hs)
    rw [h]

/-- Orientation changes no vertex membership. -/
theorem NonemptyPath.mem_toward_support (P : NonemptyPath G) (x w : V) :
    w ∈ (P.toward x).walk.support ↔ w ∈ P.walk.support := by
  by_cases hs : P.start = x
  · have h := congrArg (fun Q : NonemptyPath G => Q.walk.support) (P.toward_of_start_eq x hs)
    rw [h]
    change w ∈ P.walk.reverse.support ↔ _
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
  · have h := congrArg (fun Q : NonemptyPath G => Q.walk.support) (P.toward_of_start_ne x hs)
    rw [h]

/-- If the designated vertex was an endpoint, it is the new final endpoint. -/
theorem NonemptyPath.toward_finish (P : NonemptyPath G) (x : V)
    (hx : P.start = x ∨ P.finish = x) : (P.toward x).finish = x := by
  unfold toward
  split_ifs with hs
  · exact hs
  · exact hx.resolve_left hs

/-- Orientation preserves the endpoint contribution at every vertex. -/
theorem NonemptyPath.toward_endpoint_contribution (P : NonemptyPath G) (x w : V) :
    ((if (P.toward x).start = w then 1 else 0) +
      (if (P.toward x).finish = w then 1 else 0 : ℕ)) =
    ((if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0)) := by
  by_cases hs : P.start = x
  · rw [P.toward_of_start_eq x hs]
    exact Nat.add_comm _ _
  · rw [P.toward_of_start_ne x hs]

/-- Orient every path starting at the hub toward that hub, preserving exact coverage. -/
def Decomposition.orientToward (D : Decomposition G) (x : V) : Decomposition G where
  size := D.size
  path := fun i => (D.path i).toward x
  covers := by
    intro e he
    obtain ⟨i, hi, hu⟩ := D.covers e he
    refine ⟨i, ((D.path i).mem_toward_edges x e).mpr hi, ?_⟩
    intro j hj
    exact hu j (((D.path j).mem_toward_edges x e).mp hj)

/-- Uniform orientation preserves the number of decomposition carriers. -/
@[simp] theorem Decomposition.orientToward_size (D : Decomposition G) (x : V) :
    (D.orientToward x).size = D.size := rfl

/-- Uniform orientation preserves every vertex's endpoint multiplicity. -/
theorem Decomposition.orientToward_endpointCount (D : Decomposition G) (x w : V) :
    (D.orientToward x).endpointCount w = D.endpointCount w := by
  apply Finset.sum_congr rfl
  intro i _
  exact (D.path i).toward_endpoint_contribution x w

/-- Every old terminal carrier now finishes at the hub, with its index retained. -/
theorem Decomposition.orientToward_terminal (D : Decomposition G) (x : V) (i : Fin D.size)
    (hx : (D.path i).start = x ∨ (D.path i).finish = x) :
    ((D.orientToward x).path i).finish = x := (D.path i).toward_finish x hx

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# The exact spokes used by a simple carrier

At an endpoint a nonempty path has exactly its terminal spoke. At an internal
vertex it has exactly the two distinct HubRelease spokes. This identifies
the fibres of the spoke-ownership dictionary with the literal local runs.
-/

namespace Gallai.NonemptyPath

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The only spoke at a path's initial vertex is its first edge. -/
theorem first_spoke_iff (P : NonemptyPath G) (v : V) :
    s(P.start, v) ∈ P.walk.edges ↔ v = P.walk.snd := by
  have htail : s(P.start, v) ∉ P.walk.tail.edges := fun he =>
    P.start_notMem_tail_support (P.walk.tail.fst_mem_support_of_mem_edges he)
  rw [← P.firstEdge_cons_tail_edges, List.mem_cons]
  simp only [htail, or_false]
  exact (Sym2.mkEmbedding P.start).injective.eq_iff

/-- The only spoke at a path's final vertex is its last edge. -/
theorem last_spoke_iff (P : NonemptyPath G) (v : V) :
    s(P.finish, v) ∈ P.walk.edges ↔ v = P.walk.reverse.snd := by
  have h := P.reverse.first_spoke_iff v
  simpa only [reverse, SimpleGraph.Walk.edges_reverse, List.mem_reverse] using h

variable [DecidableEq V]

/-- Orienting a terminal carrier identifies its unique spoke at the designated hub. -/
theorem terminal_spoke_iff (P : NonemptyPath G) (x v : V)
    (hx : P.start = x ∨ P.finish = x) :
    s(x, v) ∈ P.walk.edges ↔ v = (P.toward x).walk.reverse.snd := by
  have h := (P.toward x).last_spoke_iff v
  have hend := P.toward_finish x hx
  have hedge := congrArg (fun w => s(w, v)) hend
  rw [hedge] at h
  exact (P.mem_toward_edges x s(x, v)).symm.trans h

/-- An internal hub has exactly the two released spokes on this carrier. -/
theorem through_spoke_iff (P : NonemptyPath G) (x v : V)
    (hx : x ∈ P.walk.support) (hs : P.start ≠ x) (ht : x ≠ P.finish) :
    s(x, v) ∈ P.walk.edges ↔
      v = (P.takeTo x hx hs).walk.reverse.snd ∨ v = (P.dropFrom x hx ht).walk.snd := by
  have hL : s(x, v) ∉ (P.releaseLeft x hx hs).edges := fun he =>
    P.hub_notMem_releaseLeft x hx hs
      ((P.releaseLeft x hx hs).fst_mem_support_of_mem_edges he)
  have hR : s(x, v) ∉ (P.releaseRight x hx ht).edges := fun he =>
    P.hub_notMem_releaseRight x hx ht
      ((P.releaseRight x hx ht).fst_mem_support_of_mem_edges he)
  rw [← P.release_edges x hx hs ht]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    hL, hR, false_or]
  exact or_congr (Sym2.mkEmbedding x).injective.eq_iff
    (Sym2.mkEmbedding x).injective.eq_iff

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Spokes with their actual decomposition owners

A spoke slot records a carrier index and a neighbour, together with actual
spoke membership. Unique edge coverage makes neighbour projection a bijection.
The attachment lemmas connect this ownership model to the local runs that
will consume a star-release identity.
-/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- A spoke together with the index of the carrier that actually contains it. -/
abbrev SpokeSlot (D : Decomposition G) (x : V) :=
  {slot : Fin D.size × V // G.Adj x slot.2 ∧ s(x, slot.2) ∈ (D.path slot.1).walk.edges}

/-- Forget the owner of a spoke, retaining its adjacent attachment vertex. -/
def slotNeighbor (D : Decomposition G) (x : V) (slot : D.SpokeSlot x) : G.neighborSet x :=
  ⟨slot.val.2, slot.property.1⟩

/-- Unique edge coverage forbids two different slots at the same neighbour. -/
theorem slotNeighbor_injective (D : Decomposition G) (x : V) :
    Function.Injective (D.slotNeighbor x) := by
  intro s t h
  have hv : s.val.2 = t.val.2 := congrArg Subtype.val h
  have ht : s(x, s.val.2) ∈ (D.path t.val.1).walk.edges := by
    rw [hv]
    exact t.property.2
  obtain ⟨i, _, hu⟩ := D.covers s(x, s.val.2) s.property.1
  apply Subtype.ext
  exact Prod.ext ((hu s.val.1 s.property.2).trans (hu t.val.1 ht).symm) hv

/-- Every hub neighbour has a slot, since its spoke has an owner. -/
theorem slotNeighbor_surjective (D : Decomposition G) (x : V) :
    Function.Surjective (D.slotNeighbor x) := by
  intro v
  obtain ⟨i, hi, _⟩ := D.covers s(x, v.val) v.property
  exact ⟨⟨⟨i, v.val⟩, v.property, hi⟩, rfl⟩

/-- Actual owned spokes and hub neighbours are equivalent, with no missing slots. -/
noncomputable def spokeSlotEquivNeighbor (D : Decomposition G) (x : V) :
    D.SpokeSlot x ≃ G.neighborSet x :=
  Equiv.ofBijective (D.slotNeighbor x)
    ⟨D.slotNeighbor_injective x, D.slotNeighbor_surjective x⟩

/-- Distinct carriers cannot use spokes with the same attachment vertex. -/
theorem spoke_attachments_ne (D : Decomposition G) (x : V)
    {i j : Fin D.size} (hne : i ≠ j) {a b : V}
    (ha : s(x, a) ∈ (D.path i).walk.edges)
    (hb : s(x, b) ∈ (D.path j).walk.edges) : a ≠ b := by
  intro hab
  have hb' : s(x, a) ∈ (D.path j).walk.edges := by
    rw [hab]
    exact hb
  obtain ⟨k, _, hu⟩ := D.covers s(x, a) ((D.path i).walk.edges_subset_edgeSet ha)
  exact hne ((hu i ha).trans (hu j hb').symm)

variable [DecidableEq V]

/-- Every spoke owner belongs to the actual terminal/through carrier inventory. -/
theorem slot_owner_terminal_or_through (D : Decomposition G) (x : V) (slot : D.SpokeSlot x) :
    slot.val.1 ∈ D.terminalCarriers x ∨ slot.val.1 ∈ D.throughCarriers x :=
  (D.mem_support_iff_terminal_or_through x slot.val.1).mp
    ((D.path slot.val.1).walk.fst_mem_support_of_mem_edges slot.property.2)

variable [Fintype V] [DecidableRel G.Adj]

/-- The number of actual owned spokes equals the ordinary degree of the hub. -/
theorem card_spokeSlots (D : Decomposition G) (x : V) :
    Fintype.card (D.SpokeSlot x) = G.degree x := by
  rw [Fintype.card_congr (D.spokeSlotEquivNeighbor x)]
  exact G.card_neighborSet_eq_degree x

/-- A degree-four hub has exactly four owned spoke slots. -/
theorem card_spokeSlots_of_degree_four (D : Decomposition G) (x : V)
    (hdegree : G.degree x = 4) : Fintype.card (D.SpokeSlot x) = 4 := by
  rw [D.card_spokeSlots x, hdegree]

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Terminal and through runs realize the owned-spoke slots

Each terminal carrier contributes one slot and each through carrier two.
The map below uses the actual terminal/released attachment vertices. Its
bijection to owned spokes is the missing realization step between carrier
counts and the four-neighbour labelling.
-/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Indices of actual terminal carriers at a vertex. -/
abbrev TerminalIndex (D : Decomposition G) (x : V) := ↥(D.terminalCarriers x)

/-- Indices of actual through carriers at a vertex. -/
abbrev ThroughIndex (D : Decomposition G) (x : V) := ↥(D.throughCarriers x)

/-- One slot per terminal run and two labelled sides per through run. -/
abbrev RunSlot (D : Decomposition G) (x : V) :=
  D.TerminalIndex x ⊕ (D.ThroughIndex x × Bool)

theorem terminal_hyp (D : Decomposition G) (x : V) (i : D.TerminalIndex x) :
    (D.path i.val).start = x ∨ (D.path i.val).finish = x :=
  (Finset.mem_filter.mp i.property).2

theorem through_hyp (D : Decomposition G) (x : V) (i : D.ThroughIndex x) :
    x ∈ (D.path i.val).walk.support ∧
      (D.path i.val).start ≠ x ∧ (D.path i.val).finish ≠ x :=
  (Finset.mem_filter.mp i.property).2

/-- The old carrier containing a given terminal/through run slot. -/
def runOwner (D : Decomposition G) (x : V) : D.RunSlot x → Fin D.size
  | .inl i => i.val
  | .inr (i, _) => i.val

/-- The actual attachment vertex of a terminal run or a side of a through run. -/
def runNeighbor (D : Decomposition G) (x : V) : D.RunSlot x → V
  | .inl i => ((D.path i.val).toward x).walk.reverse.snd
  | .inr (i, false) =>
    ((D.path i.val).takeTo x (through_hyp D x i).1 (through_hyp D x i).2.1).walk.reverse.snd
  | .inr (i, true) =>
    ((D.path i.val).dropFrom x (through_hyp D x i).1
      (through_hyp D x i).2.2.symm).walk.snd

/-- Every run slot's spoke really belongs to its recorded carrier. -/
theorem run_spoke_mem (D : Decomposition G) (x : V) (r : D.RunSlot x) :
    s(x, D.runNeighbor x r) ∈ (D.path (D.runOwner x r)).walk.edges := by
  rcases r with i | ⟨i, b⟩
  · exact ((D.path i.val).terminal_spoke_iff x _ (terminal_hyp D x i)).mpr rfl
  · have h := through_hyp D x i
    apply ((D.path i.val).through_spoke_iff x _ h.1 h.2.1 h.2.2.symm).mpr
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Realize a terminal/through run slot as its actual owned spoke. -/
def runToSpokeSlot (D : Decomposition G) (x : V) (r : D.RunSlot x) : D.SpokeSlot x :=
  ⟨⟨D.runOwner x r, D.runNeighbor x r⟩,
    (D.path (D.runOwner x r)).walk.edges_subset_edgeSet (D.run_spoke_mem x r),
    D.run_spoke_mem x r⟩

/-- No owned spoke is omitted by the terminal/through run inventory. -/
theorem runToSpokeSlot_surjective (D : Decomposition G) (x : V) :
    Function.Surjective (D.runToSpokeSlot x) := by
  intro s
  rcases D.slot_owner_terminal_or_through x s with ht | hp
  · let i : D.TerminalIndex x := ⟨s.val.1, ht⟩
    have hv := ((D.path i.val).terminal_spoke_iff x s.val.2 (terminal_hyp D x i)).mp s.property.2
    refine ⟨.inl i, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl hv.symm
  · let i : D.ThroughIndex x := ⟨s.val.1, hp⟩
    have h := through_hyp D x i
    have hv := ((D.path i.val).through_spoke_iff x s.val.2 h.1 h.2.1 h.2.2.symm).mp s.property.2
    rcases hv with hleft | hright
    · refine ⟨.inr (i, false), ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl hleft.symm
    · refine ⟨.inr (i, true), ?_⟩
      apply Subtype.ext
      exact Prod.ext rfl hright.symm

/-- Different terminal/through run slots never realize the same owned spoke. -/
theorem runToSpokeSlot_injective (D : Decomposition G) (x : V) :
    Function.Injective (D.runToSpokeSlot x) := by
  intro r s heq
  have ho : D.runOwner x r = D.runOwner x s := congrArg (fun q : D.SpokeSlot x => q.val.1) heq
  have hn : D.runNeighbor x r = D.runNeighbor x s := congrArg (fun q : D.SpokeSlot x => q.val.2) heq
  rcases r with i | ⟨i, b⟩ <;> rcases s with j | ⟨j, c⟩
  · exact congrArg Sum.inl (Subtype.ext ho)
  · have hj : j.val ∈ D.terminalCarriers x := by
      change i.val = j.val at ho
      rw [← ho]
      exact i.property
    exact False.elim ((Finset.disjoint_left.mp (D.disjoint_terminal_through x)) hj j.property)
  · have hi : i.val ∈ D.terminalCarriers x := by
      change i.val = j.val at ho
      rw [ho]
      exact j.property
    exact False.elim ((Finset.disjoint_left.mp (D.disjoint_terminal_through x)) hi i.property)
  · have hij : i = j := Subtype.ext ho
    subst j
    have h := through_hyp D x i
    have hne := (D.path i.val).release_attachments_ne x h.1 h.2.1 h.2.2.symm
    cases b <;> cases c
    · rfl
    · exact False.elim (hne hn)
    · exact False.elim (hne hn.symm)
    · rfl

/-- The terminal/through inventory is exactly the owned-spoke inventory. -/
noncomputable def runSlotEquivSpoke (D : Decomposition G) (x : V) :
    D.RunSlot x ≃ D.SpokeSlot x :=
  Equiv.ofBijective (D.runToSpokeSlot x)
    ⟨D.runToSpokeSlot_injective x, D.runToSpokeSlot_surjective x⟩

/-- Actual terminal/through slots bijectively label the hub neighbours. -/
noncomputable def runSlotEquivNeighbor (D : Decomposition G) (x : V) :
    D.RunSlot x ≃ G.neighborSet x :=
  (D.runSlotEquivSpoke x).trans (D.spokeSlotEquivNeighbor x)

/-- Enumerate the actual terminal carriers without changing their ownership. -/
noncomputable def terminalIndexEquivFin (D : Decomposition G) (x : V) :
    D.TerminalIndex x ≃ Fin (D.endpointCount x) :=
  Finset.equivFinOfCardEq (D.card_terminalCarriers x)

/-- Enumerate the actual through carriers without separating their two sides. -/
noncomputable def throughIndexEquivFin (D : Decomposition G) (x : V) :
    D.ThroughIndex x ≃ Fin (D.throughCount x) :=
  Finset.equivFinOfCardEq (D.card_throughCarriers x)

/-- Order slots with terminals first and each through carrier's two sides consecutive. -/
noncomputable def orderedRunSlotEquiv (D : Decomposition G) (x : V) :
    Fin (D.endpointCount x + D.throughCount x * 2) ≃ D.RunSlot x :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (D.terminalIndexEquivFin x).symm
      (finProdFinEquiv.symm.trans
        (Equiv.prodCongr (D.throughIndexEquivFin x).symm finTwoEquiv)))

/-- The first block of the ordering consists exactly of the enumerated terminals. -/
theorem orderedRunSlotEquiv_terminal (D : Decomposition G) (x : V)
    (i : Fin (D.endpointCount x)) :
    D.orderedRunSlotEquiv x (Fin.castAdd (D.throughCount x * 2) i) =
      Sum.inl ((D.terminalIndexEquivFin x).symm i) := by
  simp [orderedRunSlotEquiv]

/-- The remaining ordering keeps the two sides of each through carrier together. -/
theorem orderedRunSlotEquiv_through (D : Decomposition G) (x : V)
    (i : Fin (D.throughCount x)) (b : Fin 2) :
    D.orderedRunSlotEquiv x (Fin.natAdd (D.endpointCount x) (finProdFinEquiv (i, b))) =
      Sum.inr ((D.throughIndexEquivFin x).symm i, finTwoEquiv b) := by
  simp [orderedRunSlotEquiv]

/-- Ordered run slots label every neighbour, respecting terminal and through structure. -/
noncomputable def orderedNeighborEquiv (D : Decomposition G) (x : V) :
    Fin (D.endpointCount x + D.throughCount x * 2) ≃ G.neighborSet x :=
  (D.orderedRunSlotEquiv x).trans (D.runSlotEquivNeighbor x)

/-- The ordered terminal anchor is the attachment of its actual oriented carrier. -/
theorem orderedNeighborEquiv_terminal (D : Decomposition G) (x : V)
    (i : Fin (D.endpointCount x)) :
    (D.orderedNeighborEquiv x (Fin.castAdd (D.throughCount x * 2) i)).val =
      D.runNeighbor x (.inl ((D.terminalIndexEquivFin x).symm i)) := by
  change D.runNeighbor x (D.orderedRunSlotEquiv x _) = _
  rw [D.orderedRunSlotEquiv_terminal]

/-- The ordered through anchors are the actual released attachments, in side order. -/
theorem orderedNeighborEquiv_through (D : Decomposition G) (x : V)
    (i : Fin (D.throughCount x)) (b : Fin 2) :
    (D.orderedNeighborEquiv x
      (Fin.natAdd (D.endpointCount x) (finProdFinEquiv (i, b)))).val =
      D.runNeighbor x (.inr ((D.throughIndexEquivFin x).symm i, finTwoEquiv b)) := by
  change D.runNeighbor x (D.orderedRunSlotEquiv x _) = _
  rw [D.orderedRunSlotEquiv_through]

variable [Fintype V] [DecidableRel G.Adj]

/-- A degree-four hub admits a complete run-compatible labelling by four anchors. -/
noncomputable def fourNeighborEquiv (D : Decomposition G) (x : V)
    (hdegree : G.degree x = 4) : Fin 4 ≃ G.neighborSet x :=
  (finCongr (by have h := D.degree_eq_endpoint_add_twice_through x; omega)).trans
    (D.orderedNeighborEquiv x)

/-- Terminal number i occupies anchor i in the four-neighbour labelling. -/
theorem fourNeighborEquiv_terminal (D : Decomposition G) (x : V)
    (hdegree : G.degree x = 4) (i : Fin (D.endpointCount x)) :
    (D.fourNeighborEquiv x hdegree
      ⟨i.val, by have h := D.degree_eq_endpoint_add_twice_through x; omega⟩).val =
      D.runNeighbor x (.inl ((D.terminalIndexEquivFin x).symm i)) := by
  change (D.orderedNeighborEquiv x _).val = _
  convert D.orderedNeighborEquiv_terminal x i using 1
  congr 2

/-- Through number i occupies consecutive anchors after all the terminals. -/
theorem fourNeighborEquiv_through (D : Decomposition G) (x : V)
    (hdegree : G.degree x = 4) (i : Fin (D.throughCount x)) (b : Fin 2) :
    (D.fourNeighborEquiv x hdegree
      ⟨D.endpointCount x + (2 * i.val + b.val), by
        have h := D.degree_eq_endpoint_add_twice_through x; omega⟩).val =
      D.runNeighbor x (.inr ((D.throughIndexEquivFin x).symm i, finTwoEquiv b)) := by
  change (D.orderedNeighborEquiv x _).val = _
  convert D.orderedNeighborEquiv_through x i b using 1
  congr 2
  apply Fin.ext
  simp [finProdFinEquiv, Nat.add_comm]

/-- The four run-compatible anchor labels are pairwise distinct. -/
theorem fourNeighborEquiv_injective (D : Decomposition G) (x : V)
    (hdegree : G.degree x = 4) :
    Function.Injective (fun i => (D.fourNeighborEquiv x hdegree i).val) := by
  intro i j hij
  exact (D.fourNeighborEquiv x hdegree).injective (Subtype.ext hij)

/-- Every neighbour occurs among the four run-compatible anchor labels. -/
theorem fourNeighborEquiv_covers (D : Decomposition G) (x v : V)
    (hdegree : G.degree x = 4) :
    G.Adj x v ↔ ∃ i : Fin 4, (D.fourNeighborEquiv x hdegree i).val = v := by
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := (D.fourNeighborEquiv x hdegree).surjective ⟨v, hv⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, hi⟩
    exact hi ▸ (D.fourNeighborEquiv x hdegree i).property

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Endpoint and predecessor incidences at a hub

The existing run inventory distinguishes the two sides of a through carrier.
Its neighbour is the predecessor of the hub when approached from the endpoint
defined here. These incidences, not bare carrier indices, underlie Fan sequences.
-/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- The non-hub endpoint on the side represented by a run. -/
def runEndpoint (D : Decomposition G) (a : V) : D.RunSlot a → V
  | .inl i => if (D.path i.val).start = a then (D.path i.val).finish else (D.path i.val).start
  | .inr (i, false) => (D.path i.val).start
  | .inr (i, true) => (D.path i.val).finish

/-- A run endpoint is a genuine endpoint of its one recorded carrier. -/
theorem runEndpoint_is_endpoint (D : Decomposition G) (a : V) (r : D.RunSlot a) :
    (D.path (D.runOwner a r)).start = D.runEndpoint a r ∨
      (D.path (D.runOwner a r)).finish = D.runEndpoint a r := by
  rcases r with i | ⟨i, b⟩
  · change (D.path i.val).start = (if (D.path i.val).start = a then
        (D.path i.val).finish else (D.path i.val).start) ∨
      (D.path i.val).finish = (if (D.path i.val).start = a then
        (D.path i.val).finish else (D.path i.val).start)
    by_cases hs : (D.path i.val).start = a
    · rw [if_pos hs]
      exact Or.inr rfl
    · rw [if_neg hs]
      exact Or.inl rfl
  · cases b <;> simp [runEndpoint, runOwner]

/-- The endpoint represented by a hub run is never the hub itself. -/
theorem runEndpoint_ne_hub (D : Decomposition G) (a : V) (r : D.RunSlot a) :
    D.runEndpoint a r ≠ a := by
  rcases r with i | ⟨i, b⟩
  · have hn := (D.path i.val).start_ne_finish G
    change (if (D.path i.val).start = a then (D.path i.val).finish
      else (D.path i.val).start) ≠ a
    split_ifs with hs
    · intro ht
      exact hn (hs.trans ht.symm)
    · exact hs
  · have h := (Finset.mem_filter.mp i.property).2
    cases b
    · exact h.2.1
    · exact h.2.2

/-- A run's owner contains the hub; this does not impose disjointness between carriers. -/
theorem runOwner_contains_hub (D : Decomposition G) (a : V) (r : D.RunSlot a) :
    a ∈ (D.path (D.runOwner a r)).walk.support :=
  (D.path (D.runOwner a r)).walk.fst_mem_support_of_mem_edges (D.run_spoke_mem a r)

/-- Different oriented runs have different predecessor neighbours. -/
theorem runNeighbor_injective (D : Decomposition G) (a : V) :
    Function.Injective (D.runNeighbor a) := by
  intro r s h
  apply (D.runSlotEquivNeighbor a).injective
  exact Subtype.ext h

/-- Carrier ownership and its chosen endpoint together identify the run. -/
theorem runOwner_endpoint_injective (D : Decomposition G) (a : V) :
    Function.Injective (fun r : D.RunSlot a => (D.runOwner a r, D.runEndpoint a r)) := by
  intro r s h
  have ho := congrArg Prod.fst h
  have he := congrArg Prod.snd h
  rcases r with i | ⟨i, b⟩ <;> rcases s with j | ⟨j, c⟩
  · exact congrArg Sum.inl (Subtype.ext ho)
  · have hj : j.val ∈ D.terminalCarriers a := by
      change i.val = j.val at ho
      rw [← ho]
      exact i.property
    exact False.elim ((Finset.disjoint_left.mp (D.disjoint_terminal_through a)) hj j.property)
  · have hi : i.val ∈ D.terminalCarriers a := by
      change i.val = j.val at ho
      rw [ho]
      exact j.property
    exact False.elim ((Finset.disjoint_left.mp (D.disjoint_terminal_through a)) hi i.property)
  · have hij : i = j := Subtype.ext ho
    subst j
    have hn := (D.path i.val).start_ne_finish G
    cases b <;> cases c
    · rfl
    · exact False.elim (hn he)
    · exact False.elim (hn he.symm)
    · rfl

/-- Every non-hub endpoint on a hub-containing carrier has its exact run. -/
theorem exists_run_of_endpoint (D : Decomposition G) (a v : V) (i : Fin D.size)
    (hva : v ≠ a) (hv : (D.path i).start = v ∨ (D.path i).finish = v)
    (ha : a ∈ (D.path i).walk.support) :
    ∃ r : D.RunSlot a, D.runOwner a r = i ∧ D.runEndpoint a r = v := by
  rcases (D.mem_support_iff_terminal_or_through a i).mp ha with ht | hp
  · let j : D.TerminalIndex a := ⟨i, ht⟩
    refine ⟨.inl j, rfl, ?_⟩
    have ht' := (Finset.mem_filter.mp ht).2
    change (if (D.path i).start = a then (D.path i).finish else (D.path i).start) = v
    split_ifs with hs
    · exact hv.resolve_left (fun h => hva (h.symm.trans hs))
    · have hf := ht'.resolve_left hs
      exact hv.resolve_right (fun h => hva (h.symm.trans hf))
  · let j : D.ThroughIndex a := ⟨i, hp⟩
    rcases hv with hv | hv
    · exact ⟨.inr (j, false), rfl, hv⟩
    · exact ⟨.inr (j, true), rfl, hv⟩

/-- At fixed endpoint, distinct runs have distinct carriers. -/
theorem runOwner_injective_on_endpoint (D : Decomposition G) (a v : V) :
    Function.Injective (fun r : {r : D.RunSlot a // D.runEndpoint a r = v} =>
      D.runOwner a r.val) := by
  intro r s h
  apply Subtype.ext
  exact D.runOwner_endpoint_injective a (Prod.ext h (r.property.trans s.property.symm))

/-- If all carriers ending at v contain the hub, their run fibre counts all endpoints at v. -/
theorem card_runEndpoint_fiber (D : Decomposition G) (a v : V) (hva : v ≠ a)
    (hall : ∀ i : Fin D.size, ((D.path i).start = v ∨ (D.path i).finish = v) →
      a ∈ (D.path i).walk.support) :
    Fintype.card {r : D.RunSlot a // D.runEndpoint a r = v} = D.endpointCount v := by
  let f : {r : D.RunSlot a // D.runEndpoint a r = v} → D.TerminalIndex v := fun r =>
    ⟨D.runOwner a r.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      exact (D.runEndpoint_is_endpoint a r.val).imp
        (fun h => h.trans r.property) (fun h => h.trans r.property)⟩⟩
  have hi : Function.Injective f := by
    intro r s h
    exact D.runOwner_injective_on_endpoint a v (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro i
    have hv := (Finset.mem_filter.mp i.property).2
    obtain ⟨r, ho, he⟩ := D.exists_run_of_endpoint a v i.val hva hv (hall i.val hv)
    exact ⟨⟨r, he⟩, Subtype.ext ho⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Fintype.card_coe]
  exact D.card_terminalCarriers v

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Finite reachability in the hub predecessor graph

An arc runs from an old carrier endpoint to its predecessor of the hub.
Unique spoke ownership makes the head map injective. A closed reachable set
without an avoiding carrier would have too few heads to support its endpoint
counts under Fan's strict inequality.
-/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- One step along an actual oriented endpoint-to-predecessor incidence. -/
def HubStep (D : Decomposition G) (a v w : V) : Prop :=
  ∃ r : D.RunSlot a, D.runEndpoint a r = v ∧ D.runNeighbor a r = w

/-- Every step ends at a genuine neighbour of the hub. -/
theorem hubStep_adj (D : Decomposition G) (a v w : V) (h : D.HubStep a v w) :
    G.Adj a w := by
  obtain ⟨r, _, hw⟩ := h
  have hr := (D.path (D.runOwner a r)).walk.edges_subset_edgeSet (D.run_spoke_mem a r)
  exact hw ▸ hr

/-- Reachable vertices other than the root are hub neighbours. -/
theorem reachable_eq_root_or_adj (D : Decomposition G) (a b v : V)
    (h : Relation.ReflTransGen (D.HubStep a) b v) : v = b ∨ G.Adj a v := by
  rcases h.cases_tail with h | ⟨w, _, hw⟩
  · exact Or.inl h
  · exact Or.inr (D.hubStep_adj a w v hw)

/-- Endpoint incidences in a hub-avoiding vertex set count the runs rooted there,
provided all their carriers contain the hub. -/
theorem sum_endpoint_eq_run_filter (D : Decomposition G) (a : V) (S : Finset V)
    (ha : a ∉ S)
    (hall : ∀ v ∈ S, ∀ i : Fin D.size,
      ((D.path i).start = v ∨ (D.path i).finish = v) → a ∈ (D.path i).walk.support) :
    ∑ v ∈ S, D.endpointCount v =
      #{r : D.RunSlot a | D.runEndpoint a r ∈ S} := by
  classical
  calc
    ∑ v ∈ S, D.endpointCount v = ∑ v ∈ S, #{r : D.RunSlot a | D.runEndpoint a r = v} := by
      apply Finset.sum_congr rfl
      intro v hv
      have hva : v ≠ a := fun h => ha (h ▸ hv)
      simpa only [Fintype.card_subtype] using (D.card_runEndpoint_fiber a v hva (hall v hv)).symm
    _ = _ := Finset.sum_card_fiberwise_eq_card_filter Finset.univ S (D.runEndpoint a)

variable [Fintype V] [DecidableRel G.Adj]

/-- A closed set with no avoiding endpoint carrier pays the root multiplicity in passing neighbours. -/
theorem endpoint_le_passing_of_closed (D : Decomposition G) (a b : V) (S : Finset V)
    (hb : b ∈ S) (ha : a ∉ S) (hmissing : ¬ G.Adj a b)
    (hclosed : ∀ r : D.RunSlot a, D.runEndpoint a r ∈ S → D.runNeighbor a r ∈ S)
    (hshape : ∀ v ∈ S, v = b ∨ G.Adj a v)
    (hall : ∀ v ∈ S, ∀ i : Fin D.size,
      ((D.path i).start = v ∨ (D.path i).finish = v) → a ∈ (D.path i).walk.support) :
    D.endpointCount b ≤ #{v ∈ G.neighborFinset a | D.endpointCount v = 0} := by
  classical
  let R := Finset.univ.filter (fun r : D.RunSlot a => D.runEndpoint a r ∈ S)
  have hhead : #R ≤ #(S.erase b) := by
    apply Finset.card_le_card_of_injOn (D.runNeighbor a)
    · intro r hr
      apply Finset.mem_erase.mpr
      refine ⟨?_, hclosed r (Finset.mem_filter.mp hr).2⟩
      intro heq
      have hadj := (D.path (D.runOwner a r)).walk.edges_subset_edgeSet (D.run_spoke_mem a r)
      exact hmissing (heq ▸ hadj)
    · intro r _ s _ h
      exact D.runNeighbor_injective a h
  have hsum : (∑ v ∈ S, D.endpointCount v) ≤ #(S.erase b) := by
    rw [D.sum_endpoint_eq_run_filter a S ha hall]
    exact hhead
  have hpositive : #{v ∈ S.erase b | D.endpointCount v ≠ 0} ≤
      ∑ v ∈ S.erase b, D.endpointCount v := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with h <;> omega
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := S.erase b) (fun v => D.endpointCount v = 0)
  change #{v ∈ S.erase b | D.endpointCount v = 0} +
    #{v ∈ S.erase b | D.endpointCount v ≠ 0} = #(S.erase b) at hpartition
  have herase := Finset.sum_erase_add (s := S) (f := D.endpointCount) hb
  have hzero : #{v ∈ S.erase b | D.endpointCount v = 0} ≤
      #{v ∈ G.neighborFinset a | D.endpointCount v = 0} := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hv, hz⟩ := Finset.mem_filter.mp hv
    obtain ⟨hne, hvS⟩ := Finset.mem_erase.mp hv
    have hadj := (hshape v hvS).resolve_left hne
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a v).mpr hadj, hz⟩
  omega

/-- Fan's strict inequality forces a finite predecessor chain to an actual avoiding endpoint carrier. -/
theorem exists_reachable_avoiding_endpoint (D : Decomposition G) (a b : V)
    (hab : a ≠ b) (hmissing : ¬ G.Adj a b)
    (hstrict : #{v ∈ G.neighborFinset a | D.endpointCount v = 0} < D.endpointCount b) :
    ∃ v, ∃ i : Fin D.size, Relation.ReflTransGen (D.HubStep a) b v ∧ v ≠ a ∧
      ((D.path i).start = v ∨ (D.path i).finish = v) ∧ a ∉ (D.path i).walk.support := by
  classical
  by_contra hnone
  let S := Finset.univ.filter (fun v => Relation.ReflTransGen (D.HubStep a) b v)
  have hb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
  have hshape : ∀ v ∈ S, v = b ∨ G.Adj a v := by
    intro v hv
    exact D.reachable_eq_root_or_adj a b v (Finset.mem_filter.mp hv).2
  have ha : a ∉ S := by
    intro h
    exact (hshape a h).elim hab (fun h => h.ne rfl)
  have hclosed : ∀ r : D.RunSlot a, D.runEndpoint a r ∈ S → D.runNeighbor a r ∈ S := by
    intro r hr
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.tail ⟨r, rfl, rfl⟩⟩
  have hall : ∀ v ∈ S, ∀ i : Fin D.size,
      ((D.path i).start = v ∨ (D.path i).finish = v) → a ∈ (D.path i).walk.support := by
    intro v hv i hi
    by_contra havoid
    exact hnone ⟨v, i, (Finset.mem_filter.mp hv).2,
      fun h => ha (h ▸ hv), hi, havoid⟩
  exact (D.endpoint_le_passing_of_closed a b S hb ha hmissing hclosed hshape hall).not_gt hstrict

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Selecting the finite switched runs

Injective predecessor heads and the missing root spoke prevent a reachable
sequence from repeating a run. The selected finite set has an exact boundary
identity, usable for both edge multiplicities and endpoint counts.
-/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- A finite reachable sequence selects distinct runs with its literal telescoping boundary. -/
theorem exists_selected_runs (D : Decomposition G) (a b v : V)
    (hmissing : ¬ G.Adj a b) (h : Relation.ReflTransGen (D.HubStep a) b v) :
    ∃ R : Finset (D.RunSlot a),
      (∀ r ∈ R, D.runEndpoint a r ≠ v) ∧
      (∀ r ∈ R, D.runEndpoint a r = b ∨ G.Adj a (D.runEndpoint a r)) ∧
      ∀ f : V → ℕ,
        (∑ r ∈ R, f (D.runEndpoint a r)) + f v =
          (∑ r ∈ R, f (D.runNeighbor a r)) + f b := by
  classical
  induction h with
  | refl => exact ⟨∅, by simp, by simp, by simp⟩
  | @tail v w hv step ih =>
    obtain ⟨R, hlast, hshape, hsum⟩ := ih
    obtain ⟨r, hr, hw⟩ := step
    have hrR : r ∉ R := fun hm => hlast r hm hr
    have hhead : ∀ s ∈ R, D.runNeighbor a s ≠ w := by
      intro s hs he
      have hsr := D.runNeighbor_injective a (he.trans hw.symm)
      exact hrR (hsr ▸ hs)
    have hwb : w ≠ b := by
      intro he
      exact hmissing (he ▸ D.hubStep_adj a v w ⟨r, hr, hw⟩)
    have hz := hsum (fun t => if t = w then 1 else 0)
    have hzero : (∑ s ∈ R, if D.runNeighbor a s = w then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      exact if_neg (hhead s hs)
    rw [hzero, if_neg hwb.symm, Nat.zero_add] at hz
    have hvw : v ≠ w := by
      intro he
      rw [if_pos he] at hz
      omega
    have htail : ∀ s ∈ R, D.runEndpoint a s ≠ w := by
      intro s hs he
      have hle := Finset.single_le_sum
        (f := fun t : D.RunSlot a => if D.runEndpoint a t = w then 1 else 0)
        (fun t _ => Nat.zero_le _) hs
      rw [if_pos he] at hle
      omega
    refine ⟨insert r R, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hr ▸ hvw
      · exact htail s hs
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [hr]
        exact D.reachable_eq_root_or_adj a b v hv
      · exact hshape s hs
    · intro f
      rw [Finset.sum_insert hrR, Finset.sum_insert hrR, hr, hw]
      have hh := hsum f
      omega

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Actual arms and exact carrier fibres of the existing run inventory -/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Orient the actual nonempty arm represented by a run toward its hub. -/
def runArm (D : Decomposition G) (a : V) : D.RunSlot a → NonemptyPath G
  | .inl i => (D.path i.val).toward a
  | .inr (i, false) =>
    (D.path i.val).takeTo a (Finset.mem_filter.mp i.property).2.1
      (Finset.mem_filter.mp i.property).2.2.1
  | .inr (i, true) =>
    ((D.path i.val).dropFrom a (Finset.mem_filter.mp i.property).2.1
      (Finset.mem_filter.mp i.property).2.2.2.symm).reverse

/-- Arm orientation realizes exactly the endpoint used in the predecessor relation. -/
theorem runArm_start (D : Decomposition G) (a : V) (r : D.RunSlot a) :
    (D.runArm a r).start = D.runEndpoint a r := by
  rcases r with i | ⟨i, b⟩
  · simp only [runArm, runEndpoint, NonemptyPath.toward]
    split <;> rfl
  · cases b <;> rfl

/-- Every oriented arm finishes at the same hub. -/
theorem runArm_finish (D : Decomposition G) (a : V) (r : D.RunSlot a) :
    (D.runArm a r).finish = a := by
  rcases r with i | ⟨i, b⟩
  · exact (D.path i.val).toward_finish a (Finset.mem_filter.mp i.property).2
  · cases b <;> rfl

/-- The arm's final predecessor is the neighbour recorded by the run inventory. -/
theorem runArm_predecessor (D : Decomposition G) (a : V) (r : D.RunSlot a) :
    (D.runArm a r).walk.reverse.snd = D.runNeighbor a r := by
  rcases r with i | ⟨i, b⟩
  · rfl
  · cases b
    · rfl
    · exact congrArg SimpleGraph.Walk.snd (SimpleGraph.Walk.reverse_reverse _)

/-- All oriented runs belonging to one old carrier. -/
def ownerRuns (D : Decomposition G) (a : V) (i : Fin D.size) : Finset (D.RunSlot a) :=
  Finset.univ.filter (fun r => D.runOwner a r = i)

/-- A terminal carrier has precisely its one terminal run. -/
theorem ownerRuns_terminal (D : Decomposition G) (a : V) (i : D.TerminalIndex a) :
    D.ownerRuns a i.val = {Sum.inl i} := by
  ext r
  simp only [ownerRuns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro ho
    rcases r with j | ⟨j, b⟩
    · exact congrArg Sum.inl (Subtype.ext ho)
    · change j.val = i.val at ho
      have hj : j.val ∈ D.terminalCarriers a := ho.symm ▸ i.property
      exact False.elim ((Finset.disjoint_left.mp (D.disjoint_terminal_through a)) hj j.property)
  · rintro rfl
    rfl

/-- A through carrier has exactly its two sides, even when both are selected. -/
theorem ownerRuns_through (D : Decomposition G) (a : V) (i : D.ThroughIndex a) :
    D.ownerRuns a i.val = {Sum.inr (i, false), Sum.inr (i, true)} := by
  ext r
  simp only [ownerRuns, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ho
    rcases r with j | ⟨j, b⟩
    · change j.val = i.val at ho
      have hj : j.val ∈ D.throughCarriers a := ho.symm ▸ i.property
      exact False.elim ((Finset.disjoint_left.mp (D.disjoint_terminal_through a)) j.property hj)
    · have hj : j = i := Subtype.ext ho
      subst j
      cases b <;> simp
  · rintro (rfl | rfl) <;> rfl

/-- An avoiding carrier has no hub runs. -/
theorem ownerRuns_avoiding (D : Decomposition G) (a : V) (i : Fin D.size)
    (ha : a ∉ (D.path i).walk.support) : D.ownerRuns a i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have ho := (Finset.mem_filter.mp hr).2
  exact ha (ho ▸ D.runOwner_contains_hub a r)

/-- Owner fibres partition every selected-run sum without duplicating a through carrier. -/
theorem sum_ownerRuns (D : Decomposition G) (a : V) (f : D.RunSlot a → ℕ) :
    (∑ i : Fin D.size, ∑ r ∈ D.ownerRuns a i, f r) = ∑ r, f r := by
  simp only [ownerRuns, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Simple concatenation with an exact support-intersection hypothesis -/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Two simple walks concatenate simply if their only common vertex is the join. -/
theorem isPath_append_of_intersection {a b c : V} (P : G.Walk a b) (Q : G.Walk b c)
    (hp : P.IsPath) (hq : Q.IsPath)
    (hinter : ∀ w, w ∈ P.support → w ∈ Q.support → w = b) : (P.append Q).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  rw [SimpleGraph.Walk.support_append]
  apply List.nodup_append'.mpr
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro w hwP hwQ
  have heq : w = b := hinter w hwP (List.mem_of_mem_tail hwQ)
  have hnot : b ∉ Q.support.tail := by
    have hn := hq.support_nodup
    rw [← Q.cons_tail_support] at hn
    exact (List.nodup_cons.mp hn).1
  exact hnot (heq ▸ hwQ)

/-- Join nonempty simple paths at their only common vertex. -/
def NonemptyPath.append (P Q : NonemptyPath G) (hjoin : P.finish = Q.start)
    (hinter : ∀ w, w ∈ P.walk.support → w ∈ Q.walk.support → w = P.finish) :
    NonemptyPath G where
  start := P.start
  finish := Q.finish
  walk := P.walk.append (Q.walk.copy hjoin.symm rfl)
  isPath := isPath_append_of_intersection _ _ P.isPath
    ((Q.walk.isPath_copy hjoin.symm rfl).mpr Q.isPath)
    (by simpa only [SimpleGraph.Walk.support_copy] using hinter)
  nonempty := by
    intro hn
    exact P.nonempty (SimpleGraph.Walk.nil_append_iff.mp hn).1

/-- Joining preserves every edge, in its original order within each path. -/
theorem NonemptyPath.append_edges (P Q : NonemptyPath G) (hjoin : P.finish = Q.start)
    (hinter : ∀ w, w ∈ P.walk.support → w ∈ Q.walk.support → w = P.finish) :
    (P.append Q hjoin hinter).walk.edges = P.walk.edges ++ Q.walk.edges := by
  change (P.walk.append (Q.walk.copy hjoin.symm rfl)).edges = _
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_copy]

/-- Joining removes exactly the two endpoint incidences at the join. -/
theorem NonemptyPath.append_endpoint_contribution [DecidableEq V]
    (P Q : NonemptyPath G) (hjoin : P.finish = Q.start)
    (hinter : ∀ w, w ∈ P.walk.support → w ∈ Q.walk.support → w = P.finish) (w : V) :
    ((if (P.append Q hjoin hinter).start = w then 1 else 0) +
      (if (P.append Q hjoin hinter).finish = w then 1 else 0)) +
        (if P.finish = w then 2 else 0 : ℕ) =
    ((if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0)) +
      ((if Q.start = w then 1 else 0) + (if Q.finish = w then 1 else 0)) := by
  change ((if P.start = w then 1 else 0 : ℕ) + (if Q.finish = w then 1 else 0)) +
    (if P.finish = w then 2 else 0) = _
  rw [← hjoin]
  by_cases h : P.finish = w <;> simp only [h, ite_true, ite_false] <;> omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Rotation of one endpoint arm at a supported hub

Remove the spoke immediately before the hub, reverse the released prefix,
and join its old endpoint directly to the hub. The suffix stays unchanged.
The hub may be the final endpoint; the released prefix may have no edges.
-/

namespace Gallai.NonemptyPath

universe u

variable {V : Type u} {G K : SimpleGraph V} [DecidableEq V]

/-- The released prefix and full suffix are vertex-disjoint. -/
theorem releaseLeft_disjoint_dropUntil (P : NonemptyPath G) (a : V)
    (ha : a ∈ P.walk.support) (hs : P.start ≠ a) :
    (P.releaseLeft a ha hs).support.Disjoint (P.walk.dropUntil a ha).support := by
  intro w hwL hwR
  have hp : ((P.walk.takeUntil a ha).append (P.walk.dropUntil a ha)).IsPath := by
    rw [P.walk.take_spec ha]
    exact P.isPath
  have hw := P.releaseLeft_support_subset a ha hs hwL
  have hne : w ≠ a := fun h => P.hub_notMem_releaseLeft a ha hs (h ▸ hwL)
  exact hp.ne_of_mem_support_of_append hne hw hwR rfl

/-- Removing the incoming spoke separates the released prefix from the unchanged suffix. -/
theorem rotation_source_edges (P : NonemptyPath G) (a : V)
    (ha : a ∈ P.walk.support) (hs : P.start ≠ a) :
    (P.releaseLeft a ha hs).edges ++
      s(a, (P.takeTo a ha hs).walk.reverse.snd) :: (P.walk.dropUntil a ha).edges =
        P.walk.edges := by
  have h := congrArg SimpleGraph.Walk.edges (P.walk.take_spec ha)
  rw [SimpleGraph.Walk.edges_append] at h
  change (P.takeTo a ha hs).walk.edges ++ (P.walk.dropUntil a ha).edges = _ at h
  rw [← (P.takeTo a ha hs).reverse_tail_edges_append_spoke] at h
  simp only [List.append_assoc, List.singleton_append] at h
  convert h using 1
  rfl

theorem rotation_left_edges (P : NonemptyPath G) (a : V)
    (ha : a ∈ P.walk.support) (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet) :
    ∀ e ∈ (P.releaseLeft a ha hs).reverse.edges, e ∈ K.edgeSet := by
  intro e he
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
  apply hkeep e
  · rw [← P.rotation_source_edges a ha hs]
    exact List.mem_append_left _ he
  · intro heq
    exact P.hub_notMem_releaseLeft a ha hs
      ((P.releaseLeft a ha hs).fst_mem_support_of_mem_edges (heq ▸ he))

theorem rotation_right_edges (P : NonemptyPath G) (a : V)
    (ha : a ∈ P.walk.support) (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet) :
    ∀ e ∈ (P.walk.dropUntil a ha).edges, e ∈ K.edgeSet := by
  intro e he
  apply hkeep e (P.walk.edges_dropUntil_subset_edges ha he)
  intro heq
  have hp : s(a, (P.takeTo a ha hs).walk.reverse.snd) ∈ (P.takeTo a ha hs).walk.edges := by
    have h := (P.takeTo a ha hs).reverse.firstEdge_cons_tail_edges
    change s(a, (P.takeTo a ha hs).walk.reverse.snd) ::
      (P.takeTo a ha hs).walk.reverse.tail.edges = (P.takeTo a ha hs).walk.reverse.edges at h
    have hm : s(a, (P.takeTo a ha hs).walk.reverse.snd) ∈
        (P.takeTo a ha hs).walk.reverse.edges := by
      rw [← h]
      exact List.mem_cons_self
    simpa only [SimpleGraph.Walk.edges_reverse, List.mem_reverse] using hm
  exact P.isPath.isTrail.disjoint_edges_takeUntil_dropUntil ha hp (heq ▸ he)

/-- Rotate the initial arm, supplied with the actual retained edges and replacement edge. -/
def rotateStart (P : NonemptyPath G) (a : V) (ha : a ∈ P.walk.support) (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet)
    (hnew : K.Adj P.start a) : NonemptyPath K where
  start := (P.takeTo a ha hs).walk.reverse.snd
  finish := P.finish
  walk := ((P.releaseLeft a ha hs).reverse.transfer K (P.rotation_left_edges a ha hs hkeep)).append
    (.cons hnew ((P.walk.dropUntil a ha).transfer K (P.rotation_right_edges a ha hs hkeep)))
  isPath := by
    apply Gallai.isPath_append_of_intersection
    · exact (P.releaseLeft_isPath a ha hs).reverse.transfer _
    · apply SimpleGraph.Walk.IsPath.mk'
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_transfer]
      exact List.nodup_cons.mpr
        ⟨fun h => P.releaseLeft_disjoint_dropUntil a ha hs
          (P.releaseLeft a ha hs).start_mem_support h, (P.isPath.dropUntil ha).support_nodup⟩
    · intro w hwL hwR
      simp only [SimpleGraph.Walk.support_transfer, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hwL
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_transfer,
        List.mem_cons] at hwR
      exact hwR.elim id (fun h => False.elim (P.releaseLeft_disjoint_dropUntil a ha hs hwL h))
  nonempty := fun h => SimpleGraph.Walk.not_nil_cons (SimpleGraph.Walk.nil_append_iff.mp h).2

/-- The rotated path reverses the released prefix and replaces exactly the incoming spoke. -/
theorem rotateStart_edges (P : NonemptyPath G) (a : V) (ha : a ∈ P.walk.support)
    (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet)
    (hnew : K.Adj P.start a) :
    (P.rotateStart a ha hs hkeep hnew).walk.edges =
      (P.releaseLeft a ha hs).edges.reverse ++ s(P.start, a) :: (P.walk.dropUntil a ha).edges := by
  simp only [rotateStart, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_transfer, SimpleGraph.Walk.edges_reverse]

omit [DecidableEq V] in
/-- Reversing a nonempty carrier's terminal-spoke deletion leaves all but its final vertex. -/
theorem reverse_tail_support_append_finish (P : NonemptyPath G) :
    P.walk.reverse.tail.reverse.support ++ [P.finish] = P.walk.support := by
  rw [SimpleGraph.Walk.support_reverse,
    P.walk.reverse.support_tail_of_not_nil P.reverse.nonempty]
  have h := congrArg List.reverse P.walk.reverse.cons_tail_support
  simpa only [SimpleGraph.Walk.support_reverse, List.reverse_cons, List.reverse_reverse] using h

/-- The released prefix and full suffix partition the original support. -/
theorem rotation_support_parts (P : NonemptyPath G) (a : V)
    (ha : a ∈ P.walk.support) (hs : P.start ≠ a) :
    P.walk.support = (P.releaseLeft a ha hs).support ++ (P.walk.dropUntil a ha).support := by
  have h := congrArg SimpleGraph.Walk.support (P.walk.take_spec ha)
  rw [SimpleGraph.Walk.support_append] at h
  change (P.takeTo a ha hs).walk.support ++ (P.walk.dropUntil a ha).support.tail = _ at h
  rw [← (P.takeTo a ha hs).reverse_tail_support_append_finish] at h
  simp only [List.append_assoc, List.singleton_append] at h
  change (P.releaseLeft a ha hs).support ++ a :: (P.walk.dropUntil a ha).support.tail = _ at h
  rw [(P.walk.dropUntil a ha).cons_tail_support] at h
  exact h.symm

/-- Rotation reorders vertices but does not change the carrier's support set. -/
theorem mem_rotateStart_support (P : NonemptyPath G) (a : V) (ha : a ∈ P.walk.support)
    (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet)
    (hnew : K.Adj P.start a) (v : V) :
    v ∈ (P.rotateStart a ha hs hkeep hnew).walk.support ↔ v ∈ P.walk.support := by
  have hout : (P.rotateStart a ha hs hkeep hnew).walk.support =
      (P.releaseLeft a ha hs).support.reverse ++ (P.walk.dropUntil a ha).support := by
    simp only [rotateStart, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_transfer, SimpleGraph.Walk.support_reverse, List.tail_cons]
  rw [hout, P.rotation_support_parts a ha hs]
  simp only [List.mem_append, List.mem_reverse]

/-- Exact edge multiplicity balance for a rotated carrier. -/
theorem rotateStart_edge_count (P : NonemptyPath G) (a : V) (ha : a ∈ P.walk.support)
    (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet)
    (hnew : K.Adj P.start a) (e : Sym2 V) :
    (P.rotateStart a ha hs hkeep hnew).walk.edges.count e +
        (if s(a, (P.takeTo a ha hs).walk.reverse.snd) = e then 1 else 0) =
      P.walk.edges.count e + if s(P.start, a) = e then 1 else 0 := by
  rw [P.rotateStart_edges a ha hs hkeep hnew, ← P.rotation_source_edges a ha hs]
  simp only [List.count_append, List.count_reverse, List.count_cons, beq_iff_eq]
  split_ifs <;> omega

/-- Rotation transfers one endpoint from the old initial vertex to the removed spoke's leaf. -/
theorem rotateStart_endpoint_contribution (P : NonemptyPath G) (a : V)
    (ha : a ∈ P.walk.support) (hs : P.start ≠ a)
    (hkeep : ∀ e ∈ P.walk.edges,
      e ≠ s(a, (P.takeTo a ha hs).walk.reverse.snd) → e ∈ K.edgeSet)
    (hnew : K.Adj P.start a) (v : V) :
    ((if (P.rotateStart a ha hs hkeep hnew).start = v then 1 else 0) +
      (if (P.rotateStart a ha hs hkeep hnew).finish = v then 1 else 0)) +
        (if P.start = v then 1 else 0) =
    ((if P.start = v then 1 else 0) + (if P.finish = v then 1 else 0)) +
      (if (P.takeTo a ha hs).walk.reverse.snd = v then 1 else 0 : ℕ) := by
  change ((if (P.takeTo a ha hs).walk.reverse.snd = v then 1 else 0 : ℕ) +
      (if P.finish = v then 1 else 0)) + (if P.start = v then 1 else 0) =
    ((if P.start = v then 1 else 0) + (if P.finish = v then 1 else 0)) +
      (if (P.takeTo a ha hs).walk.reverse.snd = v then 1 else 0)
  omega

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Independent switching of terminal arms

An arm is oriented toward its hub. Switching it changes its initial endpoint
to the old predecessor of the hub and preserves its support. Two arms of one
carrier may therefore both be switched without being mistaken for two paths.
-/

namespace Gallai.NonemptyPath

universe u

variable {V : Type u} {G K : SimpleGraph V} [DecidableEq V]

/-- A simple path's first arrival at its final endpoint is its whole walk. -/
theorem takeTo_finish_walk (P : NonemptyPath G) :
    (P.takeTo P.finish P.walk.end_mem_support (P.start_ne_finish G)).walk = P.walk := by
  have hn : (P.walk.dropUntil P.finish P.walk.end_mem_support).Nil :=
    (P.isPath.dropUntil P.walk.end_mem_support).nil_iff_eq.mpr rfl
  have h := P.walk.take_spec P.walk.end_mem_support
  rw [hn.eq_nil, SimpleGraph.Walk.append_nil] at h
  exact h

/-- Choose whether to rotate an arm, retaining all support and exact edge multiplicities. -/
theorem exists_switched_arm (P : NonemptyPath G) (flag : Bool)
    (hkeep : ∀ e ∈ P.walk.edges,
      (flag = false ∨ e ≠ s(P.finish, P.walk.reverse.snd)) → e ∈ K.edgeSet)
    (hnew : flag = true → K.Adj P.start P.finish) :
    ∃ Q : NonemptyPath K,
      Q.start = (if flag then P.walk.reverse.snd else P.start) ∧ Q.finish = P.finish ∧
      (∀ v, v ∈ Q.walk.support ↔ v ∈ P.walk.support) ∧
      ∀ e, Q.walk.edges.count e +
          (if flag then (if s(P.finish, P.walk.reverse.snd) = e then 1 else 0) else 0) =
        P.walk.edges.count e +
          (if flag then (if s(P.start, P.finish) = e then 1 else 0) else 0) := by
  cases flag
  · let Q := P.transfer K (fun e he => hkeep e he (Or.inl rfl))
    refine ⟨Q, rfl, rfl, ?_, ?_⟩
    · intro v
      simp only [Q, transfer_support]
    · intro e
      simp only [Bool.false_eq_true, if_false, Nat.add_zero, Q, transfer_edges]
  · have hp : (P.takeTo P.finish P.walk.end_mem_support (P.start_ne_finish G)).walk.reverse.snd =
        P.walk.reverse.snd := congrArg (fun w => w.reverse.snd) P.takeTo_finish_walk
    have hk : ∀ e ∈ P.walk.edges,
        e ≠ s(P.finish,
          (P.takeTo P.finish P.walk.end_mem_support (P.start_ne_finish G)).walk.reverse.snd) →
            e ∈ K.edgeSet := by
      intro e he hne
      apply hkeep e he (Or.inr ?_)
      simpa only [hp] using hne
    let Q := P.rotateStart P.finish P.walk.end_mem_support (P.start_ne_finish G) hk (hnew rfl)
    refine ⟨Q, hp, rfl, ?_, ?_⟩
    · exact fun v => P.mem_rotateStart_support P.finish P.walk.end_mem_support
        (P.start_ne_finish G) hk (hnew rfl) v
    · intro e
      have h := P.rotateStart_edge_count P.finish P.walk.end_mem_support
        (P.start_ne_finish G) hk (hnew rfl) e
      change Q.walk.edges.count e + (if s(P.finish, _) = e then 1 else 0) =
        P.walk.edges.count e + (if s(P.start, P.finish) = e then 1 else 0) at h
      rw [hp] at h
      exact h

/-- Switch either or both arms and join them into one simple carrier, not two. -/
theorem exists_switched_arm_pair (L R : NonemptyPath G) (left right : Bool)
    (hjoin : L.finish = R.finish)
    (hinter : ∀ v, v ∈ L.walk.support → v ∈ R.walk.support → v = L.finish)
    (hleft : ∀ e ∈ L.walk.edges,
      (left = false ∨ e ≠ s(L.finish, L.walk.reverse.snd)) → e ∈ K.edgeSet)
    (hright : ∀ e ∈ R.walk.edges,
      (right = false ∨ e ≠ s(R.finish, R.walk.reverse.snd)) → e ∈ K.edgeSet)
    (hnewLeft : left = true → K.Adj L.start L.finish)
    (hnewRight : right = true → K.Adj R.start R.finish) :
    ∃ Q : NonemptyPath K,
      Q.start = (if left then L.walk.reverse.snd else L.start) ∧
      Q.finish = (if right then R.walk.reverse.snd else R.start) ∧
      ∀ e, Q.walk.edges.count e +
          ((if left then (if s(L.finish, L.walk.reverse.snd) = e then 1 else 0) else 0) +
           (if right then (if s(R.finish, R.walk.reverse.snd) = e then 1 else 0) else 0)) =
        (L.walk.edges.count e + R.walk.edges.count e) +
          ((if left then (if s(L.start, L.finish) = e then 1 else 0) else 0) +
           (if right then (if s(R.start, R.finish) = e then 1 else 0) else 0)) := by
  obtain ⟨L', hLs, hLf, hLv, hLe⟩ := L.exists_switched_arm left hleft hnewLeft
  obtain ⟨R', hRs, hRf, hRv, hRe⟩ := R.exists_switched_arm right hright hnewRight
  have hj : L'.finish = R'.reverse.start := hLf.trans (hjoin.trans hRf.symm)
  have hi : ∀ v, v ∈ L'.walk.support → v ∈ R'.reverse.walk.support → v = L'.finish := by
    intro v hvL hvR
    have hr : v ∈ R'.walk.support := by
      simpa only [reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hvR
    exact (hinter v ((hLv v).mp hvL) ((hRv v).mp hr)).trans hLf.symm
  refine ⟨L'.append R'.reverse hj hi, hLs, hRs, ?_⟩
  intro e
  rw [append_edges, reverse_edges, List.count_append, List.count_reverse]
  have hl := hLe e
  have hr := hRe e
  omega

end Gallai.NonemptyPath
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # A simultaneous selected-run switch on each original carrier -/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G K : SimpleGraph V} [DecidableEq V]

/-- Selected contributions belonging to one old carrier. -/
def selectedOwnerSum (D : Decomposition G) (a : V) (R : Finset (D.RunSlot a))
    (i : Fin D.size) (f : D.RunSlot a → ℕ) : ℕ :=
  ∑ r ∈ D.ownerRuns a i, if r ∈ R then f r else 0

/-- Summing carrier contributions counts each selected run exactly once. -/
theorem sum_selectedOwnerSum (D : Decomposition G) (a : V) (R : Finset (D.RunSlot a))
    (f : D.RunSlot a → ℕ) :
    (∑ i : Fin D.size, D.selectedOwnerSum a R i f) = ∑ r ∈ R, f r := by
  simp only [selectedOwnerSum]
  rw [D.sum_ownerRuns]
  simp

/-- Simultaneously switch the selected sides of a terminal carrier, preserving one path. -/
theorem exists_switch_terminal (D : Decomposition G) (a : V) (R : Finset (D.RunSlot a))
    (i : D.TerminalIndex a) (hsub : G ≤ K)
    (hnew : ∀ r ∈ R, K.Adj (D.runEndpoint a r) a) :
    ∃ Q : NonemptyPath K,
      (∀ e, Q.walk.edges.count e +
          D.selectedOwnerSum a R i.val (fun r => if s(a, D.runNeighbor a r) = e then 1 else 0) =
        (D.path i.val).walk.edges.count e +
          D.selectedOwnerSum a R i.val (fun r => if s(a, D.runEndpoint a r) = e then 1 else 0)) ∧
      ∀ w, ((if Q.start = w then 1 else 0) + (if Q.finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i.val (fun r => if D.runEndpoint a r = w then 1 else 0) =
        ((if (D.path i.val).start = w then 1 else 0) +
          (if (D.path i.val).finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i.val (fun r => if D.runNeighbor a r = w then 1 else 0) := by
  classical
  let r : D.RunSlot a := .inl i
  let P := D.runArm a r
  obtain ⟨Q, hQs, hQf, _, hQe⟩ := P.exists_switched_arm (decide (r ∈ R))
    (fun e he _ => SimpleGraph.edgeSet_mono hsub (P.walk.edges_subset_edgeSet he))
    (fun hm => by
      rw [D.runArm_start, D.runArm_finish]
      exact hnew r (of_decide_eq_true hm))
  have hPs : P.start = D.runEndpoint a r := D.runArm_start a r
  have hPf : P.finish = a := D.runArm_finish a r
  have hPn : P.walk.reverse.snd = D.runNeighbor a r := D.runArm_predecessor a r
  have hPe (e : Sym2 V) : P.walk.edges.count e = (D.path i.val).walk.edges.count e := by
    change ((D.path i.val).toward a).walk.edges.count e = _
    by_cases hs : (D.path i.val).start = a
    · rw [(D.path i.val).toward_of_start_eq a hs, NonemptyPath.reverse_edges, List.count_reverse]
    · rw [(D.path i.val).toward_of_start_ne a hs]
  have hPend := (D.path i.val).toward_endpoint_contribution a
  refine ⟨Q, ?_, ?_⟩
  · intro e
    have hh := hQe e
    have hswap : s(D.runEndpoint a r, a) = s(a, D.runEndpoint a r) := Sym2.eq_swap
    rw [hPn, hPe, hPf, hPs, hswap] at hh
    simpa only [selectedOwnerSum, D.ownerRuns_terminal, Finset.sum_singleton,
      decide_eq_true_eq, r] using hh
  · intro w
    have hh := hPend w
    change ((if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0)) = _ at hh
    rw [hPs, hPf] at hh
    rw [hQs, hQf, hPn, hPs, hPf]
    simp only [selectedOwnerSum, D.ownerRuns_terminal, Finset.sum_singleton]
    simp only [r] at hh ⊢
    by_cases hm : r ∈ R
    · simp only [r] at hm
      simp only [hm, decide_true, if_true]
      omega
    · simp only [r] at hm
      simp only [hm, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
      exact hh

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Switching both selected sides of one through carrier -/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G K : SimpleGraph V} [DecidableEq V]

/-- A through carrier remains one path, with both selected run contributions accounted for. -/
theorem exists_switch_through (D : Decomposition G) (a : V) (R : Finset (D.RunSlot a))
    (i : D.ThroughIndex a) (hsub : G ≤ K)
    (hnew : ∀ r ∈ R, K.Adj (D.runEndpoint a r) a) :
    ∃ Q : NonemptyPath K,
      (∀ e, Q.walk.edges.count e +
          D.selectedOwnerSum a R i.val (fun r => if s(a, D.runNeighbor a r) = e then 1 else 0) =
        (D.path i.val).walk.edges.count e +
          D.selectedOwnerSum a R i.val (fun r => if s(a, D.runEndpoint a r) = e then 1 else 0)) ∧
      ∀ w, ((if Q.start = w then 1 else 0) + (if Q.finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i.val (fun r => if D.runEndpoint a r = w then 1 else 0) =
        ((if (D.path i.val).start = w then 1 else 0) +
          (if (D.path i.val).finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i.val (fun r => if D.runNeighbor a r = w then 1 else 0) := by
  classical
  let l : D.RunSlot a := .inr (i, false)
  let t : D.RunSlot a := .inr (i, true)
  let L := D.runArm a l
  let T := D.runArm a t
  have hp := (Finset.mem_filter.mp i.property).2
  have hj : L.finish = T.finish := (D.runArm_finish a l).trans (D.runArm_finish a t).symm
  have hi : ∀ v, v ∈ L.walk.support → v ∈ T.walk.support → v = L.finish := by
    intro v hvL hvT
    change v ∈ ((D.path i.val).dropFrom a hp.1 hp.2.2.symm).walk.reverse.support at hvT
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hvT
    exact ((D.path i.val).mem_prefix_support_and_suffix_support_iff a hp.1 hp.2.1
      hp.2.2.symm v).mp ⟨hvL, hvT⟩
  obtain ⟨Q, hQs, hQf, hQe⟩ := L.exists_switched_arm_pair T (decide (l ∈ R)) (decide (t ∈ R))
    hj hi
    (fun e he _ => SimpleGraph.edgeSet_mono hsub (L.walk.edges_subset_edgeSet he))
    (fun e he _ => SimpleGraph.edgeSet_mono hsub (T.walk.edges_subset_edgeSet he))
    (fun hm => by
      rw [D.runArm_start, D.runArm_finish]
      exact hnew l (of_decide_eq_true hm))
    (fun hm => by
      rw [D.runArm_start, D.runArm_finish]
      exact hnew t (of_decide_eq_true hm))
  have hparts (e : Sym2 V) : L.walk.edges.count e + T.walk.edges.count e =
      (D.path i.val).walk.edges.count e := by
    change ((D.path i.val).takeTo a hp.1 hp.2.1).walk.edges.count e +
      ((D.path i.val).dropFrom a hp.1 hp.2.2.symm).walk.reverse.edges.count e = _
    rw [SimpleGraph.Walk.edges_reverse, List.count_reverse, ← List.count_append,
      (D.path i.val).prefix_edges_append_suffix_edges a hp.1 hp.2.1 hp.2.2.symm]
  have hLn : L.walk.reverse.snd = D.runNeighbor a l := D.runArm_predecessor a l
  have hTn : T.walk.reverse.snd = D.runNeighbor a t := D.runArm_predecessor a t
  have hLs : L.start = D.runEndpoint a l := D.runArm_start a l
  have hTs : T.start = D.runEndpoint a t := D.runArm_start a t
  have hLf : L.finish = a := D.runArm_finish a l
  have hTf : T.finish = a := D.runArm_finish a t
  refine ⟨Q, ?_, ?_⟩
  · intro e
    have hh := hQe e
    have hswapL : s(D.runEndpoint a l, a) = s(a, D.runEndpoint a l) := Sym2.eq_swap
    have hswapT : s(D.runEndpoint a t, a) = s(a, D.runEndpoint a t) := Sym2.eq_swap
    rw [hLn, hTn, hparts, hLs, hTs, hLf, hTf, hswapL, hswapT] at hh
    have hne : (Sum.inr (i, false) : D.RunSlot a) ≠ Sum.inr (i, true) := by simp
    simpa only [selectedOwnerSum, D.ownerRuns_through, Finset.sum_pair hne,
      decide_eq_true_eq, l, t] using hh
  · intro w
    rw [hQs, hQf, hLn, hTn, hLs, hTs]
    simp only [selectedOwnerSum, D.ownerRuns_through]
    have hlt : l ≠ t := by simp [l, t]
    change ((if (if decide (l ∈ R) then D.runNeighbor a l else D.runEndpoint a l) = w
          then 1 else 0) +
        (if (if decide (t ∈ R) then D.runNeighbor a t else D.runEndpoint a t) = w
          then 1 else 0)) +
      (∑ r ∈ {l, t}, if r ∈ R then (if D.runEndpoint a r = w then 1 else 0) else 0) =
      ((if D.runEndpoint a l = w then 1 else 0) + (if D.runEndpoint a t = w then 1 else 0)) +
      (∑ r ∈ {l, t}, if r ∈ R then (if D.runNeighbor a r = w then 1 else 0) else 0)
    rw [Finset.sum_pair hlt, Finset.sum_pair hlt]
    by_cases hl : l ∈ R <;> by_cases ht : t ∈ R <;>
      simp only [hl, ht, decide_true, decide_false, Bool.false_eq_true, if_false, if_true] <;> omega

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Reversing a decomposition without changing edge ownership or endpoints -/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Reverse every carrier while retaining its index and its unordered edges. -/
def reverse (D : Decomposition G) : Decomposition G where
  size := D.size
  path := fun i => (D.path i).reverse
  covers := by
    intro e he
    simpa only [NonemptyPath.reverse_edges, List.mem_reverse] using D.covers e he

/-- Reversing orientations does not change the path count. -/
@[simp] theorem reverse_size (D : Decomposition G) : D.reverse.size = D.size := rfl

/-- Reversing orientations does not change any endpoint multiplicity. -/
@[simp] theorem reverse_endpointCount [DecidableEq V] (D : Decomposition G) (v : V) :
    D.reverse.endpointCount v = D.endpointCount v := by
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.add_comm _ _

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Direct addition at an avoiding endpoint carrier

This is the terminating (length-one) branch of Fan's path-sequence proof.
The hypothesis is actual support avoidance, not merely distinct endpoints.
The general single-edge addibility lemma still requires the sequence argument.
-/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Prepend an edge to a path that avoids its new initial vertex. -/
def NonemptyPath.prependFresh (P : NonemptyPath G) (a : V)
    (ha : a ∉ P.walk.support) : NonemptyPath (G ⊔ SimpleGraph.edge a P.start) where
  start := a
  finish := P.finish
  walk := .cons (Or.inr (by
    have hne : a ≠ P.start := fun h => ha (h ▸ P.walk.start_mem_support)
    change (SimpleGraph.edge a P.start).Adj a P.start
    rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_edge_of_ne hne]
    exact Set.mem_singleton _))
    (P.walk.transfer (G ⊔ SimpleGraph.edge a P.start) (fun _ he => by
      exact SimpleGraph.edgeSet_mono le_sup_left (P.walk.edges_subset_edgeSet he)))
  isPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simpa only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_transfer] using
      List.nodup_cons.mpr ⟨ha, P.isPath.support_nodup⟩
  nonempty := SimpleGraph.Walk.not_nil_cons

/-- Direct extension adds exactly its new edge to the carrier's edge list. -/
@[simp] theorem NonemptyPath.prependFresh_edges (P : NonemptyPath G) (a : V)
    (ha : a ∉ P.walk.support) :
    (P.prependFresh a ha).walk.edges = s(a, P.start) :: P.walk.edges := by
  simp only [prependFresh, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_transfer]

namespace Decomposition

variable [DecidableEq V]

def addFamily (D : Decomposition G) (i : Fin D.size) (a : V)
    (ha : a ∉ (D.path i).walk.support) (j : Fin D.size) :
    NonemptyPath (G ⊔ SimpleGraph.edge a (D.path i).start) :=
  if j = i then (D.path i).prependFresh a ha else
    (D.path j).transfer _ (fun _ he => by
      exact SimpleGraph.edgeSet_mono le_sup_left ((D.path j).walk.edges_subset_edgeSet he))

omit [DecidableEq V] in
theorem addFamily_mem_edges (D : Decomposition G) (i j : Fin D.size) (a : V)
    (ha : a ∉ (D.path i).walk.support) (e : Sym2 V) :
    e ∈ (addFamily D i a ha j).walk.edges ↔
      e ∈ (D.path j).walk.edges ∨ (j = i ∧ e = s(a, (D.path i).start)) := by
  by_cases hji : j = i
  · subst j
    have hp : addFamily D i a ha i = (D.path i).prependFresh a ha := by
      unfold addFamily
      exact if_pos rfl
    rw [congrArg (fun P : NonemptyPath _ => P.walk.edges) hp]
    simp [or_comm]
  · have he : (addFamily D i a ha j).walk.edges = (D.path j).walk.edges := by
      unfold addFamily
      rw [if_neg hji]
      exact NonemptyPath.transfer_edges ..
    rw [he]
    simp [hji]

/-- Extend one avoiding initial carrier by a missing edge, preserving unique coverage. -/
def addAtStart (D : Decomposition G) (i : Fin D.size) (a : V)
    (ha : a ∉ (D.path i).walk.support) (hmissing : ¬ G.Adj a (D.path i).start) :
    Decomposition (G ⊔ SimpleGraph.edge a (D.path i).start) where
  size := D.size
  path := addFamily D i a ha
  covers := by
    have hne : a ≠ (D.path i).start :=
      fun h => ha (h ▸ (D.path i).walk.start_mem_support)
    have hab : s(a, (D.path i).start) ∉ G.edgeSet := hmissing
    intro e he
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hne] at he
    rcases he with he | he
    · obtain ⟨j, hj, hu⟩ := D.covers e he
      refine ⟨j, (addFamily_mem_edges D i j a ha e).mpr (Or.inl hj), ?_⟩
      intro k hk
      rcases (addFamily_mem_edges D i k a ha e).mp hk with hk | ⟨_, heq⟩
      · exact hu k hk
      · exact False.elim (hab (heq ▸ he))
    · have heq : e = s(a, (D.path i).start) := he
      subst e
      refine ⟨i, (addFamily_mem_edges D i i a ha _).mpr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      intro k hk
      rcases (addFamily_mem_edges D i k a ha _).mp hk with hk | ⟨hki, _⟩
      · exact False.elim (hab ((D.path k).walk.edges_subset_edgeSet hk))
      · exact hki

omit [DecidableEq V] in
/-- Direct extension changes no carrier count. -/
@[simp] theorem addAtStart_size (D : Decomposition G) (i : Fin D.size) (a : V)
    (ha : a ∉ (D.path i).walk.support) (hmissing : ¬ G.Adj a (D.path i).start) :
    (D.addAtStart i a ha hmissing).size = D.size := rfl

/-- The same output witness moves exactly one endpoint from the donor to the new vertex. -/
theorem addAtStart_endpointCount (D : Decomposition G) (i : Fin D.size) (a w : V)
    (ha : a ∉ (D.path i).walk.support) (hmissing : ¬ G.Adj a (D.path i).start) :
    (D.addAtStart i a ha hmissing).endpointCount w +
        (if (D.path i).start = w then 1 else 0) =
      D.endpointCount w + if a = w then 1 else 0 := by
  let ends {K : SimpleGraph V} (P : NonemptyPath K) :=
    (if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0 : ℕ)
  have hsum :
      (∑ j : Fin D.size, (ends (addFamily D i a ha j) +
        if j = i then (if (D.path i).start = w then 1 else 0) else 0)) =
      ∑ j : Fin D.size, (ends (D.path j) +
        if j = i then (if a = w then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp only [addFamily, ends, NonemptyPath.prependFresh, if_true]
      omega
    · simp [addFamily, hji, ends, NonemptyPath.transfer]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  exact hsum

/-- An avoiding carrier at either donor endpoint gives the exact direct-addition certificate. -/
theorem exists_add_of_avoiding_endpoint (D : Decomposition G) (i : Fin D.size) (a b : V)
    (hb : (D.path i).start = b ∨ (D.path i).finish = b)
    (ha : a ∉ (D.path i).walk.support) (hmissing : ¬ G.Adj a b) :
    ∃ E : Decomposition (G ⊔ SimpleGraph.edge a b), E.size = D.size ∧
      ∀ w, E.endpointCount w + (if b = w then 1 else 0) =
        D.endpointCount w + if a = w then 1 else 0 := by
  rcases hb with hb | hb
  · subst b
    exact ⟨D.addAtStart i a ha hmissing, rfl,
      fun w => D.addAtStart_endpointCount i a w ha hmissing⟩
  · subst b
    have hr : a ∉ (D.reverse.path i).walk.support := by
      simpa only [reverse, NonemptyPath.reverse, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] using ha
    refine ⟨D.reverse.addAtStart i a hr hmissing, rfl, ?_⟩
    intro w
    have h := D.reverse.addAtStart_endpointCount i a w hr hmissing
    rw [reverse_endpointCount] at h
    convert h using 1
    rfl

end Decomposition

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Simultaneous switched family, including the final avoiding carrier -/

namespace Gallai

open scoped Finset

universe u

variable {V : Type u} {G K : SimpleGraph V} [DecidableEq V]

/-- Extend either endpoint of an avoiding carrier in a specified larger ambient graph. -/
theorem NonemptyPath.exists_extend_in (P : NonemptyPath G) (a v : V)
    (hv : P.start = v ∨ P.finish = v) (ha : a ∉ P.walk.support)
    (hsub : G ≤ K) (hnew : K.Adj a v) :
    ∃ Q : NonemptyPath K,
      (∀ e, Q.walk.edges.count e = P.walk.edges.count e + if s(a, v) = e then 1 else 0) ∧
      ∀ w, ((if Q.start = w then 1 else 0) + (if Q.finish = w then 1 else 0)) +
          (if v = w then 1 else 0) =
        ((if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0)) +
          if a = w then 1 else 0 := by
  classical
  let T := (P.toward v).reverse
  have hTs : T.start = v := P.toward_finish v hv
  have hTa : a ∉ T.walk.support := by
    simpa only [T, NonemptyPath.reverse, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      P.mem_toward_support] using ha
  have hle : G ⊔ SimpleGraph.edge a T.start ≤ K := by
    apply sup_le hsub
    rw [hTs]
    exact (SimpleGraph.edge_le_iff K).mpr (Or.inr hnew)
  let U := T.prependFresh a hTa
  let Q := U.transfer K (fun e he => SimpleGraph.edgeSet_mono hle (U.walk.edges_subset_edgeSet he))
  have hTe (e : Sym2 V) : T.walk.edges.count e = P.walk.edges.count e := by
    simp only [T, NonemptyPath.reverse_edges, List.count_reverse]
    by_cases hs : P.start = v
    · rw [P.toward_of_start_eq v hs, NonemptyPath.reverse_edges, List.count_reverse]
    · rw [P.toward_of_start_ne v hs]
  refine ⟨Q, ?_, ?_⟩
  · intro e
    simp only [Q, NonemptyPath.transfer_edges, U, NonemptyPath.prependFresh_edges,
      List.count_cons, beq_iff_eq, hTs, hTe]
  · intro w
    have ht := P.toward_endpoint_contribution v w
    change ((if T.finish = w then 1 else 0) + (if T.start = w then 1 else 0)) = _ at ht
    rw [hTs] at ht
    change ((if a = w then 1 else 0) + (if T.finish = w then 1 else 0)) + _ = _
    omega

namespace Decomposition

/-- Switch all selected runs owned by one carrier, or transfer an avoiding carrier unchanged. -/
theorem exists_switch_owner (D : Decomposition G) (a : V) (R : Finset (D.RunSlot a))
    (i : Fin D.size) (hsub : G ≤ K) (hnew : ∀ r ∈ R, K.Adj (D.runEndpoint a r) a) :
    ∃ Q : NonemptyPath K,
      (∀ e, Q.walk.edges.count e +
          D.selectedOwnerSum a R i (fun r => if s(a, D.runNeighbor a r) = e then 1 else 0) =
        (D.path i).walk.edges.count e +
          D.selectedOwnerSum a R i (fun r => if s(a, D.runEndpoint a r) = e then 1 else 0)) ∧
      ∀ w, ((if Q.start = w then 1 else 0) + (if Q.finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i (fun r => if D.runEndpoint a r = w then 1 else 0) =
        ((if (D.path i).start = w then 1 else 0) + (if (D.path i).finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i (fun r => if D.runNeighbor a r = w then 1 else 0) := by
  classical
  by_cases ha : a ∈ (D.path i).walk.support
  · rcases (D.mem_support_iff_terminal_or_through a i).mp ha with ht | hp
    · exact D.exists_switch_terminal a R ⟨i, ht⟩ hsub hnew
    · exact D.exists_switch_through a R ⟨i, hp⟩ hsub hnew
  · refine ⟨(D.path i).transfer K (fun e he =>
      SimpleGraph.edgeSet_mono hsub ((D.path i).walk.edges_subset_edgeSet he)), ?_, ?_⟩
    · intro e
      simp only [NonemptyPath.transfer_edges, selectedOwnerSum, D.ownerRuns_avoiding a i ha,
        Finset.sum_empty, Nat.add_zero]
    · intro w
      simp only [selectedOwnerSum, D.ownerRuns_avoiding a i ha, Finset.sum_empty, Nat.add_zero]
      rfl

/-- All local switches and the avoiding extension fit on exactly the old carrier index set. -/
theorem exists_switch_family (D : Decomposition G) (a v : V) (R : Finset (D.RunSlot a))
    (k : Fin D.size) (hv : (D.path k).start = v ∨ (D.path k).finish = v)
    (ha : a ∉ (D.path k).walk.support) (hsub : G ≤ K)
    (hnew : ∀ r ∈ R, K.Adj (D.runEndpoint a r) a) (hav : K.Adj a v) :
    ∃ paths : Fin D.size → NonemptyPath K,
      (∀ i e, (paths i).walk.edges.count e +
          D.selectedOwnerSum a R i (fun r => if s(a, D.runNeighbor a r) = e then 1 else 0) =
        (D.path i).walk.edges.count e +
          D.selectedOwnerSum a R i (fun r => if s(a, D.runEndpoint a r) = e then 1 else 0) +
          if i = k then (if s(a, v) = e then 1 else 0) else 0) ∧
      ∀ i w, ((if (paths i).start = w then 1 else 0) + (if (paths i).finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i (fun r => if D.runEndpoint a r = w then 1 else 0) +
          (if i = k then (if v = w then 1 else 0) else 0) =
        ((if (D.path i).start = w then 1 else 0) + (if (D.path i).finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i (fun r => if D.runNeighbor a r = w then 1 else 0) +
          if i = k then (if a = w then 1 else 0) else 0 := by
  classical
  have hex (i : Fin D.size) : ∃ Q : NonemptyPath K,
      (∀ e, Q.walk.edges.count e +
          D.selectedOwnerSum a R i (fun r => if s(a, D.runNeighbor a r) = e then 1 else 0) =
        (D.path i).walk.edges.count e +
          D.selectedOwnerSum a R i (fun r => if s(a, D.runEndpoint a r) = e then 1 else 0) +
          if i = k then (if s(a, v) = e then 1 else 0) else 0) ∧
      ∀ w, ((if Q.start = w then 1 else 0) + (if Q.finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i (fun r => if D.runEndpoint a r = w then 1 else 0) +
          (if i = k then (if v = w then 1 else 0) else 0) =
        ((if (D.path i).start = w then 1 else 0) + (if (D.path i).finish = w then 1 else 0)) +
          D.selectedOwnerSum a R i (fun r => if D.runNeighbor a r = w then 1 else 0) +
          if i = k then (if a = w then 1 else 0) else 0 := by
    by_cases hik : i = k
    · subst i
      obtain ⟨Q, he, hw⟩ := (D.path k).exists_extend_in a v hv ha hsub hav
      refine ⟨Q, ?_, ?_⟩
      · simpa only [selectedOwnerSum, D.ownerRuns_avoiding a k ha,
          Finset.sum_empty, Nat.add_zero, if_true] using he
      · simpa only [selectedOwnerSum, D.ownerRuns_avoiding a k ha,
          Finset.sum_empty, Nat.add_zero, if_true] using hw
    · obtain ⟨Q, he, hw⟩ := D.exists_switch_owner a R i hsub hnew
      exact ⟨Q, by simpa only [hik, if_false, Nat.add_zero] using he,
        by simpa only [hik, if_false, Nat.add_zero] using hw⟩
  choose paths he hw using hex
  exact ⟨paths, he, hw⟩

end Decomposition

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Exact edge multiplicities and unique carrier coverage -/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- The total multiplicity of any edge in a decomposition is its graph membership indicator. -/
theorem sum_edge_count [DecidableRel G.Adj] (D : Decomposition G) (e : Sym2 V) :
    (∑ i : Fin D.size, (D.path i).walk.edges.count e) = if e ∈ G.edgeSet then 1 else 0 := by
  classical
  by_cases he : e ∈ G.edgeSet
  · obtain ⟨i, hi, hu⟩ := D.covers e he
    rw [if_pos he, Finset.sum_eq_single i]
    · exact List.count_eq_one_of_mem (D.path i).isPath.isTrail.edges_nodup hi
    · intro j _ hji
      exact List.count_eq_zero.mpr (fun hj => hji (hu j hj))
    · simp
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro i _
    exact List.count_eq_zero.mpr (fun hi => he ((D.path i).walk.edges_subset_edgeSet hi))

/-- A finite family with total multiplicity one on each graph edge has unique carrier coverage. -/
theorem unique_cover_of_edge_count {n : ℕ} (paths : Fin n → NonemptyPath G)
    (hcount : ∀ e ∈ G.edgeSet, (∑ i, (paths i).walk.edges.count e) = 1) :
    ∀ e ∈ G.edgeSet, ∃! i, e ∈ (paths i).walk.edges := by
  classical
  intro e he
  have ht := hcount e he
  have hex : ∃ i, e ∈ (paths i).walk.edges := by
    by_contra hn
    have hz : (∑ i, (paths i).walk.edges.count e) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact List.count_eq_zero.mpr (fun hi => hn ⟨i, hi⟩)
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  have hle : (paths j).walk.edges.count e + (paths i).walk.edges.count e ≤
      ∑ k, (paths k).walk.edges.count e := by
    simpa only [Finset.sum_pair hji] using
      (Finset.sum_le_sum_of_subset (f := fun k => (paths k).walk.edges.count e)
        (Finset.subset_univ ({j, i} : Finset (Fin n))))
  have hci := List.count_pos_iff.mpr hi
  have hcj := List.count_pos_iff.mpr hj
  omega

/-- Construct a decomposition on the original index type from literal edge-count identities. -/
def ofEdgeCounts {n : ℕ} (paths : Fin n → NonemptyPath G)
    (hcount : ∀ e ∈ G.edgeSet, (∑ i, (paths i).walk.edges.count e) = 1) : Decomposition G where
  size := n
  path := paths
  covers := unique_cover_of_edge_count paths hcount

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Fan's single-edge addibility lemma

The finite predecessor argument supplies selected runs and an avoiding carrier.
Their simultaneous switch constructs the decomposition, preserving its size
and moving exactly one endpoint from the donor to the recipient.
-/

namespace Gallai.Decomposition

open scoped Finset

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Exact selected-run balance transports the actual family to an edge-union decomposition. -/
theorem exists_add_of_selected_runs (D : Decomposition G) (a b v : V)
    (hab : a ≠ b) (hmissing : ¬ G.Adj a b) (R : Finset (D.RunSlot a))
    (hshape : ∀ r ∈ R, D.runEndpoint a r = b ∨ G.Adj a (D.runEndpoint a r))
    (hvshape : v = b ∨ G.Adj a v)
    (hbalance : ∀ f : V → ℕ,
      (∑ r ∈ R, f (D.runEndpoint a r)) + f v =
        (∑ r ∈ R, f (D.runNeighbor a r)) + f b)
    (k : Fin D.size) (hv : (D.path k).start = v ∨ (D.path k).finish = v)
    (ha : a ∉ (D.path k).walk.support) :
    ∃ E : Decomposition (G ⊔ SimpleGraph.edge a b), E.size = D.size ∧
      ∀ w, E.endpointCount w + (if b = w then 1 else 0) =
        D.endpointCount w + if a = w then 1 else 0 := by
  classical
  let K := G ⊔ SimpleGraph.edge a b
  have hroot : K.Adj a b := by
    apply Or.inr
    rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_edge_of_ne hab]
    exact Set.mem_singleton _
  have hnew : ∀ r ∈ R, K.Adj (D.runEndpoint a r) a := by
    intro r hr
    rcases hshape r hr with he | he
    · rw [he]
      exact hroot.symm
    · exact Or.inl he.symm
  have hav : K.Adj a v := by
    rcases hvshape with he | he
    · rw [he]
      exact hroot
    · exact Or.inl he
  obtain ⟨paths, he, hw⟩ := D.exists_switch_family a v R k hv ha le_sup_left hnew hav
  have hcounts (e : Sym2 V) : (∑ i, (paths i).walk.edges.count e) =
      (∑ i : Fin D.size, (D.path i).walk.edges.count e) + if s(a, b) = e then 1 else 0 := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i e)
    simp only [Finset.sum_add_distrib, D.sum_selectedOwnerSum,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
    have hb := hbalance (fun w => if s(a, w) = e then 1 else 0)
    omega
  have hcover : ∀ e ∈ K.edgeSet, (∑ i, (paths i).walk.edges.count e) = 1 := by
    intro e heK
    rw [hcounts, D.sum_edge_count]
    change e ∈ (G ⊔ SimpleGraph.edge a b).edgeSet at heK
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hab] at heK
    rcases heK with heG | heq
    · have hn : s(a, b) ≠ e := fun hh =>
        hmissing (show s(a, b) ∈ G.edgeSet from hh.symm ▸ heG)
      simp only [heG, hn, if_true, if_false, Nat.add_zero]
    · have heq' : e = s(a, b) := heq
      subst e
      simp only [show s(a, b) ∉ G.edgeSet from hmissing, if_false, if_true, Nat.zero_add]
  let E := ofEdgeCounts paths hcover
  refine ⟨E, rfl, ?_⟩
  intro w
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hw i w)
  simp only [Finset.sum_add_distrib, D.sum_selectedOwnerSum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  have hb := hbalance (fun t => if t = w then 1 else 0)
  change (∑ i, ((if (paths i).start = w then 1 else 0) +
      (if (paths i).finish = w then 1 else 0))) + (if b = w then 1 else 0) =
    (∑ i : Fin D.size, ((if (D.path i).start = w then 1 else 0) +
      (if (D.path i).finish = w then 1 else 0))) + if a = w then 1 else 0
  simp only [Finset.sum_add_distrib]
  omega

/-- Fan's strict-inequality single-edge lemma, with no assumed favourable carrier or sequence. -/
theorem single_edge_addibility [Fintype V] [DecidableRel G.Adj]
    (D : Decomposition G) (a b : V) (hab : a ≠ b) (hmissing : ¬ G.Adj a b)
    (hstrict : #{v ∈ G.neighborFinset a | D.endpointCount v = 0} < D.endpointCount b) :
    ∃ E : Decomposition (G ⊔ SimpleGraph.edge a b), E.size = D.size ∧
      ∀ w, E.endpointCount w + (if b = w then 1 else 0) =
        D.endpointCount w + if a = w then 1 else 0 := by
  obtain ⟨v, k, hreach, _, hv, ha⟩ := D.exists_reachable_avoiding_endpoint a b hab hmissing hstrict
  obtain ⟨R, _, hshape, hbalance⟩ := D.exists_selected_runs a b v hmissing hreach
  exact D.exists_add_of_selected_runs a b v hab hmissing R hshape
    (D.reachable_eq_root_or_adj a b v hreach) hbalance k hv ha

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Direct restoration in the unique-positive-even-vertex case

This is the positive-even branch of the planned direct Lovasz base proof,
not the complete base theorem. Deletion moves the possible positive even
vertex from x to y. Addibility then restores the deleted edge towards y.
Isolated vertices are allowed and excluded from the positive-even condition.
-/

namespace Gallai

open scoped Finset

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Deleting an edge at a positive even vertex moves the possible positive
even exception to its other end, including when that end becomes isolated. -/
theorem unique_even_after_delete (x y : V) (hxy : G.Adj x y)
    (hx : Even (G.degree x))
    (hunique : ∀ v, 0 < G.degree v → Even (G.degree v) → v = x) :
    Odd ((G.deleteEdges {s(x, y)}).degree x) ∧
      ∀ v, 0 < (G.deleteEdges {s(x, y)}).degree v →
        Even ((G.deleteEdges {s(x, y)}).degree v) → v = y := by
  have hdx := degree_delete_edge_add_one G x y hxy
  have hxodd : Odd ((G.deleteEdges {s(x, y)}).degree x) := by
    rw [Nat.even_iff] at hx
    rw [Nat.odd_iff]
    omega
  refine ⟨hxodd, ?_⟩
  intro v hp he
  by_cases hvx : v = x
  · subst v
    exact (Nat.not_even_iff_odd.mpr hxodd he).elim
  by_cases hvy : v = y
  · exact hvy
  have hd := degree_delete_edge_of_ne G x y v hvx hvy
  rw [hd] at hp he
  exact (hvx (hunique v hp he)).elim

/-- Any decomposition of the edge puncture lifts at unchanged size when x
is the sole possible positive even vertex of the original graph. -/
theorem Decomposition.restore_unique_even_edge (x y : V) (hxy : G.Adj x y)
    (hx : Even (G.degree x))
    (hunique : ∀ v, 0 < G.degree v → Even (G.degree v) → v = x)
    (D : Decomposition (G.deleteEdges {s(x, y)})) :
    ∃ E : Decomposition G, E.size = D.size ∧
      ∀ v, E.endpointCount v + (if x = v then 1 else 0) =
        D.endpointCount v + if y = v then 1 else 0 := by
  classical
  obtain ⟨hxodd, heven⟩ := unique_even_after_delete x y hxy hx hunique
  have hpassing :
      #{v ∈ (G.deleteEdges {s(x, y)}).neighborFinset y | D.endpointCount v = 0} = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hadj, hz⟩ := Finset.mem_filter.mp hv
    have hadj := ((G.deleteEdges {s(x, y)}).mem_neighborFinset y v).mp hadj
    have hp : 0 < (G.deleteEdges {s(x, y)}).degree v :=
      ((G.deleteEdges {s(x, y)}).degree_pos_iff_exists_adj v).mpr ⟨y, hadj.symm⟩
    have ho : Odd ((G.deleteEdges {s(x, y)}).degree v) := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact hadj.ne (heven v hp he).symm
    have h := D.endpointCount_pos_of_odd_degree v ho
    omega
  have hm : ¬ (G.deleteEdges {s(x, y)}).Adj y x := by
    simp [SimpleGraph.deleteEdges_adj, Sym2.eq_swap]
  have hbudget := D.single_edge_addibility y x hxy.ne.symm hm
    (by rw [hpassing]; exact D.endpointCount_pos_of_odd_degree x hxodd)
  have hg : G.deleteEdges {s(x, y)} ⊔ SimpleGraph.edge y x = G := by
    rw [SimpleGraph.edge_comm]
    exact delete_edge_sup_edge G x y hxy
  rw [hg] at hbudget
  exact hbudget

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Normalized return for the unique-even branch of the Lovasz induction -/

namespace Gallai

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The unique-even restoration preserves the exact normalized endpoint target. -/
theorem Decomposition.restore_unique_even_normalized (x y : V) (hxy : G.Adj x y)
    (hx : Even (G.degree x))
    (hunique : ∀ v, 0 < G.degree v → Even (G.degree v) → v = x)
    (D : Decomposition (G.deleteEdges {s(x, y)}))
    (hn : ∀ v, D.endpointCount v = (G.deleteEdges {s(x, y)}).degree v % 2) :
    ∃ E : Decomposition G, E.size = D.size ∧
      ∀ v, E.endpointCount v = G.degree v % 2 := by
  have hyodd : Odd (G.degree y) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hp := (G.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩
    exact hxy.ne.symm (hunique y hp he)
  have hdy := degree_delete_edge_add_one G y x hxy.symm
  have he : s(y, x) = s(x, y) := Sym2.eq_swap
  rw [he] at hdy
  have hny := hn y
  rw [Nat.odd_iff] at hyodd
  have hyzero : D.endpointCount y = 0 := by omega
  obtain ⟨E, hs, hb⟩ := D.restore_unique_even_edge x y hxy hx hunique
  refine ⟨E, hs, ?_⟩
  intro v
  have hp := E.endpointCount_mod_two v
  have hbalance := hb v
  have hnv := hn v
  have hbound : E.endpointCount v ≤ 1 := by
    by_cases hv : y = v
    · subst v
      have hby := hb y
      simp [hxy.ne, hyzero] at hby
      omega
    · simp only [if_neg hv] at hbalance
      split_ifs at hbalance <;> omega
  omega

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Replacing a displayed two-edge run by its shortcut -/

namespace Gallai

open scoped Finset

universe u
variable {V : Type u} {G : SimpleGraph V} {a b x y z : V}

/-- Extract the actual two-edge run around an internal supported vertex.
The outer walks may be nil; no carrier-avoidance or selection premise is added. -/
theorem exists_internal_run (P : G.Walk a b) (hz : z ∈ P.support)
    (ha : a ≠ z) (hb : z ≠ b) :
    ∃ (x y : V) (L : G.Walk a x) (R : G.Walk y b)
      (hxz : G.Adj x z) (hzy : G.Adj z y),
      P = L.append (.cons hxz (.cons hzy R)) := by
  obtain ⟨L, R, hP⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hz
  obtain ⟨x, hzx, L', hL⟩ :=
    SimpleGraph.Walk.exists_eq_cons_of_ne ha.symm L.reverse
  obtain ⟨y, hzy, R', hR⟩ :=
    SimpleGraph.Walk.exists_eq_cons_of_ne hb R
  refine ⟨x, y, L'.reverse, R', hzx.symm, hzy, ?_⟩
  have hleft : L = L'.reverse.concat hzx.symm := by
    have h := congrArg SimpleGraph.Walk.reverse hL
    simpa only [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons,
      SimpleGraph.Walk.concat_eq_append] using h
  rw [hP, hleft, hR, SimpleGraph.Walk.concat_append]

/-- Removing the middle vertex from a displayed run preserves simplicity. -/
theorem isPath_shortcut (P : G.Walk a x) (Q : G.Walk y b)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hxy : G.Adj x y)
    (hp : (P.append (.cons hxz (.cons hzy Q))).IsPath) :
    (P.append (.cons hxy Q)).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  have hn := hp.support_nodup
  simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
    List.tail_cons] at hn ⊢
  exact hn.sublist ((List.Sublist.refl P.support).append
    ((List.Sublist.refl Q.support).cons z))

/-- Build the nonempty shortcut path, allowing either outer walk to be nil. -/
def NonemptyPath.shortcut (P : G.Walk a x) (Q : G.Walk y b)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hxy : G.Adj x y)
    (hp : (P.append (.cons hxz (.cons hzy Q))).IsPath) : NonemptyPath G where
  start := a
  finish := b
  walk := P.append (.cons hxy Q)
  isPath := isPath_shortcut P Q hxz hzy hxy hp
  nonempty := by
    intro hn
    have h := hn.length_eq_zero
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at h
    omega

/-- Exact balance: remove the two run edges and introduce exactly the shortcut. -/
theorem NonemptyPath.shortcut_edge_count [DecidableEq V]
    (P : G.Walk a x) (Q : G.Walk y b)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hxy : G.Adj x y)
    (hp : (P.append (.cons hxz (.cons hzy Q))).IsPath) (e : Sym2 V) :
    (NonemptyPath.shortcut P Q hxz hzy hxy hp).walk.edges.count e +
        (if s(x, z) = e then 1 else 0) + (if s(z, y) = e then 1 else 0) =
      (P.append (.cons hxz (.cons hzy Q))).edges.count e +
        (if s(x, y) = e then 1 else 0) := by
  simp only [shortcut, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    List.count_append, List.count_cons]
  split <;> split <;> split <;> simp_all <;> omega

/-- The suppressed vertex is absent from the resulting carrier. -/
theorem NonemptyPath.shortcut_notMem_support
    (P : G.Walk a x) (Q : G.Walk y b)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hxy : G.Adj x y)
    (hp : (P.append (.cons hxz (.cons hzy Q))).IsPath) :
    z ∉ (NonemptyPath.shortcut P Q hxz hzy hxy hp).walk.support := by
  have hn := hp.support_nodup
  simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
    List.tail_cons] at hn
  have hd := List.disjoint_of_nodup_append hn
  have hq := (List.nodup_cons.mp hn.of_append_right).1
  simp only [shortcut, SimpleGraph.Walk.support_append,
    SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append, not_or]
  exact ⟨fun hz => hd hz (List.mem_cons_self), hq⟩

/-- A degree-two vertex with no endpoints has exactly one containing carrier,
and that occurrence is internal. This selects the carrier to suppress. -/
theorem Decomposition.degree_two_unique_carrier [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (D : Decomposition G) (z : V)
    (hd : G.degree z = 2) (hz : D.endpointCount z = 0) :
    ∃ i : Fin D.size, (D.path i).start ≠ z ∧ (D.path i).finish ≠ z ∧
      ∀ j, z ∈ (D.path j).walk.support ↔ j = i := by
  have hb := D.degree_eq_endpoint_add_twice_through z
  have hc : #(D.throughCarriers z) = 1 := by
    rw [D.card_throughCarriers]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have ht : D.terminalCarriers z = ∅ :=
    Finset.card_eq_zero.mp ((D.card_terminalCarriers z).trans hz)
  have himem : i ∈ D.throughCarriers z := by rw [hi]; simp
  have hip := (Finset.mem_filter.mp himem).2
  refine ⟨i, hip.2.1, hip.2.2, ?_⟩
  intro j
  rw [D.mem_support_iff_terminal_or_through, ht, hi]
  simp

/-- Locate the prescribed neighbour pair, in either orientation, on the unique
carrier through a degree-two vertex with zero endpoints. -/
theorem Decomposition.exists_suppression_run [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (D : Decomposition G) (z x y : V)
    (hd : G.degree z = 2) (hz : D.endpointCount z = 0)
    (hn : ∀ v, G.Adj z v → v = x ∨ v = y) :
    ∃ (i : Fin D.size) (u v : V)
      (L : G.Walk (D.path i).start u) (R : G.Walk v (D.path i).finish)
      (huz : G.Adj u z) (hzv : G.Adj z v),
      (D.path i).walk = L.append (.cons huz (.cons hzv R)) ∧
      ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
      ∀ j, j ≠ i → z ∉ (D.path j).walk.support := by
  obtain ⟨i, hs, ht, hi⟩ := D.degree_two_unique_carrier z hd hz
  obtain ⟨u, v, L, R, huz, hzv, he⟩ :=
    exists_internal_run (D.path i).walk ((hi i).mpr rfl) hs ht.symm
  have hp := (D.path i).isPath
  rw [he] at hp
  have huv : u ≠ v := by
    intro h
    have havoid := (SimpleGraph.Walk.cons_isPath_iff huz (.cons hzv R)).mp
      hp.of_append_right
    apply havoid.2
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    exact Or.inr (h ▸ R.start_mem_support)
  have hu := hn u huz.symm
  have hv := hn v hzv
  refine ⟨i, u, v, L, R, huz, hzv, he, ?_, ?_⟩
  · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (huv rfl).elim
  · intro j hj hmem
    exact hj ((hi j).mp hmem)

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Injective transport of an entire path decomposition -/

namespace Gallai.Decomposition

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V}

/-- Map the whole family to the graph image. Vertices outside the image are isolated. -/
def map (D : Decomposition G) (f : V ↪ W) : Decomposition (G.map f) where
  size := D.size
  path i := (D.path i).map (SimpleGraph.Embedding.map f G).toHom
    (SimpleGraph.Embedding.map f G).injective
  covers := by
    intro e he
    rw [SimpleGraph.edgeSet_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    obtain ⟨i, hi, hu⟩ := D.covers a ha
    refine ⟨i, ?_, ?_⟩
    · dsimp only
      rw [NonemptyPath.map_edges]
      exact List.mem_map.mpr ⟨a, hi, rfl⟩
    · intro j hj
      rw [NonemptyPath.map_edges] at hj
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hj
      have hab : b = a := Sym2.map.injective f.injective heq
      exact hu j (hab ▸ hb)

/-- Injective transport preserves the number of paths exactly. -/
@[simp] theorem map_size (D : Decomposition G) (f : V ↪ W) :
    (D.map f).size = D.size := rfl

/-- Each old vertex keeps its endpoint multiplicity at its image. -/
@[simp] theorem map_endpointCount [DecidableEq V] [DecidableEq W]
    (D : Decomposition G) (f : V ↪ W) (x : V) :
    (D.map f).endpointCount (f x) = D.endpointCount x := by
  simp [endpointCount, map, NonemptyPath.map, f.injective.eq_iff]
  rfl

/-- A vertex outside the image occurs on no mapped carrier. -/
theorem map_endpointCount_of_notMem_range [DecidableEq W]
    (D : Decomposition G) (f : V ↪ W) (w : W) (hw : w ∉ Set.range f) :
    (D.map f).endpointCount w = 0 := by
  have hn : ∀ x, f x ≠ w := fun x h => hw ⟨x, h⟩
  simp [endpointCount, map, NonemptyPath.map, hn]

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Restricting a path decomposition to an induced vertex set -/

namespace Gallai

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Restrict a nonempty path whose whole support lies in the retained set. -/
def NonemptyPath.induce (P : NonemptyPath G) (s : Set V)
    (hs : ∀ v ∈ P.walk.support, v ∈ s) : NonemptyPath (G.induce s) where
  start := ⟨P.start, hs _ P.walk.start_mem_support⟩
  finish := ⟨P.finish, hs _ P.walk.end_mem_support⟩
  walk := P.walk.induce s hs
  isPath := by
    apply (SimpleGraph.Walk.isPath_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce (G := G) s).toHom)
      (SimpleGraph.Embedding.induce (G := G) s).injective).mp
    rw [SimpleGraph.Walk.map_induce]
    exact P.isPath
  nonempty := SimpleGraph.Walk.not_nil_of_ne
    (fun h => P.start_ne_finish G (congrArg Subtype.val h))

/-- Induced edges correspond exactly to their original unordered edges. -/
theorem NonemptyPath.induce_edge_iff (P : NonemptyPath G) (s : Set V)
    (hs : ∀ v ∈ P.walk.support, v ∈ s) (e : Sym2 s) :
    e ∈ (P.induce s hs).walk.edges ↔ Sym2.map Subtype.val e ∈ P.walk.edges := by
  have h := congrArg SimpleGraph.Walk.edges (P.walk.map_induce hs)
  rw [SimpleGraph.Walk.edges_map] at h
  change List.map (Sym2.map Subtype.val) (P.induce s hs).walk.edges = P.walk.edges at h
  rw [← h]
  constructor
  · intro he
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · intro he
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp he
    exact (Sym2.map.injective Subtype.val_injective heq) ▸ ha

/-- Restrict the entire family, retaining its original index set. -/
def Decomposition.induce (D : Decomposition G) (s : Set V)
    (hs : ∀ i v, v ∈ (D.path i).walk.support → v ∈ s) : Decomposition (G.induce s) where
  size := D.size
  path i := (D.path i).induce s (hs i)
  covers := by
    intro e he
    have he' : Sym2.map Subtype.val e ∈ G.edgeSet :=
      (SimpleGraph.Embedding.induce (G := G) s).toHom.map_mem_edgeSet he
    obtain ⟨i, hi, hu⟩ := D.covers _ he'
    refine ⟨i, ((D.path i).induce_edge_iff s (hs i) e).mpr hi, ?_⟩
    intro j hj
    exact hu j (((D.path j).induce_edge_iff s (hs j) e).mp hj)

/-- Restriction changes no path count. -/
@[simp] theorem Decomposition.induce_size (D : Decomposition G) (s : Set V)
    (hs : ∀ i v, v ∈ (D.path i).walk.support → v ∈ s) :
    (D.induce s hs).size = D.size := rfl

/-- Every retained vertex keeps its original endpoint count. -/
@[simp] theorem Decomposition.induce_endpointCount [DecidableEq V]
    (D : Decomposition G) (s : Set V)
    (hs : ∀ i v, v ∈ (D.path i).walk.support → v ∈ s) (v : s) :
    (D.induce s hs).endpointCount v = D.endpointCount v.val := by
  simp [Decomposition.endpointCount, Decomposition.induce, NonemptyPath.induce,
    Subtype.ext_iff]
  rfl

/-- Transport across equal induced vertex sets, preserving size and every endpoint count. -/
theorem Decomposition.induce_set_congr [DecidableEq V] {s t : Set V}
    (D : Decomposition (G.induce s)) (h : s = t) :
    ∃ E : Decomposition (G.induce t), E.size = D.size ∧
      ∀ v : s, E.endpointCount ⟨v.val, h ▸ v.property⟩ = D.endpointCount v := by
  subst t
  exact ⟨D, rfl, fun _ => rfl⟩

/-- An isolated vertex cannot occur on a nonempty carrier. -/
theorem NonemptyPath.notMem_support_of_isolated (P : NonemptyPath G) (z : V)
    (hz : ∀ v, ¬ G.Adj z v) : z ∉ P.walk.support := by
  intro h
  obtain ⟨v, _, hv⟩ := SimpleGraph.adj_of_mem_walk_support P.walk P.nonempty h
  exact hz v hv

/-- Remove an isolated vertex from the ambient type, with no change to the
path count or endpoint multiplicities of retained vertices. -/
theorem Decomposition.remove_isolated [DecidableEq V] (D : Decomposition G)
    (z : V) (hz : ∀ v, ¬ G.Adj z v) :
    ∃ E : Decomposition (G.induce {v | v ≠ z}), E.size = D.size ∧
      ∀ v : {v : V // v ≠ z}, E.endpointCount v = D.endpointCount v.val := by
  have hs : ∀ i v, v ∈ (D.path i).walk.support → v ∈ {v | v ≠ z} := by
    intro i v hv he
    exact (D.path i).notMem_support_of_isolated z hz (he ▸ hv)
  exact ⟨D.induce _ hs, rfl, fun v => D.induce_endpointCount _ hs v⟩

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Same-size suppression of an actual two-edge carrier run -/

namespace Gallai

open scoped Finset
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Suppression keeps the old vertex type, with the middle vertex isolated. -/
def suppressedGraph (G : SimpleGraph V) (z x y : V) : SimpleGraph V :=
  (G ⊔ SimpleGraph.edge x y).deleteEdges {e | z ∈ e}

/-- Restore a missing shortcut and delete the middle vertex's incidences,
using an actual selected run. No path is added and no endpoint moves. -/
theorem Decomposition.suppress_of_run [DecidableRel G.Adj]
    (D : Decomposition G) (i : Fin D.size) (z x y : V)
    (L : G.Walk (D.path i).start x) (R : G.Walk y (D.path i).finish)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hxy : x ≠ y)
    (hfresh : ¬ G.Adj x y)
    (hrun : (D.path i).walk = L.append (.cons hxz (.cons hzy R)))
    (hother : ∀ j, j ≠ i → z ∉ (D.path j).walk.support) :
    ∃ E : Decomposition (suppressedGraph G z x y), E.size = D.size ∧
      ∀ v, E.endpointCount v = D.endpointCount v := by
  classical
  let K := G ⊔ SimpleGraph.edge x y
  let f : G →g K := SimpleGraph.Hom.ofLE le_sup_left
  have hf : Function.Injective f := by intro a b h; exact h
  have hnew : K.Adj x y := Or.inr (by simp [SimpleGraph.edge_adj, hxy])
  have hp : ((L.map f).append (.cons (f.map_adj hxz) (.cons (f.map_adj hzy) (R.map f)))).IsPath := by
    have h := (D.path i).isPath.map hf
    rw [hrun] at h
    simpa only [SimpleGraph.Walk.map_append, SimpleGraph.Walk.map_cons] using h
  let Q : NonemptyPath K := .shortcut (L.map f) (R.map f)
    (f.map_adj hxz) (f.map_adj hzy) hnew hp
  have hQavoid : z ∉ Q.walk.support :=
    NonemptyPath.shortcut_notMem_support (L.map f) (R.map f)
      (f.map_adj hxz) (f.map_adj hzy) hnew hp
  let raw : Fin D.size → NonemptyPath K := fun j =>
    if j = i then Q else (D.path j).map f hf
  have hav (j : Fin D.size) : z ∉ (raw j).walk.support := by
    by_cases hj : j = i
    · dsimp only [raw]
      rw [if_pos hj]
      exact hQavoid
    · dsimp only [raw]
      rw [if_neg hj, NonemptyPath.map_support]
      simpa [f] using hother j hj
  let paths : Fin D.size → NonemptyPath (suppressedGraph G z x y) := fun j =>
    (raw j).transfer _ (fun e he => by
      rw [suppressedGraph, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨(raw j).walk.edges_subset_edgeSet he,
        fun hz => hav j (SimpleGraph.Walk.mem_support_of_mem_edges he hz)⟩)
  have hedge (j : Fin D.size) : (paths j).walk.edges = (raw j).walk.edges :=
    NonemptyPath.transfer_edges ..
  have hcount (e : Sym2 V) (he : e ∈ (suppressedGraph G z x y).edgeSet) :
      (∑ j, (paths j).walk.edges.count e) = 1 := by
    have he' := he
    rw [suppressedGraph, SimpleGraph.edgeSet_deleteEdges] at he'
    have hz : z ∉ e := he'.2
    have hne1 : s(x, z) ≠ e := fun h => hz (h ▸ (by simp : z ∈ s(x, z)))
    have hne2 : s(z, y) ≠ e := fun h => hz (h ▸ (by simp : z ∈ s(z, y)))
    have hqc : Q.walk.edges.count e = (D.path i).walk.edges.count e +
        if s(x, y) = e then 1 else 0 := by
      have h := NonemptyPath.shortcut_edge_count (L.map f) (R.map f)
        (f.map_adj hxz) (f.map_adj hzy) hnew hp e
      change Q.walk.edges.count e + (if s(x,z) = e then 1 else 0) +
        (if s(z,y) = e then 1 else 0) = _ at h
      simp only [if_neg hne1, if_neg hne2, add_zero] at h
      simpa [Q, hrun, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        SimpleGraph.Walk.edges_map, f] using h
    have hj (j : Fin D.size) : (paths j).walk.edges.count e =
        (D.path j).walk.edges.count e + if j = i then (if s(x, y) = e then 1 else 0) else 0 := by
      rw [hedge]
      by_cases hji : j = i
      · subst j
        dsimp only [raw]
        rw [if_pos rfl, if_pos rfl]
        exact hqc
      · dsimp only [raw]
        rw [if_neg hji, if_neg hji, NonemptyPath.map_edges]
        simp [f]
    simp_rw [hj]
    rw [Finset.sum_add_distrib, D.sum_edge_count]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hnewedge : s(x, y) = e
    · have hnot : e ∉ G.edgeSet := by
        rw [← hnewedge, SimpleGraph.mem_edgeSet]
        exact hfresh
      simp [hnewedge, hnot]
    · have hold : e ∈ G.edgeSet := by
        have hk : e ∈ K.edgeSet := he'.1
        change e ∈ (G ⊔ SimpleGraph.edge x y).edgeSet at hk
        rw [SimpleGraph.edgeSet_sup] at hk
        rcases hk with h | h
        · exact h
        · have hh : e = s(x, y) := (by simpa [SimpleGraph.edge] using h :
            e = s(x,y) ∧ ¬ e.IsDiag).1
          exact (hnewedge hh.symm).elim
      simp [hnewedge, hold]
  refine ⟨Decomposition.ofEdgeCounts paths hcount, rfl, ?_⟩
  intro v
  change (∑ j : Fin D.size, _) = _
  apply Finset.sum_congr rfl
  intro j _
  change ((if (paths j).start = v then 1 else 0) +
    if (paths j).finish = v then 1 else 0) = _
  have hs : (paths j).start = (D.path j).start := by
    dsimp only [paths, NonemptyPath.transfer, raw]
    by_cases hj : j = i
    · rw [if_pos hj]
      subst j
      rfl
    · rw [if_neg hj]
      rfl
  have ht : (paths j).finish = (D.path j).finish := by
    dsimp only [paths, NonemptyPath.transfer, raw]
    by_cases hj : j = i
    · rw [if_pos hj]
      subst j
      rfl
    · rw [if_neg hj]
      rfl
  simp only [hs, ht]

omit [DecidableEq V] in
/-- Swapping the named neighbours does not change the suppressed graph. -/
theorem suppressedGraph_comm (G : SimpleGraph V) (z x y : V) :
    suppressedGraph G z x y = suppressedGraph G z y x := by
  unfold suppressedGraph
  rw [SimpleGraph.edge_comm x y]

/-- Suppress a degree-two vertex with zero endpoints, deriving the actual
carrier and its orientation. The isolated vertex remains in the ambient type. -/
theorem Decomposition.suppress_degree_two [Fintype V] [DecidableRel G.Adj]
    (D : Decomposition G) (z x y : V) (hxy : x ≠ y)
    (hd : G.degree z = 2) (hz : D.endpointCount z = 0)
    (hn : ∀ v, G.Adj z v → v = x ∨ v = y) (hfresh : ¬ G.Adj x y) :
    ∃ E : Decomposition (suppressedGraph G z x y), E.size = D.size ∧
      ∀ v, E.endpointCount v = D.endpointCount v := by
  obtain ⟨i, u, v, L, R, hu, hv, he, hpair, hother⟩ :=
    D.exists_suppression_run z x y hd hz hn
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact D.suppress_of_run i z u v L R hu hv hxy hfresh he hother
  · rw [suppressedGraph_comm]
    exact D.suppress_of_run i z u v L R hu hv hxy.symm
      (fun h => hfresh h.symm) he hother

/-- Suppress the degree-two vertex and remove it from the ambient vertex type.
The decomposition has the same size and preserves all retained endpoints. -/
theorem Decomposition.suppress_delete_degree_two [Fintype V] [DecidableRel G.Adj]
    (D : Decomposition G) (z x y : V) (hxy : x ≠ y)
    (hd : G.degree z = 2) (hz : D.endpointCount z = 0)
    (hn : ∀ v, G.Adj z v → v = x ∨ v = y) (hfresh : ¬ G.Adj x y) :
    ∃ E : Decomposition ((suppressedGraph G z x y).induce {v | v ≠ z}),
      E.size = D.size ∧
      ∀ v : {v : V // v ≠ z}, E.endpointCount v = D.endpointCount v.val := by
  obtain ⟨E, hsize, hend⟩ := D.suppress_degree_two z x y hxy hd hz hn hfresh
  have hiso : ∀ v, ¬ (suppressedGraph G z x y).Adj z v := by
    intro v
    simp [suppressedGraph, SimpleGraph.deleteEdges_adj]
  obtain ⟨R, hr, hv⟩ := E.remove_isolated z hiso
  exact ⟨R, hr.trans hsize, fun v => (hv v).trans (hend v.val)⟩

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Exact graph identity for the all-odd auxiliary return -/

namespace Gallai

universe u
variable {V : Type u}

/-- Close the transferred leaf by restoring the donor-to-new-vertex edge. -/
abbrev closedLeafTransfer (G : SimpleGraph V) (x y : V) : SimpleGraph (V ⊕ Unit) :=
  leafTransfer G x y ⊔ SimpleGraph.edge (.inl x) (.inr ())

/-- The closed auxiliary has exactly the prescribed neighbours at its new vertex. -/
theorem closedLeafTransfer_adj_new (G : SimpleGraph V) (x y : V) (v : V ⊕ Unit) :
    (closedLeafTransfer G x y).Adj (.inr ()) v ↔ v = .inl x ∨ v = .inl y := by
  rw [SimpleGraph.sup_adj, leafTransfer_adj_new]
  cases v <;> simp [SimpleGraph.edge_adj, eq_comm, or_comm]

/-- The removed old edge is still absent after closing the new leaf. -/
theorem closedLeafTransfer_missing (G : SimpleGraph V) (x y : V) :
    ¬ (closedLeafTransfer G x y).Adj (.inl x) (.inl y) := by
  rw [SimpleGraph.sup_adj, leafTransfer_adj_old]
  simp [SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj]

/-- Suppressing the new vertex restores precisely the graph image of G. -/
theorem closedLeafTransfer_suppressed (G : SimpleGraph V) (x y : V) (hxy : G.Adj x y) :
    suppressedGraph (closedLeafTransfer G x y) (.inr ()) (.inl x) (.inl y) =
      G.map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
  classical
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have h := congrArg (fun J : SimpleGraph V => J.Adj a b)
        (delete_edge_sup_edge G x y hxy)
      simpa [suppressedGraph, closedLeafTransfer, leafTransfer, SimpleGraph.deleteEdges_adj,
        SimpleGraph.edge_adj, SimpleGraph.map_adj] using h
    | inr b =>
      cases b
      simp [suppressedGraph, SimpleGraph.deleteEdges_adj, SimpleGraph.map_adj]
  | inr a =>
    cases a
    simp [suppressedGraph, SimpleGraph.deleteEdges_adj, SimpleGraph.map_adj]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local classical adjacency decision for finite degrees of the closed auxiliary. -/
noncomputable local instance (x y : V) : DecidableRel (closedLeafTransfer G x y).Adj :=
  fun _ _ => Classical.propDecidable _

omit [DecidableRel G.Adj] in
/-- The new vertex has degree exactly two when the old ends are distinct. -/
theorem closedLeafTransfer_degree_new (x y : V) (hxy : x ≠ y) :
    (closedLeafTransfer G x y).degree (.inr ()) = 2 := by
  have hs : (closedLeafTransfer G x y).neighborFinset (.inr ()) = {.inl x, .inl y} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, closedLeafTransfer_adj_new,
      Finset.mem_insert, Finset.mem_singleton]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hs]
  simp [hxy]

omit [DecidableRel G.Adj] in
/-- A closed auxiliary decomposition with no new-vertex endpoints returns to
the exact image of G, preserving size and every endpoint multiplicity. -/
theorem Decomposition.suppress_closedLeafTransfer (x y : V) (hxy : G.Adj x y)
    (D : Decomposition (closedLeafTransfer G x y)) (hz : D.endpointCount (.inr ()) = 0) :
    ∃ E : Decomposition (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)),
      E.size = D.size ∧ ∀ v, E.endpointCount v = D.endpointCount v := by
  -- Transport all dependent witness properties together with the graph identity.
  have hresult := D.suppress_degree_two (.inr ()) (.inl x) (.inl y)
    (by simpa using hxy.ne) (closedLeafTransfer_degree_new G x y hxy.ne) hz
    (fun v h => (closedLeafTransfer_adj_new G x y v).mp h)
    (closedLeafTransfer_missing G x y)
  rw [closedLeafTransfer_suppressed G x y hxy] at hresult
  exact hresult

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Return from an injective image with one isolated new vertex -/

namespace Gallai

universe u
variable {V : Type u}

/-- The complement of the new sum vertex is exactly the original vertex type. -/
noncomputable def retainedInlEquiv : V ≃ {w : V ⊕ Unit // w ≠ .inr ()} :=
  Equiv.ofBijective (fun v => ⟨.inl v, by simp⟩) (by
    constructor
    · intro a b h
      exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨w, hw⟩
      cases w with
      | inl v => exact ⟨v, rfl⟩
      | inr v => cases v; exact (hw rfl).elim)

/-- Restricting the graph image and mapping back gives the original graph. -/
theorem map_retainedInl_inverse (G : SimpleGraph V) :
    ((G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)).induce
      {w | w ≠ (Sum.inr () : V ⊕ Unit)}).map
      (retainedInlEquiv (V := V)).symm.toEmbedding = G := by
  ext a b
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨u, v, h, ha, hb⟩
    have hu : u = retainedInlEquiv a :=
      retainedInlEquiv.symm.injective (ha.trans (retainedInlEquiv.symm_apply_apply a).symm)
    have hv : v = retainedInlEquiv b :=
      retainedInlEquiv.symm.injective (hb.trans (retainedInlEquiv.symm_apply_apply b).symm)
    subst u
    subst v
    change (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)).Adj (.inl a) (.inl b) at h
    simpa using h
  · intro h
    refine ⟨retainedInlEquiv a, retainedInlEquiv b, ?_, ?_, ?_⟩
    · change (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)).Adj (.inl a) (.inl b)
      simpa using h
    · exact retainedInlEquiv.symm_apply_apply a
    · exact retainedInlEquiv.symm_apply_apply b

/-- Every decomposition of the graph image returns to G with unchanged size
and old endpoint multiplicities, including when V is empty. -/
theorem Decomposition.remove_new_vertex [DecidableEq V] (G : SimpleGraph V)
    (D : Decomposition (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit))) :
    ∃ E : Decomposition G, E.size = D.size ∧
      ∀ v, E.endpointCount v = D.endpointCount (.inl v) := by
  classical
  obtain ⟨R, hs, hv⟩ := D.remove_isolated (.inr ()) (by
    intro v
    simp [SimpleGraph.map_adj])
  have hresult : ∃ E : Decomposition
      (((G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)).induce
        {w | w ≠ (Sum.inr () : V ⊕ Unit)}).map
        (retainedInlEquiv (V := V)).symm.toEmbedding),
      E.size = D.size ∧ ∀ v, E.endpointCount v = D.endpointCount (.inl v) := by
    refine ⟨R.map retainedInlEquiv.symm.toEmbedding, hs, ?_⟩
    intro v
    have h := R.map_endpointCount retainedInlEquiv.symm.toEmbedding (retainedInlEquiv v)
    have hv' : R.endpointCount (retainedInlEquiv v) = D.endpointCount (.inl v) :=
      hv (retainedInlEquiv v)
    simpa using h.trans hv'
  rw [map_retainedInl_inverse] at hresult
  exact hresult

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Normalized all-odd return through leaf closure and suppression -/

namespace Gallai

open scoped Finset

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local adjacency decision for the finite auxiliary degrees. -/
noncomputable local instance allOddReturnDecidableAdj (x y : V) :
    DecidableRel (leafTransfer G x y).Adj :=
  fun _ _ => Classical.propDecidable _

/-- The normalized auxiliary returns to the original graph image with no
surplus endpoints and no path-count loss. -/
theorem Decomposition.restore_all_odd_image (x y : V) (hxy : G.Adj x y)
    (hx : 3 ≤ G.degree x) (hodd : ∀ v, 0 < G.degree v → Odd (G.degree v))
    (D : Decomposition (leafTransfer G x y))
    (hn : ∀ v, D.endpointCount v = (leafTransfer G x y).degree v % 2) :
    ∃ E : Decomposition (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)),
      E.size = D.size ∧ ∀ v, E.endpointCount (.inl v) = G.degree v % 2 := by
  obtain ⟨_, heven, huniq⟩ := leafTransfer_unique_positive_even G x y hxy hx hodd
  have hz : D.endpointCount (.inr ()) = 1 := by
    rw [hn, leafTransfer_degree_new]
  have hxzero : D.endpointCount (.inl x) = 0 := by
    rw [hn]
    exact Nat.even_iff.mp heven
  have hp : #{v ∈ (leafTransfer G x y).neighborFinset (.inl x) |
      D.endpointCount v = 0} = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨ha, hzero⟩ := Finset.mem_filter.mp hv
    have ha := ((leafTransfer G x y).mem_neighborFinset _ _).mp ha
    have hpos := ((leafTransfer G x y).degree_pos_iff_exists_adj v).mpr
      ⟨.inl x, ha.symm⟩
    have hvEven : Even ((leafTransfer G x y).degree v) := by
      apply Nat.even_iff.mpr
      rw [← hn v, hzero]
    exact ha.ne (huniq v hpos hvEven).symm
  have hm : ¬ (leafTransfer G x y).Adj (.inl x) (.inr ()) := by
    rw [SimpleGraph.adj_comm, leafTransfer_adj_new]
    simpa using hxy.ne
  obtain ⟨C, hs, hb⟩ := D.single_edge_addibility (.inl x) (.inr ())
    (by simp) hm (by rw [hp, hz]; omega)
  have hcz : C.endpointCount (.inr ()) = 0 := by
    have h := hb (.inr ())
    simp [hz] at h
    omega
  obtain ⟨E, hsize, hend⟩ := C.suppress_closedLeafTransfer G x y hxy hcz
  refine ⟨E, hsize.trans hs, ?_⟩
  intro v
  rw [hend]
  have h := hb (.inl v)
  by_cases hv : v = x
  · subst v
    have ho := hodd x (by omega)
    rw [Nat.odd_iff] at ho
    simp [hxzero] at h
    omega
  · have hd := hn (.inl v)
    rw [leafTransfer_degree_other G x y v hxy hv] at hd
    simpa [Ne.symm hv, hd] using h

/-- The complete all-odd return on the original vertex type. -/
theorem Decomposition.restore_all_odd_normalized (x y : V) (hxy : G.Adj x y)
    (hx : 3 ≤ G.degree x) (hodd : ∀ v, 0 < G.degree v → Odd (G.degree v))
    (D : Decomposition (leafTransfer G x y))
    (hn : ∀ v, D.endpointCount v = (leafTransfer G x y).degree v % 2) :
    ∃ E : Decomposition G, E.size = D.size ∧
      ∀ v, E.endpointCount v = G.degree v % 2 := by
  obtain ⟨R, hs, hv⟩ := D.restore_all_odd_image G x y hxy hx hodd hn
  obtain ⟨E, he, hend⟩ := R.remove_new_vertex G
  exact ⟨E, he.trans hs, fun v => (hend v).trans (hv v)⟩

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Direct proof of the at-most-one-even-vertex path decomposition bound

The stronger induction permits isolated vertices and normalizes every endpoint
count. All reduction and return operations are proved in the imported modules.
-/

namespace Gallai

universe u

private theorem normalized_by_excess (n : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      degreeExcess G = n →
      Set.Subsingleton {v | 0 < G.degree v ∧ Even (G.degree v)} →
      ∃ D : Decomposition G, ∀ v, D.endpointCount v = G.degree v % 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hsize huniq
    classical
    by_cases hz : degreeExcess G = 0
    · exact exists_normalized_of_degreeExcess_zero hz
    by_cases hex : ∃ x, 0 < G.degree x ∧ Even (G.degree x)
    · obtain ⟨x, hpos, heven⟩ := hex
      have hx : 2 ≤ G.degree x := by
        have he := Nat.even_iff.mp heven
        omega
      obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp hpos
      have hxuniq : ∀ v, 0 < G.degree v → Even (G.degree v) → v = x :=
        fun v hp he => huniq ⟨hp, he⟩ ⟨hpos, heven⟩
      have hu := (unique_even_after_delete x y hxy heven hxuniq).2
      have hsmall : degreeExcess (G.deleteEdges {s(x, y)}) < n := by
        rw [← hsize]
        exact degreeExcess_delete_lt G x y hxy hx
      obtain ⟨D, hn⟩ := ih _ hsmall V (G.deleteEdges {s(x, y)}) rfl
        (fun a ha b hb => (hu a ha.1 ha.2).trans (hu b hb.1 hb.2).symm)
      obtain ⟨E, _, he⟩ := D.restore_unique_even_normalized x y hxy heven hxuniq hn
      exact ⟨E, he⟩
    · have hodd : ∀ v, 0 < G.degree v → Odd (G.degree v) := by
        intro v hp
        apply Nat.not_even_iff_odd.mp
        exact fun he => hex ⟨v, hp, he⟩
      have hxexists : ∃ x, 2 ≤ G.degree x := by
        by_contra h
        apply hz
        apply (degreeExcess_eq_zero_iff G).mpr
        intro v
        by_contra hv
        exact h ⟨v, by omega⟩
      obtain ⟨x, hx⟩ := hxexists
      have hx3 : 3 ≤ G.degree x := by
        have ho := Nat.odd_iff.mp (hodd x (by omega))
        omega
      obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp (by omega)
      let : DecidableRel (leafTransfer G x y).Adj := fun _ _ => Classical.propDecidable _
      have hu := (leafTransfer_unique_positive_even G x y hxy hx3 hodd).2.2
      have hsmall : degreeExcess (leafTransfer G x y) < n := by
        rw [← hsize]
        exact degreeExcess_leafTransfer_lt G x y hxy hx
      obtain ⟨D, hn⟩ := ih _ hsmall (V ⊕ Unit) (leafTransfer G x y) rfl
        (fun a ha b hb => (hu a ha.1 ha.2).trans (hu b hb.1 hb.2).symm)
      obtain ⟨E, _, he⟩ := D.restore_all_odd_normalized G x y hxy hx3 hodd hn
      exact ⟨E, he⟩

/-- At most one positive even vertex suffices for a decomposition with exactly
one endpoint at each odd vertex and none at any even vertex. -/
theorem exists_normalized_of_unique_positive_even {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (huniq : Set.Subsingleton {v | 0 < G.degree v ∧ Even (G.degree v)}) :
    ∃ D : Decomposition G, ∀ v, D.endpointCount v = G.degree v % 2 :=
  normalized_by_excess (degreeExcess G) V G rfl huniq

/-- Lovasz's floor bound, with isolated vertices permitted in the stronger domain. -/
theorem pathBudget_of_unique_positive_even {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (huniq : Set.Subsingleton {v | 0 < G.degree v ∧ Even (G.degree v)}) :
    HasPathBudget G (Fintype.card V / 2) := by
  obtain ⟨D, hn⟩ := exists_normalized_of_unique_positive_even G huniq
  exact ⟨D, D.size_le_half_of_normalized hn⟩

/-- The literal at-most-one-even-vertex floor bound, with no connectivity assumption. -/
theorem pathBudget_of_at_most_one_even {V : Type u} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (huniq : Set.Subsingleton {v | Even (G.degree v)}) :
    HasPathBudget G (Fintype.card V / 2) :=
  pathBudget_of_unique_positive_even G (fun _ ha _ hb => huniq ha.2 hb.2)

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Adding a pendant edge on a fresh vertex

The degree-three hub reduction punctures a graph on its old vertex type and
then adds a fresh pendant edge at the prescribed bare vertex.  This is not a
leaf transfer: no old edge is replaced.  The small constructor and its degree
formulas keep that type change explicit for the component and parity audit.
-/

namespace Gallai

universe u

variable {V : Type u}

/-- Embed an old graph and attach a single fresh leaf to `h`. -/
abbrev pendantExtension (G : SimpleGraph V) (h : V) : SimpleGraph (V ⊕ Unit) :=
  G.map (Function.Embedding.inl : V ↪ V ⊕ Unit) ⊔
    SimpleGraph.edge (Sum.inl h) (Sum.inr ())

/-- The canonical lifted copy of a finite old-vertex leaf set. -/
def pendantOldLeaves (B : Finset V) : Finset (V ⊕ Unit) :=
  B.map (Function.Embedding.inl : V ↪ V ⊕ Unit)

/-- The canonical old-vertex preimage of a finite set in the pendant type. -/
def pendantOldPreimage [Fintype V] [DecidableEq V]
    (B : Finset (V ⊕ Unit)) : Finset V :=
  Finset.univ.filter fun v => (.inl v : V ⊕ Unit) ∈ B

@[simp]
theorem mem_pendantOldLeaves [DecidableEq V] (B : Finset V) (v : V) :
    (.inl v : V ⊕ Unit) ∈ pendantOldLeaves B ↔ v ∈ B := by
  simp [pendantOldLeaves]

/-- A lifted finite set containing no fresh leaf is exactly the lift of its
canonical old-vertex preimage. -/
theorem pendantOldLeaves_preimage_eq [Fintype V] [DecidableEq V]
    (B : Finset (V ⊕ Unit)) (hnew : (.inr () : V ⊕ Unit) ∉ B) :
    pendantOldLeaves (pendantOldPreimage B) = B := by
  ext z
  cases z with
  | inl v => simp [pendantOldPreimage]
  | inr u =>
    cases u
    simp [pendantOldLeaves, hnew]

/-- The lifted copy of an old-centred finite star. -/
def pendantOldStar (a : V) (B : Finset V) : SimpleGraph (V ⊕ Unit) :=
  (pendantOldLeaves (V := V) B).sup
    (fun b : V ⊕ Unit => SimpleGraph.edge (.inl a : V ⊕ Unit) b)

/-- The old-vertex restriction of a pendant extension is exactly the old graph. -/
theorem pendantExtension_adj_old (G : SimpleGraph V) (h a b : V) :
    (pendantExtension G h).Adj (.inl a) (.inl b) ↔ G.Adj a b := by
  simp [pendantExtension, SimpleGraph.edge_adj]

/-- The fresh vertex has exactly the specified old neighbour. -/
theorem pendantExtension_adj_new (G : SimpleGraph V) (h : V) (v : V ⊕ Unit) :
    (pendantExtension G h).Adj (.inr ()) v ↔ v = .inl h := by
  cases v <;> simp [pendantExtension, SimpleGraph.map_adj, SimpleGraph.edge_adj, eq_comm]

private theorem map_sup_embedding {U W : Type*} (f : U ↪ W)
    (A B : SimpleGraph U) :
    (A ⊔ B).map f = A.map f ⊔ B.map f := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.sup_adj]
  aesop

private theorem map_edge_embedding {U W : Type*} (f : U ↪ W) (a b : U) :
    (SimpleGraph.edge a b).map f = SimpleGraph.edge (f a) (f b) := by
  ext u v
  simp only [SimpleGraph.map_adj, SimpleGraph.edge_adj]
  aesop

private theorem map_starSup_inl [DecidableEq V] (a : V) (B : Finset V) :
    (B.sup (SimpleGraph.edge a)).map (Function.Embedding.inl : V ↪ V ⊕ Unit) =
      pendantOldStar a B := by
  induction B using Finset.induction with
  | empty =>
    ext u v
    simp [pendantOldLeaves, pendantOldStar, SimpleGraph.map_adj]
  | @insert b B hb ih =>
    simp only [pendantOldStar, pendantOldLeaves, Finset.map_insert, Finset.sup_insert]
    rw [map_sup_embedding, map_edge_embedding, ih]
    rfl

/-- Pendant extension commutes with adding an old-centred finite star.  This
is the graph-level transport used to return a selected half-star output from
the lifted auxiliary to its old puncture while retaining the pendant edge. -/
theorem pendantExtension_sup_star [DecidableEq V]
    (G : SimpleGraph V) (h a : V) (B : Finset V) :
    pendantExtension (V := V) (G ⊔
      (B.sup (fun b : V => SimpleGraph.edge a b) : SimpleGraph V)) h =
      pendantExtension (V := V) G h ⊔ pendantOldStar (V := V) a B := by
  unfold pendantExtension
  rw [map_sup_embedding, map_starSup_inl]
  ac_rfl

/-- Deleting the unique pendant edge leaves precisely the old graph image.
This is the graph identity used after terminally trimming the fresh-leaf
carrier; the isolated fresh vertex is removed separately at the decomposition
level. -/
theorem pendantExtension_delete_pendant (G : SimpleGraph V) (h : V) :
    (pendantExtension G h).deleteEdges {s((.inl h : V ⊕ Unit), .inr ())} =
      G.map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
  ext u v
  cases u <;> cases v <;>
    simp [pendantExtension, SimpleGraph.deleteEdges_adj, SimpleGraph.map_adj]

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The fresh-pendant auxiliary has exactly one more vertex than its old
puncture. This is the order term used by the Section 5 component budget. -/
theorem pendantExtension_card : Fintype.card (V ⊕ Unit) = Fintype.card V + 1 := by
  rw [Fintype.card_sum, Fintype.card_unit]

/-- Local classical adjacency decision for degree calculations on the extension. -/
noncomputable instance instDecidableRelAdjPendantExtension (h : V) :
    DecidableRel (pendantExtension G h).Adj :=
  fun _ _ => Classical.propDecidable _

/-- An old vertex keeps its degree, except for the pendant attachment vertex. -/
theorem pendantExtension_degree_old (h v : V) :
    (pendantExtension G h).degree (.inl v) = G.degree v + if v = h then 1 else 0 := by
  classical
  have hset : (pendantExtension G h).neighborFinset (.inl v) =
      (G.neighborFinset v).map (Function.Embedding.inl : V ↪ V ⊕ Unit) ∪
        (if v = h then {Sum.inr ()} else ∅) := by
    ext w
    cases w with
    | inl w => by_cases hv : v = h <;> simp [pendantExtension, SimpleGraph.edge_adj, hv]
    | inr w =>
      cases w
      by_cases hv : v = h
      · subst v
        simp [pendantExtension, SimpleGraph.edge_adj]
      · simp [pendantExtension, SimpleGraph.edge_adj, hv]
  have hdis : Disjoint
      ((G.neighborFinset v).map (Function.Embedding.inl : V ↪ V ⊕ Unit))
      (if v = h then {Sum.inr ()} else ∅) := by
    split <;> simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint hdis]
  simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  split <;> simp_all

/-- Away from its attachment vertex, a pendant extension leaves every old
vertex degree unchanged. -/
theorem pendantExtension_degree_old_ne (h v : V) (hv : v ≠ h) :
    (pendantExtension G h).degree (.inl v) = G.degree v := by
  rw [pendantExtension_degree_old]
  simp [hv]

/-- Away from the attachment, the pendant extension has exactly the lifted old
neighbour set.  This is the finite-set interface used to transfer a local
passing-neighbour count through the type-changing auxiliary. -/
theorem pendantExtension_neighborFinset_old_ne (h v : V) (hv : v ≠ h) :
    (pendantExtension G h).neighborFinset (.inl v) =
      (G.neighborFinset v).map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
  ext w
  cases w with
  | inl w =>
    simp [SimpleGraph.mem_neighborFinset, pendantExtension, SimpleGraph.edge_adj, hv]
  | inr u =>
    cases u
    simp [SimpleGraph.mem_neighborFinset, pendantExtension, SimpleGraph.edge_adj, hv]

/-- The attachment vertex gains exactly the new pendant edge. -/
theorem pendantExtension_degree_attach (h : V) :
    (pendantExtension G h).degree (.inl h) = G.degree h + 1 := by
  simpa using pendantExtension_degree_old G h h

/-- Away from the attachment point, even-degree status is preserved. -/
theorem pendantExtension_even_old_ne (h v : V) (hv : v ≠ h) :
    Even ((pendantExtension G h).degree (.inl v)) ↔ Even (G.degree v) := by
  rw [pendantExtension_degree_old_ne G h v hv]

/-- Away from the attachment point, odd-degree status is also preserved. -/
theorem pendantExtension_odd_old_ne (h v : V) (hv : v ≠ h) :
    Odd ((pendantExtension G h).degree (.inl v)) ↔ Odd (G.degree v) := by
  rw [pendantExtension_degree_old_ne G h v hv]

/-- Attaching one pendant edge flips the parity at its old attachment vertex. -/
theorem pendantExtension_even_attach_iff (h : V) :
    Even ((pendantExtension G h).degree (.inl h)) ↔ Odd (G.degree h) := by
  rw [pendantExtension_degree_attach]
  exact Nat.even_add_one.trans Nat.not_even_iff_odd

/-- At the attachment point, oddness after extension is precisely old
evenness. -/
theorem pendantExtension_odd_attach_iff (h : V) :
    Odd ((pendantExtension G h).degree (.inl h)) ↔ Even (G.degree h) := by
  rw [pendantExtension_degree_attach]
  exact Nat.odd_add_one.trans Nat.not_odd_iff_even

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The fresh pendant vertex has degree one. -/
theorem pendantExtension_degree_new (G : SimpleGraph V) (h : V) :
    (pendantExtension G h).degree (.inr ()) = 1 := by
  have hset : (pendantExtension G h).neighborFinset (.inr ()) = {Sum.inl h} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, pendantExtension_adj_new,
      Finset.mem_singleton]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_singleton]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- The fresh pendant vertex is odd. -/
theorem pendantExtension_odd_new (G : SimpleGraph V) (h : V) :
    Odd ((pendantExtension G h).degree (.inr ())) := by
  rw [pendantExtension_degree_new]
  exact ⟨0, by omega⟩

/-- Attaching one pendant edge at an even old vertex preserves a subcubic
E-degree cap. The attachment and the fresh leaf are odd in the extension, and
every remaining even neighbour maps injectively to an old even neighbour. -/
theorem pendantExtension_cap (h : V) (hh : Even (G.degree h))
    (hcap : ∀ v, Even (G.degree v) → eDegree G v ≤ 3) :
    ∀ v, Even ((pendantExtension G h).degree v) →
      eDegree (pendantExtension G h) v ≤ 3 := by
  intro v hv
  cases v with
  | inr u =>
    cases u
    exact False.elim ((Nat.not_even_iff_odd.mpr (pendantExtension_odd_new G h)) hv)
  | inl v =>
    have hvh : v ≠ h := by
      intro e
      subst v
      exact False.elim
        ((Nat.not_even_iff_odd.mpr
          ((pendantExtension_odd_attach_iff G h).mpr hh)) hv)
    have hvOld : Even (G.degree v) :=
      (pendantExtension_even_old_ne G h v hvh).mp hv
    have hsubset : evenNeighbors (pendantExtension G h) (.inl v) ⊆
        (evenNeighbors G v).map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
      intro w hw
      obtain ⟨hvw, hwEven⟩ :=
        (mem_evenNeighbors (G := pendantExtension G h) (.inl v) w).mp hw
      cases w with
      | inr u =>
        cases u
        exact False.elim
          ((Nat.not_even_iff_odd.mpr (pendantExtension_odd_new G h)) hwEven)
      | inl w =>
        have hwAdj : G.Adj v w :=
          (pendantExtension_adj_old G h v w).mp hvw
        have hwh : w ≠ h := by
          intro e
          subst w
          exact False.elim
            ((Nat.not_even_iff_odd.mpr
              ((pendantExtension_odd_attach_iff G h).mpr hh)) hwEven)
        have hwOld : Even (G.degree w) :=
          (pendantExtension_even_old_ne G h w hwh).mp hwEven
        exact Finset.mem_map.mpr ⟨w,
          (mem_evenNeighbors (G := G) v w).mpr ⟨hwAdj, hwOld⟩, rfl⟩
    have hle : eDegree (pendantExtension G h) (.inl v) ≤ eDegree G v := by
      change (evenNeighbors (pendantExtension G h) (.inl v)).card ≤
        (evenNeighbors G v).card
      rw [← Finset.card_map (Function.Embedding.inl : V ↪ V ⊕ Unit)]
      exact Finset.card_le_card hsubset
    exact hle.trans (hcap v hvOld)

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Terminal-edge deletion while the shortened carrier remains nonempty -/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

omit [DecidableEq V] in
theorem other_avoids_first (D : Decomposition G) (i j : Fin D.size) (hji : j ≠ i) :
    s((D.path i).start, (D.path i).walk.snd) ∉ (D.path j).walk.edges := by
  intro hj
  have hi : s((D.path i).start, (D.path i).walk.snd) ∈ (D.path i).walk.edges := by
    rw [← (D.path i).firstEdge_cons_tail_edges]
    exact List.mem_cons_self
  obtain ⟨k, _, hu⟩ := D.covers _ ((D.path i).walk.edges_subset_edgeSet hi)
  exact hji ((hu j hj).trans (hu i hi).symm)

def trimFamily (D : Decomposition G) (i : Fin D.size)
    (hlong : 1 < (D.path i).walk.length) (j : Fin D.size) :
    NonemptyPath (G.deleteEdges {s((D.path i).start, (D.path i).walk.snd)}) :=
  if hji : j = i then (D.path i).trimFirst hlong else
    (D.path j).transfer _ (fun e he => by
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨(D.path j).walk.edges_subset_edgeSet he, ?_⟩
      intro heq
      have : e = s((D.path i).start, (D.path i).walk.snd) := Set.mem_singleton_iff.mp heq
      exact D.other_avoids_first i j hji (this ▸ he))

omit [DecidableEq V] in
theorem trimFamily_edges (D : Decomposition G) (i j : Fin D.size)
    (hlong : 1 < (D.path i).walk.length) (e : Sym2 V) :
    e ∈ (trimFamily D i hlong j).walk.edges ↔
      e ∈ (D.path j).walk.edges ∧ e ≠ s((D.path i).start, (D.path i).walk.snd) := by
  by_cases hji : j = i
  · subst j
    have hpaths : trimFamily D i hlong i = (D.path i).trimFirst hlong := by
      simp [trimFamily]
    have hedges := congrArg (fun P : NonemptyPath _ => P.walk.edges) hpaths
    rw [hedges, NonemptyPath.trimFirst_edges, ← (D.path i).firstEdge_cons_tail_edges]
    simp only [List.mem_cons]
    constructor
    · intro he
      exact ⟨Or.inr he, fun h => (D.path i).firstEdge_notMem_tail_edges (h ▸ he)⟩
    · rintro ⟨he | he, hne⟩
      · exact False.elim (hne he)
      · exact he
  · have hedges : (trimFamily D i hlong j).walk.edges = (D.path j).walk.edges := by
      unfold trimFamily
      rw [dif_neg hji]
      exact NonemptyPath.transfer_edges ..
    rw [hedges]
    exact ⟨fun he => ⟨he, fun h => D.other_avoids_first i j hji (h ▸ he)⟩, And.left⟩

/-- Delete the first edge of a carrier of length at least two, without adding paths. -/
def trimFirst (D : Decomposition G) (i : Fin D.size)
    (hlong : 1 < (D.path i).walk.length) :
    Decomposition (G.deleteEdges {s((D.path i).start, (D.path i).walk.snd)}) where
  size := D.size
  path := trimFamily D i hlong
  covers := by
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges] at he
    obtain ⟨j, hj, hu⟩ := D.covers e he.1
    have hne : e ≠ s((D.path i).start, (D.path i).walk.snd) := he.2
    refine ⟨j, (trimFamily_edges D i j hlong e).mpr ⟨hj, hne⟩, ?_⟩
    intro k hk
    exact hu k ((trimFamily_edges D i k hlong e).mp hk).1

omit [DecidableEq V] in
/-- Trimming a longer terminal carrier leaves the number of paths unchanged. -/
@[simp] theorem trimFirst_size (D : Decomposition G) (i : Fin D.size)
    (hlong : 1 < (D.path i).walk.length) : (D.trimFirst i hlong).size = D.size := rfl

/-- Only the initial endpoint moves, from the old first to the old second vertex. -/
theorem trimFirst_endpointCount (D : Decomposition G) (i : Fin D.size)
    (hlong : 1 < (D.path i).walk.length) (w : V) :
    (D.trimFirst i hlong).endpointCount w + (if (D.path i).start = w then 1 else 0) =
      D.endpointCount w + if (D.path i).walk.snd = w then 1 else 0 := by
  let ends {K : SimpleGraph V} (P : NonemptyPath K) :=
    (if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0 : ℕ)
  have hsum :
      (∑ j : Fin D.size, (ends (trimFamily D i hlong j) +
        if j = i then (if (D.path i).start = w then 1 else 0) else 0)) =
      ∑ j : Fin D.size, (ends (D.path j) +
        if j = i then (if (D.path i).walk.snd = w then 1 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simpa [trimFamily, ends] using (D.path i).trimFirst_endpoint_contribution hlong w
    · simp [trimFamily, hji, ends, NonemptyPath.transfer]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  change (∑ j : Fin D.size, ends (trimFamily D i hlong j)) +
    (if (D.path i).start = w then 1 else 0) =
    (∑ j : Fin D.size, ends (D.path j)) + if (D.path i).walk.snd = w then 1 else 0
  exact hsum

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Exact deletion of a selected carrier's first edge

The remainder is either a shorter nonempty carrier or nothing. The balanced
natural-number identities retain the negative cost of erasing a single edge
without truncating subtraction or counting a trivial path.
-/

namespace Gallai

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The second vertex is the final vertex exactly for a one-edge simple path. -/
theorem NonemptyPath.snd_eq_finish_iff (P : NonemptyPath G) :
    P.walk.snd = P.finish ↔ P.walk.length = 1 :=
  P.isPath.tail.nil_iff_eq.symm.trans P.tail_nil_iff_length_one

variable [DecidableEq V]

/-- Delete the first edge, recording exact size, both endpoint changes and all other counts. -/
theorem Decomposition.exists_delete_first (D : Decomposition G) (i : Fin D.size) :
    ∃ E : Decomposition (G.deleteEdges {s((D.path i).start, (D.path i).walk.snd)}),
      E.size + (if (D.path i).walk.length = 1 then 1 else 0) = D.size ∧
      E.endpointCount (D.path i).start + 1 = D.endpointCount (D.path i).start ∧
      E.endpointCount (D.path i).walk.snd +
          (if (D.path i).walk.length = 1 then 2 else 0) =
        D.endpointCount (D.path i).walk.snd + 1 ∧
      ∀ w, w ≠ (D.path i).start → w ≠ (D.path i).walk.snd →
        E.endpointCount w = D.endpointCount w := by
  have hne : (D.path i).start ≠ (D.path i).walk.snd :=
    ((D.path i).walk.adj_snd (D.path i).nonempty).ne
  by_cases hone : (D.path i).walk.length = 1
  · have hfinish := (D.path i).snd_eq_finish_iff.mpr hone
    rw [← D.singleCarrier_deletedGraph i hone]
    refine ⟨D.eraseCarrier i, ?_, ?_, ?_, ?_⟩
    · rw [D.eraseCarrier_size, if_pos hone]
      have hi := i.isLt
      omega
    · have h := D.eraseCarrier_endpointCount i (D.path i).start
      simpa [← hfinish, hne.symm] using h
    · have h := D.eraseCarrier_endpointCount i (D.path i).walk.snd
      simp only [← hfinish, if_neg hne, if_true, zero_add] at h
      rw [if_pos hone]
      omega
    · intro w hws hwt
      have h := D.eraseCarrier_endpointCount i w
      simpa [← hfinish, hws.symm, hwt.symm] using h
  · have hpos := SimpleGraph.Walk.not_nil_iff_lt_length.mp (D.path i).nonempty
    have hlong : 1 < (D.path i).walk.length := by omega
    refine ⟨D.trimFirst i hlong, ?_, ?_, ?_, ?_⟩
    · simp [hone]
    · have h := D.trimFirst_endpointCount i hlong (D.path i).start
      simpa [hne.symm] using h
    · have h := D.trimFirst_endpointCount i hlong (D.path i).walk.snd
      simpa [hone, hne] using h
    · intro w hws hwt
      have h := D.trimFirst_endpointCount i hlong w
      simpa [hws.symm, hwt.symm] using h

end Gallai
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Deleting a terminal edge in either orientation

The selected edge, not an assumed first edge, determines the auxiliary graph.
Reversal preserves the input counts. Terminality of the other endpoint
distinguishes the single-edge carrier from the longer terminal carrier.
-/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Delete an edge incident with the initial endpoint of its unique carrier. -/
theorem exists_delete_at_start (D : Decomposition G) (i : Fin D.size) (x y : V)
    (he : s(x, y) ∈ (D.path i).walk.edges) (hs : (D.path i).start = x) :
    ∃ E : Decomposition (G.deleteEdges {s(x, y)}),
      E.size + (if (D.path i).start = y ∨ (D.path i).finish = y then 1 else 0) = D.size ∧
      E.endpointCount x + 1 = D.endpointCount x ∧
      E.endpointCount y + (if (D.path i).start = y ∨ (D.path i).finish = y then 2 else 0) =
        D.endpointCount y + 1 ∧
      ∀ w, w ≠ x → w ≠ y → E.endpointCount w = D.endpointCount w := by
  have hxy : x ≠ y := (show G.Adj x y from (D.path i).walk.edges_subset_edgeSet he).ne
  have hspoke := (D.path i).first_spoke_iff y
  have he' : s((D.path i).start, y) ∈ (D.path i).walk.edges := by
    simpa only [hs] using he
  have hsecond : (D.path i).walk.snd = y := (hspoke.mp he').symm
  have hshort : (D.path i).walk.length = 1 ↔
      (D.path i).start = y ∨ (D.path i).finish = y := by
    simpa only [hsecond, hs, if_false, hxy, false_or, eq_comm] using
      (D.path i).snd_eq_finish_iff.symm
  have hedge : s((D.path i).start, (D.path i).walk.snd) = s(x, y) :=
    congrArg₂ Sym2.mk hs hsecond
  have h := D.exists_delete_first i
  rw [hedge] at h
  simpa only [hshort, hs, hsecond] using h

/-- Delete a chosen terminal edge, including its single-edge-carrier case. -/
theorem exists_delete_terminal (D : Decomposition G) (i : Fin D.size) (x y : V)
    (he : s(x, y) ∈ (D.path i).walk.edges)
    (hx : (D.path i).start = x ∨ (D.path i).finish = x) :
    ∃ E : Decomposition (G.deleteEdges {s(x, y)}),
      E.size + (if (D.path i).start = y ∨ (D.path i).finish = y then 1 else 0) = D.size ∧
      E.endpointCount x + 1 = D.endpointCount x ∧
      E.endpointCount y + (if (D.path i).start = y ∨ (D.path i).finish = y then 2 else 0) =
        D.endpointCount y + 1 ∧
      ∀ w, w ≠ x → w ≠ y → E.endpointCount w = D.endpointCount w := by
  rcases hx with hs | ht
  · exact D.exists_delete_at_start i x y he hs
  · have he' : s(x, y) ∈ (D.reverse.path i).walk.edges := by
      simpa only [reverse, NonemptyPath.reverse_edges, List.mem_reverse] using he
    have h := D.reverse.exists_delete_at_start i x y he' ht
    simp only [reverse_endpointCount, reverse_size] at h
    simpa only [reverse, NonemptyPath.reverse, or_comm] using h

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Splitting one decomposition carrier

Replace a path by its two nonempty pieces. Other carriers may share vertices
with either piece; only unique edge coverage is required and preserved.
-/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

attribute [local simp] Fin.lastCases_castSucc Fin.lastCases_last

def splitFamily (D : Decomposition G) (i : Fin D.size) (v : V)
    (hv : v ∈ (D.path i).walk.support) (hs : (D.path i).start ≠ v)
    (ht : v ≠ (D.path i).finish) : Fin (D.size + 1) → NonemptyPath G :=
  Fin.lastCases ((D.path i).dropFrom v hv ht)
    (fun j => if j = i then (D.path i).takeTo v hv hs else D.path j)

theorem splitFamily_covers (D : Decomposition G) (i : Fin D.size) (v : V)
    (hv : v ∈ (D.path i).walk.support) (hs : (D.path i).start ≠ v)
    (ht : v ≠ (D.path i).finish) :
    ∀ e ∈ G.edgeSet, ∃! j, e ∈ (splitFamily D i v hv hs ht j).walk.edges := by
  intro e he
  obtain ⟨j, hj, huniq⟩ := D.covers e he
  have hleft := (D.path i).walk.edges_takeUntil_subset_edges hv
  have hright := (D.path i).walk.edges_dropUntil_subset_edges hv
  have hdisj := (D.path i).disjoint_prefix_suffix_edges v hv hs ht
  have hself : (splitFamily D i v hv hs ht i.castSucc).walk.edges =
      ((D.path i).takeTo v hv hs).walk.edges :=
    congrArg (fun P : NonemptyPath G => P.walk.edges) (by simp [splitFamily])
  have hlast : (splitFamily D i v hv hs ht (Fin.last D.size)).walk.edges =
      ((D.path i).dropFrom v hv ht).walk.edges :=
    congrArg (fun P : NonemptyPath G => P.walk.edges) (by simp [splitFamily])
  have hother (l : Fin D.size) (hli : l ≠ i) :
      (splitFamily D i v hv hs ht l.castSucc).walk.edges = (D.path l).walk.edges :=
    congrArg (fun P : NonemptyPath G => P.walk.edges) (by simp [splitFamily, hli])
  by_cases hji : j = i
  · subst j
    rw [← (D.path i).prefix_edges_append_suffix_edges v hv hs ht, List.mem_append] at hj
    rcases hj with hj | hj
    · refine ⟨i.castSucc, ?_, ?_⟩
      · change e ∈ (splitFamily D i v hv hs ht i.castSucc).walk.edges
        rw [hself]
        exact hj
      intro k hk
      refine Fin.lastCases ?_ (fun l => ?_) k hk
      · intro heLast
        exact False.elim (hdisj hj (hlast ▸ heLast))
      · intro hl
        by_cases hli : l = i
        · simp [hli]
        · have hold : e ∈ (D.path l).walk.edges := hother l hli ▸ hl
          exact False.elim (hli (huniq l hold))
    · refine ⟨Fin.last D.size, ?_, ?_⟩
      · change e ∈ (splitFamily D i v hv hs ht (Fin.last D.size)).walk.edges
        rw [hlast]
        exact hj
      intro k hk
      refine Fin.lastCases ?_ (fun l => ?_) k hk
      · intro _
        rfl
      · intro hl
        by_cases hli : l = i
        · subst l
          exact False.elim (hdisj (hself ▸ hl) hj)
        · have hold : e ∈ (D.path l).walk.edges := hother l hli ▸ hl
          exact False.elim (hli (huniq l hold))
  · refine ⟨j.castSucc, ?_, ?_⟩
    · change e ∈ (splitFamily D i v hv hs ht j.castSucc).walk.edges
      rw [hother j hji]
      exact hj
    intro k hk
    refine Fin.lastCases ?_ (fun l => ?_) k hk
    · intro heLast
      have hold : e ∈ (D.path i).walk.edges := hright (hlast ▸ heLast)
      exact False.elim (hji (huniq i hold).symm)
    · intro hl
      by_cases hli : l = i
      · subst l
        have hold : e ∈ (D.path i).walk.edges := hleft (hself ▸ hl)
        exact False.elim (hji (huniq i hold).symm)
      · have hold : e ∈ (D.path l).walk.edges := hother l hli ▸ hl
        exact congrArg Fin.castSucc (huniq l hold)

/-- Split an indexed carrier at an internal vertex, keeping all other paths. -/
def splitAt (D : Decomposition G) (i : Fin D.size) (v : V)
    (hv : v ∈ (D.path i).walk.support) (hs : (D.path i).start ≠ v)
    (ht : v ≠ (D.path i).finish) : Decomposition G where
  size := D.size + 1
  path := splitFamily D i v hv hs ht
  covers := splitFamily_covers D i v hv hs ht

/-- Splitting an internal vertex increases the path count by exactly one. -/
@[simp] theorem splitAt_size (D : Decomposition G) (i : Fin D.size) (v : V)
    (hv : v ∈ (D.path i).walk.support) (hs : (D.path i).start ≠ v)
    (ht : v ≠ (D.path i).finish) : (D.splitAt i v hv hs ht).size = D.size + 1 := rfl

/-- A carrier other than the split carrier is preserved verbatim. -/
theorem splitAt_path_of_ne (D : Decomposition G) (i j : Fin D.size) (v : V)
    (hv : v ∈ (D.path i).walk.support) (hs : (D.path i).start ≠ v)
    (ht : v ≠ (D.path i).finish) (hji : j ≠ i) :
    (D.splitAt i v hv hs ht).path j.castSucc = D.path j := by
  simp [splitAt, splitFamily, hji]

/-- Splitting creates two endpoints at the cut and preserves all other counts. -/
theorem splitAt_endpointCount (D : Decomposition G) (i : Fin D.size) (v : V)
    (hv : v ∈ (D.path i).walk.support) (hs : (D.path i).start ≠ v)
    (ht : v ≠ (D.path i).finish) (w : V) :
    (D.splitAt i v hv hs ht).endpointCount w =
      D.endpointCount w + if v = w then 2 else 0 := by
  let ends (P : NonemptyPath G) :=
    (if P.start = w then 1 else 0) + (if P.finish = w then 1 else 0 : ℕ)
  have hsum :
      (∑ j : Fin D.size, (ends (if j = i then (D.path i).takeTo v hv hs else D.path j) +
        if j = i then ends ((D.path i).dropFrom v hv ht) else 0)) =
      ∑ j : Fin D.size, (ends (D.path j) + if j = i then (if v = w then 2 else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simpa [ends] using (D.path i).split_endpoint_contribution v hv hs ht w
    · simp [hji]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  change (∑ j : Fin (D.size + 1), ends (splitFamily D i v hv hs ht j)) = _
  rw [Fin.sum_univ_castSucc]
  simpa only [splitFamily, Fin.lastCases_castSucc, Fin.lastCases_last,
    endpointCount, ends] using hsum

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-!
# Exposing positive even vertices by necessary splits

A positive-degree vertex with no endpoint occurrence lies internally on an
actual carrier. Splitting that carrier costs exactly one path and preserves
all other endpoint counts. Two repairs may act on the same original carrier.
-/

namespace Gallai.Decomposition

universe u

variable {V : Type u} {G : SimpleGraph V} [DecidableEq V]

/-- Zero total endpoint multiplicity rules out either endpoint on every carrier. -/
theorem endpoints_ne_of_count_zero (D : Decomposition G) (v : V)
    (hz : D.endpointCount v = 0) (i : Fin D.size) :
    (D.path i).start ≠ v ∧ (D.path i).finish ≠ v := by
  have hi : (if (D.path i).start = v then 1 else 0) +
      (if (D.path i).finish = v then 1 else 0 : ℕ) = 0 :=
    (Finset.sum_eq_zero_iff.mp hz) i (Finset.mem_univ i)
  constructor
  · intro hs
    simp [hs] at hi
  · intro ht
    simp [ht] at hi

variable [Fintype V] [DecidableRel G.Adj]

/-- Positive degree and zero endpoint count supply a carrier passing internally through the vertex. -/
theorem exists_internal_of_count_zero (D : Decomposition G) (v : V)
    (hp : 0 < G.degree v) (hz : D.endpointCount v = 0) :
    ∃ i : Fin D.size, v ∈ (D.path i).walk.support ∧
      (D.path i).start ≠ v ∧ v ≠ (D.path i).finish := by
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp hp
  obtain ⟨i, hi, _⟩ := D.covers s(v, w) hw
  have hends := D.endpoints_ne_of_count_zero v hz i
  exact ⟨i, (D.path i).walk.fst_mem_support_of_mem_edges hi, hends.1, hends.2.symm⟩

/-- Expose a positive even vertex, paying one path exactly when its endpoint count was zero. -/
theorem exists_expose_even (D : Decomposition G) (v : V)
    (hp : 0 < G.degree v) (he : Even (G.degree v)) :
    ∃ E : Decomposition G,
      E.size = D.size + (if D.endpointCount v = 0 then 1 else 0) ∧
      2 ≤ E.endpointCount v ∧
      ∀ w, w ≠ v → E.endpointCount w = D.endpointCount w := by
  by_cases hz : D.endpointCount v = 0
  · obtain ⟨i, hi, hs, ht⟩ := D.exists_internal_of_count_zero v hp hz
    refine ⟨D.splitAt i v hi hs ht, ?_, ?_, ?_⟩
    · simp [hz]
    · rw [splitAt_endpointCount]
      simp [hz]
    · intro w hw
      rw [splitAt_endpointCount]
      simp [hw.symm]
  · refine ⟨D, by simp [hz], ?_, fun _ _ => rfl⟩
    exact D.two_le_endpointCount_of_even_degree v he (Nat.pos_of_ne_zero hz)

/-- Repair both even vertices with precisely the number of initially missing exposures. -/
theorem exists_expose_two_even (D : Decomposition G) (x y : V) (hxy : x ≠ y)
    (hxp : 0 < G.degree x) (hxe : Even (G.degree x))
    (hyp : 0 < G.degree y) (hye : Even (G.degree y)) :
    ∃ E : Decomposition G,
      E.size = D.size + (if D.endpointCount x = 0 then 1 else 0) +
        (if D.endpointCount y = 0 then 1 else 0) ∧
      2 ≤ E.endpointCount x ∧ 2 ≤ E.endpointCount y ∧
      ∀ w, w ≠ x → w ≠ y → E.endpointCount w = D.endpointCount w := by
  obtain ⟨D₁, hsize₁, hx, hother₁⟩ := D.exists_expose_even x hxp hxe
  obtain ⟨D₂, hsize₂, hy, hother₂⟩ := D₁.exists_expose_even y hyp hye
  refine ⟨D₂, ?_, ?_, hy, ?_⟩
  · rw [hsize₂, hother₁ y hxy.symm, hsize₁]
  · rw [hother₂ x hxy]
    exact hx
  · intro w hwx hwy
    rw [hother₂ w hwy, hother₁ w hwx]

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Absorb a path at an exposed endpoint with exact family accounting -/

namespace Gallai.Decomposition

universe u
variable {V : Type u} [DecidableEq V] {G H : SimpleGraph V}

private def absorbFamily (D : Decomposition G) (P : NonemptyPath H) (i : Fin D.size)
    (hle : G ≤ H) (hj : (D.path i).finish = P.start)
    (hint : ∀ w, w ∈ (D.path i).walk.support → w ∈ P.walk.support → w = P.start)
    (j : Fin D.size) : NonemptyPath H :=
  if j = i then
    ((D.path i).transfer H (fun _ he =>
      SimpleGraph.edgeSet_mono hle ((D.path i).walk.edges_subset_edgeSet he))).append
      P hj (fun w hw hp => (hint w (by simpa using hw) hp).trans hj.symm)
  else (D.path j).transfer H (fun _ he =>
    SimpleGraph.edgeSet_mono hle ((D.path j).walk.edges_subset_edgeSet he))

omit [DecidableEq V] in
private theorem absorbFamily_edges (D : Decomposition G) (P : NonemptyPath H)
    (i : Fin D.size) (hle : G ≤ H) (hj : (D.path i).finish = P.start)
    (hint : ∀ w, w ∈ (D.path i).walk.support → w ∈ P.walk.support → w = P.start)
    (j : Fin D.size) (e : Sym2 V) :
    e ∈ (absorbFamily D P i hle hj hint j).walk.edges ↔
      e ∈ (D.path j).walk.edges ∨ j = i ∧ e ∈ P.walk.edges := by
  unfold absorbFamily
  split_ifs with he
  · subst j
    rw [if_pos rfl]
    simp only [NonemptyPath.append, NonemptyPath.transfer, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_transfer, List.mem_append,
      true_and]
  · rw [if_neg he]
    simp [he]

/-- A terminal carrier can absorb a disjoint-edge path at its sole shared vertex. -/
theorem absorb_at_terminal (D : Decomposition G) (P : NonemptyPath H) (i : Fin D.size)
    (hle : G ≤ H) (hj : (D.path i).finish = P.start)
    (hint : ∀ w, w ∈ (D.path i).walk.support → w ∈ P.walk.support → w = P.start)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdis : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet) :
    ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
      E.endpointCount w + (if P.start = w then 1 else 0) =
        D.endpointCount w + (if P.finish = w then 1 else 0) := by
  classical
  let paths := absorbFamily D P i hle hj hint
  have hcover : ∀ e ∈ H.edgeSet, ∃! j, e ∈ (paths j).walk.edges := by
    intro e he
    rcases (hedges e).mp he with he | he
    · obtain ⟨j, hj', hu⟩ := D.covers e he
      refine ⟨j, (absorbFamily_edges D P i hle hj hint j e).mpr (Or.inl hj'), ?_⟩
      intro k hk
      rcases (absorbFamily_edges D P i hle hj hint k e).mp hk with hk | hk
      · exact hu k hk
      · exact (hdis e hk.2 he).elim
    · refine ⟨i, (absorbFamily_edges D P i hle hj hint i e).mpr (Or.inr ⟨rfl, he⟩), ?_⟩
      intro k hk
      rcases (absorbFamily_edges D P i hle hj hint k e).mp hk with hk | hk
      · exact (hdis e he ((D.path k).walk.edges_subset_edgeSet hk)).elim
      · exact hk.1
  refine ⟨ofFamily paths hcover, by simp, ?_⟩
  intro w
  rw [ofFamily_endpointCount]
  have hrow (j : Fin D.size) :
      ((if (paths j).start = w then 1 else 0) + (if (paths j).finish = w then 1 else 0)) +
        (if j = i then (if P.start = w then 1 else 0) else 0) =
      ((if (D.path j).start = w then 1 else 0) + (if (D.path j).finish = w then 1 else 0)) +
        (if j = i then (if P.finish = w then 1 else 0) else 0 : ℕ) := by
    by_cases hji : j = i
    · subst j
      simp only [paths, absorbFamily, NonemptyPath.append,
        NonemptyPath.transfer, hj, ite_true]
      omega
    · simp [paths, absorbFamily, hji, NonemptyPath.transfer]
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => hrow j)
  simpa [Finset.sum_add_distrib, endpointCount] using hs

/-- Positive endpoint supply selects a carrier automatically, then absorbs the path. -/
theorem absorb_path (D : Decomposition G) (P : NonemptyPath H)
    (hle : G ≤ H) (hpos : 0 < D.endpointCount P.start)
    (hint : ∀ i w, w ∈ (D.path i).walk.support → w ∈ P.walk.support → w = P.start)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdis : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet) :
    ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
      E.endpointCount w + (if P.start = w then 1 else 0) =
        D.endpointCount w + (if P.finish = w then 1 else 0) := by
  classical
  have hex : ∃ i, (D.path i).start = P.start ∨ (D.path i).finish = P.start := by
    by_contra hn
    have hz : D.endpointCount P.start = 0 := by
      unfold endpointCount
      apply Finset.sum_eq_zero
      intro i _
      have hs : (D.path i).start ≠ P.start := fun he => hn ⟨i, Or.inl he⟩
      have ht : (D.path i).finish ≠ P.start := fun he => hn ⟨i, Or.inr he⟩
      simp [hs, ht]
    omega
  obtain ⟨i, hi⟩ := hex
  have hinter (w : V) (hw : w ∈ ((D.orientToward P.start).path i).walk.support)
      (hp : w ∈ P.walk.support) : w = P.start :=
    hint i w (((D.path i).mem_toward_support P.start w).mp hw) hp
  obtain ⟨E, hs, hv⟩ := (D.orientToward P.start).absorb_at_terminal P i hle
    (D.orientToward_terminal P.start i hi) hinter hedges hdis
  refine ⟨E, hs, ?_⟩
  intro w
  simpa only [orientToward_endpointCount] using hv w

/-- Two arms consume two endpoints without increasing the path count.
The second arm's vertices away from the joint are isolated in the intermediate
graph, so its compatibility is derived for the actual first output. -/
theorem absorb_two_arms {K : SimpleGraph V} (D : Decomposition G)
    (P : NonemptyPath H) (Q : NonemptyPath K)
    (hj : Q.start = P.start) (hreserve : 2 ≤ D.endpointCount P.start)
    (hGH : G ≤ H) (hHK : H ≤ K)
    (hint : ∀ i w, w ∈ (D.path i).walk.support → w ∈ P.walk.support → w = P.start)
    (hP : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdP : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet)
    (hQ : ∀ e, e ∈ K.edgeSet ↔ e ∈ H.edgeSet ∨ e ∈ Q.walk.edges)
    (hdQ : ∀ e ∈ Q.walk.edges, e ∉ H.edgeSet)
    (hiso : ∀ w ∈ Q.walk.support, w ≠ Q.start → ∀ v, ¬ H.Adj w v) :
    ∃ E : Decomposition K, E.size = D.size ∧ ∀ w,
      E.endpointCount w + 2 * (if P.start = w then 1 else 0) =
        D.endpointCount w + (if P.finish = w then 1 else 0) +
          (if Q.finish = w then 1 else 0) := by
  obtain ⟨E, hs, hv⟩ := D.absorb_path P hGH (by omega) hint hP hdP
  have hpos : 0 < E.endpointCount Q.start := by
    have h := hv P.start
    simp only [ite_true] at h
    rw [hj]
    omega
  have hinter : ∀ i w, w ∈ (E.path i).walk.support →
      w ∈ Q.walk.support → w = Q.start := by
    intro i w hw hq
    by_contra hn
    exact (E.path i).notMem_support_of_isolated w (hiso w hq hn) hw
  obtain ⟨F, ht, hw⟩ := E.absorb_path Q hHK hpos hinter hQ hdQ
  refine ⟨F, ht.trans hs, ?_⟩
  intro w
  have h₁ := hv w
  have h₂ := hw w
  rw [hj] at h₂
  omega

/-- An internally attached simple path is absorbed within the original budget.
All vertices of the attached path other than its joint are isolated in the
old graph. The intermediate graph and both carriers are constructed here. -/
theorem absorb_internal_path_endpoints (D : Decomposition G) (P : NonemptyPath H)
    (v : V) (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish)
    (hreserve : 2 ≤ D.endpointCount v) (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdis : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet)
    (hiso : ∀ w ∈ P.walk.support, w ≠ v → ∀ z, ¬ G.Adj w z) :
    ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
      E.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + (if P.start = w then 1 else 0) +
          (if P.finish = w then 1 else 0) := by
  classical
  let L := (P.takeTo v hv hs).reverse
  let R := P.dropFrom v hv ht
  let J := G ⊔ L.walk.toSubgraph.spanningCoe
  have hJL : ∀ e, e ∈ J.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ L.walk.edges := by
    intro e
    simp only [J, SimpleGraph.edgeSet_sup, Set.mem_union,
      SimpleGraph.Subgraph.edgeSet_spanningCoe, SimpleGraph.Walk.mem_edges_toSubgraph]
  have hLsub : ∀ w ∈ L.walk.support, w ∈ P.walk.support := by
    intro w hw
    have hw' : w ∈ (P.walk.takeUntil v hv).support := by
      simpa [L, NonemptyPath.reverse, NonemptyPath.takeTo] using hw
    exact P.walk.support_takeUntil_subset_support hv hw'
  have hRsub : ∀ w ∈ R.walk.support, w ∈ P.walk.support :=
    fun _ hw => P.walk.support_dropUntil_subset_support hv hw
  have hparts (e : Sym2 V) : e ∈ P.walk.edges ↔
      e ∈ L.walk.edges ∨ e ∈ R.walk.edges := by
    rw [← P.prefix_edges_append_suffix_edges v hv hs ht]
    simp [L, R]
  have hLR : ∀ e ∈ R.walk.edges, e ∉ L.walk.edges := by
    intro e he hr
    have hr' : e ∈ (P.takeTo v hv hs).walk.edges := by simpa [L] using hr
    exact (P.disjoint_prefix_suffix_edges v hv hs ht) hr' he
  have hJH : J ≤ H := sup_le hle L.walk.toSubgraph.spanningCoe_le
  let L' := L.transfer J (fun e he => (hJL e).mpr (Or.inr he))
  have hinter : ∀ i w, w ∈ (D.path i).walk.support →
      w ∈ L'.walk.support → w = L'.start := by
    intro i w hw hl
    change w = v
    by_contra hn
    have hl' : w ∈ L.walk.support := by simpa [L'] using hl
    exact (D.path i).notMem_support_of_isolated w (hiso w (hLsub w hl') hn) hw
  have hsecond : ∀ w ∈ R.walk.support, w ≠ R.start → ∀ z, ¬ J.Adj w z := by
    intro w hw hn z hadj
    rcases hadj with hg | hl
    · exact hiso w (hRsub w hw) hn z hg
    · have hwl : w ∈ L.walk.support :=
        L.walk.mem_verts_toSubgraph.mp (L.walk.toSubgraph.edge_vert hl)
      have hwl' : w ∈ (P.takeTo v hv hs).walk.support := by
        simpa [L, NonemptyPath.reverse] using hwl
      exact hn ((P.mem_prefix_support_and_suffix_support_iff v hv hs ht w).mp ⟨hwl', hw⟩)
  obtain ⟨E, hsize, hends⟩ := D.absorb_two_arms L' R rfl hreserve le_sup_left hJH
    hinter (by simpa [L'] using hJL)
    (by intro e he; exact hdis e ((hparts e).mpr (Or.inl (by simpa [L'] using he))))
    (by intro e; rw [hedges, hJL, hparts]; tauto)
    (by
      intro e he hj
      rcases (hJL e).mp hj with hg | hl
      · exact hdis e ((hparts e).mpr (Or.inr he)) hg
      · exact hLR e he hl)
    hsecond
  refine ⟨E, hsize, ?_⟩
  intro w
  simpa only [L', L, R, NonemptyPath.transfer, NonemptyPath.reverse,
    NonemptyPath.takeTo, NonemptyPath.dropFrom] using hends w

/-- The count-only form of internal attached-path absorption. -/
theorem absorb_internal_path (D : Decomposition G) (P : NonemptyPath H)
    (v : V) (hv : v ∈ P.walk.support) (hs : P.start ≠ v) (ht : v ≠ P.finish)
    (hreserve : 2 ≤ D.endpointCount v) (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdis : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet)
    (hiso : ∀ w ∈ P.walk.support, w ≠ v → ∀ z, ¬ G.Adj w z) :
    ∃ E : Decomposition H, E.size = D.size := by
  obtain ⟨E, hsize, _⟩ := D.absorb_internal_path_endpoints P v hv hs ht
    hreserve hle hedges hdis hiso
  exact ⟨E, hsize⟩

/-- A nonempty attached path is absorbed at any supported attachment vertex.
The endpoint cases require only one arm; the internal case uses both. -/
theorem absorb_attached_path_endpoints (D : Decomposition G) (P : NonemptyPath H)
    (v : V) (hv : v ∈ P.walk.support) (hreserve : 2 ≤ D.endpointCount v)
    (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdis : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet)
    (hiso : ∀ w ∈ P.walk.support, w ≠ v → ∀ z, ¬ G.Adj w z) :
    ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
      E.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + (if P.start = w then 1 else 0) +
          (if P.finish = w then 1 else 0) := by
  have terminal (Q : NonemptyPath H) (hq : Q.start = v)
      (hqe : ∀ e, e ∈ Q.walk.edges ↔ e ∈ P.walk.edges)
      (hqs : ∀ w, w ∈ Q.walk.support ↔ w ∈ P.walk.support) :
      ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
        E.endpointCount w + 2 * (if v = w then 1 else 0) =
          D.endpointCount w + (if Q.start = w then 1 else 0) +
            (if Q.finish = w then 1 else 0) := by
    have hint : ∀ i w, w ∈ (D.path i).walk.support →
        w ∈ Q.walk.support → w = Q.start := by
      intro i w hw hq'
      rw [hq]
      by_contra hn
      exact (D.path i).notMem_support_of_isolated w
        (hiso w ((hqs w).mp hq') hn) hw
    obtain ⟨E, hs, he⟩ := D.absorb_path Q hle (by rw [hq]; omega) hint
      (by intro e; rw [hedges, hqe])
      (fun e he => hdis e ((hqe e).mp he))
    refine ⟨E, hs, ?_⟩
    intro w
    have h := he w
    simp only [hq] at h ⊢
    omega
  by_cases hs : P.start = v
  · exact terminal P hs (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  by_cases ht : v = P.finish
  · obtain ⟨E, hsize, he⟩ := terminal P.reverse ht.symm
      (by intro e; simp) (by intro w; simp [NonemptyPath.reverse])
    refine ⟨E, hsize, ?_⟩
    intro w
    have h : E.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + (if P.finish = w then 1 else 0) +
          (if P.start = w then 1 else 0) := he w
    calc
      _ = D.endpointCount w + (if P.finish = w then 1 else 0) +
          (if P.start = w then 1 else 0) := h
      _ = _ := by omega
  exact D.absorb_internal_path_endpoints P v hv hs ht hreserve hle hedges hdis hiso

/-- Count-only attached-path absorption, retaining its original interface. -/
theorem absorb_attached_path (D : Decomposition G) (P : NonemptyPath H)
    (v : V) (hv : v ∈ P.walk.support) (hreserve : 2 ≤ D.endpointCount v)
    (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ P.walk.edges)
    (hdis : ∀ e ∈ P.walk.edges, e ∉ G.edgeSet)
    (hiso : ∀ w ∈ P.walk.support, w ≠ v → ∀ z, ¬ G.Adj w z) :
    ∃ E : Decomposition H, E.size = D.size := by
  obtain ⟨E, hs, _⟩ := D.absorb_attached_path_endpoints P v hv hreserve
    hle hedges hdis hiso
  exact ⟨E, hs⟩

/-- Attached-path absorption also permits a trivial path, which adds no edges. -/
theorem absorb_attached_walk_endpoints {a b : V} (D : Decomposition G) (p : H.Walk a b)
    (hp : p.IsPath) (v : V) (hv : v ∈ p.support)
    (hreserve : 2 ≤ D.endpointCount v) (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ p.edges)
    (hdis : ∀ e ∈ p.edges, e ∉ G.edgeSet)
    (hiso : ∀ w ∈ p.support, w ≠ v → ∀ z, ¬ G.Adj w z) :
    ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
      E.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + (if a = w then 1 else 0) +
          (if b = w then 1 else 0) := by
  by_cases hn : p.Nil
  · cases p with
    | nil =>
      have hEq : H = G := by
        apply SimpleGraph.edgeSet_injective
        ext e
        simpa using hedges e
      subst H
      have hva : v = a := by simpa using hv
      refine ⟨D, rfl, ?_⟩
      intro w
      rw [hva]
      omega
    | cons h p => exact (SimpleGraph.Walk.not_nil_cons hn).elim
  · exact D.absorb_attached_path_endpoints ⟨a, b, p, hp, hn⟩ v hv hreserve
      hle hedges hdis hiso

/-- Count-only absorption including trivial attached walks. -/
theorem absorb_attached_walk {a b : V} (D : Decomposition G) (p : H.Walk a b)
    (hp : p.IsPath) (v : V) (hv : v ∈ p.support)
    (hreserve : 2 ≤ D.endpointCount v) (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ p.edges)
    (hdis : ∀ e ∈ p.edges, e ∉ G.edgeSet)
    (hiso : ∀ w ∈ p.support, w ≠ v → ∀ z, ¬ G.Adj w z) :
    ∃ E : Decomposition H, E.size = D.size := by
  obtain ⟨E, hs, _⟩ := D.absorb_attached_walk_endpoints p hp v hv hreserve
    hle hedges hdis hiso
  exact ⟨E, hs⟩

/-- A literal single-vertex intersection derives edge disjointness and isolation. -/
theorem absorb_walk_of_vertex_intersection_endpoints {a b : V} (D : Decomposition G)
    (p : H.Walk a b) (hp : p.IsPath) (v : V) (hv : v ∈ p.support)
    (hreserve : 2 ≤ D.endpointCount v) (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ p.edges)
    (hmeet : ∀ w ∈ p.support, (∃ z, G.Adj w z) → w = v) :
    ∃ E : Decomposition H, E.size = D.size ∧ ∀ w,
      E.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + (if a = w then 1 else 0) +
          (if b = w then 1 else 0) := by
  apply D.absorb_attached_walk_endpoints p hp v hv hreserve hle hedges
  · intro e
    induction e using Sym2.inductionOn with
    | hf a b =>
      intro he hg
      have hab : G.Adj a b := hg
      have ha := hmeet a (p.fst_mem_support_of_mem_edges he) ⟨b, hab⟩
      have hb := hmeet b (p.snd_mem_support_of_mem_edges he) ⟨a, hab.symm⟩
      exact hab.ne (ha.trans hb.symm)
  · intro w hw hn z hz
    exact hn (hmeet w hw ⟨z, hz⟩)

/-- Count-only form of absorption at a literal single-vertex intersection. -/
theorem absorb_walk_of_vertex_intersection {a b : V} (D : Decomposition G)
    (p : H.Walk a b) (hp : p.IsPath) (v : V) (hv : v ∈ p.support)
    (hreserve : 2 ≤ D.endpointCount v) (hle : G ≤ H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ p.edges)
    (hmeet : ∀ w ∈ p.support, (∃ z, G.Adj w z) → w = v) :
    ∃ E : Decomposition H, E.size = D.size := by
  obtain ⟨E, hs, _⟩ := D.absorb_walk_of_vertex_intersection_endpoints p hp v hv
    hreserve hle hedges hmeet
  exact ⟨E, hs⟩

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Exact union of edge-disjoint decomposition families -/

namespace Gallai.Decomposition

universe u
variable {V : Type u} {G H : SimpleGraph V}

private def unionFamily (D : Decomposition G) (E : Decomposition H) :
    Fin D.size ⊕ Fin E.size → NonemptyPath (G ⊔ H)
  | Sum.inl i => (D.path i).transfer _ (fun _ he =>
      SimpleGraph.edgeSet_mono le_sup_left ((D.path i).walk.edges_subset_edgeSet he))
  | Sum.inr i => (E.path i).transfer _ (fun _ he =>
      SimpleGraph.edgeSet_mono le_sup_right ((E.path i).walk.edges_subset_edgeSet he))

/-- Edge-disjoint families have additive path counts and endpoint multiplicities. -/
theorem union_disjoint_endpoints [DecidableEq V] (D : Decomposition G) (E : Decomposition H)
    (hdis : Disjoint G.edgeSet H.edgeSet) :
    ∃ F : Decomposition (G ⊔ H), F.size = D.size + E.size ∧
      ∀ w, F.endpointCount w = D.endpointCount w + E.endpointCount w := by
  classical
  have hcover : ∀ e ∈ (G ⊔ H).edgeSet, ∃! j, e ∈ (unionFamily D E j).walk.edges := by
    intro e he
    rw [SimpleGraph.edgeSet_sup] at he
    rcases he with hg | hh
    · obtain ⟨i, hi, hu⟩ := D.covers e hg
      refine ⟨Sum.inl i, by simpa [unionFamily] using hi, ?_⟩
      intro j hj
      cases j with
      | inl j => exact congrArg Sum.inl (hu j (by simpa [unionFamily] using hj))
      | inr j =>
        have he' : e ∈ (E.path j).walk.edges := by simpa [unionFamily] using hj
        exact (Set.disjoint_left.mp hdis hg ((E.path j).walk.edges_subset_edgeSet he')).elim
    · obtain ⟨i, hi, hu⟩ := E.covers e hh
      refine ⟨Sum.inr i, by simpa [unionFamily] using hi, ?_⟩
      intro j hj
      cases j with
      | inr j => exact congrArg Sum.inr (hu j (by simpa [unionFamily] using hj))
      | inl j =>
        have he' : e ∈ (D.path j).walk.edges := by simpa [unionFamily] using hj
        exact (Set.disjoint_left.mp hdis ((D.path j).walk.edges_subset_edgeSet he') hh).elim
  refine ⟨ofFamily (unionFamily D E) hcover, by simp, ?_⟩
  intro w
  rw [ofFamily_endpointCount, Fintype.sum_sum_type]
  rfl

/-- Edge-disjoint decompositions combine with exactly additive path count. -/
theorem union_disjoint (D : Decomposition G) (E : Decomposition H)
    (hdis : Disjoint G.edgeSet H.edgeSet) :
    ∃ F : Decomposition (G ⊔ H), F.size = D.size + E.size := by
  classical
  obtain ⟨F, hs, _⟩ := D.union_disjoint_endpoints E hdis
  exact ⟨F, hs⟩

/-- Replace one remainder carrier by a decomposition of it together with an
edge-disjoint attached graph. Untouched carriers are retained exactly once. -/
theorem replace_carrier_union {K : SimpleGraph V} (D : Decomposition G)
    (i : Fin D.size) (E : Decomposition H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ K.edgeSet ∨ e ∈ (D.path i).walk.edges)
    (hdis : Disjoint K.edgeSet G.edgeSet) :
    ∃ F : Decomposition (K ⊔ G), F.size = E.size + D.size - 1 := by
  classical
  let R := G.deleteEdges {e | e ∈ (D.path i).walk.edges}
  have hdr : Disjoint H.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he hr
    have hr' : e ∈ G.edgeSet ∧ e ∉ (D.path i).walk.edges := by
      simpa [R, SimpleGraph.edgeSet_deleteEdges] using hr
    rcases (hedges e).mp he with hk | hp
    · exact Set.disjoint_left.mp hdis hk hr'.1
    · exact hr'.2 hp
  obtain ⟨F, hs⟩ := E.union_disjoint (D.eraseCarrier i) hdr
  have hgraph : H ⊔ R = K ⊔ G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    simp only [SimpleGraph.edgeSet_sup, Set.mem_union]
    rw [hedges]
    have hr : e ∈ R.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ (D.path i).walk.edges := by
      simp [R, SimpleGraph.edgeSet_deleteEdges]
    rw [hr]
    have hp : e ∈ (D.path i).walk.edges → e ∈ G.edgeSet :=
      fun he => (D.path i).walk.edges_subset_edgeSet he
    tauto
  have hs' : F.size = E.size + D.size - 1 := by
    rw [eraseCarrier_size] at hs
    have hi := i.isLt
    omega
  have castSize {L M : SimpleGraph V} (h : L = M) (B : Decomposition L) :
      (h ▸ B).size = B.size := by subst M; rfl
  exact ⟨hgraph ▸ F, (castSize hgraph F).trans hs'⟩

/-- Replace a carrier by an exact endpoint-preserving reconstruction of that
carrier together with an edge-disjoint attached graph.  Unlike the count-only
consumer above, this interface retains every endpoint multiplicity of the
original decomposition. -/
theorem replace_carrier_union_endpoints [DecidableEq V] {K : SimpleGraph V} (D : Decomposition G)
    (i : Fin D.size) (E : Decomposition H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ K.edgeSet ∨ e ∈ (D.path i).walk.edges)
    (hdis : Disjoint K.edgeSet G.edgeSet)
    (hend : ∀ w, E.endpointCount w =
      (if (D.path i).start = w then 1 else 0) +
        (if (D.path i).finish = w then 1 else 0)) :
    ∃ F : Decomposition (K ⊔ G), F.size = E.size + D.size - 1 ∧
      ∀ w, F.endpointCount w = D.endpointCount w := by
  classical
  let R := G.deleteEdges {e | e ∈ (D.path i).walk.edges}
  have hdr : Disjoint H.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he hr
    have hr' : e ∈ G.edgeSet ∧ e ∉ (D.path i).walk.edges := by
      simpa [R, SimpleGraph.edgeSet_deleteEdges] using hr
    rcases (hedges e).mp he with hk | hp
    · exact Set.disjoint_left.mp hdis hk hr'.1
    · exact hr'.2 hp
  obtain ⟨F, hs, hends⟩ := E.union_disjoint_endpoints (D.eraseCarrier i) hdr
  have hgraph : H ⊔ R = K ⊔ G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    simp only [SimpleGraph.edgeSet_sup, Set.mem_union]
    rw [hedges]
    have hr : e ∈ R.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ (D.path i).walk.edges := by
      simp [R, SimpleGraph.edgeSet_deleteEdges]
    rw [hr]
    have hp : e ∈ (D.path i).walk.edges → e ∈ G.edgeSet :=
      fun he => (D.path i).walk.edges_subset_edgeSet he
    tauto
  have hs' : F.size = E.size + D.size - 1 := by
    rw [eraseCarrier_size] at hs
    have hi := i.isLt
    omega
  have castSize {L M : SimpleGraph V} (h : L = M) (P : Decomposition L) :
      (h ▸ P).size = P.size := by subst M; rfl
  have castEnds {L M : SimpleGraph V} (h : L = M) (P : Decomposition L) (w : V) :
      (h ▸ P).endpointCount w = P.endpointCount w := by subst M; rfl
  refine ⟨hgraph ▸ F, (castSize hgraph F).trans hs', ?_⟩
  intro w
  rw [castEnds hgraph F w, hends]
  have herase := D.eraseCarrier_endpointCount i w
  rw [hend w]
  omega

/-- The one-vertex form of endpoint-preserving carrier replacement.  It is
the useful form when an attached configuration is known to preserve just a
designated endpoint reserve rather than the whole endpoint vector. -/
theorem replace_carrier_union_endpoint [DecidableEq V] {K : SimpleGraph V}
    (D : Decomposition G) (i : Fin D.size) (E : Decomposition H)
    (hedges : ∀ e, e ∈ H.edgeSet ↔ e ∈ K.edgeSet ∨ e ∈ (D.path i).walk.edges)
    (hdis : Disjoint K.edgeSet G.edgeSet) (w : V)
    (hend : E.endpointCount w =
      (if (D.path i).start = w then 1 else 0) +
        (if (D.path i).finish = w then 1 else 0)) :
    ∃ F : Decomposition (K ⊔ G), F.size = E.size + D.size - 1 ∧
      F.endpointCount w = D.endpointCount w := by
  classical
  let R := G.deleteEdges {e | e ∈ (D.path i).walk.edges}
  have hdr : Disjoint H.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e he hr
    have hr' : e ∈ G.edgeSet ∧ e ∉ (D.path i).walk.edges := by
      simpa [R, SimpleGraph.edgeSet_deleteEdges] using hr
    rcases (hedges e).mp he with hk | hp
    · exact Set.disjoint_left.mp hdis hk hr'.1
    · exact hr'.2 hp
  obtain ⟨F, hs, hends⟩ := E.union_disjoint_endpoints (D.eraseCarrier i) hdr
  have hgraph : H ⊔ R = K ⊔ G := by
    apply SimpleGraph.edgeSet_injective
    ext e
    simp only [SimpleGraph.edgeSet_sup, Set.mem_union]
    rw [hedges]
    have hr : e ∈ R.edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ (D.path i).walk.edges := by
      simp [R, SimpleGraph.edgeSet_deleteEdges]
    rw [hr]
    have hp : e ∈ (D.path i).walk.edges → e ∈ G.edgeSet :=
      fun he => (D.path i).walk.edges_subset_edgeSet he
    tauto
  have hs' : F.size = E.size + D.size - 1 := by
    rw [eraseCarrier_size] at hs
    have hi := i.isLt
    omega
  have castSize {L M : SimpleGraph V} (h : L = M) (P : Decomposition L) :
      (h ▸ P).size = P.size := by subst M; rfl
  have castEnd {L M : SimpleGraph V} (h : L = M) (P : Decomposition L) :
      (h ▸ P).endpointCount w = P.endpointCount w := by subst M; rfl
  refine ⟨hgraph ▸ F, (castSize hgraph F).trans hs', ?_⟩
  rw [castEnd hgraph F, hends, hend]
  have herase := D.eraseCarrier_endpointCount i w
  omega

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Endpoint-preserving gluing across a single vertex

Joining one exposed carrier from each side saves one path and consumes exactly
two endpoints at the joint. This is the odd split-degree case in the
one-exception theorem's cut-vertex induction.
-/

namespace Gallai.Decomposition

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V}

/-- Positive endpoint count supplies an actual terminal carrier. -/
theorem exists_terminal_of_pos (D : Decomposition G) (v : V)
    (hv : 0 < D.endpointCount v) :
    ∃ i : Fin D.size, (D.path i).start = v ∨ (D.path i).finish = v := by
  have hc : 0 < (D.terminalCarriers v).card := by
    simpa only [D.card_terminalCarriers] using hv
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- One join across a single-vertex intersection saves exactly one path and
preserves every off-joint endpoint multiplicity. Both input carriers are
nonempty; single-edge carriers require no special convention. -/
theorem single_merge_endpoints (D : Decomposition G) (E : Decomposition H) (v : V)
    (hD : 0 < D.endpointCount v) (hE : 0 < E.endpointCount v)
    (hmeet : ∀ w, (∃ a, G.Adj w a) → (∃ b, H.Adj w b) → w = v) :
    ∃ F : Decomposition (G ⊔ H), F.size + 1 = D.size + E.size ∧
      ∀ w, F.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + E.endpointCount w := by
  classical
  obtain ⟨i, hi⟩ := E.exists_terminal_of_pos v hE
  let E' := E.orientToward v
  let Q := (E'.path i).reverse
  have hq : Q.start = v := E.orientToward_terminal v i hi
  let J := G ⊔ Q.walk.toSubgraph.spanningCoe
  let R := H.deleteEdges {e | e ∈ (E'.path i).walk.edges}
  have hd : Disjoint G.edgeSet H.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | hf a b =>
      intro hg hh
      have ha : G.Adj a b := hg
      have hb : H.Adj a b := hh
      exact ha.ne ((hmeet a ⟨b, ha⟩ ⟨b, hb⟩).trans
        (hmeet b ⟨a, ha.symm⟩ ⟨a, hb.symm⟩).symm)
  have hJ (e : Sym2 V) : e ∈ J.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ Q.walk.edges := by
    simp only [J, SimpleGraph.edgeSet_sup, Set.mem_union,
      SimpleGraph.Subgraph.edgeSet_spanningCoe, SimpleGraph.Walk.mem_edges_toSubgraph]
  let Q' := Q.transfer J (fun e he => (hJ e).mpr (Or.inr he))
  obtain ⟨B, hsB, heB⟩ := D.absorb_path Q' le_sup_left
    (by simpa only [Q', NonemptyPath.transfer, hq] using hD)
    (by
      intro j w hw hq'
      have hwQ : w ∈ Q.walk.support := by simpa [Q'] using hq'
      obtain ⟨a, _, ha⟩ := SimpleGraph.adj_of_mem_walk_support
        (D.path j).walk (D.path j).nonempty hw
      obtain ⟨b, _, hb⟩ := SimpleGraph.adj_of_mem_walk_support Q.walk Q.nonempty hwQ
      exact (hmeet w ⟨a, ha⟩ ⟨b, hb⟩).trans hq.symm)
    (by intro e; simpa [Q'] using hJ e)
    (by
      intro e he hg
      have heQ : e ∈ Q.walk.edges := by simpa [Q'] using he
      exact Set.disjoint_left.mp hd hg (Q.walk.edges_subset_edgeSet heQ))
  have hJR : Disjoint J.edgeSet R.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e hj hr
    have hr' : e ∈ H.edgeSet ∧ e ∉ (E'.path i).walk.edges := by
      simpa [R, SimpleGraph.edgeSet_deleteEdges] using hr
    rcases (hJ e).mp hj with hg | hq'
    · exact Set.disjoint_left.mp hd hg hr'.1
    · exact hr'.2 (by simpa [Q] using hq')
  obtain ⟨F, hsF, heF⟩ := B.union_disjoint_endpoints (E'.eraseCarrier i) hJR
  have hgraph : J ⊔ R = G ⊔ H := by
    apply SimpleGraph.edgeSet_injective
    ext e
    simp only [SimpleGraph.edgeSet_sup, Set.mem_union]
    rw [hJ]
    have hr : e ∈ R.edgeSet ↔ e ∈ H.edgeSet ∧ e ∉ Q.walk.edges := by
      simp [R, SimpleGraph.edgeSet_deleteEdges, Q]
    rw [hr]
    have hp := Q.walk.edges_subset_edgeSet (e := e)
    tauto
  have hs : F.size + 1 = D.size + E.size := by
    have hsR : (E'.eraseCarrier i).size = E.size - 1 := E'.eraseCarrier_size i
    have hi' := i.isLt
    omega
  have he (w : V) : F.endpointCount w + 2 * (if v = w then 1 else 0) =
      D.endpointCount w + E.endpointCount w := by
    have hb := heB w
    have hr := E'.eraseCarrier_endpointCount i w
    have hf := heF w
    have hend : (E'.path i).finish = v := hq
    simp only [Q', NonemptyPath.transfer, Q, NonemptyPath.reverse, hend] at hb
    simp only [hend] at hr
    have heE : E'.endpointCount w = E.endpointCount w :=
      E.orientToward_endpointCount v w
    omega
  have hout : ∃ F : Decomposition (J ⊔ R), F.size + 1 = D.size + E.size ∧
      ∀ w, F.endpointCount w + 2 * (if v = w then 1 else 0) =
        D.endpointCount w + E.endpointCount w := ⟨F, hs, he⟩
  rw [hgraph] at hout
  exact hout

end Gallai.Decomposition
end

section
/-
Copyright (c) 2026 Idris Ali Shaik.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik (with Codex assistance)
-/



/-! # Returning across a terminal pendant edge

The fresh pendant edge can be deleted at no path-count cost when its carrier
is terminal at the new leaf.  The result is first the old graph image with an
isolated sum vertex, then the exact original graph after removing that vertex.
The terminality premise is intentionally explicit: source-specific restoration
arguments must establish it on their actual returned decomposition.
-/

namespace Gallai

universe u

variable {V : Type u} [DecidableEq V]

/-- In every decomposition of the pendant extension, the unique fresh-leaf
edge lies terminally on one of its carriers.  Endpoint positivity supplies a
terminal carrier at the odd fresh leaf; its unique graph neighbour identifies
the edge on that carrier. -/
theorem Decomposition.exists_terminal_pendant_carrier [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V)
    (D : Decomposition (pendantExtension G h)) :
    ∃ i : Fin D.size,
      s((.inr () : V ⊕ Unit), .inl h) ∈ (D.path i).walk.edges ∧
      ((D.path i).start = (.inr () : V ⊕ Unit) ∨
        (D.path i).finish = (.inr () : V ⊕ Unit)) := by
  have hpos : 0 < D.endpointCount (.inr () : V ⊕ Unit) :=
    D.endpointCount_pos_of_odd_degree (.inr ()) (pendantExtension_odd_new G h)
  obtain ⟨i, hi⟩ := D.exists_terminal_of_pos (.inr ()) hpos
  refine ⟨i, ?_, hi⟩
  rcases hi with hs | hf
  · have hadj : (pendantExtension G h).Adj (.inr ()) (D.path i).walk.snd := by
      simpa only [hs] using (D.path i).walk.adj_snd (D.path i).nonempty
    have hsnd : (D.path i).walk.snd = (.inl h : V ⊕ Unit) :=
      (pendantExtension_adj_new G h _).mp hadj
    have hmem : s((D.path i).start, (.inl h : V ⊕ Unit)) ∈ (D.path i).walk.edges :=
      ((D.path i).first_spoke_iff (.inl h)).mpr hsnd.symm
    simpa only [hs] using hmem
  · have hadj : (pendantExtension G h).Adj (.inr ())
      ((D.path i).reverse.walk.snd) := by
      simpa only [NonemptyPath.reverse, hf] using
        (D.path i).reverse.walk.adj_snd (D.path i).reverse.nonempty
    have hsnd : (D.path i).reverse.walk.snd = (.inl h : V ⊕ Unit) :=
      (pendantExtension_adj_new G h _).mp hadj
    have hmem : s((D.path i).finish, (.inl h : V ⊕ Unit)) ∈ (D.path i).walk.edges :=
      ((D.path i).last_spoke_iff (.inl h)).mpr hsnd.symm
    simpa only [hf] using hmem

/-- A decomposition of a pendant extension returns to the old graph at no
path-count cost whenever the pendant edge is terminal at its fresh leaf.
The endpoint formula records the only possible loss at the old attachment;
all other old endpoint counts are preserved. -/
theorem Decomposition.return_terminal_pendant
    (G : SimpleGraph V) (h : V)
    (D : Decomposition (pendantExtension G h)) (i : Fin D.size)
    (he : s((.inr () : V ⊕ Unit), .inl h) ∈ (D.path i).walk.edges)
    (hterminal : (D.path i).start = (.inr () : V ⊕ Unit) ∨
      (D.path i).finish = (.inr () : V ⊕ Unit)) :
    ∃ E : Decomposition G,
      E.size ≤ D.size ∧
      E.endpointCount h +
          (if (D.path i).start = (.inl h : V ⊕ Unit) ∨
              (D.path i).finish = (.inl h : V ⊕ Unit) then 2 else 0) =
        D.endpointCount (.inl h) + 1 ∧
      ∀ v, v ≠ h → E.endpointCount v = D.endpointCount (.inl v) := by
  obtain ⟨R, hsize, _, hh, hother⟩ :=
    D.exists_delete_terminal i (.inr ()) (.inl h) he hterminal
  have hedge : s((.inr () : V ⊕ Unit), .inl h) =
      s((.inl h : V ⊕ Unit), .inr ()) := Sym2.eq_swap
  have hgraph : (pendantExtension G h).deleteEdges
      {s((.inr () : V ⊕ Unit), .inl h)} =
      G.map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
    rw [hedge, pendantExtension_delete_pendant]
  have castSize {L M : SimpleGraph (V ⊕ Unit)} (e : L = M)
      (P : Decomposition L) : (e ▸ P).size = P.size := by
    subst M
    rfl
  have castEnds {L M : SimpleGraph (V ⊕ Unit)} (e : L = M)
      (P : Decomposition L) (v : V ⊕ Unit) :
      (e ▸ P).endpointCount v = P.endpointCount v := by
    subst M
    rfl
  let R' : Decomposition (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)) := hgraph ▸ R
  have hsize' : R'.size +
      (if (D.path i).start = (.inl h : V ⊕ Unit) ∨
          (D.path i).finish = (.inl h : V ⊕ Unit) then 1 else 0) = D.size := by
    rw [show R'.size = R.size by exact castSize hgraph R]
    exact hsize
  have hh' : R'.endpointCount (.inl h) +
      (if (D.path i).start = (.inl h : V ⊕ Unit) ∨
          (D.path i).finish = (.inl h : V ⊕ Unit) then 2 else 0) =
        D.endpointCount (.inl h) + 1 := by
    rw [show R'.endpointCount (.inl h) = R.endpointCount (.inl h) by
      exact castEnds hgraph R (.inl h)]
    exact hh
  have hother' : ∀ w : V ⊕ Unit, w ≠ .inr () → w ≠ .inl h →
      R'.endpointCount w = D.endpointCount w := by
    intro w hwNew hwH
    rw [show R'.endpointCount w = R.endpointCount w by exact castEnds hgraph R w]
    exact hother w hwNew hwH
  obtain ⟨E, hEsize, hEends⟩ := R'.remove_new_vertex G
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hEsize]
    exact Nat.le_of_add_right_le hsize'.le
  · rw [hEends h]
    exact hh'
  · intro v hv
    rw [hEends v]
    exact hother' (.inl v) (by simp) (by simpa using hv)

/-- The fresh pendant can always be removed from a decomposition of its own
extension.  This merely combines degree-one terminality with the exact return
accounting above; reconstruction schedules may use it after any operation
that restores the old graph while retaining the fresh leaf. -/
theorem Decomposition.return_pendant [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V)
    (D : Decomposition (pendantExtension G h)) :
    ∃ E : Decomposition G,
      E.size ≤ D.size ∧
      ∃ i : Fin D.size,
        E.endpointCount h +
            (if (D.path i).start = (.inl h : V ⊕ Unit) ∨
                (D.path i).finish = (.inl h : V ⊕ Unit) then 2 else 0) =
          D.endpointCount (.inl h) + 1 ∧
        ∀ v, v ≠ h → E.endpointCount v = D.endpointCount (.inl v) := by
  obtain ⟨i, he, hterminal⟩ := D.exists_terminal_pendant_carrier G h
  obtain ⟨E, hsize, hh, hother⟩ := D.return_terminal_pendant G h i he hterminal
  exact ⟨E, hsize, i, hh, hother⟩

/-- Returning a pendant attached to an even-degree vertex preserves a double
endpoint reserve, except in one literal terminal-carrier profile.  The bad
profile is exact: the returned hub has no endpoints, the auxiliary had exactly
one, and the pendant carrier also ended at the old hub.  This separates the
genuine endpoint-selection obstruction from ordinary pendant bookkeeping. -/
theorem Decomposition.return_pendant_even_endpoint_dichotomy [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V)
    (D : Decomposition (pendantExtension G h)) (heven : Even (G.degree h)) :
    ∃ E : Decomposition G, E.size ≤ D.size ∧
      (2 ≤ E.endpointCount h ∨
        E.endpointCount h = 0 ∧ D.endpointCount (.inl h) = 1 ∧
          ∃ i : Fin D.size,
            (D.path i).start = (.inl h : V ⊕ Unit) ∨
              (D.path i).finish = (.inl h : V ⊕ Unit)) := by
  obtain ⟨E, hsize, i, hends, _⟩ := D.return_pendant G h
  by_cases hterminal : (D.path i).start = (.inl h : V ⊕ Unit) ∨
      (D.path i).finish = (.inl h : V ⊕ Unit)
  · by_cases htwo : 2 ≤ E.endpointCount h
    · exact ⟨E, hsize, Or.inl htwo⟩
    · have hEzero : E.endpointCount h = 0 := by
        have hparity := E.endpointCount_mod_two h
        rw [Nat.even_iff] at heven
        omega
      refine ⟨E, hsize, Or.inr ⟨hEzero, ?_, i, hterminal⟩⟩
      · simp only [if_pos hterminal] at hends
        omega
  · refine ⟨E, hsize, Or.inl ?_⟩
    have hodd : Odd ((pendantExtension G h).degree (.inl h)) := by
      rw [pendantExtension_degree_attach]
      rcases heven with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      omega
    have hpos := D.endpointCount_pos_of_odd_degree (.inl h) hodd
    simp only [if_neg hterminal] at hends
    omega

/-- If the pendant carrier also ends at its old attachment, deleting that
carrier saves exactly one path.  The endpoint equation is retained explicitly
so a later split at the old attachment can spend precisely this saving. -/
theorem Decomposition.return_terminal_pendant_at_old_end_saves_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V)
    (D : Decomposition (pendantExtension G h)) (i : Fin D.size)
    (he : s((.inr () : V ⊕ Unit), .inl h) ∈ (D.path i).walk.edges)
    (hnew : (D.path i).start = (.inr () : V ⊕ Unit) ∨
      (D.path i).finish = (.inr () : V ⊕ Unit))
    (hold : (D.path i).start = (.inl h : V ⊕ Unit) ∨
      (D.path i).finish = (.inl h : V ⊕ Unit)) :
    ∃ E : Decomposition G,
      E.size + 1 = D.size ∧
      E.endpointCount h + 2 = D.endpointCount (.inl h) + 1 ∧
      ∀ v, v ≠ h → E.endpointCount v = D.endpointCount (.inl v) := by
  obtain ⟨R, hsR, _, hhR, hotherR⟩ :=
    D.exists_delete_terminal i (.inr ()) (.inl h) he hnew
  have hedge : s((.inr () : V ⊕ Unit), .inl h) =
      s((.inl h : V ⊕ Unit), .inr ()) := Sym2.eq_swap
  have hgraph : (pendantExtension G h).deleteEdges
      {s((.inr () : V ⊕ Unit), .inl h)} =
      G.map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
    rw [hedge, pendantExtension_delete_pendant]
  let R' : Decomposition (G.map (Function.Embedding.inl : V ↪ V ⊕ Unit)) :=
    hgraph ▸ R
  have castSize {L M : SimpleGraph (V ⊕ Unit)} (e : L = M)
      (P : Decomposition L) : (e ▸ P).size = P.size := by
    subst M
    rfl
  have castEnds {L M : SimpleGraph (V ⊕ Unit)} (e : L = M)
      (P : Decomposition L) (v : V ⊕ Unit) :
      (e ▸ P).endpointCount v = P.endpointCount v := by
    subst M
    rfl
  have hsR' : R'.size + 1 = D.size := by
    have hcast : R'.size = R.size := castSize hgraph R
    rw [hcast]
    simpa only [hold, ↓reduceIte] using hsR
  have hhR' : R'.endpointCount (.inl h) + 2 = D.endpointCount (.inl h) + 1 := by
    have hcast : R'.endpointCount (.inl h) = R.endpointCount (.inl h) :=
      castEnds hgraph R (.inl h)
    rw [hcast]
    simpa only [hold, ↓reduceIte] using hhR
  have hotherR' : ∀ w : V ⊕ Unit, w ≠ .inr () → w ≠ .inl h →
      R'.endpointCount w = D.endpointCount w := by
    intro w hwNew hwH
    rw [show R'.endpointCount w = R.endpointCount w by exact castEnds hgraph R w]
    exact hotherR w hwNew hwH
  obtain ⟨E, hsE, heE⟩ := R'.remove_new_vertex G
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hsE]
    exact hsR'
  · rw [heE h]
    exact hhR'
  · intro v hv
    rw [heE v]
    exact hotherR' (.inl v) (by simp) (by simpa using hv)

/-- A pendant attached to a positive even old vertex can always be returned
within the original budget while exposing that vertex twice.  A non-singleton
carrier creates the reserve directly.  If the carrier is the pendant edge
itself, its exact one-path saving pays for `exists_expose_even`. -/
theorem Decomposition.return_pendant_even_exposes [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V)
    (D : Decomposition (pendantExtension G h))
    (hpositive : 0 < G.degree h) (heven : Even (G.degree h)) :
    ∃ E : Decomposition G, E.size ≤ D.size ∧ 2 ≤ E.endpointCount h ∧
      ∀ v, v ≠ h → E.endpointCount v = D.endpointCount (.inl v) := by
  obtain ⟨i, hi, hnew⟩ := D.exists_terminal_pendant_carrier G h
  by_cases hold : (D.path i).start = (.inl h : V ⊕ Unit) ∨
      (D.path i).finish = (.inl h : V ⊕ Unit)
  · obtain ⟨E, hEsize, _, hEother⟩ :=
      D.return_terminal_pendant_at_old_end_saves_one G h i hi hnew hold
    obtain ⟨F, hFsize, hFends, hFother⟩ := E.exists_expose_even h hpositive heven
    refine ⟨F, ?_, hFends, ?_⟩
    · rw [hFsize]
      split_ifs <;> omega
    · intro v hv
      rw [hFother v hv, hEother v hv]
  · obtain ⟨E, hEsize, hEends, hEother⟩ := D.return_terminal_pendant G h i hi hnew
    refine ⟨E, hEsize, ?_, hEother⟩
    have hodd : Odd ((pendantExtension G h).degree (.inl h)) := by
      rw [pendantExtension_degree_attach]
      rcases heven with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      omega
    have hpos := D.endpointCount_pos_of_odd_degree (.inl h) hodd
    simp only [hold, ↓reduceIte] at hEends
    omega

end Gallai
end

namespace CrowdSharpGallai

open scoped Sym2

def graphOf {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loopless : ∀ u, adj u u = false) (symmetric : ∀ u v, adj u v = adj v u) :
    SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun {u v} h => (symmetric v u).trans h⟩
  loopless := ⟨fun u h => by simp [loopless u] at h⟩

instance {n : ℕ} (adj : Fin n → Fin n → Bool) (loopless) (symmetric) :
    DecidableRel (graphOf adj loopless symmetric).Adj :=
  fun u v => inferInstanceAs (Decidable (adj u v = true))

theorem degree_graphOf {n : ℕ} {adj : Fin n → Fin n → Bool} {loopless} {symmetric}
    (u : Fin n) :
    (graphOf adj loopless symmetric).degree u =
      (Finset.univ.filter (fun v => adj u v = true)).card := by
  rw [SimpleGraph.degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem mk_eq_pair_iff {V : Type*} {a b u v : V} :
    s(a, b) = s(u, v) ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simpa only [Prod.mk.injEq, Prod.swap_prod_mk] using
    (Sym2.mk_eq_mk_iff (p := (a, b)) (q := (u, v)))

theorem exactPartition {n : ℕ} {adj : Fin n → Fin n → Bool} {loopless} {symmetric}
    (D : Gallai.Decomposition (graphOf adj loopless symmetric)) :
    ∃ (len : Fin D.size → ℕ) (p : (r : Fin D.size) → Fin (len r + 1) → Fin n),
      (∀ r, Function.Injective (p r)) ∧
      (∀ (r : Fin D.size) (j : Fin (len r)), adj (p r j.castSucc) (p r j.succ) = true) ∧
      (∀ u v : Fin n, u < v → adj u v = true →
        ∃! slot : Σ r : Fin D.size, Fin (len r),
          (p slot.1 slot.2.castSucc = u ∧ p slot.1 slot.2.succ = v) ∨
          (p slot.1 slot.2.castSucc = v ∧ p slot.1 slot.2.succ = u)) := by
  let len (r : Fin D.size) := (D.path r).walk.length
  let p (r : Fin D.size) (j : Fin (len r + 1)) := (D.path r).walk.getVert j.val
  refine ⟨len, p, ?_, ?_, ?_⟩
  · intro r i j h
    apply Fin.ext
    exact (D.path r).isPath.getVert_injOn (by omega : i.val ≤ len r)
      (by omega : j.val ≤ len r) h
  · intro r j
    exact (D.path r).walk.adj_getVert_succ j.isLt
  · intro u v _ huv
    have hedge : s(u, v) ∈ (graphOf adj loopless symmetric).edgeSet := huv
    obtain ⟨r, hr, unique_r⟩ := D.covers s(u, v) hedge
    obtain ⟨j, hj, hslot⟩ := (D.path r).walk.mk_mem_edges_iff_exists.mp hr
    refine ⟨⟨r, ⟨j, hj⟩⟩, mk_eq_pair_iff.mp hslot, ?_⟩
    rintro ⟨r', j'⟩ hslot'
    have hadj := mk_eq_pair_iff.mpr hslot'
    have hmem : s(u, v) ∈ (D.path r').walk.edges :=
      (D.path r').walk.mk_mem_edges_iff_exists.mpr ⟨j'.val, j'.isLt, hadj⟩
    have heq : r' = r := unique_r r' hmem
    subst r'
    have hj' : j'.val < (D.path r).walk.edges.length := by
      rw [SimpleGraph.Walk.length_edges]
      exact j'.isLt
    have hj'' : j < (D.path r).walk.edges.length := by
      rw [SimpleGraph.Walk.length_edges]
      exact hj
    have hval : j'.val = j :=
      (D.path r).isPath.isTrail.edges_nodup.getElem_inj.mp
        ((SimpleGraph.Walk.getElem_edges hj').trans
          (hadj.trans ((SimpleGraph.Walk.getElem_edges hj'').trans hslot).symm))
    exact congrArg (Sigma.mk r) (Fin.ext hval)

theorem oddBudget {n : ℕ} {adj : Fin n → Fin n → Bool} {loopless} {symmetric}
    (odd : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card % 2 = 1) :
    Gallai.HasPathBudget (graphOf adj loopless symmetric) (n / 2) := by
  let G := graphOf adj loopless symmetric
  suffices Gallai.HasPathBudget G (Fintype.card (Fin n) / 2) by
    simpa only [Fintype.card_fin] using this
  apply Gallai.pathBudget_of_at_most_one_even
  intro u hu
  exfalso
  have h := Nat.even_iff.mp hu
  rw [degree_graphOf] at h
  exact Nat.zero_ne_one (h.symm.trans (odd u))

end CrowdSharpGallai

namespace CrowdSharpGallai

open Gallai

universe u

private noncomputable def evenVertices {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V := by
  classical
  exact Finset.univ.filter fun v => Even (G.degree v)

private theorem mem_evenVertices {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ evenVertices G ↔ Even (G.degree v) := by
  classical
  simp [evenVertices]

private theorem evenVertices_pendant {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V) (hh : Even (G.degree h)) :
    evenVertices (pendantExtension G h) =
      ((evenVertices G).erase h).map (Function.Embedding.inl : V ↪ V ⊕ Unit) := by
  ext w
  cases w with
  | inr t =>
    cases t
    simpa only [mem_evenVertices, Finset.mem_map, Function.Embedding.inl_apply,
      Sum.inl_ne_inr, and_false, exists_false, iff_false] using
      Nat.not_even_iff_odd.mpr (pendantExtension_odd_new G h)
  | inl v =>
    simp only [mem_evenVertices, Finset.mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
      exists_eq_right, Finset.mem_erase]
    by_cases hv : v = h
    · subst v
      rw [pendantExtension_even_attach_iff]
      simp [Nat.not_odd_iff_even.mpr hh]
    · rw [pendantExtension_even_old_ne G h v hv]
      exact ⟨fun h => ⟨hv, h⟩, And.right⟩

private theorem evenCount_budget_aux (m : ℕ) :
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (evenVertices G).card = m →
      HasPathBudget G ((Fintype.card V + m) / 2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ G _ hm
    classical
    by_cases exists_even : ∃ h, Even (G.degree h)
    · obtain ⟨h, hh⟩ := exists_even
      have hmem : h ∈ evenVertices G := mem_evenVertices.mpr hh
      have hmpos : 0 < m := hm ▸ Finset.card_pos.mpr ⟨h, hmem⟩
      have hc : (evenVertices (pendantExtension G h)).card = m - 1 := by
        rw [evenVertices_pendant G h hh, Finset.card_map, Finset.card_erase_of_mem hmem, hm]
      obtain ⟨D, hD⟩ := ih (m - 1) (by omega) (V ⊕ Unit) (pendantExtension G h) hc
      obtain ⟨E, hE, _⟩ := D.return_pendant G h
      refine ⟨E, hE.trans (hD.trans ?_)⟩
      rw [pendantExtension_card]
      omega
    · have hz : (evenVertices G).card = 0 := by
        apply Finset.card_eq_zero.mpr
        exact Finset.eq_empty_iff_forall_notMem.mpr
          (fun v hv => exists_even ⟨v, mem_evenVertices.mp hv⟩)
      have h := pathBudget_of_at_most_one_even G
        (fun v hv => (exists_even ⟨v, hv⟩).elim)
      simpa only [← hm, hz, Nat.add_zero] using h

theorem universalPathBudget {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPathBudget G (Fintype.card V) := by
  obtain ⟨D, hD⟩ := evenCount_budget_aux (evenVertices G).card V G rfl
  exact ⟨D, hD.trans (by have := Finset.card_le_univ (evenVertices G); omega)⟩

end CrowdSharpGallai

/- CrowdSharp Constructive Sub-DAG Building Block: `GallaiPathDecompDag.LovaszLinearPathBoundWitness`
   Role: Proves every n-vertex simple graph decomposes into at most n edge-disjoint simple paths
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Locked Target Type: `GallaiPathDecompDag.Specs.LovaszLinearPathBoundWitnessSpec`
   Required Export: `theorem lovasz_n_paths_gallai_ok : GallaiPathDecompDag.Specs.LovaszLinearPathBoundWitnessSpec := ...` inside `namespace GallaiPathDecompDag.LovaszLinearPathBoundWitness` -/


open scoped Classical

namespace GallaiPathDecompDag.LovaszLinearPathBoundWitness

-- Replace this comment with a complete, 0-sorry Lean v4.36.0 proof:
-- theorem lovasz_n_paths_gallai_ok : GallaiPathDecompDag.Specs.LovaszLinearPathBoundWitnessSpec := by
--   ...

theorem lovasz_n_paths_gallai_ok : GallaiPathDecompDag.Specs.LovaszLinearPathBoundWitnessSpec := by
  intro n adj _ loopless symmetric
  let G := CrowdSharpGallai.graphOf adj loopless symmetric
  obtain ⟨D, hD⟩ := CrowdSharpGallai.universalPathBudget G
  obtain ⟨len, p, hinj, hlegal, hexact⟩ := CrowdSharpGallai.exactPartition D
  exact ⟨D.size, len, p, by simpa only [Fintype.card_fin] using hD, hinj, hlegal, hexact⟩

end GallaiPathDecompDag.LovaszLinearPathBoundWitness

set_option pp.fullNames true in
#print axioms GallaiPathDecompDag.LovaszLinearPathBoundWitness.lovasz_n_paths_gallai_ok
