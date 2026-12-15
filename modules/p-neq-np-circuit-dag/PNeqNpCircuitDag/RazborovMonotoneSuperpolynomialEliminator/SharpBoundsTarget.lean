import PNeqNpCircuitDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.FunLike.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Function.DependsOn
import Mathlib.Logic.Relation
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.SetNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.GCongr

/-
Port of Apache-2.0 sources from the two pinned public repositories.
https://github.com/cslib-community/cslib-frontier/tree/cc2c5a8c9d5fbfea65c7f371f1721877d31cd2d1
https://github.com/leanprover/cslib/tree/25276c4f91decbefca686493af028a1319b293a0
Individual author and copyright notices are preserved before their source sections.
Changes comprise single-file packaging and Lean version adaptations.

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

/- Source Cslib.Foundations.Data.BitString; normalized SHA-256 6c4d53c19bf738b60a123ee4b4a7c1201e53d146a6c06bd2b0d958e1d7c9fe7d. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Fixed-length bit strings and Boolean functions

A bit string is indexed by its coordinates, so selecting or updating one bit uses the usual
functions on `Fin n → Bool`.
-/


namespace Cslib

/-- A string of `n` bits, indexed by its coordinates. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- A Boolean function of `n` input bits. -/
abbrev BooleanFunction (n : ℕ) : Type := BitString n → Bool

end Cslib

end

/- Source CslibFrontier.Foundations.Data.BitString.Graph; normalized SHA-256 bb38657f7288663a4363009f25431d518509ec1f230d0addaf5e4d092ad2ed41. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

-- upstream: candidate


/-!
# Graphs encoded by edge bits

A simple graph on `n` labelled vertices is encoded by one Boolean coordinate for each unordered
pair of distinct vertices. `edgeEquiv` numbers these coordinates without changing the layout
formerly used by the clique function. The common encoding supports graph properties such as
clique containment and connectivity without importing either application.

## Main definitions

* `Cslib.BitString.Graph.Edge`, `edgeCount`, `edgeEquiv`: the possible edges and their numbering.
* `Cslib.BitString.Graph.cliqueEdges`: all possible edges with both endpoints in a vertex set.
* `Cslib.BitString.Graph.graph`, `ofGraph`: graph/edge-word conversion.

## Main results

* `Cslib.BitString.Graph.edgeCount_eq_choose`: the coordinate count is `n.choose 2`.
* `Cslib.BitString.Graph.mem_cliqueEdges`, `edge_mem_cliqueEdges`: endpoint membership for
  `cliqueEdges`.
* `Cslib.BitString.Graph.graph_adj`: adjacency is the corresponding edge bit.
* `Cslib.BitString.Graph.graph_ofGraph`, `ofGraph_graph`: both conversions are inverse.
* `Cslib.BitString.Graph.graph_not`: negating the edge bits complements the graph.

The encoding and its original lemmas were extracted from Samuel Schlesinger's clique module.
-/


namespace Cslib.BitString.Graph

variable {n : ℕ}

/-- The possible edges of a graph on `n` vertices: unordered pairs of distinct vertices. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬e.IsDiag}

/-- The number of possible edges of a graph on `n` vertices. -/
abbrev edgeCount (n : ℕ) : ℕ := Fintype.card (Edge n)

/-- A graph on `n` vertices has `n.choose 2` possible edges. -/
theorem edgeCount_eq_choose (n : ℕ) : edgeCount n = n.choose 2 := by
  rw [edgeCount, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- A numbering of the possible edges by the inputs of a circuit. -/
noncomputable def edgeEquiv (n : ℕ) : Edge n ≃ Fin (edgeCount n) := Fintype.equivFin _

/-- The graph of an input: its edges are the possible edges set to `true`. -/
def graph (x : Fin (edgeCount n) → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬e.IsDiag, x (edgeEquiv n ⟨e, h⟩) = true}

/-- The edge between two distinct vertices. -/
def edge {u v : Fin n} (h : u ≠ v) : Edge n := ⟨s(u, v), by simpa using h⟩

/-- The endpoints of `edge h` are `{u, v}`. -/
@[simp] theorem toFinset_edge {u v : Fin n} (h : u ≠ v) : (edge h).val.toFinset = {u, v} :=
  Sym2.toFinset_mk_eq

/-- The edge between `u` and `v` is the edge between `v` and `u`. -/
theorem edge_comm {u v : Fin n} (h : u ≠ v) : edge h = edge (Ne.symm h) :=
  Subtype.ext Sym2.eq_swap

/-- All possible edges with both endpoints in `S`. -/
def cliqueEdges (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.val.toFinset ⊆ S

/-- Membership in `cliqueEdges S` means both endpoints lie in `S`. -/
@[simp] theorem mem_cliqueEdges {S : Finset (Fin n)} {e : Edge n} :
    e ∈ cliqueEdges S ↔ e.val.toFinset ⊆ S := by
  simp [cliqueEdges]

/-- An explicit edge `edge h` lies in `cliqueEdges S` iff both endpoints lie in `S`. -/
theorem edge_mem_cliqueEdges {S : Finset (Fin n)} {u v : Fin n} (h : u ≠ v) :
    edge h ∈ cliqueEdges S ↔ u ∈ S ∧ v ∈ S := by
  simp [mem_cliqueEdges, toFinset_edge, Finset.insert_subset_iff]

/-- Two distinct vertices are adjacent in the graph of an input exactly when the input sets the
edge between them. -/
theorem graph_adj {x : Fin (edgeCount n) → Bool} {u v : Fin n} (h : u ≠ v) :
    (graph x).Adj u v ↔ x (edgeEquiv n (edge h)) = true := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun ⟨⟨_, hx⟩, _⟩ => hx, fun hx => ⟨⟨_, hx⟩, h⟩⟩

/-- A possible edge belongs to the encoded graph exactly when its bit is set. -/
@[simp] theorem mem_edgeSet_graph (x : Fin (edgeCount n) → Bool) (e : Edge n) :
    e.val ∈ (graph x).edgeSet ↔ x (edgeEquiv n e) = true := by
  simp [graph, SimpleGraph.edgeSet_fromEdgeSet, e.property]

/-- Distinct edge words encode distinct graphs. -/
theorem graph_injective : Function.Injective (graph (n := n)) := fun _ _ h => funext fun i =>
  Bool.eq_iff_iff.mpr <| by
    simpa only [Equiv.apply_symm_apply, mem_edgeSet_graph] using
      (congrArg (fun G : SimpleGraph (Fin n) => ((edgeEquiv n).symm i).val ∈ G.edgeSet) h).to_iff

/-- Setting more edge bits preserves graph inclusion. -/
theorem graph_mono {x y : Fin (edgeCount n) → Bool}
    (h : ∀ i, x i = true → y i = true) : graph x ≤ graph y :=
  fun _ _ huv => (graph_adj huv.ne).2 (h _ ((graph_adj huv.ne).1 huv))

@[simp] theorem graph_false : graph (n := n) (fun _ => false) = ⊥ := by
  ext u v
  exact ⟨fun huv => by simp [graph_adj huv.ne] at huv, False.elim⟩

@[simp] theorem graph_true : graph (n := n) (fun _ => true) = ⊤ := by
  ext u v
  exact ⟨fun huv => huv.ne, fun h => (graph_adj h).2 rfl⟩

/-- Negating every edge bit complements the graph. -/
@[simp] theorem graph_not (x : Fin (edgeCount n) → Bool) :
    graph (fun i => !x i) = (graph x)ᶜ := by
  ext u v
  by_cases h : u = v
  · subst h
    simp
  rw [graph_adj h, SimpleGraph.compl_adj, graph_adj h]
  simp [h]

/-- Clearing a coordinate deletes precisely that edge. -/
theorem graph_update_false (x : Fin (edgeCount n) → Bool) (i : Fin (edgeCount n)) :
    graph (Function.update x i false) =
      (graph x).deleteEdges {((edgeEquiv n).symm i).val} := by
  apply SimpleGraph.edgeSet_injective
  ext e
  by_cases he : e.IsDiag
  · simp [he]
  · simp only [mem_edgeSet_graph _ ⟨e, he⟩, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff]
    have hiff : edgeEquiv n ⟨e, he⟩ = i ↔ e = ((edgeEquiv n).symm i).val :=
      (edgeEquiv n).eq_symm_apply.symm.trans Subtype.ext_iff
    by_cases hi : edgeEquiv n ⟨e, he⟩ = i <;> simp [hi, ← hiff]

/-- The edge word of a labelled simple graph, in the same numbering as `graph`. -/
noncomputable def ofGraph (G : SimpleGraph (Fin n)) : BitString (edgeCount n) :=
  fun i => @decide (((edgeEquiv n).symm i).val ∈ G.edgeSet) (Classical.propDecidable _)

/-- Encoding a graph and reading its edge word recovers the graph. -/
@[simp] theorem graph_ofGraph (G : SimpleGraph (Fin n)) : graph (ofGraph G) = G := by
  apply SimpleGraph.edgeSet_injective
  ext e
  by_cases he : e.IsDiag
  · simp [he]
  · simp only [mem_edgeSet_graph _ ⟨e, he⟩, ofGraph, Equiv.symm_apply_apply, decide_eq_true_eq]

/-- Encoding an edge word's graph recovers the edge word. -/
@[simp] theorem ofGraph_graph (x : BitString (edgeCount n)) : ofGraph (graph x) = x :=
  graph_injective (graph_ofGraph (graph x))

end Cslib.BitString.Graph

end

/- Source CslibFrontier.Computability.Circuit.Clique; normalized SHA-256 4cf7587bf1507b1bd41afa4afe55d2a59b30fcde98b16d539fbdc2753545612b. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# The clique function

A Boolean function of the possible edges of a graph on `n` vertices, the unordered pairs of distinct
vertices (`Cslib.BitString.Graph.Edge`), reads its input as a graph (`Cslib.BitString.Graph.graph`).
The `k`-clique function `Cslib.Circuits.clique n k` says whether that graph has a clique of `k`
vertices.

Two families of inputs are used to prove lower bounds for it: the complete graph on a set of `k`
vertices (`Cslib.Circuits.Clique.ofFinset`), which has a `k`-clique, and the complete multipartite
graph of a colouring with fewer than `k` colours (`Cslib.Circuits.Clique.ofColoring`), which has
none. A Boolean function *separates* the graphs with a `k`-clique from the `r`-colourable graphs
(`Cslib.Circuits.Clique.Separates`) when it is `true` on the former and `false` on the latter, as
`k`-clique does for `r < k`. The test inputs lie in these two classes, so the method of
approximations, which reads a circuit only on the test inputs, bounds the size of every monotone
circuit computing a separating function, not only of those computing `k`-clique.

## Main definitions

* `Cslib.BitString.Graph.Edge`, `Cslib.BitString.Graph.edgeCount`,
  `Cslib.BitString.Graph.edgeEquiv`, `Cslib.BitString.Graph.edge`: the possible edges, their count,
  their numbering, and the edge between two distinct vertices.
* `Cslib.BitString.Graph.graph`: the graph of an input.
* `Cslib.Circuits.Clique.Contains`: the input contains all edges inside a set of vertices.
* `Cslib.Circuits.Clique.CliqueSet`, `Cslib.Circuits.Clique.Coloring`: sets of `k` vertices and
  vertex colourings.
* `Cslib.Circuits.clique`: the `k`-clique function.
* `Cslib.Circuits.Clique.ofFinset`, `Cslib.Circuits.Clique.ofColoring`: test inputs.
* `Cslib.Circuits.Clique.Separates`: a Boolean function separating the graphs with a `k`-clique
  from the `r`-colourable graphs.

## Main results

* `Cslib.BitString.Graph.edgeCount_eq_choose`: there are `n.choose 2` possible edges.
* `Cslib.Circuits.clique_eq_true_iff`: the clique function in terms of `SimpleGraph.IsNClique`.
* `Cslib.BitString.Graph.graph_adj`: adjacency in the graph of an input.
* `Cslib.Circuits.clique_ofFinset`, `Cslib.Circuits.clique_ofColoring`,
  `Cslib.Circuits.Clique.colorable_graph_ofColoring`: the test inputs.
* `Cslib.Circuits.Clique.separates_clique`: `k`-clique separates the graphs with a `k`-clique from
  the `r`-colourable graphs for `r < k`.
* `Cslib.Circuits.Clique.Separates.ofFinset_eq_true`,
  `Cslib.Circuits.Clique.Separates.ofColoring_eq_false`: a separating function on the test inputs.
-/


namespace Cslib.Circuits

open BitString.Graph

namespace Clique

variable {n r : ℕ}

/-- The input `x` contains all edges between the vertices of `s`. -/
def Contains (x : Fin (edgeCount n) → Bool) (s : Finset (Fin n)) : Prop :=
  ∀ e : Edge n, e.val.toFinset ⊆ s → x (edgeEquiv n e) = true

/-- Decidability of `Contains x s`. -/
noncomputable instance (x : Fin (edgeCount n) → Bool) (s : Finset (Fin n)) :
    Decidable (Contains x s) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- Containing all edges inside a vertex set is antitone in the vertex set. -/
theorem Contains.mono {x : Fin (edgeCount n) → Bool} {s t : Finset (Fin n)} (hst : s ⊆ t)
    (h : Contains x t) : Contains x s :=
  fun e he => h e (he.trans hst)

/-- Containing all edges inside `s` is being a clique of the graph. -/
theorem contains_iff_isClique {x : Fin (edgeCount n) → Bool} {s : Finset (Fin n)} :
    Contains x s ↔ (graph x).IsClique (s : Set (Fin n)) := by
  constructor
  · intro h u hu v hv huv
    rw [graph, SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨_, h (edge huv) (by
      simp only [toFinset_edge, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu, hv⟩)⟩, huv⟩
  · rintro h ⟨z, hz⟩ hzs
    induction z using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := by simpa using hz
      have hadj := h (hzs (by simp)) (hzs (by simp)) huv
      rw [graph, SimpleGraph.fromEdgeSet_adj] at hadj
      exact hadj.1.2

/-- The complete graph on `s`, as an input. -/
noncomputable def ofFinset (s : Finset (Fin n)) : Fin (edgeCount n) → Bool :=
  fun i => decide (((edgeEquiv n).symm i).val.toFinset ⊆ s)

/-- `ofFinset s` sets an edge to `true` exactly when both of its endpoints lie in `s`. -/
@[simp] theorem ofFinset_edgeEquiv (s : Finset (Fin n)) (e : Edge n) :
    ofFinset s (edgeEquiv n e) = decide (e.val.toFinset ⊆ s) := by
  simp [ofFinset]

/-- The complete graph on `s` contains all edges between vertices of `s`. -/
theorem contains_ofFinset (s : Finset (Fin n)) : Contains (ofFinset s) s :=
  fun e he => by simpa using he

/-- In the complete graph on `s`, the sets of at least two vertices with all edges inside are the
subsets of `s`. -/
theorem subset_of_contains_ofFinset {s t : Finset (Fin n)} (ht : 2 ≤ t.card)
    (h : Contains (ofFinset s) t) : t ⊆ s := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := t.exists_mem_ne (by omega) v
  have := h (edge (Ne.symm huv)) (by simp [Finset.insert_subset_iff, hu, hv])
  rw [ofFinset_edgeEquiv, decide_eq_true_iff, toFinset_edge] at this
  exact this (Finset.mem_insert_self v {u})

/-- The complete multipartite graph of a colouring, as an input: two vertices are adjacent when
they have different colours. -/
noncomputable def ofColoring (c : Fin n → Fin r) : Fin (edgeCount n) → Bool :=
  fun i => decide (∀ u ∈ ((edgeEquiv n).symm i).val.toFinset,
    ∀ v ∈ ((edgeEquiv n).symm i).val.toFinset, c u = c v → u = v)

/-- In the graph of a colouring, the sets with all edges inside are those coloured injectively. -/
theorem contains_ofColoring_iff {c : Fin n → Fin r} {s : Finset (Fin n)} :
    Contains (ofColoring c) s ↔ Set.InjOn c s := by
  constructor
  · intro h u hu v hv hc
    by_contra huv
    have := h (edge huv) (by
      simp only [toFinset_edge, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hu, hv⟩)
    simp only [ofColoring, Equiv.symm_apply_apply, toFinset_edge, decide_eq_true_iff] at this
    exact huv (this u (by simp) v (by simp) hc)
  · intro h e he
    simp only [ofColoring, Equiv.symm_apply_apply, decide_eq_true_iff]
    exact fun u hu v hv => h (he hu) (he hv)

/-- The graph of a colouring with `r` colours is `r`-colourable. -/
theorem colorable_graph_ofColoring (c : Fin n → Fin r) : (graph (ofColoring c)).Colorable r := by
  refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv hc => ?_⟩
  have h := (graph_adj huv.ne).1 huv
  simp only [ofColoring, Equiv.symm_apply_apply, toFinset_edge, decide_eq_true_iff] at h
  exact huv.ne (h u (by simp) v (by simp) hc)

/-- A set with all edges inside in the graph of a colouring with `r` colours has at most `r`
vertices. -/
theorem card_le_of_contains_ofColoring {c : Fin n → Fin r} {s : Finset (Fin n)}
    (h : Contains (ofColoring c) s) : s.card ≤ r := by
  simpa using Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _)
    (contains_ofColoring_iff.1 h)

/-- The sets of `k` vertices. -/
abbrev CliqueSet (n k : ℕ) : Type := ↥((Finset.univ : Finset (Fin n)).powersetCard k)

/-- The colourings of `n` vertices with `r` colours. -/
abbrev Coloring (n r : ℕ) : Type := Fin n → Fin r

end Clique

open Clique

/-- The `k`-clique function on graphs with `n` vertices: whether the graph of the input has a
clique of `k` vertices. -/
noncomputable def clique (n k : ℕ) : BooleanFunction (edgeCount n) :=
  fun x => decide (∃ s : Finset (Fin n), s.card = k ∧ Contains x s)

variable {n k r : ℕ}

/-- `clique n k x` is `true` if and only if `graph x` has a `k`-clique. -/
theorem clique_eq_true_iff {x : Fin (edgeCount n) → Bool} :
    clique n k x = true ↔ ∃ s : Finset (Fin n), (graph x).IsNClique k s := by
  simp only [clique, decide_eq_true_iff, contains_iff_isClique, SimpleGraph.isNClique_iff]
  exact exists_congr fun s => and_comm

/-- The complete graph on `k` vertices has a `k`-clique. -/
theorem clique_ofFinset {s : Finset (Fin n)} (hs : s.card = k) : clique n k (ofFinset s) = true :=
  decide_eq_true ⟨s, hs, contains_ofFinset s⟩

/-- The complete multipartite graph of a colouring with fewer than `k` colours has no
`k`-clique. -/
theorem clique_ofColoring (hr : r < k) (c : Fin n → Fin r) : clique n k (ofColoring c) = false :=
  decide_eq_false fun ⟨_, hs, h⟩ => absurd (card_le_of_contains_ofColoring h) (by omega)

/-- A Boolean function of the possible edges **separates** the graphs with a `k`-clique from the
`r`-colourable graphs when it is `true` on the former and `false` on the latter. -/
def Clique.Separates (k r : ℕ) (f : BooleanFunction (edgeCount n)) : Prop :=
  (∀ x, clique n k x = true → f x = true) ∧ ∀ x, (graph x).Colorable r → f x = false

/-- A function separating the graphs with a `k`-clique from the `r`-colourable graphs is `true` on
the complete graph on a `k`-set. -/
theorem Clique.Separates.ofFinset_eq_true {f : BooleanFunction (edgeCount n)}
    (h : Separates k r f) {s : Finset (Fin n)} (hs : s.card = k) : f (ofFinset s) = true :=
  h.1 _ (clique_ofFinset hs)

/-- A function separating the graphs with a `k`-clique from the `r`-colourable graphs is `false`
on the complete multipartite graph of a colouring with `r` colours. -/
theorem Clique.Separates.ofColoring_eq_false {f : BooleanFunction (edgeCount n)}
    (h : Separates k r f) (c : Fin n → Fin r) : f (ofColoring c) = false :=
  h.2 _ (colorable_graph_ofColoring c)

/-- For `r < k`, `k`-clique separates the graphs with a `k`-clique from the `r`-colourable graphs:
an `r`-colouring is injective on every clique. -/
theorem Clique.separates_clique (hr : r < k) : Separates k r (clique n k) :=
  ⟨fun _ h => h, fun _ hx => decide_eq_false fun ⟨_, hs, h⟩ =>
    absurd ((contains_iff_isClique.1 h).card_le_of_colorable hx) (by omega)⟩

/-- The clique function is monotone. -/
theorem clique_le_clique {x y : Fin (edgeCount n) → Bool} (h : ∀ i, x i ≤ y i) :
    clique n k x ≤ clique n k y := by
  by_cases hx : clique n k x = true
  · obtain ⟨s, hs, hxs⟩ := of_decide_eq_true hx
    rw [show clique n k y = true from decide_eq_true ⟨s, hs, fun e he => by
      have := h (edgeEquiv n e)
      rw [hxs e he] at this
      exact Bool.eq_true_of_true_le this⟩]
    exact Bool.le_true _
  · rw [Bool.eq_false_iff.2 hx]
    exact Bool.false_le _

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Signature; normalized SHA-256 5f108a148398f9a443cdee3401f3e1daa713aa881154bea85cb20bf2e54aab16. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Signatures and interpretations

A `Signature` specifies operation symbols with finite arities. The set of symbols
may be infinite, and their arities need not have a uniform bound.
An `Interpretation` assigns each symbol an operation on a carrier type.
Programs and circuits keep the signature separate from its interpretation.
-/


namespace Cslib.Circuits

universe v

/-- A collection of operation symbols, each with a fixed finite arity. -/
structure Signature where
  /-- The operation symbols of the signature. -/
  Op : Type v
  /-- The number of arguments taken by each operation symbol. -/
  Arity : Op → Nat

/-- An interpretation assigns an operation on `Carrier` to every symbol in `σ`. -/
abbrev Interpretation (σ : Signature) (Carrier : Type*) :=
  (op : σ.Op) → (Fin (σ.Arity op) → Carrier) → Carrier

/-- An operation with labels for all constants and operations of arity k. -/
inductive FullOp (k : Nat) Carrier where
  | fn : ((Fin k -> Carrier) -> Carrier) -> FullOp k Carrier
  | con : Carrier → FullOp k Carrier

/-- The signature for FullOp. -/
def fullSignature (k : Nat) (Carrier : Type v) : Signature where
  Op := FullOp k Carrier
  Arity op := match op with
    | .fn _ => k
    | .con _ => 0

/-- The natural interpretation for FullOp, where we evaluate each constant
and function to itself. -/
def fullInterpretation : Interpretation (fullSignature k Carrier) Carrier :=
  fun op tuple ↦ match op with
    | .fn f => f tuple
    | .con c => c

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Homomorphism; normalized SHA-256 566142be2969e92d30eaccff72852e34ef385b8bdf972698975920d40edf4edd. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Homomorphisms of interpretations

A homomorphism between two interpretations of the same signature is a map of
carriers that commutes with every operation. This file defines identity and
composition and proves their laws.

The main use of homomorphisms in this library is that evaluation of lines,
programs, and circuits commutes with them (`Line.map_eval`, `Program.map_eval`,
`Program.map_trace`, and `Circuit.map_eval`).
-/


namespace Cslib.Circuits

universe v u u₁ u₂ u₃ u₄

variable {σ : Signature.{v}} {U : Type u}
variable {U₁ : Type u₁} {U₂ : Type u₂} {U₃ : Type u₃} {U₄ : Type u₄}

/-- A map that preserves every operation in a pair of interpretations. -/
structure Homomorphism (i₁ : Interpretation σ U₁) (i₂ : Interpretation σ U₂) where
  /-- The underlying map. -/
  map : U₁ → U₂
  /-- The map commutes with every operation in the signature. -/
  homomorphic :
    ∀ (op : σ.Op) (input : Fin (σ.Arity op) → U₁),
      map (i₁ op input) = i₂ op (map ∘ input)

namespace Homomorphism

@[ext] theorem ext
    {source : Interpretation σ U₁}
    {target : Interpretation σ U₂}
    {left right : Homomorphism source target}
    (map_eq : left.map = right.map) : left = right := by
  cases left
  cases right
  cases map_eq
  rfl

/-- The identity map is a homomorphism. -/
def id (interpretation : Interpretation σ U) :
    Homomorphism interpretation interpretation where
  map := _root_.id
  homomorphic := by
    intro op input
    rfl

/-- Compose homomorphisms in the direction of their underlying maps. -/
def comp
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    {i₃ : Interpretation σ U₃}
    (outer : Homomorphism i₂ i₃)
    (inner : Homomorphism i₁ i₂) : Homomorphism i₁ i₃ where
  map := outer.map ∘ inner.map
  homomorphic := by
    intro op input
    rw [Function.comp_apply, inner.homomorphic, outer.homomorphic]
    congr 1

@[simp] theorem id_map
    (interpretation : Interpretation σ U) :
    (Homomorphism.id interpretation).map = _root_.id := rfl

@[simp] theorem comp_map
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    {i₃ : Interpretation σ U₃}
    (outer : Homomorphism i₂ i₃)
    (inner : Homomorphism i₁ i₂) :
    (outer.comp inner).map = outer.map ∘ inner.map := rfl

@[simp] theorem id_comp
    {source : Interpretation σ U₁}
    {target : Interpretation σ U₂}
    (homomorphism : Homomorphism source target) :
    (Homomorphism.id target).comp homomorphism = homomorphism := by
  apply Homomorphism.ext
  rfl

@[simp] theorem comp_id
    {source : Interpretation σ U₁}
    {target : Interpretation σ U₂}
    (homomorphism : Homomorphism source target) :
    homomorphism.comp (Homomorphism.id source) = homomorphism := by
  apply Homomorphism.ext
  rfl

theorem comp_assoc
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    {i₃ : Interpretation σ U₃}
    {i₄ : Interpretation σ U₄}
    (outer : Homomorphism i₃ i₄)
    (middle : Homomorphism i₂ i₃)
    (inner : Homomorphism i₁ i₂) :
    (outer.comp middle).comp inner = outer.comp (middle.comp inner) := by
  apply Homomorphism.ext
  rfl

end Homomorphism

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Wire; normalized SHA-256 93faa4f24b4f4bc53aa9224f397c43b73a2b36b63988ffecddcfa753bef6c054. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Circuit wires and renamings

A `Wire inputCount gateCount` refers to an original input or an internal gate.
A valuation of wires is assembled with `Wire.elim` from values for the inputs and
values for the gates.

`Wire.Renaming` fixes the original inputs and maps each gate to an input or gate
in the target namespace. This file provides identity and composition, extension
by a gate, replacement of the last gate, and renaming by a permutation.
-/


namespace Cslib.Circuits

/-- A wire is either an original input or the output of an earlier gate. -/
inductive Wire (inputCount gateCount : Nat) where
  /-- An original input. -/
  | input (input : Fin inputCount)
  /-- The output of an internal gate. -/
  | gate (gate : Fin gateCount)
  deriving DecidableEq

namespace Wire

variable {inputCount gateCount : Nat} {α : Sort*}

/-- Define a function on wires from its values on inputs and on gates. -/
protected def elim (inputs : Fin inputCount → α) (gates : Fin gateCount → α) :
    Wire inputCount gateCount → α
  | input i => inputs i
  | gate j => gates j

@[simp] theorem elim_input (inputs : Fin inputCount → α) (gates : Fin gateCount → α)
    (i : Fin inputCount) : Wire.elim inputs gates (input i) = inputs i := rfl

@[simp] theorem elim_gate (inputs : Fin inputCount → α) (gates : Fin gateCount → α)
    (j : Fin gateCount) : Wire.elim inputs gates (gate j) = gates j := rfl

/-- A wire is an input or a gate. -/
def equiv (inputCount gateCount : Nat) :
    Wire inputCount gateCount ≃ Fin inputCount ⊕ Fin gateCount where
  toFun := Wire.elim Sum.inl Sum.inr
  invFun := Sum.elim input gate
  left_inv wire := by cases wire <;> rfl
  right_inv wire := by cases wire <;> rfl

instance : Fintype (Wire inputCount gateCount) :=
  Fintype.ofEquiv _ (equiv inputCount gateCount).symm

@[simp]
protected theorem card : Fintype.card (Wire inputCount gateCount) = inputCount + gateCount := by
  simp [Fintype.card_congr (equiv inputCount gateCount)]

/-- Map the input of a wire through a function, if it's connected to one. -/
def mapInputs {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount') :
    Wire inputCount gateCount → Wire inputCount' gateCount
  | .input i => .input <| f i
  | .gate g => .gate g

@[simp]
theorem mapInputs_input {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (i : Fin inputCount) : (.input i : Wire inputCount gateCount).mapInputs f = .input (f i) :=
  rfl

@[simp]
theorem mapInputs_gate {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (g : Fin gateCount) : (.gate g : Wire inputCount gateCount).mapInputs f = .gate g :=
  rfl

@[simp] theorem mapInputs_id :
    (mapInputs id : Wire inputCount gateCount → Wire inputCount gateCount) = id := by
  funext wire
  cases wire <;> rfl

@[simp]
theorem mapInputs_mapInputs {inputCount' inputCount'' : ℕ} (f : Fin inputCount → Fin inputCount')
    (g : Fin inputCount' → Fin inputCount'') (w : Wire inputCount gateCount) :
    (w.mapInputs f).mapInputs g = w.mapInputs (g ∘ f) := by
  cases w <;> rfl

/-- Evaluating a relabeled wire precomposes the input valuation with the relabeling. -/
@[simp] theorem elim_mapInputs {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (inputs : Fin inputCount' → α) (gates : Fin gateCount → α) (wire : Wire inputCount gateCount) :
    Wire.elim inputs gates (wire.mapInputs f) = Wire.elim (inputs ∘ f) gates wire := by
  cases wire <;> rfl

/-- Function form of `elim_mapInputs`. -/
@[simp] theorem elim_comp_mapInputs {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (inputs : Fin inputCount' → α) (gates : Fin gateCount → α) :
    Wire.elim inputs gates ∘ Wire.mapInputs f = Wire.elim (inputs ∘ f) gates := by
  funext wire
  exact elim_mapInputs f inputs gates wire

/-- Regard a wire as a wire in a namespace with one additional gate. -/
def castSucc : Wire inputCount gateCount → Wire inputCount (gateCount + 1)
  | input i => input i
  | gate j => gate j.castSucc

@[simp] theorem castSucc_input (i : Fin inputCount) :
    (input i : Wire inputCount gateCount).castSucc = input i := rfl

@[simp] theorem castSucc_gate (j : Fin gateCount) :
    (gate j : Wire inputCount gateCount).castSucc = gate j.castSucc := rfl

/-- Regard a wire as a wire of the same program continued by `extra` further gates. -/
def castAdd (extra : Nat) : Wire inputCount gateCount → Wire inputCount (gateCount + extra)
  | input i => input i
  | gate j => gate (j.castAdd extra)

@[simp] theorem castAdd_input (extra : Nat) (i : Fin inputCount) :
    (input i : Wire inputCount gateCount).castAdd extra = input i := rfl

@[simp] theorem castAdd_gate (extra : Nat) (j : Fin gateCount) :
    (gate j : Wire inputCount gateCount).castAdd extra = gate (j.castAdd extra) := rfl

/-- A wire in a namespace with one additional gate is either the new last gate or an
earlier wire. -/
@[elab_as_elim]
def lastCases {motive : Wire inputCount (gateCount + 1) → Sort*}
    (last : motive (gate (Fin.last gateCount)))
    (castSucc : ∀ wire : Wire inputCount gateCount, motive wire.castSucc) :
    ∀ wire, motive wire
  | input i => castSucc (input i)
  | gate j =>
      Fin.lastCases (motive := fun j => motive (gate j)) last (fun j => castSucc (gate j)) j

end Wire

/-- A renaming of gate wires that fixes every original input. Gate wires may be
sent to either inputs or gates in the target namespace. -/
structure Wire.Renaming (inputCount sourceGateCount targetGateCount : Nat) where
  /-- The target wire representing each source gate. -/
  gates : Fin sourceGateCount → Wire inputCount targetGateCount

namespace Wire.Renaming

variable {inputCount gateCount sourceGateCount middleGateCount targetGateCount : Nat}
variable {U : Type*}

/-- Apply an input-fixing wire renaming. -/
def apply (ρ : Wire.Renaming inputCount sourceGateCount targetGateCount) :
    Wire inputCount sourceGateCount → Wire inputCount targetGateCount :=
  Wire.elim Wire.input ρ.gates

instance : CoeFun (Wire.Renaming inputCount sourceGateCount targetGateCount)
    fun _ => Wire inputCount sourceGateCount → Wire inputCount targetGateCount :=
  ⟨apply⟩

@[simp] theorem apply_input
    (ρ : Wire.Renaming inputCount sourceGateCount targetGateCount) (input : Fin inputCount) :
    ρ (Wire.input input) = Wire.input input := rfl

@[simp] theorem apply_gate
    (ρ : Wire.Renaming inputCount sourceGateCount targetGateCount) (gate : Fin sourceGateCount) :
    ρ (Wire.gate gate) = ρ.gates gate := rfl

/-- The identity wire renaming. -/
def id : Wire.Renaming inputCount gateCount gateCount where
  gates := Wire.gate

@[simp] theorem id_apply (wire : Wire inputCount gateCount) :
    (id : Wire.Renaming inputCount gateCount gateCount) wire = wire := by
  cases wire <;> rfl

/-- Compose input-fixing wire renamings. -/
def comp
    (outer : Wire.Renaming inputCount middleGateCount targetGateCount)
    (inner : Wire.Renaming inputCount sourceGateCount middleGateCount) :
    Wire.Renaming inputCount sourceGateCount targetGateCount where
  gates := outer ∘ inner.gates

@[simp] theorem comp_apply
    (outer : Wire.Renaming inputCount middleGateCount targetGateCount)
    (inner : Wire.Renaming inputCount sourceGateCount middleGateCount)
    (wire : Wire inputCount sourceGateCount) :
    (outer.comp inner) wire = outer (inner wire) := by
  cases wire <;> rfl

/-- Include all wires into a namespace with one additional gate. -/
def castSucc : Wire.Renaming inputCount gateCount (gateCount + 1) where
  gates := fun gate => Wire.gate gate.castSucc

@[simp] theorem castSucc_apply (wire : Wire inputCount gateCount) :
    (castSucc : Wire.Renaming inputCount gateCount (gateCount + 1)) wire = wire.castSucc := by
  cases wire <;> rfl

/-- Extend a renaming while replacing the new last gate by an existing wire. -/
def skipLast
    (prior : Wire.Renaming inputCount sourceGateCount targetGateCount)
    (replacement : Wire inputCount targetGateCount) :
    Wire.Renaming inputCount (sourceGateCount + 1) targetGateCount where
  gates := Fin.lastCases replacement prior.gates

@[simp] theorem skipLast_gates_last
    (prior : Wire.Renaming inputCount sourceGateCount targetGateCount)
    (replacement : Wire inputCount targetGateCount) :
    (prior.skipLast replacement).gates (Fin.last sourceGateCount) = replacement := by
  simp [skipLast]

@[simp] theorem skipLast_castSucc
    (prior : Wire.Renaming inputCount sourceGateCount targetGateCount)
    (replacement : Wire inputCount targetGateCount)
    (wire : Wire inputCount sourceGateCount) :
    prior.skipLast replacement wire.castSucc = prior wire := by
  cases wire <;> simp [skipLast]

/-- Extend a renaming and retain the new last gate as a fresh target gate. -/
def appendLast
    (prior : Wire.Renaming inputCount sourceGateCount targetGateCount) :
    Wire.Renaming inputCount (sourceGateCount + 1) (targetGateCount + 1) where
  gates := Fin.lastCases (Wire.gate (Fin.last targetGateCount)) fun gate =>
    (prior.gates gate).castSucc

@[simp] theorem appendLast_gates_last
    (prior : Wire.Renaming inputCount sourceGateCount targetGateCount) :
    prior.appendLast.gates (Fin.last sourceGateCount) = Wire.gate (Fin.last targetGateCount) := by
  simp [appendLast]

@[simp] theorem appendLast_castSucc
    (prior : Wire.Renaming inputCount sourceGateCount targetGateCount)
    (wire : Wire inputCount sourceGateCount) :
    prior.appendLast wire.castSucc = (prior wire).castSucc := by
  cases wire <;> simp [appendLast]

/-- Rename gate wires by a permutation. -/
def ofPermutation (permutation : Equiv.Perm (Fin gateCount)) :
    Wire.Renaming inputCount gateCount gateCount where
  gates := fun gate => Wire.gate (permutation gate)

theorem ofPermutation_gate
    (permutation : Equiv.Perm (Fin gateCount)) (gate : Fin gateCount) :
    (ofPermutation permutation : Wire.Renaming inputCount gateCount gateCount) (Wire.gate gate) =
      Wire.gate (permutation gate) := rfl

/-- A source and target gate valuation agree along a renaming when they agree
on the image of every source gate. Original inputs agree automatically. -/
theorem value_apply
    (ρ : Wire.Renaming inputCount sourceGateCount targetGateCount)
    (inputs : Fin inputCount → U)
    (oldGates : Fin sourceGateCount → U)
    (newGates : Fin targetGateCount → U)
    (preservesGates : ∀ gate, Wire.elim inputs newGates (ρ.gates gate) = oldGates gate)
    (wire : Wire inputCount sourceGateCount) :
    Wire.elim inputs newGates (ρ wire) = Wire.elim inputs oldGates wire := by
  cases wire with
  | input => rfl
  | gate gate => exact preservesGates gate

end Wire.Renaming

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Program; normalized SHA-256 021dc142fe7fd5ed6d9e744369c762dcaec8f7b0a96e4b032aeff4d094443816. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Straight-line programs

A program is a topologically ordered sequence of gates. Each `Line` records an
operation and its argument wires. The gate-count index ensures that wires refer
only to original inputs or earlier gates.

This file defines

* lines, their evaluation and depth, and `Line.mapWires` together with the
  transport lemmas `Line.eval_mapWires` and `Line.eval_mapRenaming`;
* programs, their table of gate values `Program.evalVector`, the gate valuation
  `Program.eval`, the input-and-gate valuation
  `Program.trace`, gate depths, and the bounded-fan-in predicate
  `Program.FanInAtMost`;
* folds over program lines in execution order (`Program.foldl`) and reverse
  execution order (`Program.foldr`), with `Program.foldl_rel` and `Program.foldr_rel`
  for proving that the steps preserve a relation between accumulators;
* the scalar views `Program.gateFunction` and `Program.wireFunction`, and the
  widened line collection `Program.lines` with `Program.lines_eval`.

Evaluation of lines and programs commutes with homomorphisms
(`Line.map_eval`, `Program.map_eval`, `Program.map_trace`).
-/


namespace Cslib.Circuits

universe v u u₁ u₂

variable {σ : Signature.{v}} {inputCount gateCount : Nat}
variable {sourceInputCount targetInputCount sourceGateCount targetGateCount : Nat}
variable {U : Type u} {U₁ : Type u₁} {U₂ : Type u₂}
variable {α : Type u₁} {β : Type u₂}

/-- One gate together with the wires supplying its arguments. -/
structure Line (σ : Signature) (inputCount gateCount : Nat) where
  /-- The operation performed by the gate. -/
  op : σ.Op
  /-- The wire supplying each argument of the operation. -/
  wires : Fin (σ.Arity op) → Wire inputCount gateCount

/-- A line is an operation symbol together with a tuple of argument wires. -/
def Line.equiv (σ : Signature) (inputCount gateCount : Nat) :
    Line σ inputCount gateCount ≃ Σ op : σ.Op, Fin (σ.Arity op) → Wire inputCount gateCount where
  toFun line := ⟨line.op, line.wires⟩
  invFun line := ⟨line.1, line.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[ext (iff := false)]
protected theorem Line.ext {l₁ l₂ : Line σ inputCount gateCount} (hop : l₁.op = l₂.op)
    (hw : l₁.wires = hop ▸ l₂.wires) : l₁ = l₂ := by
  cases l₁
  cases l₂
  cases hop
  dsimp only at hw
  rw [hw]

/-- Map the inputs of a line through a function, if it is connected to any. -/
@[implicit_reducible, simps -fullyApplied op wires]
def Line.mapInputs {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (l : Line σ inputCount gateCount) : Line σ inputCount' gateCount where
  op := l.op
  wires := .mapInputs f ∘ l.wires

@[simp] theorem Line.mapInputs_id :
    (Line.mapInputs id : Line σ inputCount gateCount → Line σ inputCount gateCount) = id := by
  funext line
  ext <;> simp

@[simp]
theorem Line.mapInputs_mapInputs {inputCount' inputCount'' : ℕ}
    (g : Fin inputCount' → Fin inputCount'') (f : Fin inputCount → Fin inputCount')
    (l : Line σ inputCount gateCount) : (l.mapInputs f).mapInputs g = l.mapInputs (g ∘ f) := by
  ext <;> simp

/-- Apply a function to every wire read by a line. -/
def Line.mapWires
    (line : Line σ sourceInputCount sourceGateCount)
    (wireMap : Wire sourceInputCount sourceGateCount → Wire targetInputCount targetGateCount) :
    Line σ targetInputCount targetGateCount where
  op := line.op
  wires := wireMap ∘ line.wires

@[simp] theorem Line.mapWires_op
    (line : Line σ sourceInputCount sourceGateCount)
    (wireMap : Wire sourceInputCount sourceGateCount → Wire targetInputCount targetGateCount) :
    (line.mapWires wireMap).op = line.op := rfl

@[simp] theorem Line.mapWires_wires
    (line : Line σ sourceInputCount sourceGateCount)
    (wireMap : Wire sourceInputCount sourceGateCount → Wire targetInputCount targetGateCount)
    (argument : Fin (σ.Arity line.op)) :
    (line.mapWires wireMap).wires argument = wireMap (line.wires argument) := rfl

/-- A topologically ordered straight-line program, indexed by its gate count. -/
inductive Program (σ : Signature.{v}) (inputCount : Nat) : Nat → Type v where
  | empty : Program σ inputCount 0
  | gate {gateCount : Nat} :
      Program σ inputCount gateCount → Line σ inputCount gateCount →
        Program σ inputCount (gateCount + 1)

/-- The empty program is the only program with no gates. -/
def Program.emptyEquiv (σ : Signature) (inputCount : Nat) : Program σ inputCount 0 ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := .empty
  left_inv p := by cases p; rfl
  right_inv x := by cases x; rfl

/-- A nonempty program is a prefix followed by its last gate. -/
def Program.gateEquiv (σ : Signature) (inputCount gateCount : Nat) :
    Program σ inputCount (gateCount + 1) ≃
      Program σ inputCount gateCount × Line σ inputCount gateCount where
  toFun | .gate p line => (p, line)
  invFun p := p.1.gate p.2
  left_inv p := by cases p; rfl
  right_inv _ := rfl

/-- Fold the lines from the first gate to the last. The step accepts a line at any gate count,
retaining its original bound on references to previous gates. -/
def Program.foldl {gateCount : Nat} (p : Program σ inputCount gateCount)
    (f : ∀ {k : Nat}, α → Line σ inputCount k → α) (init : α) : α :=
  match p with
  | .empty => init
  | .gate q line => f (q.foldl f init) line

@[simp] theorem Program.foldl_empty
    (f : ∀ {k : Nat}, α → Line σ inputCount k → α) (init : α) :
    (Program.empty : Program σ inputCount 0).foldl f init = init := rfl

@[simp] theorem Program.foldl_gate (p : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (f : ∀ {k : Nat}, α → Line σ inputCount k → α) (init : α) :
    (p.gate line).foldl f init = f (p.foldl f init) line := rfl

/-- Two left folds preserve a relation if their initial accumulators are related and each
pair of steps preserves it. For example, use equality or an order relation. -/
theorem Program.foldl_rel (p : Program σ inputCount gateCount) (R : α → β → Prop)
    {f : ∀ {k : Nat}, α → Line σ inputCount k → α}
    {f' : ∀ {k : Nat}, β → Line σ inputCount k → β}
    {a : α} {b : β} (hinit : R a b)
    (hstep : ∀ {k : Nat} {a : α} {b : β} (line : Line σ inputCount k),
      R a b → R (f a line) (f' b line)) : R (p.foldl f a) (p.foldl f' b) := by
  induction p with
  | empty => exact hinit
  | gate q line ih => exact hstep line ih

/-- Fold the lines from the last gate to the first. Each line retains its original bound on
references to previous gates, and the step receives the line before the accumulator. -/
def Program.foldr {gateCount : Nat} (p : Program σ inputCount gateCount)
    (f : ∀ {k : Nat}, Line σ inputCount k → α → α) (init : α) : α :=
  match p with
  | .empty => init
  | .gate q line => q.foldr f (f line init)

@[simp] theorem Program.foldr_empty
    (f : ∀ {k : Nat}, Line σ inputCount k → α → α) (init : α) :
    (Program.empty : Program σ inputCount 0).foldr f init = init := rfl

@[simp] theorem Program.foldr_gate (p : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (f : ∀ {k : Nat}, Line σ inputCount k → α → α) (init : α) :
    (p.gate line).foldr f init = p.foldr f (f line init) := rfl

/-- Two right folds preserve a relation if their initial accumulators are related and each
pair of steps preserves it. -/
theorem Program.foldr_rel (p : Program σ inputCount gateCount) (R : α → β → Prop)
    {f : ∀ {k : Nat}, Line σ inputCount k → α → α}
    {f' : ∀ {k : Nat}, Line σ inputCount k → β → β}
    {a : α} {b : β} (hinit : R a b)
    (hstep : ∀ {k : Nat} {a : α} {b : β} (line : Line σ inputCount k),
      R a b → R (f line a) (f' line b)) : R (p.foldr f a) (p.foldr f' b) := by
  induction p generalizing a b with
  | empty => exact hinit
  | gate q line ih => exact ih (hstep line hinit)

/-- Map the inputs of a program through a function. -/
def Program.mapInputs {gateCount inputCount' : ℕ} (f : Fin inputCount → Fin inputCount') :
    Program σ inputCount gateCount → Program σ inputCount' gateCount
  | .empty => .empty
  | .gate p l => .gate (p.mapInputs f) (l.mapInputs f)

@[simp]
theorem Program.mapInputs_empty {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount') :
    (.empty : Program σ inputCount 0).mapInputs f = .empty :=
  rfl

@[simp]
theorem Program.mapInputs_gate {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (p : Program σ inputCount gateCount) (l : Line σ inputCount gateCount) :
    (p.gate l).mapInputs f = .gate (p.mapInputs f) (l.mapInputs f) :=
  rfl

@[simp] theorem Program.mapInputs_id :
    (Program.mapInputs id :
      Program σ inputCount gateCount → Program σ inputCount gateCount) = id := by
  funext program
  induction program with
  | empty => rfl
  | gate p line ih => simp only [Program.mapInputs_gate, ih, Line.mapInputs_id, id_eq]

@[simp]
theorem Program.mapInputs_mapInputs {inputCount' inputCount'' : ℕ}
    (g : Fin inputCount' → Fin inputCount'') (f : Fin inputCount → Fin inputCount')
    (p : Program σ inputCount gateCount) : (p.mapInputs f).mapInputs g = p.mapInputs (g ∘ f) := by
  induction p <;> simp! [*]

/-- Every gate in a program has at most `r` arguments. -/
def Program.FanInAtMost {gateCount : Nat} : (program : Program σ inputCount gateCount) → Nat → Prop
  | .empty, _ => True
  | .gate program line, r =>
      program.FanInAtMost r ∧ σ.Arity line.op ≤ r

/-- Bounded fan-in is decidable for every concrete program. -/
instance Program.instDecidableFanInAtMost {gateCount : Nat}
    (program : Program σ inputCount gateCount)
    (r : Nat) : Decidable (program.FanInAtMost r) :=
  match program with
  | .empty => isTrue trivial
  | .gate prior line =>
      @instDecidableAnd (prior.FanInAtMost r)
        (σ.Arity line.op ≤ r)
        (Program.instDecidableFanInAtMost prior r) inferInstance

/-- Evaluate a line from the values of the inputs and preceding gates. -/
def Line.eval
    (line : Line σ inputCount gateCount)
    (i : Interpretation σ U)
    (inputs : Fin inputCount → U)
    (gates : Fin gateCount → U) : U :=
  i line.op (Wire.elim inputs gates ∘ line.wires)

/-- Mapping a line's wires preserves evaluation when the new valuation agrees
with the old valuation along the map. The source and target input namespaces
may differ. -/
theorem Line.eval_mapWires
    (line : Line σ sourceInputCount sourceGateCount)
    (wireMap : Wire sourceInputCount sourceGateCount → Wire targetInputCount targetGateCount)
    (interpretation : Interpretation σ U)
    (oldInputs : Fin sourceInputCount → U)
    (newInputs : Fin targetInputCount → U)
    (oldGates : Fin sourceGateCount → U)
    (newGates : Fin targetGateCount → U)
    (preserves : ∀ wire,
      Wire.elim newInputs newGates (wireMap wire) = Wire.elim oldInputs oldGates wire) :
    (line.mapWires wireMap).eval interpretation newInputs newGates =
      line.eval interpretation oldInputs oldGates := by
  unfold Line.mapWires Line.eval
  congr 1
  funext argument
  simp only [Function.comp_apply]
  exact preserves (line.wires argument)

/-- Evaluating a line with relabeled inputs precomposes its input valuation. -/
@[simp] theorem Line.eval_mapInputs {inputCount' : ℕ}
    (line : Line σ inputCount gateCount) (f : Fin inputCount → Fin inputCount')
    (i : Interpretation σ U) (inputs : Fin inputCount' → U) (gates : Fin gateCount → U) :
    (line.mapInputs f).eval i inputs gates = line.eval i (inputs ∘ f) gates :=
  line.eval_mapWires (Wire.mapInputs f) i (inputs ∘ f) inputs gates gates
    (Wire.elim_mapInputs f inputs gates)

/-- Specialization of `Line.eval_mapWires` to an input-fixing wire renaming. -/
theorem Line.eval_mapRenaming
    (line : Line σ inputCount sourceGateCount)
    (ρ : Wire.Renaming inputCount sourceGateCount targetGateCount)
    (interpretation : Interpretation σ U)
    (inputs : Fin inputCount → U)
    (oldGates : Fin sourceGateCount → U)
    (newGates : Fin targetGateCount → U)
    (preservesGates : ∀ gate, Wire.elim inputs newGates (ρ.gates gate) = oldGates gate) :
    (line.mapWires ρ).eval interpretation inputs newGates =
      line.eval interpretation inputs oldGates := by
  apply Line.eval_mapWires
  exact ρ.value_apply inputs oldGates newGates preservesGates

/-- The depth of a line, given the depth of every wire it may read. -/
def Line.depth
    (line : Line σ inputCount gateCount)
    (wireDepths : Wire inputCount gateCount → Nat) : Nat :=
  Nat.succ <| Fin.foldl (σ.Arity line.op)
    (fun depth k => max depth (wireDepths (line.wires k))) 0

/-- Evaluating a line commutes with a homomorphism. -/
theorem Line.map_eval
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    (line : Line σ inputCount gateCount)
    (h : Homomorphism i₁ i₂)
    (inputs : Fin inputCount → U₁)
    (gates : Fin gateCount → U₁) :
    h.map (line.eval i₁ inputs gates) =
      line.eval i₂ (h.map ∘ inputs) (h.map ∘ gates) := by
  rw [Line.eval, Line.eval, h.homomorphic]
  congr 1
  funext k
  simp only [Function.comp_apply]
  cases line.wires k <;> rfl

/-- Evaluate every gate in a program into a vector in a single pass. -/
def Program.evalVector {gateCount : Nat}
    (p : Program σ inputCount gateCount)
    (i : Interpretation σ U)
    (x : Fin inputCount → U) : Vector U gateCount :=
  match p with
  | .empty => #v[]
  | .gate p line =>
      let prior := p.evalVector i x
      prior.push (line.eval i x fun k => prior[k])

/-- The value of each gate. Bind `p.eval i x` once when reading several gates.
The first lookup computes the table, and later lookups through that valuation reuse it.
`macro_inline` lets a partially applied call allocate the shared thunk before receiving
the gate index. -/
@[macro_inline] def Program.eval {gateCount : Nat}
    (p : Program σ inputCount gateCount)
    (i : Interpretation σ U)
    (x : Fin inputCount → U) : Fin gateCount → U :=
  let values := Thunk.mk fun _ => p.evalVector i x
  fun j => values.get[j]

@[simp] theorem Program.eval_gate_last
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (input : Fin inputCount → U) :
    (program.gate line).eval interpretation input (Fin.last gateCount) =
      line.eval interpretation input (program.eval interpretation input) := by
  simp [Program.eval, Thunk.get, Program.evalVector]

@[simp] theorem Program.eval_gate_castSucc
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (input : Fin inputCount → U)
    (gate : Fin gateCount) :
    (program.gate line).eval interpretation input gate.castSucc =
      program.eval interpretation input gate := by
  simp [Program.eval, Thunk.get, Program.evalVector]

/-- Evaluating a program with relabeled inputs precomposes its input valuation. -/
@[simp] theorem Program.eval_mapInputs {inputCount' : ℕ}
    (program : Program σ inputCount gateCount) (f : Fin inputCount → Fin inputCount')
    (i : Interpretation σ U) (inputs : Fin inputCount' → U) :
    (program.mapInputs f).eval i inputs = program.eval i (inputs ∘ f) := by
  induction program with
  | empty => rfl
  | gate p line ih =>
    funext k
    cases k using Fin.lastCases <;> simp [ih]

/-- Looking up a gate in the table gives its value under `Program.eval`. -/
@[simp] theorem Program.evalVector_getElem
    (p : Program σ inputCount gateCount) (i : Interpretation σ U) (x : Fin inputCount → U)
    (j : Fin gateCount) : (p.evalVector i x)[j.val] = p.eval i x j := rfl

/-- Add each operation's cost to the greatest depth of its arguments.
A nullary gate has depth equal to its own cost. -/
def depthInterpretation (cost : σ.Op → Nat) : Interpretation σ Nat :=
  fun op depths => Fin.foldl (σ.Arity op) (fun depth k => max depth (depths k)) 0 + cost op

/-- The depth of every gate in a program. Inputs have implicit depth zero. -/
@[macro_inline] def Program.depths (p : Program σ inputCount gateCount) : Fin gateCount → Nat :=
  p.eval (depthInterpretation fun _ => 1) (fun _ => 0)

/-- The depth of every input or gate wire in a program. -/
@[macro_inline] def Program.wireDepths (p : Program σ inputCount gateCount) :
    Wire inputCount gateCount → Nat :=
  Wire.elim (fun _ => 0) p.depths

/-- The maximum depth of any gate in a program. -/
def Program.depth (p : Program σ inputCount gateCount) : Nat :=
  let depths := p.depths
  Fin.foldl gateCount (fun depth k => max depth (depths k)) 0

/-- Evaluating a program commutes with a homomorphism. -/
theorem Program.map_eval
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    (p : Program σ inputCount gateCount)
    (h : Homomorphism i₁ i₂)
    (x : Fin inputCount → U₁) :
    h.map ∘ p.eval i₁ x = p.eval i₂ (h.map ∘ x) := by
  induction p with
  | empty => exact Subsingleton.elim _ _
  | gate q line ih =>
    funext k
    cases k using Fin.lastCases <;> simp [← ih, Line.map_eval]

/-- The value of every input and gate wire. -/
@[macro_inline] def Program.trace
    (p : Program σ inputCount gateCount)
    (i : Interpretation σ U)
    (x : Fin inputCount → U) : Wire inputCount gateCount → U :=
  Wire.elim x (p.eval i x)

@[simp] theorem Program.trace_input
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (input : Fin inputCount → U)
    (sourceInput : Fin inputCount) :
    program.trace interpretation input (Wire.input sourceInput) =
      input sourceInput := rfl

@[simp] theorem Program.trace_gate_castSucc
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (input : Fin inputCount → U)
    (wire : Wire inputCount gateCount) :
    (program.gate line).trace interpretation input wire.castSucc =
      program.trace interpretation input wire := by
  cases wire <;> simp [Program.trace]

/-- The interpretation that computes the original inputs supporting a wire. -/
def supportInterpretation (σ : Signature) (inputCount : ℕ) :
    Interpretation σ (Finset (Fin inputCount)) :=
  fun _ supports => Finset.univ.biUnion supports

/-- The original inputs supporting a line, given the support of each wire it may read. -/
def Line.inputSupport
    (line : Line σ inputCount gateCount)
    (wireSupport : Wire inputCount gateCount → Finset (Fin inputCount)) :
    Finset (Fin inputCount) :=
  Finset.univ.biUnion fun argument => wireSupport (line.wires argument)

@[simp] theorem Line.mem_inputSupport
    {line : Line σ inputCount gateCount}
    {wireSupport : Wire inputCount gateCount → Finset (Fin inputCount)}
    {input : Fin inputCount} :
    input ∈ line.inputSupport wireSupport ↔
      ∃ argument, input ∈ wireSupport (line.wires argument) := by
  simp [Line.inputSupport]

/-- The original inputs that can reach a wire through the program. -/
def Program.wireSupport
    (program : Program σ inputCount gateCount) :
    Wire inputCount gateCount → Finset (Fin inputCount) :=
  program.trace (supportInterpretation σ inputCount) (fun input => {input})

@[simp] theorem Program.wireSupport_input
    (program : Program σ inputCount gateCount)
    (input : Fin inputCount) :
    program.wireSupport (.input input) = {input} :=
  rfl

@[simp] theorem Program.wireSupport_gate_castSucc
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (wire : Wire inputCount gateCount) :
    (program.gate line).wireSupport wire.castSucc = program.wireSupport wire :=
  program.trace_gate_castSucc line
    (supportInterpretation σ inputCount) (fun input => {input}) wire

@[simp] theorem Program.wireSupport_gate_last
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount) :
    (program.gate line).wireSupport (.gate (Fin.last gateCount)) =
      line.inputSupport program.wireSupport := by
  change
    (program.gate line).eval
        (supportInterpretation σ inputCount) (fun input => {input})
        (Fin.last gateCount) = _
  rw [Program.eval_gate_last]
  rfl

/-- Program traces agree on a wire when its supporting inputs agree. -/
theorem Program.trace_congr
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (left right : Fin inputCount → U)
    (wire : Wire inputCount gateCount)
    (agree : ∀ input ∈ program.wireSupport wire, left input = right input) :
    program.trace interpretation left wire =
      program.trace interpretation right wire := by
  induction program with
  | empty =>
      cases wire with
      | input input => exact agree input (by simp)
      | gate gate => exact Fin.elim0 gate
  | @gate gateCount program line ih =>
      induction wire using Wire.lastCases with
      | last =>
          change
            (program.gate line).eval interpretation left (Fin.last gateCount) =
              (program.gate line).eval interpretation right (Fin.last gateCount)
          rw [Program.eval_gate_last, Program.eval_gate_last]
          unfold Line.eval
          congr 1 with argument
          apply ih (line.wires argument)
          intro input present
          apply agree input
          rw [Program.wireSupport_gate_last]
          exact Line.mem_inputSupport.mpr ⟨argument, present⟩
      | castSucc wire =>
          rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
          apply ih wire
          simpa using agree

/-- Evaluating every input and gate wire commutes with a homomorphism. -/
theorem Program.map_trace
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    (p : Program σ inputCount gateCount)
    (h : Homomorphism i₁ i₂)
    (x : Fin inputCount → U₁) :
    h.map ∘ p.trace i₁ x = p.trace i₂ (h.map ∘ x) := by
  funext wire
  cases wire with
  | input => rfl
  | gate gate => exact congrFun (p.map_eval h x) gate

/-- The scalar function computed by an internal gate. -/
def Program.gateFunction
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (gate : Fin gateCount)
    (input : Fin inputCount → U) : U :=
  program.eval interpretation input gate

/-- The scalar function carried by an input or internal-gate wire. -/
def Program.wireFunction
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (wire : Wire inputCount gateCount)
    (input : Fin inputCount → U) : U :=
  program.trace interpretation input wire

@[simp] theorem Program.gateFunction_apply
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (gate : Fin gateCount)
    (input : Fin inputCount → U) :
    program.gateFunction interpretation gate input =
      program.eval interpretation input gate := rfl

@[simp] theorem Program.wireFunction_input
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (inputWire : Fin inputCount) :
    program.wireFunction interpretation (Wire.input inputWire) =
      fun input => input inputWire := rfl

@[simp] theorem Program.wireFunction_gate
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (gate : Fin gateCount) :
    program.wireFunction interpretation (Wire.gate gate) =
      program.gateFunction interpretation gate := rfl

@[simp] theorem Program.gateFunction_gate_last
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (interpretation : Interpretation σ U) :
    (program.gate line).gateFunction interpretation (Fin.last gateCount) =
      fun input => line.eval interpretation input
        (program.eval interpretation input) := by
  funext input
  exact Program.eval_gate_last program line interpretation input

@[simp] theorem Program.gateFunction_gate_castSucc
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (gate : Fin gateCount) :
    (program.gate line).gateFunction interpretation gate.castSucc =
      program.gateFunction interpretation gate := by
  funext input
  exact Program.eval_gate_castSucc program line interpretation input gate

@[simp] theorem Program.trace_gateWire
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (input : Fin inputCount → U)
    (gate : Fin gateCount) :
    program.trace interpretation input (Wire.gate gate) =
      program.gateFunction interpretation gate input := rfl

/-- The program's lines, each widened to the final wire namespace. -/
def Program.lines {gateCount : Nat} :
    (program : Program σ inputCount gateCount) → Fin gateCount → Line σ inputCount gateCount
  | .empty => Fin.elim0
  | @Program.gate _ _ gateCount program line =>
      Fin.lastCases
        (line.mapWires Wire.Renaming.castSucc)
        (fun gate => (program.lines gate).mapWires Wire.Renaming.castSucc)

@[simp] theorem Program.lines_gate_last
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount) :
    (program.gate line).lines (Fin.last gateCount) =
      line.mapWires Wire.Renaming.castSucc := by
  simp [Program.lines]

@[simp] theorem Program.lines_gate_castSucc
    (program : Program σ inputCount gateCount)
    (line : Line σ inputCount gateCount)
    (gate : Fin gateCount) :
    (program.gate line).lines gate.castSucc =
      (program.lines gate).mapWires Wire.Renaming.castSucc := by
  simp [Program.lines]

/-- A widened line evaluates to the value of its corresponding program gate. -/
theorem Program.lines_eval
    (program : Program σ inputCount gateCount)
    (interpretation : Interpretation σ U)
    (input : Fin inputCount → U)
    (gate : Fin gateCount) :
    (program.lines gate).eval interpretation input
        (program.eval interpretation input) =
      program.eval interpretation input gate := by
  induction program with
  | empty => exact Fin.elim0 gate
  | @gate gateCount program line ih =>
      have evalWidened (oldLine : Line σ inputCount gateCount) :
          (oldLine.mapWires Wire.Renaming.castSucc).eval interpretation input
              ((program.gate line).eval interpretation input) =
            oldLine.eval interpretation input
              (program.eval interpretation input) := by
        apply Line.eval_mapWires
        intro wire
        simpa only [Wire.Renaming.castSucc_apply, Program.trace] using
          Program.trace_gate_castSucc program line interpretation input wire
      refine Fin.lastCases ?_ (fun priorGate => ?_) gate
      · simpa only [Program.lines_gate_last, Program.eval_gate_last] using
          evalWidened line
      · simp only [Program.lines_gate_castSucc, Program.eval_gate_castSucc]
        exact (evalWidened (program.lines priorGate)).trans (ih priorGate)

/-- A valuation satisfying every gate equation is the program's evaluation. -/
theorem Program.eq_eval_of_forall_lines_eval
    (p : Program σ inputCount gateCount) (i : Interpretation σ U) (x : Fin inputCount → U)
    (values : Fin gateCount → U)
    (h : ∀ gate, (p.lines gate).eval i x values = values gate) :
    values = p.eval i x := by
  induction p with
  | empty => exact Subsingleton.elim _ _
  | @gate g p line ih =>
      have hmap (l : Line σ inputCount g) :
          (l.mapWires Wire.Renaming.castSucc).eval i x values =
            l.eval i x (values ∘ Fin.castSucc) := by
        apply Line.eval_mapWires
        intro w
        cases w <;> rfl
      have hp : values ∘ Fin.castSucc = p.eval i x :=
        ih _ (fun gate => by simpa [hmap] using h gate.castSucc)
      funext gate
      refine Fin.lastCases ?_ (fun gate => ?_) gate
      · simpa [hmap, hp] using (h (Fin.last g)).symm
      · simpa using congrFun hp gate

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Basic; normalized SHA-256 760ddd3e700a3ce5721e65fb35f6bd42d7162a09f51579c0ca64acc52bda9ece. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Circuits

A circuit is a straight-line `Program` together with a choice of output wires.
Any input or internal-gate wire may be designated as an output, and designating
an output is free: projections and duplicated outputs cost no gates. The size
of a circuit is its gate count and its depth is the maximum depth of a
designated output wire.

For the standard Boolean circuit model, see [Arora and Barak, Section 6.1][AroraBarak09].
Here a topological ordering is part of the representation, and the Boolean gate
basis is generalized to an arbitrary `Signature` and `Interpretation`. Our size
counts only operation gates; Arora and Barak count all nodes, including inputs.
An output wire may also supply a later gate.

A circuit computes a function with as many values as it has outputs when its designated
outputs agree with the function on every input; a single-valued function `f`, written `single f`,
is computed by a circuit with one output. Evaluation commutes with homomorphisms of interpretations.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Section 6.1][AroraBarak09]
-/


namespace Cslib.Circuits

universe v u u₁ u₂

variable {σ : Signature.{v}} {inputCount outputCount : Nat}
variable {U : Type u} {U₁ : Type u₁} {U₂ : Type u₂}

/-- A straight-line program with designated output wires. -/
structure Circuit (σ : Signature) (inputCount outputCount : Nat) where
  /-- The number of gates in the program; inputs and designated outputs cost nothing. -/
  {size : Nat}
  /-- The internal gates of the circuit. -/
  program : Program σ inputCount size
  /-- The input or internal-gate wire carrying each output. -/
  outputs : Fin outputCount → Wire inputCount size

@[ext (iff := false)]
protected theorem Circuit.ext {c₁ c₂ : Circuit σ inputCount outputCount} (hsize : c₁.size = c₂.size)
    (hp : c₁.program = hsize ▸ c₂.program) (ho : c₁.outputs = hsize ▸ c₂.outputs) : c₁ = c₂ := by
  cases c₁
  cases c₂
  cases hsize
  dsimp only at hp ho
  rw [hp, ho]

/-- The zero-gate circuit whose outputs are the inputs chosen by `select`. Projections,
duplications, and permutations of the inputs cost no gates. -/
def Circuit.wiring (σ : Signature) (select : Fin outputCount → Fin inputCount) :
    Circuit σ inputCount outputCount :=
  ⟨.empty, .input ∘ select⟩

/-- The zero-gate identity circuit, whose outputs are its inputs. -/
protected abbrev Circuit.id (σ : Signature) (inputCount : Nat) : Circuit σ inputCount inputCount :=
  .wiring σ id

@[simp] theorem Circuit.size_wiring (select : Fin outputCount → Fin inputCount) :
    (wiring σ select).size = 0 := rfl

@[simp] theorem Circuit.program_wiring (select : Fin outputCount → Fin inputCount) :
    (wiring σ select).program = .empty := rfl

@[simp] theorem Circuit.outputs_wiring (select : Fin outputCount → Fin inputCount) :
    (wiring σ select).outputs = .input ∘ select := rfl

/-- Map the inputs of a circuit through a function. -/
@[implicit_reducible, simps -fullyApplied size program outputs]
def Circuit.mapInputs {inputCount' : ℕ} (f : Fin inputCount → Fin inputCount')
    (c : Circuit σ inputCount outputCount) : Circuit σ inputCount' outputCount where
  size := c.size
  program := c.program.mapInputs f
  outputs := .mapInputs f ∘ c.outputs

@[simp] theorem Circuit.mapInputs_id :
    (Circuit.mapInputs id :
      Circuit σ inputCount outputCount → Circuit σ inputCount outputCount) = id := by
  funext c
  exact Circuit.ext rfl (by simp) (funext <| by simp)

@[simp]
theorem Circuit.mapInputs_mapInputs {inputCount' inputCount'' : ℕ}
    (g : Fin inputCount' → Fin inputCount'') (f : Fin inputCount → Fin inputCount')
    (c : Circuit σ inputCount outputCount) : (c.mapInputs f).mapInputs g = c.mapInputs (g ∘ f) :=
  Circuit.ext rfl (by simp) (funext <| by simp)

/-- Map the outputs of a circuit through a function. -/
@[implicit_reducible, simps -fullyApplied size program outputs]
def Circuit.comapOutputs {outputCount' : ℕ} (f : Fin outputCount' → Fin outputCount)
    (c : Circuit σ inputCount outputCount) : Circuit σ inputCount outputCount' where
  size := c.size
  program := c.program
  outputs := c.outputs ∘ f

@[simp] theorem Circuit.comapOutputs_id :
    (Circuit.comapOutputs id :
      Circuit σ inputCount outputCount → Circuit σ inputCount outputCount) = id := rfl

@[simp]
theorem Circuit.comapOutputs_comapOutputs {outputCount' outputCount'' : ℕ}
    (g : Fin outputCount'' → Fin outputCount') (f : Fin outputCount' → Fin outputCount)
    (c : Circuit σ inputCount outputCount) :
    (c.comapOutputs f).comapOutputs g = c.comapOutputs (f ∘ g) :=
  Circuit.ext rfl rfl (funext <| by simp)

/-- Every gate in a circuit has at most `r` arguments. -/
def Circuit.FanInAtMost (c : Circuit σ inputCount outputCount) (r : Nat) : Prop :=
  c.program.FanInAtMost r

/-- Bounded fan-in is decidable for every concrete circuit. -/
instance Circuit.instDecidableFanInAtMost
    (c : Circuit σ inputCount outputCount)
    (r : Nat) : Decidable (c.FanInAtMost r) :=
  Program.instDecidableFanInAtMost c.program r

@[simp] theorem Circuit.fanInAtMost_wiring (select : Fin outputCount → Fin inputCount)
    (r : Nat) : (Circuit.wiring σ select).FanInAtMost r := trivial

/-- The depth of every designated output wire in a circuit. -/
@[macro_inline] def Circuit.outputDepths (c : Circuit σ inputCount outputCount) :
    Fin outputCount → Nat :=
  c.program.wireDepths ∘ c.outputs

/-- The maximum depth of a designated output wire in a circuit. -/
def Circuit.depth (c : Circuit σ inputCount outputCount) : Nat :=
  let depths := c.outputDepths
  Fin.foldl outputCount (fun depth k => max depth (depths k)) 0

@[simp] theorem Circuit.outputDepths_wiring (select : Fin outputCount → Fin inputCount) :
    (Circuit.wiring σ select).outputDepths = fun _ => 0 := rfl

@[simp] theorem Circuit.depth_wiring (select : Fin outputCount → Fin inputCount) :
    (Circuit.wiring σ select).depth = 0 := by
  unfold Circuit.depth
  simp only [Circuit.outputDepths_wiring, Nat.max_zero]
  clear select
  induction outputCount with
  | zero => rfl
  | succ outputCount ih => simpa only [Fin.foldl_succ] using ih

/-- Read the designated output wires after evaluating the program. -/
@[macro_inline] def Circuit.eval
    (c : Circuit σ inputCount outputCount)
    (i : Interpretation σ U)
    (x : Fin inputCount → U) : Fin outputCount → U :=
  c.program.trace i x ∘ c.outputs

/-- The original inputs that can reach a designated output. -/
def Circuit.inputSupport
    (c : Circuit σ inputCount outputCount) : Finset (Fin inputCount) :=
  Finset.univ.biUnion fun output => c.program.wireSupport (c.outputs output)

@[simp] theorem Circuit.mem_inputSupport
    {c : Circuit σ inputCount outputCount}
    {input : Fin inputCount} :
    input ∈ c.inputSupport ↔
      ∃ output, input ∈ c.program.wireSupport (c.outputs output) := by
  simp [Circuit.inputSupport]

/-- Circuit evaluation depends only on the inputs that can reach an output. -/
theorem Circuit.dependsOn_eval
    (c : Circuit σ inputCount outputCount)
    (interpretation : Interpretation σ U) :
    DependsOn (c.eval interpretation) (c.inputSupport : Set (Fin inputCount)) := by
  intro left right agree
  funext output
  apply c.program.trace_congr interpretation left right (c.outputs output)
  intro input present
  exact agree input (Circuit.mem_inputSupport.mpr ⟨output, present⟩)

/-- Output `j` of a wiring circuit is input `select j`. -/
@[simp] theorem Circuit.eval_wiring (select : Fin outputCount → Fin inputCount)
    (interpretation : Interpretation σ U) (input : Fin inputCount → U) :
    (Circuit.wiring σ select).eval interpretation input = input ∘ select := rfl

/-- Evaluating a circuit with relabeled inputs precomposes its input valuation. -/
@[simp] theorem Circuit.eval_mapInputs {inputCount' : ℕ}
    (c : Circuit σ inputCount outputCount) (f : Fin inputCount → Fin inputCount')
    (i : Interpretation σ U) (inputs : Fin inputCount' → U) :
    (c.mapInputs f).eval i inputs = c.eval i (inputs ∘ f) := by
  funext output
  simp [Circuit.eval, Program.trace]

/-- Selecting output wires selects the corresponding values after evaluation. -/
@[simp] theorem Circuit.eval_comapOutputs {outputCount' : ℕ}
    (c : Circuit σ inputCount outputCount) (f : Fin outputCount' → Fin outputCount)
    (i : Interpretation σ U) (inputs : Fin inputCount → U) :
    (c.comapOutputs f).eval i inputs = c.eval i inputs ∘ f := rfl

/-- A circuit computes `f` when its outputs agree with `f` on every input. -/
def Circuit.Computes (c : Circuit σ inputCount outputCount)
    (interpretation : Interpretation σ U) (f : (Fin inputCount → U) → Fin outputCount → U) :
    Prop :=
  ∀ x, c.eval interpretation x = f x

/-- A single-valued function as a function with one output, which is what a circuit with one
output computes. -/
def single (f : (Fin inputCount → U) → U) : (Fin inputCount → U) → Fin 1 → U :=
  fun x _ => f x

@[simp] theorem single_apply (f : (Fin inputCount → U) → U) (x : Fin inputCount → U)
    (i : Fin 1) : single f x i = f x :=
  rfl

/-- A circuit computes `f` on the support `S` when its outputs agree with `f` on every input in
`S`; what `f` does outside `S` does not matter. -/
def Circuit.ComputesOn (c : Circuit σ inputCount outputCount)
    (interpretation : Interpretation σ U) (S : Set (Fin inputCount → U))
    (f : (Fin inputCount → U) → Fin outputCount → U) : Prop :=
  Set.EqOn (c.eval interpretation) f S

/-- Computing on every input is computing. -/
@[simp] theorem Circuit.computesOn_univ_iff (c : Circuit σ inputCount outputCount)
    (interpretation : Interpretation σ U) (f : (Fin inputCount → U) → Fin outputCount → U) :
    c.ComputesOn interpretation Set.univ f ↔ c.Computes interpretation f := by
  rw [Circuit.ComputesOn, Set.eqOn_univ, funext_iff]
  rfl

/-- A circuit that computes `f` computes it on every support. -/
theorem Circuit.Computes.computesOn {c : Circuit σ inputCount outputCount}
    {interpretation : Interpretation σ U} {f : (Fin inputCount → U) → Fin outputCount → U}
    (h : c.Computes interpretation f) (S : Set (Fin inputCount → U)) :
    c.ComputesOn interpretation S f :=
  fun x _ => h x

/-- A wiring circuit computes the selection of its inputs. -/
theorem Circuit.wiring_computes (select : Fin outputCount → Fin inputCount)
    (interpretation : Interpretation σ U) :
    (Circuit.wiring σ select).Computes interpretation fun x => x ∘ select := by
  intro x
  simp

/-- Evaluating a circuit commutes with a homomorphism. -/
theorem Circuit.map_eval
    {i₁ : Interpretation σ U₁}
    {i₂ : Interpretation σ U₂}
    (c : Circuit σ inputCount outputCount)
    (h : Homomorphism i₁ i₂)
    (x : Fin inputCount → U₁) :
    h.map ∘ c.eval i₁ x = c.eval i₂ (h.map ∘ x) := by
  funext k
  exact congrFun (c.program.map_trace h x) (c.outputs k)

/-- All internal-gate values followed by the designated output values. -/
@[macro_inline] def Circuit.computation
    (c : Circuit σ inputCount outputCount)
    (i : Interpretation σ U)
    (x : Fin inputCount → U) : Fin (c.size + outputCount) → U :=
  let gates := c.program.eval i x
  Fin.addCases gates (Wire.elim x gates ∘ c.outputs)

/-- The input and internal-gate values followed by the designated outputs. -/
@[macro_inline] def Circuit.trace
    (c : Circuit σ inputCount outputCount)
    (i : Interpretation σ U)
    (x : Fin inputCount → U) : Fin (inputCount + c.size + outputCount) → U :=
  let gates := c.program.eval i x
  Fin.addCases (Fin.addCases x gates) (Wire.elim x gates ∘ c.outputs)

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Composition; normalized SHA-256 b5735054e61ec275dc0847d5978d111274e05878120b2a60f52679e6b73c1eb5. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/



/-!
# Composing circuits

A program can be continued by a second program whose inputs are read from wires of the first.
Reading them from the outputs of a circuit gives sequential composition, `Circuit.comp`, which
evaluates to the composite of the two functions. Reading them from the original inputs gives
parallel composition on shared inputs, `Circuit.append`, whose outputs are those of the first
circuit followed by those of the second. In both cases the gate counts add.
-/


namespace Fin

variable {α : Type*} {m n : ℕ}

@[simp] theorem append_comp_castAdd (u : Fin m → α) (v : Fin n → α) :
    append u v ∘ castAdd n = u :=
  funext (append_left u v)

@[simp] theorem append_comp_natAdd (u : Fin m → α) (v : Fin n → α) :
    append u v ∘ natAdd m = v :=
  funext (append_right u v)

end Fin

namespace Cslib.Circuits

universe v u

variable {σ : Signature.{v}} {U : Type u} {n m p k g₁ g₂ : ℕ}

namespace Program

/-- For programs `p : Program σ n g₁` and `q : Program σ k g₂`, with
`feed : Fin k → Wire n g₁`, map a wire of `q` to its wire in the combined program.
Inputs follow `feed`, and gate indices are shifted past the gates of `p`.
This is the wire map used by `Program.append` below. -/
def appendedWire (feed : Fin k → Wire n g₁) : Wire k g₂ → Wire n (g₁ + g₂)
  | .input i => (feed i).castAdd g₂
  | .gate j => .gate (Fin.natAdd g₁ j)

@[simp] theorem appendedWire_input (feed : Fin k → Wire n g₁) (i : Fin k) :
    appendedWire (g₂ := g₂) feed (Wire.input i) = (feed i).castAdd g₂ := rfl

@[simp] theorem appendedWire_gate (feed : Fin k → Wire n g₁) (j : Fin g₂) :
    appendedWire feed (Wire.gate j) = Wire.gate (Fin.natAdd g₁ j) := rfl

/-- Continue `p` by `q`, reading the inputs of `q` from the wires `feed` of `p`. -/
def append (p : Program σ n g₁) (feed : Fin k → Wire n g₁)
    {g₂ : ℕ} (q : Program σ k g₂) : Program σ n (g₁ + g₂) :=
  match q with
  | .empty => p
  | .gate q line => .gate (p.append feed q) (line.mapWires (appendedWire feed))

variable (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (I : Interpretation σ U)
  (x : Fin n → U)

/-- The wires of `p` keep their values after `p` is continued. -/
theorem trace_append_castAdd (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).trace I x (w.castAdd g₂) = p.trace I x w := by
  induction q with
  | empty => cases w <;> rfl
  | gate q line ih => cases w <;> exact (Program.trace_gate_castSucc _ _ I x _).trans ih

/-- A wire of `q` carries, in the continued program, the value it has when `q` runs on the
values of the wires feeding it. -/
theorem trace_append_appendedWire (q : Program σ k g₂) (w : Wire k g₂) :
    (p.append feed q).trace I x (appendedWire feed w) =
      q.trace I (fun i => p.trace I x (feed i)) w := by
  induction q with
  | empty =>
    cases w with
    | input i => exact trace_append_castAdd p feed I x .empty (feed i)
    | gate j => exact j.elim0
  | gate q line ih =>
    cases w with
    | input i => exact trace_append_castAdd p feed I x _ (feed i)
    | gate j =>
      refine Fin.lastCases ?_ (fun j => ?_) j
      · refine (Program.eval_gate_last _ _ I x).trans ?_
        refine Eq.trans ?_ (Program.eval_gate_last q line I _).symm
        exact Line.eval_mapWires line (appendedWire feed) I _ x _ _ ih
      · exact (Program.trace_gate_castSucc _ _ I x (.gate (Fin.natAdd _ j))).trans
          ((ih (.gate j)).trans (Program.trace_gate_castSucc q line I _ (.gate j)).symm)

end Program

namespace Circuit

variable {I : Interpretation σ U}

/-- Feed the outputs of `c` to the inputs of `d`. -/
protected def comp (d : Circuit σ m p) (c : Circuit σ n m) : Circuit σ n p :=
  ⟨c.program.append c.outputs d.program, Program.appendedWire c.outputs ∘ d.outputs⟩

@[simp] theorem size_comp (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).size = c.size + d.size := rfl

@[simp]
theorem program_comp (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).program = c.program.append c.outputs d.program :=
  rfl

@[simp]
theorem outputs_comp (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).outputs = Program.appendedWire c.outputs ∘ d.outputs :=
  rfl

@[simp] theorem eval_comp (d : Circuit σ m p) (c : Circuit σ n m) (x : Fin n → U) :
    (d.comp c).eval I x = d.eval I (c.eval I x) := by
  funext o
  exact Program.trace_append_appendedWire c.program c.outputs I x d.program (d.outputs o)

/-- Run `c` and `d` on the same inputs, listing the outputs of `c` before those of `d`. -/
def append (c : Circuit σ n m) (d : Circuit σ n p) : Circuit σ n (m + p) :=
  ⟨c.program.append Wire.input d.program,
    Fin.append (Wire.castAdd d.size ∘ c.outputs)
      (Program.appendedWire Wire.input ∘ d.outputs)⟩

@[simp] theorem size_append (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).size = c.size + d.size := rfl

@[simp] theorem eval_append (c : Circuit σ n m) (d : Circuit σ n p) (x : Fin n → U) :
    (c.append d).eval I x = Fin.append (c.eval I x) (d.eval I x) := by
  funext o
  induction o using Fin.addCases with
  | left o =>
    simp only [eval, append, Function.comp_apply, Fin.append_left]
    exact Program.trace_append_castAdd c.program Wire.input I x d.program (c.outputs o)
  | right o =>
    simp only [eval, append, Function.comp_apply, Fin.append_right]
    exact Program.trace_append_appendedWire c.program Wire.input I x d.program _

/-- Feeding a circuit computing `f` into one computing `g` computes `g ∘ f`. -/
theorem Computes.comp {c : Circuit σ n m} {d : Circuit σ m p}
    {f : (Fin n → U) → Fin m → U} {g : (Fin m → U) → Fin p → U}
    (hc : c.Computes I f) (hd : d.Computes I g) : (d.comp c).Computes I (g ∘ f) := fun x => by
  rw [eval_comp, hc x, hd]
  rfl

/-- Circuits computing `f` and `g`, run side by side, compute their outputs together. -/
theorem Computes.append {c : Circuit σ n m} {d : Circuit σ n p}
    {f : (Fin n → U) → Fin m → U} {g : (Fin n → U) → Fin p → U}
    (hc : c.Computes I f) (hd : d.Computes I g) :
    (c.append d).Computes I (fun x => Fin.append (f x) (g x)) := fun x => by
  rw [eval_append, hc x, hd x]

/-- Feeding a circuit computing `f` on `S` into one computing `g` on the image of `S` computes
`g ∘ f` on `S`. -/
theorem ComputesOn.comp {c : Circuit σ n m} {d : Circuit σ m p} {S : Set (Fin n → U)}
    {f : (Fin n → U) → Fin m → U} {g : (Fin m → U) → Fin p → U}
    (hc : c.ComputesOn I S f) (hd : d.ComputesOn I (f '' S) g) :
    (d.comp c).ComputesOn I S (g ∘ f) := fun x hx => by
  rw [eval_comp, hc hx]
  exact hd ⟨x, hx, rfl⟩

/-- Circuits computing `f` and `g` on `S`, run side by side, compute their outputs together. -/
theorem ComputesOn.append {c : Circuit σ n m} {d : Circuit σ n p} {S : Set (Fin n → U)}
    {f : (Fin n → U) → Fin m → U} {g : (Fin n → U) → Fin p → U}
    (hc : c.ComputesOn I S f) (hd : d.ComputesOn I S g) :
    (c.append d).ComputesOn I S (fun x => Fin.append (f x) (g x)) := fun x hx => by
  rw [eval_append, hc hx, hd hx]

end Circuit

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Depth; normalized SHA-256 4155716d219ba71be9780873067cd295423fee4400eac01119eb0ac1f2ced49e. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Circuit depth bounds

This file proves bounds for `Program.depth`, defined in `Cslib.Computability.Circuit.Program`,
and `Circuit.depth`, defined in `Cslib.Computability.Circuit.Basic`. Program depth is the maximum
depth of its gates; circuit depth is the maximum depth of its designated outputs.
`Program.depth_le_iff` and `Circuit.depth_le_iff` express bounds in terms of the individual
gates and outputs. These characterizations give
`Circuit.depth_le_program_depth` and `Circuit.depth_le_size` without assumptions on the
signature's fan-in or its interpretation.

Constructor simplification lemmas preserve the depth of earlier wires when a gate is added.
Every gate, including a constant gate, contributes one level; selecting outputs contributes
none. A circuit with no outputs has depth zero, even when its program contains gates.
-/


namespace Cslib.Circuits

universe v
variable {σ : Signature.{v}} {n g m : Nat}

private theorem foldl_max_le_iff {n : Nat} (f : Fin n → Nat) (initial bound : Nat) :
    Fin.foldl n (fun acc i => max acc (f i)) initial ≤ bound ↔
      initial ≤ bound ∧ ∀ i, f i ≤ bound := by
  induction n generalizing initial with
  | zero => simp
  | succ n ih =>
      rw [Fin.foldl_succ, ih]
      simp [Fin.forall_fin_succ, and_assoc]

/-- Bounding every argument by `d` bounds the gate's depth by `d + 1`. -/
theorem Line.depth_le_add_one_iff (line : Line σ n g) (depths : Wire n g → Nat) {d : Nat} :
    line.depth depths ≤ d + 1 ↔ ∀ j, depths (line.wires j) ≤ d := by
  simp only [Line.depth, Nat.succ_le_succ_iff]
  simpa using foldl_max_le_iff (fun j => depths (line.wires j)) 0 d

/-- Every gate, including a constant gate, has positive depth. -/
theorem Line.depth_pos (line : Line σ n g) (depths : Wire n g → Nat) :
    0 < line.depth depths := Nat.zero_lt_succ _

@[simp] theorem Program.depths_gate_last (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).depths (Fin.last g) = line.depth p.wireDepths :=
  p.eval_gate_last line (depthInterpretation fun _ => 1) (fun _ => 0)

@[simp] theorem Program.depths_gate_castSucc (p : Program σ n g) (line : Line σ n g)
    (j : Fin g) : (p.gate line).depths j.castSucc = p.depths j := by
  simp [Program.depths]

@[simp] theorem Program.wireDepths_input (p : Program σ n g) (i : Fin n) :
    p.wireDepths (.input i) = 0 := rfl

@[simp] theorem Program.wireDepths_gateWire (p : Program σ n g) (j : Fin g) :
    p.wireDepths (.gate j) = p.depths j := rfl

@[simp] theorem Program.wireDepths_gate_castSucc (p : Program σ n g) (line : Line σ n g)
    (w : Wire n g) : (p.gate line).wireDepths w.castSucc = p.wireDepths w := by
  cases w <;> simp

@[simp] theorem Program.depth_empty : (Program.empty : Program σ n 0).depth = 0 := rfl

@[simp] theorem Program.depth_gate (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).depth = max p.depth (line.depth p.wireDepths) := by
  simp [Program.depth, Fin.foldl_succ_last]

/-- Program depth is bounded by `d` exactly when every gate depth is bounded by `d`. -/
theorem Program.depth_le_iff (p : Program σ n g) {d : Nat} :
    p.depth ≤ d ↔ ∀ j, p.depths j ≤ d := by
  simpa [Program.depth] using foldl_max_le_iff p.depths 0 d

/-- Every gate depth is at most the depth of the program. -/
theorem Program.depths_le_depth (p : Program σ n g) (j : Fin g) : p.depths j ≤ p.depth :=
  p.depth_le_iff.mp le_rfl j

/-- Every input or gate wire has depth at most the depth of the program. -/
theorem Program.wireDepths_le_depth (p : Program σ n g) (w : Wire n g) :
    p.wireDepths w ≤ p.depth := by
  cases w with
  | input i => exact Nat.zero_le _
  | gate j => exact p.depths_le_depth j

/-- A program's depth is at most its number of gates. -/
theorem Program.depth_le_gateCount (p : Program σ n g) : p.depth ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
      rw [depth_gate, max_le_iff]
      exact ⟨Nat.le_succ_of_le ih, (line.depth_le_add_one_iff p.wireDepths).mpr
        (fun j => (p.wireDepths_le_depth (line.wires j)).trans ih)⟩

/-- Circuit depth is bounded by `d` exactly when every designated output depth is bounded by `d`. -/
theorem Circuit.depth_le_iff (c : Circuit σ n m) {d : Nat} :
    c.depth ≤ d ↔ ∀ j, c.outputDepths j ≤ d := by
  simpa [Circuit.depth] using foldl_max_le_iff c.outputDepths 0 d

/-- Every designated output has depth at most the circuit depth. -/
theorem Circuit.outputDepths_le_depth (c : Circuit σ n m) (j : Fin m) :
    c.outputDepths j ≤ c.depth := c.depth_le_iff.mp le_rfl j

/-- Selecting outputs cannot increase the maximum depth over all program gates. -/
theorem Circuit.depth_le_program_depth (c : Circuit σ n m) : c.depth ≤ c.program.depth :=
  c.depth_le_iff.mpr fun j => c.program.wireDepths_le_depth (c.outputs j)

/-- Circuit depth is at most the number of gates. -/
theorem Circuit.depth_le_size (c : Circuit σ n m) : c.depth ≤ c.size :=
  c.depth_le_program_depth.trans c.program.depth_le_gateCount

@[simp] theorem Circuit.depth_zero_outputs (c : Circuit σ n 0) : c.depth = 0 := rfl

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Program; normalized SHA-256 1560a902e07436888dc59a73324cc30770cb7725c786f323665733378d387928. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (addition to `Cslib/Computability/Circuit/Program.lean`)


/-!
# Lines read earlier wires

In the widened lines of a program (`Program.lines`), every gate wire that a line reads comes
before the line's own gate (`Program.lt_of_lines_wires_eq_gate`), so facts about wires can be
proved by induction along the program order (`Program.wire_induction`). Bounded fan-in is a
bound on the arity of every line (`Program.fanInAtMost_iff`).

The value of a gate is its operation applied to the values of the wires it reads
(`Program.trace_gate`, and `Program.trace_gate_last` for the last gate), and a valuation of the
wires that reads the inputs and satisfies the equation of every gate is the trace
(`Program.eq_trace_of_forall_gate`).

## Main results

* `Program.wire_induction`: induction along the program order.
* `Program.fanInAtMost_iff`: bounded fan-in, gate by gate.
* `Program.trace_gate`, `Program.trace_gate_last`: the value of a gate.
* `Program.trace_induction`: propagate a semantic invariant from inputs through gates.
* `Program.trace_rel`, `Program.eval_rel`: lift a relation between two interpretations.
* `Program.eq_trace_of_forall_gate`: the trace is the unique solution of the gate equations.
-/


namespace Cslib.Circuits

variable {σ : Signature} {n g : ℕ}

/-- The gate wires read by a line come before its gate. -/
theorem Program.lt_of_lines_wires_eq_gate (p : Program σ n g) (k : Fin g)
    (s : Fin (σ.Arity (p.lines k).op)) (j : Fin g) (h : (p.lines k).wires s = .gate j) :
    j < k := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    -- Both kinds of gate widen a line whose gate wires are earlier, by `Wire.castSucc`.
    have widen (line' : Line σ n g) (bound : Fin (g + 1))
        (hbound : ∀ s j, line'.wires s = .gate j → j.castSucc < bound) :
        ∀ s j, (line'.mapWires Wire.Renaming.castSucc).wires s = .gate j → j < bound := by
      intro s j h
      change Wire.Renaming.castSucc (line'.wires s) = _ at h
      rw [Wire.Renaming.castSucc_apply] at h
      cases hw : line'.wires s with
      | input => rw [hw] at h; cases h
      | gate j' =>
        rw [hw] at h
        cases h
        exact hbound s j' hw
    revert s j
    induction k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last]
      exact widen line _ fun _ j _ => Fin.castSucc_lt_last j
    | cast k =>
      rw [Program.lines_gate_castSucc]
      exact widen _ _ fun s j hw => Fin.castSucc_lt_castSucc_iff.2 (ih k s j hw)

/-- A program has fan-in at most `r` exactly when every gate reads at most `r` wires. -/
theorem Program.fanInAtMost_iff {p : Program σ n g} {r : ℕ} :
    p.FanInAtMost r ↔ ∀ k, σ.Arity (p.lines k).op ≤ r := by
  induction p with
  | empty => exact iff_of_true trivial fun k => k.elim0
  | gate p line ih =>
    rw [Program.FanInAtMost, ih, Fin.forall_fin_succ']
    simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]

/-- Induction along the program order: a property of wires that holds for the inputs, and for a
gate whenever it holds for the wires the gate reads, holds for every wire. -/
theorem Program.wire_induction (p : Program σ n g) {P : Wire n g → Prop}
    (input : ∀ i, P (.input i)) (gate : ∀ k, (∀ s, P ((p.lines k).wires s)) → P (.gate k))
    (w : Wire n g) : P w := by
  cases w with
  | input i => exact input i
  | gate k =>
    induction k using (measure (Fin.val : Fin g → ℕ)).wf.induction with
    | h k ih =>
      refine gate k fun s => ?_
      cases hw : (p.lines k).wires s with
      | input i => exact input i
      | gate j => exact ih j (p.lt_of_lines_wires_eq_gate k s j hw)

section Trace

variable {U : Type*}

/-- The value of a gate is its operation applied to the values of the wires it reads. -/
theorem Program.trace_gate (p : Program σ n g) (I : Interpretation σ U) (x : Fin n → U)
    (k : Fin g) :
    p.trace I x (.gate k) = I (p.lines k).op fun a => p.trace I x ((p.lines k).wires a) :=
  (p.lines_eval I x k).symm

/-- The value of the last gate of a program is its operation applied to the values of its
arguments. -/
theorem Program.trace_gate_last (p : Program σ n g) (line : Line σ n g) (I : Interpretation σ U)
    (x : Fin n → U) :
    (p.gate line).trace I x (.gate (Fin.last g)) = I line.op fun a => p.trace I x (line.wires a) :=
  p.eval_gate_last line I x

/-- An invariant holding on the inputs and preserved by every evaluated gate holds on every
wire. The preservation hypothesis is needed only for the arguments actually read by the gate. -/
theorem Program.trace_induction (p : Program σ n g) (I : Interpretation σ U) (x : Fin n → U)
    {P : U → Prop} (input : ∀ i, P (x i))
    (gate : ∀ k, (∀ a, P (p.trace I x ((p.lines k).wires a))) →
      P (I (p.lines k).op (p.trace I x ∘ (p.lines k).wires))) (w : Wire n g) :
    P (p.trace I x w) := by
  refine p.wire_induction (P := fun w => P (p.trace I x w)) input (fun k ih => ?_) w
  rw [p.trace_gate]
  exact gate k ih

/-- A valuation of the wires is the trace of `p` when it reads the inputs and satisfies the
equation of every gate. -/
theorem Program.eq_trace_of_forall_gate {p : Program σ n g} {I : Interpretation σ U}
    {v : Wire n g → U} {x : Fin n → U} (hin : ∀ i, v (.input i) = x i)
    (hgate : ∀ k, v (.gate k) = I (p.lines k).op fun a => v ((p.lines k).wires a)) :
    v = p.trace I x := by
  have hv : v = Wire.elim x fun k => v (.gate k) := by
    funext w
    cases w with
    | input i => exact hin i
    | gate k => rfl
  have hgates : (fun k => v (.gate k)) = p.eval I x := by
    refine p.eq_eval_of_forall_lines_eval I x _ fun k => ?_
    simp only [Line.eval, Function.comp_def, ← hv]
    exact (hgate k).symm
  rw [Program.trace, ← hgates, ← hv]

end Trace

/-- Two interpretations preserve a relation on every wire if the inputs are related and the
operations occurring in the program preserve it. No condition is imposed on unused operations. -/
theorem Program.trace_rel {U V : Type*} (p : Program σ n g)
    {I : Interpretation σ U} {J : Interpretation σ V} {x : Fin n → U} {y : Fin n → V}
    (R : U → V → Prop) (input : ∀ i, R (x i) (y i))
    (gate : ∀ k a b, (∀ i, R (a i) (b i)) → R (I (p.lines k).op a) (J (p.lines k).op b))
    (w : Wire n g) : R (p.trace I x w) (p.trace J y w) := by
  refine p.wire_induction (P := fun w => R (p.trace I x w) (p.trace J y w))
    input (fun k ih => ?_) w
  rw [p.trace_gate, p.trace_gate]
  exact gate k _ _ ih

/-- Related inputs and gate interpretations give related gate values. -/
theorem Program.eval_rel {U V : Type*} (p : Program σ n g)
    {I : Interpretation σ U} {J : Interpretation σ V} {x : Fin n → U} {y : Fin n → V}
    (R : U → V → Prop) (input : ∀ i, R (x i) (y i))
    (gate : ∀ k a b, (∀ i, R (a i) (b i)) → R (I (p.lines k).op a) (J (p.lines k).op b))
    (k : Fin g) : R (p.eval I x k) (p.eval J y k) :=
  p.trace_rel R input gate (.gate k)

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Depth; normalized SHA-256 8bfd0f806bc50b34a4070c536a8d515973294440797c0e456237b2b773fad253. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (addition to `Circuit/Depth.lean`)


/-!
# Depths along program lines, and depths with costs

Every wire read by a gate is shallower than the gate (`Program.wireDepths_lines_lt`), which is what
makes induction on depth go through for programs.

The depth with costs (`Circuit.depthWith cost`) charges `cost op` for a gate of operation `op`
instead of one, so it is the largest total cost of the gates on a path to an output. Unit costs
give `Circuit.depth` (`Circuit.depthWith_one`). With free negations it is the largest number of
AND and OR gates on a path in a circuit over the unbounded fan-in basis, the depth of AC⁰ circuits
with negations at the inputs.

## Main definitions

* `Cslib.Circuits.Line.depthWith`, `Cslib.Circuits.Program.depthsWith`,
  `Cslib.Circuits.Program.wireDepthsWith`, `Cslib.Circuits.Circuit.depthWith`: depths with costs.

## Main results

* `Fin.foldl_max_eq_max_sup`: folding `max` is taking the supremum, so depths are suprema
  (`Cslib.Circuits.Line.depthWith_eq_sup`, `Cslib.Circuits.Circuit.depthWith_eq_sup`).
* `Cslib.Circuits.Program.depths_eq_depth_lines`: the depth of a gate is the depth of its line.
* `Cslib.Circuits.Program.wireDepths_lines_lt`: the wires a gate reads are shallower than it.
* `Cslib.Circuits.Program.depths_pos`: gates have positive depth.
* `Cslib.Circuits.Program.wireDepthsWith_lines_add_le`: with costs, the wires a gate reads are
  shallower than it by at least its cost.
* `Cslib.Circuits.Program.wireDepthsWith_lines_lt`: the wires a gate of positive cost reads are
  strictly shallower than it.
* `Cslib.Circuits.Circuit.depthWith_one`: unit costs give the depth.
* `Cslib.Circuits.Circuit.depthWith_le_iff`, `Cslib.Circuits.Circuit.depthWith_mono`: bounds, and
  monotonicity in the costs.
* `Cslib.Circuits.Circuit.depthWith_le_depth`: costs of at most one never increase the depth.
* `Cslib.Circuits.Circuit.depthWith_le_mul_depth`: if every gate costs at most `b`, the depth with
  costs is at most `b` times the depth.
-/


/-- Folding `max` over the values of `f`, from `init`, gives the larger of `init` and their
supremum. -/
theorem Fin.foldl_max_eq_max_sup {α : Type*} [LinearOrder α] [OrderBot α] {m : ℕ} (f : Fin m → α)
    (init : α) :
    Fin.foldl m (fun acc i => max acc (f i)) init = max init (Finset.univ.sup f) := by
  induction m generalizing init with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ, ih, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    simp [max_assoc, Function.comp_def]

namespace Cslib.Circuits

variable {σ : Signature} {n g : ℕ}

/-- A gate is deeper than every wire it reads. -/
theorem Line.wireDepth_lt_depth (line : Line σ n g) (depths : Wire n g → ℕ)
    (a : Fin (σ.Arity line.op)) : depths (line.wires a) < line.depth depths := by
  have h := (line.depth_le_add_one_iff depths (d := line.depth depths - 1)).1
    (by have := line.depth_pos depths; omega) a
  have := line.depth_pos depths
  omega

/-- The depth of a gate of a program is the depth of its line, over the depths of the wires. -/
theorem Program.depths_eq_depth_lines (p : Program σ n g) (k : Fin g) :
    p.depths k = (p.lines k).depth p.wireDepths := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    have h : (fun w => (p.gate line).wireDepths (Wire.Renaming.castSucc w)) = p.wireDepths :=
      funext fun w => by rw [Wire.Renaming.castSucc_apply, Program.wireDepths_gate_castSucc]
    induction k using Fin.lastCases with
    | last =>
      rw [Program.lines_gate_last, Program.depths_gate_last]
      exact congrArg line.depth h.symm
    | cast k =>
      rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc, ih]
      exact congrArg (p.lines k).depth h.symm

/-- The wires read by a gate of a program are shallower than the gate. -/
theorem Program.wireDepths_lines_lt (p : Program σ n g) (k : Fin g)
    (a : Fin (σ.Arity (p.lines k).op)) : p.wireDepths ((p.lines k).wires a) < p.depths k :=
  p.depths_eq_depth_lines k ▸ (p.lines k).wireDepth_lt_depth _ a

/-- Every gate of a program has positive depth. -/
theorem Program.depths_pos (p : Program σ n g) (k : Fin g) : 0 < p.depths k :=
  p.depths_eq_depth_lines k ▸ (p.lines k).depth_pos _

/-! ### Depth with costs

The depth of a wire when each operation `op` costs `cost op` instead of one: the largest total
cost of the gates on a path to the wire. With negations costing nothing, it is the largest number
of AND and OR gates on a path, the depth of AC⁰ circuits with negations at the inputs. -/

/-- Folding `max` over natural numbers from `0` gives their supremum. -/
private theorem foldl_max_zero {m : ℕ} (f : Fin m → ℕ) :
    Fin.foldl m (fun acc i => max acc (f i)) 0 = Finset.univ.sup f := by
  rw [Fin.foldl_max_eq_max_sup, Nat.zero_max]

/-- The depth of a line when its operation costs `cost op`. -/
def Line.depthWith (cost : σ.Op → ℕ) (line : Line σ n g) (wireDepths : Wire n g → ℕ) : ℕ :=
  Fin.foldl (σ.Arity line.op) (fun depth k => max depth (wireDepths (line.wires k))) 0 +
    cost line.op

/-- The depth of a line with costs is the largest depth of the wires it reads plus its cost. -/
theorem Line.depthWith_eq_sup (cost : σ.Op → ℕ) (line : Line σ n g) (depths : Wire n g → ℕ) :
    line.depthWith cost depths = (Finset.univ.sup fun a => depths (line.wires a)) + cost line.op :=
  congrArg (· + cost line.op) (foldl_max_zero _)

/-- A line is at least as deep as its cost. -/
theorem Line.cost_le_depthWith (cost : σ.Op → ℕ) (line : Line σ n g) (depths : Wire n g → ℕ) :
    cost line.op ≤ line.depthWith cost depths :=
  Nat.le_add_left _ _

/-- A line is at least as deep as every wire it reads plus its cost. -/
theorem Line.wireDepth_add_le_depthWith (cost : σ.Op → ℕ) (line : Line σ n g)
    (depths : Wire n g → ℕ) (a : Fin (σ.Arity line.op)) :
    depths (line.wires a) + cost line.op ≤ line.depthWith cost depths := by
  rw [Line.depthWith_eq_sup]
  exact Nat.add_le_add_right
    (Finset.le_sup (f := fun a => depths (line.wires a)) (Finset.mem_univ a)) _

/-- With unit costs, `Line.depthWith` is `Line.depth`. -/
@[simp] theorem Line.depthWith_one (line : Line σ n g) (depths : Wire n g → ℕ) :
    line.depthWith 1 depths = line.depth depths := by
  simp only [Line.depthWith, Line.depth, Pi.one_apply]
  omega

/-- Raising argument depths by at most `D` raises an operation's depth by at most `D`. -/
theorem depthInterpretation_le_add (cost : σ.Op → ℕ) (op : σ.Op)
    {depths depths' : Fin (σ.Arity op) → ℕ} {D : ℕ} (h : ∀ a, depths a ≤ depths' a + D) :
    depthInterpretation cost op depths ≤ depthInterpretation cost op depths' + D := by
  have : Finset.univ.sup depths ≤ Finset.univ.sup depths' + D :=
    Finset.sup_le fun a _ => (h a).trans (Nat.add_le_add_right
      (Finset.le_sup (f := depths') (Finset.mem_univ a)) _)
  simp only [depthInterpretation, foldl_max_zero]
  lia

/-- Raising the depths of the wires by at most `D` raises the depth of a line by at most `D`. -/
theorem Line.depthWith_le_add (cost : σ.Op → ℕ) (line : Line σ n g) {depths depths' : Wire n g → ℕ}
    {D : ℕ} (h : ∀ a, depths (line.wires a) ≤ depths' (line.wires a) + D) :
    line.depthWith cost depths ≤ line.depthWith cost depths' + D :=
  depthInterpretation_le_add cost line.op h

/-- A line reading only wires of depth zero has the depth of its cost. -/
theorem Line.depthWith_eq_cost (cost : σ.Op → ℕ) (line : Line σ n g) {depths : Wire n g → ℕ}
    (h : ∀ a, depths (line.wires a) = 0) : line.depthWith cost depths = cost line.op := by
  rw [Line.depthWith_eq_sup, (Finset.sup_eq_bot_iff _ _).2 fun a _ => h a, Nat.bot_eq_zero,
    zero_add]

/-- `Line.depthWith` is monotone in the costs and in the depths of the wires. -/
theorem Line.depthWith_mono {cost cost' : σ.Op → ℕ} (hcost : ∀ op, cost op ≤ cost' op)
    {depths depths' : Wire n g → ℕ} (hdepths : ∀ w, depths w ≤ depths' w) (line : Line σ n g) :
    line.depthWith cost depths ≤ line.depthWith cost' depths' := by
  rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup]
  exact Nat.add_le_add (Finset.sup_mono_fun fun _ _ => hdepths _) (hcost _)

/-- The depth of every gate is evaluation in the depth interpretation, with zero-depth inputs. -/
def Program.depthsWith (cost : σ.Op → ℕ) (p : Program σ n g) : Fin g → ℕ :=
  p.eval (depthInterpretation cost) (fun _ => 0)

/-- The depth of every wire of a program when each operation `op` costs `cost op`. -/
def Program.wireDepthsWith (cost : σ.Op → ℕ) (p : Program σ n g) : Wire n g → ℕ :=
  Wire.elim (fun _ => 0) (p.depthsWith cost)

/-- Every input wire has depth `0` under `wireDepthsWith`. -/
@[simp] theorem Program.wireDepthsWith_input (cost : σ.Op → ℕ) (p : Program σ n g) (i : Fin n) :
    p.wireDepthsWith cost (.input i) = 0 := rfl

/-- The depth of a gate wire under `wireDepthsWith` is the weighted depth of that gate. -/
@[simp] theorem Program.wireDepthsWith_gateWire (cost : σ.Op → ℕ) (p : Program σ n g) (k : Fin g) :
    p.wireDepthsWith cost (.gate k) = p.depthsWith cost k := rfl

/-- The weighted depth of the last gate in `p.gate line` is `line.depthWith` over `p`'s wire
depths. -/
@[simp] theorem Program.depthsWith_gate_last (cost : σ.Op → ℕ) (p : Program σ n g)
    (line : Line σ n g) :
    (p.gate line).depthsWith cost (Fin.last g) = line.depthWith cost (p.wireDepthsWith cost) := by
  exact p.eval_gate_last line (depthInterpretation cost) (fun _ => 0)

/-- Appending a gate line leaves the weighted depths of earlier gates unchanged. -/
@[simp] theorem Program.depthsWith_gate_castSucc (cost : σ.Op → ℕ) (p : Program σ n g)
    (line : Line σ n g) (j : Fin g) :
    (p.gate line).depthsWith cost j.castSucc = p.depthsWith cost j := by
  exact p.eval_gate_castSucc line (depthInterpretation cost) (fun _ => 0) j

/-- Appending a gate line leaves the weighted depths of earlier wires unchanged. -/
@[simp] theorem Program.wireDepthsWith_gate_castSucc (cost : σ.Op → ℕ) (p : Program σ n g)
    (line : Line σ n g) (w : Wire n g) :
    (p.gate line).wireDepthsWith cost w.castSucc = p.wireDepthsWith cost w := by
  cases w <;> simp

/-- The depth of a gate is the depth of its line over the depths of the wires. -/
theorem Program.depthsWith_eq_depthWith_lines (cost : σ.Op → ℕ) (p : Program σ n g) (k : Fin g) :
    p.depthsWith cost k = (p.lines k).depthWith cost (p.wireDepthsWith cost) :=
  (p.lines_eval (depthInterpretation cost) (fun _ => 0) k).symm

/-- A gate is at least as deep as its cost. -/
theorem Program.cost_le_depthsWith (cost : σ.Op → ℕ) (p : Program σ n g) (k : Fin g) :
    cost (p.lines k).op ≤ p.depthsWith cost k :=
  p.depthsWith_eq_depthWith_lines cost k ▸ (p.lines k).cost_le_depthWith cost _

/-- With unit costs, `Program.depthsWith` is `Program.depths`. -/
@[simp] theorem Program.depthsWith_one (p : Program σ n g) :
    p.depthsWith 1 = p.depths := by
  symm
  apply p.eq_eval_of_forall_lines_eval
  intro k
  change (p.lines k).depthWith 1 p.wireDepths = p.depths k
  rw [Line.depthWith_one, p.depths_eq_depth_lines]

/-- With unit costs, `Program.wireDepthsWith` is `Program.wireDepths`. -/
@[simp] theorem Program.wireDepthsWith_one (p : Program σ n g) :
    p.wireDepthsWith 1 = p.wireDepths := by
  simp [Program.wireDepthsWith, Program.wireDepths]

/-- `Program.depthsWith` is monotone in the costs. -/
theorem Program.depthsWith_mono {cost cost' : σ.Op → ℕ} (hcost : ∀ op, cost op ≤ cost' op)
    (p : Program σ n g) (k : Fin g) : p.depthsWith cost k ≤ p.depthsWith cost' k := by
  apply p.eval_rel (· ≤ ·) (fun _ => le_rfl) _ k
  intro k a b hab
  simp only [depthInterpretation, foldl_max_zero]
  exact Nat.add_le_add (Finset.sup_mono_fun fun i _ => hab i) (hcost _)

/-- `Program.wireDepthsWith` is monotone in the costs. -/
theorem Program.wireDepthsWith_mono {cost cost' : σ.Op → ℕ} (hcost : ∀ op, cost op ≤ cost' op)
    (p : Program σ n g) (w : Wire n g) : p.wireDepthsWith cost w ≤ p.wireDepthsWith cost' w := by
  cases w <;> simp [p.depthsWith_mono hcost]

/-- The wires read by a gate are shallower than the gate by at least its cost. -/
theorem Program.wireDepthsWith_lines_add_le (cost : σ.Op → ℕ) (p : Program σ n g) (k : Fin g)
    (a : Fin (σ.Arity (p.lines k).op)) :
    p.wireDepthsWith cost ((p.lines k).wires a) + cost (p.lines k).op ≤ p.depthsWith cost k :=
  p.depthsWith_eq_depthWith_lines cost k ▸ (p.lines k).wireDepth_add_le_depthWith cost _ a

/-- The wires read by a gate of positive cost are strictly shallower than the gate. -/
theorem Program.wireDepthsWith_lines_lt (cost : σ.Op → ℕ) (p : Program σ n g) (k : Fin g)
    (hk : 0 < cost (p.lines k).op) (a : Fin (σ.Arity (p.lines k).op)) :
    p.wireDepthsWith cost ((p.lines k).wires a) < p.depthsWith cost k :=
  (Nat.lt_add_of_pos_right hk).trans_le (p.wireDepthsWith_lines_add_le cost k a)

/-- The largest depth of an output when each operation `op` costs `cost op`. -/
def Circuit.depthWith (cost : σ.Op → ℕ) {m : ℕ} (c : Circuit σ n m) : ℕ :=
  Fin.foldl m (fun depth k => max depth (c.program.wireDepthsWith cost (c.outputs k))) 0

/-- The depth of a circuit with costs is the largest depth of its outputs. -/
theorem Circuit.depthWith_eq_sup (cost : σ.Op → ℕ) {m : ℕ} (c : Circuit σ n m) :
    c.depthWith cost = Finset.univ.sup fun j => c.program.wireDepthsWith cost (c.outputs j) :=
  foldl_max_zero _

/-- A circuit has depth at most `D` with costs exactly when all its outputs do. -/
theorem Circuit.depthWith_le_iff (cost : σ.Op → ℕ) {m : ℕ} (c : Circuit σ n m) {D : ℕ} :
    c.depthWith cost ≤ D ↔ ∀ j, c.program.wireDepthsWith cost (c.outputs j) ≤ D := by
  simp [Circuit.depthWith_eq_sup]

/-- Every output is at most as deep, with costs, as the circuit. -/
theorem Circuit.wireDepthsWith_outputs_le_depthWith (cost : σ.Op → ℕ) {m : ℕ}
    (c : Circuit σ n m) (j : Fin m) :
    c.program.wireDepthsWith cost (c.outputs j) ≤ c.depthWith cost :=
  (c.depthWith_le_iff cost).1 le_rfl j

/-- With unit costs, `Circuit.depthWith` is `Circuit.depth`. -/
@[simp] theorem Circuit.depthWith_one {m : ℕ} (c : Circuit σ n m) :
    c.depthWith 1 = c.depth := by
  simp [Circuit.depthWith, Circuit.depth, Circuit.outputDepths]

/-- `Circuit.depthWith` is monotone in the costs. -/
theorem Circuit.depthWith_mono {cost cost' : σ.Op → ℕ} (hcost : ∀ op, cost op ≤ cost' op)
    {m : ℕ} (c : Circuit σ n m) : c.depthWith cost ≤ c.depthWith cost' :=
  (c.depthWith_le_iff cost).2 fun j =>
    (c.program.wireDepthsWith_mono hcost _).trans (c.wireDepthsWith_outputs_le_depthWith cost' j)

/-- A pure input-wiring circuit has weighted depth `0`. -/
@[simp] theorem Circuit.depthWith_wiring (cost : σ.Op → ℕ) {m : ℕ} (select : Fin m → Fin n) :
    (Circuit.wiring σ select).depthWith cost = 0 :=
  Nat.eq_zero_of_le_zero <| (Circuit.depthWith_le_iff cost _).2 fun _ => le_rfl

/-- A circuit with `0` outputs has weighted depth `0`. -/
@[simp] theorem Circuit.depthWith_zero_outputs (cost : σ.Op → ℕ) (c : Circuit σ n 0) :
    c.depthWith cost = 0 :=
  rfl

/-- Costs of at most one never increase the depth. -/
theorem Circuit.depthWith_le_depth {cost : σ.Op → ℕ} (hcost : ∀ op, cost op ≤ 1) {m : ℕ}
    (c : Circuit σ n m) : c.depthWith cost ≤ c.depth :=
  c.depthWith_one ▸ c.depthWith_mono hcost

/-- If every gate of a program costs at most `b`, every gate is at most `b` times as deep with
costs as without. -/
theorem Program.depthsWith_le_mul_depths {cost : σ.Op → ℕ} {b : ℕ} (p : Program σ n g)
    (h : ∀ k, cost (p.lines k).op ≤ b) (k : Fin g) : p.depthsWith cost k ≤ b * p.depths k := by
  rw [← p.depthsWith_one]
  apply p.eval_rel (fun a d => a ≤ b * d) (fun _ => by simp) _ k
  intro j a d had
  simp only [depthInterpretation, foldl_max_zero, Pi.one_apply, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add _ (h j)
  exact Finset.sup_le fun i _ => (had i).trans
    (Nat.mul_le_mul_left b (Finset.le_sup (f := d) (Finset.mem_univ i)))

/-- If every gate of a program costs at most `b`, every wire is at most `b` times as deep with
costs as without. -/
theorem Program.wireDepthsWith_le_mul_wireDepths {cost : σ.Op → ℕ} {b : ℕ} (p : Program σ n g)
    (h : ∀ k, cost (p.lines k).op ≤ b) (w : Wire n g) :
    p.wireDepthsWith cost w ≤ b * p.wireDepths w := by
  cases w with
  | input i => simp
  | gate j => exact p.depthsWith_le_mul_depths h j

/-- If every gate of a circuit costs at most `b`, its depth with costs is at most `b` times its
depth. -/
theorem Circuit.depthWith_le_mul_depth {cost : σ.Op → ℕ} {b m : ℕ} (c : Circuit σ n m)
    (h : ∀ k, cost (c.program.lines k).op ≤ b) : c.depthWith cost ≤ b * c.depth :=
  (c.depthWith_le_iff cost).2 fun j => (c.program.wireDepthsWith_le_mul_wireDepths h _).trans
    (Nat.mul_le_mul_left b (c.outputDepths_le_depth j))

/-- With zero costs, every circuit has depth zero. -/
@[simp] theorem Circuit.depthWith_zero {m : ℕ} (c : Circuit σ n m) : c.depthWith 0 = 0 :=
  Nat.eq_zero_of_le_zero <| (c.depthWith_le_mul_depth (b := 0) fun _ => le_rfl).trans_eq
    (Nat.zero_mul _)

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.CompositionDepth; normalized SHA-256 2c6ee275c7994c3414e4eb8b3ac3265499b934514b326518f805d62beb1baa92. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (addition to `Circuit/Composition.lean`)


/-!
# Depth of composed circuits

Continuing a program does not change the depths of its wires (`Program.wireDepths_append_castAdd`),
and the wires of the continuation are at most as deep as in the continuation alone, plus the depth
of the wires feeding it (`Program.wireDepths_append_appendedWire_le`). So sequential composition
adds depths (`Circuit.depth_comp_le`) and parallel composition takes their maximum
(`Circuit.depth_append_le`).

## Main results

* `Cslib.Circuits.Program.wireDepths_append_castAdd`,
  `Cslib.Circuits.Program.wireDepths_append_appendedWire_le`: depths in a continued program.
* `Cslib.Circuits.Circuit.depth_comp_le`: `depth (d.comp c) ≤ depth d + depth c`.
* `Cslib.Circuits.Circuit.depth_append_le`: `depth (c.append d) ≤ max (depth c) (depth d)`.
* `Cslib.Circuits.Circuit.depthWith_comp_le`, `Cslib.Circuits.Circuit.depthWith_append_le`: the
  same for depths with costs.
-/


namespace Cslib.Circuits

variable {σ : Signature} {n k m p g₁ g₂ : ℕ}

namespace Program

variable (P : Program σ n g₁) (feed : Fin k → Wire n g₁)

/-- Continuing a program does not change the depths with costs of its wires. -/
@[simp] theorem wireDepthsWith_append_castAdd (cost : σ.Op → ℕ) (q : Program σ k g₂)
    (w : Wire n g₁) :
    (P.append feed q).wireDepthsWith cost (w.castAdd g₂) = P.wireDepthsWith cost w :=
  P.trace_append_castAdd feed (depthInterpretation cost) (fun _ => 0) q w

/-- With costs, a wire of the continuation is at most as deep as in the continuation alone, plus
the depth of the wires feeding it. -/
theorem wireDepthsWith_append_appendedWire_le (cost : σ.Op → ℕ) {D : ℕ}
    (hD : ∀ i, P.wireDepthsWith cost (feed i) ≤ D) (q : Program σ k g₂) (w : Wire k g₂) :
    (P.append feed q).wireDepthsWith cost (appendedWire feed w) ≤ q.wireDepthsWith cost w + D := by
  change (P.append feed q).trace (depthInterpretation cost) (fun _ => 0)
    (appendedWire feed w) ≤ q.trace (depthInterpretation cost) (fun _ => 0) w + D
  rw [P.trace_append_appendedWire]
  exact q.trace_rel (fun a b => a ≤ b + D) (fun i => (hD i).trans_eq (Nat.zero_add D).symm)
    (fun j _ _ h => depthInterpretation_le_add cost (q.lines j).op h) w

/-- Continuing a program does not change the depths of its wires. -/
@[simp] theorem wireDepths_append_castAdd (q : Program σ k g₂) (w : Wire n g₁) :
    (P.append feed q).wireDepths (w.castAdd g₂) = P.wireDepths w := by
  simpa only [Program.wireDepthsWith_one] using wireDepthsWith_append_castAdd P feed 1 q w

/-- A wire of the continuation is at most as deep as in the continuation alone, plus the depth of
the wires feeding it. -/
theorem wireDepths_append_appendedWire_le {D : ℕ} (hD : ∀ i, P.wireDepths (feed i) ≤ D)
    (q : Program σ k g₂) (w : Wire k g₂) :
    (P.append feed q).wireDepths (appendedWire feed w) ≤ q.wireDepths w + D := by
  simpa only [Program.wireDepthsWith_one] using
    wireDepthsWith_append_appendedWire_le P feed 1 (by simpa only [Program.wireDepthsWith_one]) q w

end Program

namespace Circuit

/-- Output `o` in the left block of `c.append d` is the corresponding output wire of `c`. -/
@[simp] theorem outputs_append_castAdd (c : Circuit σ n m) (d : Circuit σ n p) (o : Fin m) :
    (c.append d).outputs (Fin.castAdd p o) = (c.outputs o).castAdd d.size :=
  Fin.append_left _ _ o

/-- Output `o` in the right block of `c.append d` is the appended output wire of `d`. -/
@[simp] theorem outputs_append_natAdd (c : Circuit σ n m) (d : Circuit σ n p) (o : Fin p) :
    (c.append d).outputs (Fin.natAdd m o) = Program.appendedWire Wire.input (d.outputs o) :=
  Fin.append_right _ _ o

/-- **Sequential composition adds depths with costs.** -/
theorem depthWith_comp_le (cost : σ.Op → ℕ) (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).depthWith cost ≤ d.depthWith cost + c.depthWith cost :=
  (Circuit.depthWith_le_iff cost _).2 fun o =>
    (Program.wireDepthsWith_append_appendedWire_le c.program c.outputs cost
      (fun i => c.wireDepthsWith_outputs_le_depthWith cost i) d.program (d.outputs o)).trans
      (Nat.add_le_add_right (d.wireDepthsWith_outputs_le_depthWith cost o) _)

/-- **Parallel composition takes the larger depth with costs.** -/
theorem depthWith_append_le (cost : σ.Op → ℕ) (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).depthWith cost ≤ max (c.depthWith cost) (d.depthWith cost) := by
  refine (Circuit.depthWith_le_iff cost _).2 fun o => ?_
  induction o using Fin.addCases with
  | left o =>
    change (c.program.append Wire.input d.program).wireDepthsWith cost
      ((c.append d).outputs _) ≤ _
    rw [outputs_append_castAdd, Program.wireDepthsWith_append_castAdd]
    exact (c.wireDepthsWith_outputs_le_depthWith cost o).trans (le_max_left _ _)
  | right o =>
    change (c.program.append Wire.input d.program).wireDepthsWith cost
      ((c.append d).outputs _) ≤ _
    rw [outputs_append_natAdd]
    exact (Program.wireDepthsWith_append_appendedWire_le c.program Wire.input cost (D := 0)
      (fun i => le_rfl) d.program (d.outputs o)).trans
      ((d.wireDepthsWith_outputs_le_depthWith cost o).trans (le_max_right _ _))

/-- **Sequential composition adds depths.** -/
theorem depth_comp_le (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).depth ≤ d.depth + c.depth := by
  simpa only [Circuit.depthWith_one] using depthWith_comp_le 1 d c

/-- **Parallel composition takes the larger depth.** -/
theorem depth_append_le (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).depth ≤ max c.depth d.depth := by
  simpa only [Circuit.depthWith_one] using depthWith_append_le 1 c d

end Circuit

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Pi; normalized SHA-256 a55fc3f6336b4e5053714fa880560d5f1223341c9a75cffb7e8f3226e35b87c9. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (addition to `Circuit/Composition.lean`)


/-!
# Circuits side by side

`Circuit.pi cs` runs the single-output circuits `cs j` on the same inputs and lists their outputs
(`Circuit.eval_pi`); its size is the sum of their sizes (`Circuit.size_pi`) and its depth is at
most the largest of their depths (`Circuit.depth_pi_le`), also with costs
(`Circuit.depthWith_pi_le`).

## Main definitions

* `Cslib.Circuits.Circuit.pi`: single-output circuits side by side.
* `Cslib.Circuits.Circuit.oneGate`: the circuit of one gate on inputs.

## Main results

* `Cslib.Circuits.Circuit.eval_pi`, `Cslib.Circuits.Circuit.size_pi`,
  `Cslib.Circuits.Circuit.depth_pi_le`: the function, the size and an upper bound on the depth of
  circuits side by side.
* `Cslib.Circuits.Circuit.depth_oneGate`, `Cslib.Circuits.Circuit.fanInAtMost_oneGate`: one gate
  has depth one, and fan-in the arity of its operation.
* `Cslib.Circuits.Circuit.depthWith_pi_le`, `Cslib.Circuits.Circuit.depthWith_oneGate`: the same
  for depths with costs.
-/


namespace Cslib.Circuits.Circuit

variable {σ : Signature} {n : ℕ} {U : Type*}

/-- The single-output circuits `cs j` on shared inputs, with output `j` the output of `cs j`. -/
def pi : {m : ℕ} → (Fin m → Circuit σ n 1) → Circuit σ n m
  | 0, _ => Circuit.wiring σ Fin.elim0
  | m + 1, cs => (pi fun i => cs i.castSucc).append (cs (Fin.last m))

/-- Output `j` of `pi cs` is the output of `cs j`. -/
@[simp] theorem eval_pi {I : Interpretation σ U} {m : ℕ} (cs : Fin m → Circuit σ n 1)
    (x : Fin n → U) : (pi cs).eval I x = fun j => (cs j).eval I x 0 := by
  induction m with
  | zero => funext j; exact j.elim0
  | succ m ih =>
    funext j
    rw [pi, eval_append]
    induction j using Fin.lastCases with
    | last => exact Fin.append_right _ _ 0
    | cast j =>
      rw [show j.castSucc = Fin.castAdd 1 j from rfl, Fin.append_left, ih]
      rfl

/-- The size of `pi cs` is the sum of the sizes. -/
@[simp] theorem size_pi {m : ℕ} (cs : Fin m → Circuit σ n 1) : (pi cs).size = ∑ j, (cs j).size := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pi, size_append, ih, Fin.sum_univ_castSucc]

/-- With costs, the depth of `pi cs` is at most the largest depth. -/
theorem depthWith_pi_le (cost : σ.Op → ℕ) {m : ℕ} (cs : Fin m → Circuit σ n 1) {D : ℕ}
    (h : ∀ j, (cs j).depthWith cost ≤ D) : (pi cs).depthWith cost ≤ D := by
  induction m with
  | zero => exact (Circuit.depthWith_le_iff cost _).2 fun j => j.elim0
  | succ m ih =>
    rw [pi]
    exact (depthWith_append_le cost _ _).trans (max_le (ih _ fun j => h _) (h _))

/-- The circuit of one gate: the operation `op` applied to the inputs `args`. -/
def oneGate (op : σ.Op) (args : Fin (σ.Arity op) → Fin n) : Circuit σ n 1 :=
  ⟨.gate .empty ⟨op, fun a => .input (args a)⟩, fun _ => .gate 0⟩

/-- Evaluating `oneGate op args` at `x` applies `I op` to the selected inputs `x ∘ args`. -/
@[simp] theorem eval_oneGate {I : Interpretation σ U} (op : σ.Op) (args : Fin (σ.Arity op) → Fin n)
    (x : Fin n → U) (j : Fin 1) : (oneGate op args).eval I x j = I op fun a => x (args a) :=
  rfl

/-- The circuit `oneGate op args` has size `1`. -/
@[simp] theorem size_oneGate (op : σ.Op) (args : Fin (σ.Arity op) → Fin n) :
    (oneGate op args).size = 1 :=
  rfl

/-- With costs, one gate has the depth of its cost. -/
@[simp] theorem depthWith_oneGate (cost : σ.Op → ℕ) (op : σ.Op)
    (args : Fin (σ.Arity op) → Fin n) : (oneGate op args).depthWith cost = cost op := by
  refine le_antisymm ((Circuit.depthWith_le_iff cost _).2 fun _ => ?_) ?_
  · exact (Line.depthWith_eq_cost cost _ fun _ => rfl).le
  · exact (Line.depthWith_eq_cost cost _ fun _ => rfl).symm.le.trans
      ((oneGate op args).wireDepthsWith_outputs_le_depthWith cost 0)

/-- The depth of `pi cs` is at most the largest depth. -/
theorem depth_pi_le {m : ℕ} (cs : Fin m → Circuit σ n 1) {D : ℕ} (h : ∀ j, (cs j).depth ≤ D) :
    (pi cs).depth ≤ D := by
  simpa only [Circuit.depthWith_one] using
    depthWith_pi_le 1 cs fun j => by simpa only [Circuit.depthWith_one] using h j

/-- One gate has depth one. -/
@[simp] theorem depth_oneGate (op : σ.Op) (args : Fin (σ.Arity op) → Fin n) :
    (oneGate op args).depth = 1 := by
  simpa only [Circuit.depthWith_one, Pi.one_apply] using depthWith_oneGate 1 op args

/-- One gate has fan-in at most `r` exactly when its operation has arity at most `r`. -/
@[simp] theorem fanInAtMost_oneGate (op : σ.Op) (args : Fin (σ.Arity op) → Fin n) (r : ℕ) :
    (oneGate op args).FanInAtMost r ↔ σ.Arity op ≤ r :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

end Cslib.Circuits.Circuit

end

/- Source CslibFrontier.Foundations.Data.List.BalancedFold; normalized SHA-256 d60b59b1a00b098b9631d59ef0a8f75f0f35354cfda73755711f7277921d0ab3. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Balanced folds of lists

`List.balancedFold op e f l` combines the images under `f` of the elements of `l` by the binary
operation `op` along a balanced binary tree: the empty list gives `e`, a singleton `[b]` gives
`f b`, and a list of length `k ≥ 2` gives `op` of the folds of its first `⌊k / 2⌋` elements and of
the others. The tree has depth `⌈log₂ k⌉`, so a measure that grows by at most `c` with every
application of `op` grows by at most `c ⌈log₂ k⌉` along the fold (`List.apply_balancedFold_le`).
For an associative operation with identity `e`, the fold is `foldr` (`List.balancedFold_eq_foldr`),
whatever the shape of the tree.

Balanced folds give formulas of logarithmic depth: the disjunction of `k` formulas, and the
formula saying that a branching program of length `k` maps one state to another.

## Main definitions

* `List.balancedFold`: the fold of a list along a balanced binary tree.

## Main results

* `List.balancedFold_induction`: a property preserved by concatenation holds for balanced folds.
  `List.balancedFold_induction_halves` also gives the lengths of the two halves.
* `List.balancedFold_hom`: maps commuting with the operations commute with balanced folds.
* `List.balancedFold_eq_foldr`: for an associative operation with an identity, the balanced fold
  is `foldr`.
* `List.apply_balancedFold_le`: a measure growing by at most `c` with each operation grows by at
  most `c ⌈log₂ k⌉` along a balanced fold of `k` elements.
-/


namespace List

variable {α β γ : Type*}

/-- The fold of `l` along a balanced binary tree: `e` for the empty list, `f b` for `[b]`, and for
a list of length `k ≥ 2`, `op` applied to the folds of its first `⌊k / 2⌋` elements and of the
others. -/
def balancedFold (op : α → α → α) (e : α) (f : β → α) (l : List β) : α :=
  match h : l with
  | [] => e
  | [b] => f b
  | _ :: _ :: _ =>
    op ((l.take (l.length / 2)).balancedFold op e f) ((l.drop (l.length / 2)).balancedFold op e f)
termination_by l.length
decreasing_by
  all_goals subst h; simp only [List.length_take, List.length_drop, List.length_cons]; omega

variable {op : α → α → α} {e : α} {f : β → α}

/-- The balanced fold of the empty list is `e`. -/
@[simp] theorem balancedFold_nil : ([] : List β).balancedFold op e f = e := by
  rw [balancedFold]

/-- The balanced fold of a singleton `[b]` is `f b`. -/
@[simp] theorem balancedFold_singleton (b : β) : [b].balancedFold op e f = f b := by
  rw [balancedFold]

/-- A list of length at least two folds into `op` of the folds of its two halves. -/
theorem balancedFold_of_two_le {l : List β} (hl : 2 ≤ l.length) :
    l.balancedFold op e f =
      op ((l.take (l.length / 2)).balancedFold op e f)
        ((l.drop (l.length / 2)).balancedFold op e f) := by
  match l, hl with
  | _ :: _ :: _, _ => rw [balancedFold]

/-- **Induction for balanced folds, with the lengths of the halves.** A property of lists and
values that holds for the empty list and `e`, for every singleton `[b]` and `f b`, and for
`l₁ ++ l₂` and `op x y` whenever it holds for `l₁` and `x` and for `l₂` and `y`, where `l₁` is
nonempty and `l₂` has the same length as `l₁` or one more, holds for every list and its balanced
fold. These are the halves that `balancedFold` splits a list into. -/
theorem balancedFold_induction_halves {p : List β → α → Prop} (nil : p [] e)
    (singleton : ∀ b, p [b] (f b))
    (append : ∀ l₁ l₂ x y, l₁ ≠ [] → l₁.length ≤ l₂.length → l₂.length ≤ l₁.length + 1 →
      p l₁ x → p l₂ y → p (l₁ ++ l₂) (op x y))
    (l : List β) : p l (l.balancedFold op e f) := by
  induction l using balancedFold.induct with
  | case1 => simpa using nil
  | case2 b => simpa using singleton b
  | case3 b b' l ih₁ ih₂ =>
    have := append _ _ _ _ (by simp [List.take_eq_nil_iff])
      (by simp only [length_take, length_drop, length_cons]; omega)
      (by simp only [length_take, length_drop, length_cons]; omega) ih₁ ih₂
    rwa [List.take_append_drop,
      ← balancedFold_of_two_le (op := op) (e := e) (f := f) (l := b :: b' :: l) (by simp)] at this

/-- **Induction for balanced folds.** A property of lists and values that holds for the empty list
and `e`, for every singleton `[b]` and `f b`, and for `l₁ ++ l₂` and `op x y` whenever it holds for
nonempty `l₁` and `x` and for nonempty `l₂` and `y`, holds for every list and its balanced fold. -/
theorem balancedFold_induction {p : List β → α → Prop} (nil : p [] e)
    (singleton : ∀ b, p [b] (f b))
    (append : ∀ l₁ l₂ x y, l₁ ≠ [] → l₂ ≠ [] → p l₁ x → p l₂ y → p (l₁ ++ l₂) (op x y))
    (l : List β) : p l (l.balancedFold op e f) :=
  balancedFold_induction_halves nil singleton
    (fun l₁ l₂ x y h₁ h₁₂ _ => append l₁ l₂ x y h₁ (by rintro rfl; simp_all)) l

/-- A map commuting with the operations commutes with balanced folds. -/
theorem balancedFold_hom (g : α → γ) {op' : γ → γ → γ} (hg : ∀ x y, g (op x y) = op' (g x) (g y))
    (l : List β) : g (l.balancedFold op e f) = l.balancedFold op' (g e) (g ∘ f) := by
  induction l using balancedFold.induct with
  | case1 => simp
  | case2 b => simp
  | case3 b b' l ih₁ ih₂ =>
    rw [balancedFold_of_two_le (l := b :: b' :: l) (by simp),
      balancedFold_of_two_le (l := b :: b' :: l) (by simp), hg, ih₁, ih₂]

/-- For an associative operation with identity `e`, the balanced fold is `foldr`. -/
theorem balancedFold_eq_foldr [Std.Associative op] [Std.LawfulIdentity op e] (l : List β) :
    l.balancedFold op e f = (l.map f).foldr op e := by
  refine balancedFold_induction (p := fun l x => x = (l.map f).foldr op e) (by simp)
    (fun b => by simp [Std.LawfulRightIdentity.right_id]) (fun l₁ l₂ x y _ _ hx hy => ?_) l
  have h := foldr_assoc (op := op) (l := l₁.map f) (a₁ := e) (a₂ := (l₂.map f).foldr op e)
  rw [Std.LawfulLeftIdentity.left_id (op := op) (o := e)] at h
  rw [hx, hy, map_append, foldr_append, h]

/-- **Depth of a balanced fold.** If applying `op` raises a measure `d` by at most `c` above its
values on the arguments, and `d` is at most `D` on the leaves, then `d` is at most
`D + c ⌈log₂ k⌉` on the balanced fold of a list of `k` elements; `e` only matters for the empty
list. -/
theorem apply_balancedFold_le (d : α → ℕ) {c D : ℕ}
    (hop : ∀ x y, d (op x y) ≤ max (d x) (d y) + c) {l : List β} (hf : ∀ b ∈ l, d (f b) ≤ D)
    (he : l = [] → d e ≤ D) : d (l.balancedFold op e f) ≤ D + c * Nat.clog 2 l.length := by
  induction l using balancedFold.induct with
  | case1 => simpa using he rfl
  | case2 b => simpa using hf b (mem_singleton_self b)
  | case3 b b' l ih₁ ih₂ =>
    set L := b :: b' :: l
    have hk : 2 ≤ L.length := by simp [L]
    have hlen₁ : (L.take (L.length / 2)).length ≤ (L.length + 2 - 1) / 2 := by
      simp only [length_take]
      omega
    have hlen₂ : (L.drop (L.length / 2)).length ≤ (L.length + 2 - 1) / 2 := by
      simp only [length_drop]
      omega
    have h₁ := ih₁ (fun b hb => hf b (mem_of_mem_take hb))
      (fun h => absurd h (by simp [L, List.take_eq_nil_iff]))
    have h₂ := ih₂ (fun b hb => hf b (mem_of_mem_drop hb))
      (fun h => absurd h (by simp only [L, List.drop_eq_nil_iff, length_cons]; omega))
    have hm₁ := Nat.mul_le_mul_left c (Nat.clog_mono_right 2 hlen₁)
    have hm₂ := Nat.mul_le_mul_left c (Nat.clog_mono_right 2 hlen₂)
    have := hop ((L.take (L.length / 2)).balancedFold op e f)
      ((L.drop (L.length / 2)).balancedFold op e f)
    rw [balancedFold_of_two_le hk, Nat.clog_of_two_le (by decide) hk, Nat.mul_succ]
    omega

end List

end

/- Source Cslib.Computability.Circuit.Synthesis; normalized SHA-256 1c6b556797851a718b92ac0e4d3ce057d8c1ece4f2b556f088cef18f60c49ac3. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Simultaneous circuit synthesis

`Synthesis I sources targets cost` bounds the number of additional gates needed to compute
`targets` from `sources` under an interpretation `I`. Every function already available in the
starting program remains available, so successive constructions can share intermediate results.
The signature and its carrier are arbitrary; neither needs to be finite or decidable.

The core rules compose bounds, combine finite families, and apply operations of the signature,
either to functions that are already available or to functions synthesized in turn. Composition
keeps everything built along the way available to later steps. The fold rules accept a bound
for combining two arguments, which may itself use several gates.
`Synthesis.exists_circuit_outputs` selects any tuple of outputs without adding gates;
`Synthesis.exists_circuit` specializes this to a single output.
-/


namespace Cslib.Circuits

universe v u w
variable {σ : Signature.{v}} {U : Type u} {n : ℕ} {ι : Type w}
variable {I : Interpretation σ U}

/-- The coordinate projections supplied by the circuit's inputs. -/
def inputs (n : ℕ) : Set ((Fin n → U) → U) := Set.range fun i x => x i

/-- The functions computed by the wires of `p`, whether input wires or internal
gates. -/
def available (I : Interpretation σ U) {g : ℕ} (p : Program σ n g) : Set ((Fin n → U) → U) :=
  Set.range (p.wireFunction I)

/-- A function is available exactly when some wire computes it pointwise. -/
theorem mem_available {g : ℕ} {p : Program σ n g} {f : (Fin n → U) → U} :
    f ∈ available I p ↔ ∃ w, ∀ x, p.trace I x w = f x := by
  simp [available, Program.wireFunction, funext_iff]

/-- The input projections are available in every program. -/
theorem inputs_subset_available {g : ℕ} (p : Program σ n g) :
    inputs n ⊆ available I p := by
  rintro _ ⟨i, rfl⟩
  exact ⟨Wire.input i, p.wireFunction_input I i⟩

/-- `Synthesis I sources targets cost` says that `targets` can be computed from `sources`
using at most `cost` additional gates, without losing anything already computed.

Precisely: for every program `p₁` on whose wires every function in `sources` is available,
there is a program `p₂` such that
* `p₂` has at most `cost` more gates than `p₁`,
* every function available in `p₁` is still available in `p₂`, and
* every function in `targets` is available in `p₂`.

Quantifying over an arbitrary starting program, rather than the empty one, is what lets
constructions share intermediate results: `Synthesis.comp` adds budgets because the second
construction may reuse wires built by the first. -/
def Synthesis (I : Interpretation σ U) (sources targets : Set ((Fin n → U) → U))
    (cost : ℕ) : Prop :=
  ∀ (g₁ : ℕ) (p₁ : Program σ n g₁), sources ⊆ available I p₁ →
    ∃ (g₂ : ℕ) (p₂ : Program σ n g₂), g₂ ≤ g₁ + cost ∧
      available I p₁ ⊆ available I p₂ ∧ targets ⊆ available I p₂

namespace Synthesis

variable {s t t₁ : Set ((Fin n → U) → U)} {a b : ℕ} {f g : (Fin n → U) → U}

/-- Available functions require no additional gates. -/
theorem of_subset (h : t ⊆ s) : Synthesis I s t 0 :=
  fun g p hp => ⟨g, p, by omega, Set.Subset.rfl, h.trans hp⟩

/-- An available function requires no additional gates. -/
theorem of_mem (hf : f ∈ s) : Synthesis I s {f} 0 :=
  of_subset (Set.singleton_subset_iff.mpr hf)

/-- Enlarge the source family, narrow the target family, or increase the budget. -/
theorem mono (h : Synthesis I s t a) {s' t' : Set ((Fin n → U) → U)}
    (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b) : Synthesis I s' t' b := by
  intro g₁ p hp
  obtain ⟨g₂, q, hq, hkeep, hout⟩ := h g₁ p (hs.trans hp)
  exact ⟨g₂, q, by omega, hkeep, ht.trans hout⟩

/-- Successive constructions add their gate budgets. The second construction may use the
targets of the first, and both target families remain available. -/
theorem comp (h : Synthesis I s t a) (h' : Synthesis I (s ∪ t) t₁ b) :
    Synthesis I s (t ∪ t₁) (a + b) := by
  intro g₁ p hp
  obtain ⟨g₂, q, hq, hpq, ht⟩ := h g₁ p hp
  obtain ⟨g₃, r, hr, hqr, hu⟩ := h' g₂ q (Set.union_subset (hp.trans hpq) ht)
  exact ⟨g₃, r, by omega, hpq.trans hqr, Set.union_subset (ht.trans hqr) hu⟩

/-- Successive constructions, keeping only the final targets. -/
theorem trans (h : Synthesis I s t a) (h' : Synthesis I (s ∪ t) t₁ b) :
    Synthesis I s t₁ (a + b) :=
  (h.comp h').mono Set.Subset.rfl Set.subset_union_right le_rfl

/-- Combine two target families, preserving the first while constructing the second. -/
theorem union (h : Synthesis I s t a) (h' : Synthesis I s t₁ b) :
    Synthesis I s (t ∪ t₁) (a + b) :=
  h.comp (h'.mono Set.subset_union_left Set.Subset.rfl le_rfl)

/-- Synthesize an operation whose arguments are already available. -/
theorem gate (op : σ.Op) (args : Fin (σ.Arity op) → (Fin n → U) → U)
    (hargs : ∀ i, args i ∈ s) :
    Synthesis I s {fun x => I op (fun i => args i x)} 1 := by
  intro g₁ p hp
  choose wires hw using fun i => mem_available.mp (hp (hargs i))
  let line : Line σ n g₁ := ⟨op, wires⟩
  refine ⟨g₁ + 1, p.gate line, le_rfl, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hw'⟩ := mem_available.mp hf
    exact mem_available.mpr
      ⟨w.castSucc, fun x => (Program.trace_gate_castSucc _ _ _ _ _).trans (hw' x)⟩
  · rw [Set.singleton_subset_iff, mem_available]
    refine ⟨.gate (Fin.last g₁), fun x => (Program.eval_gate_last p line I x).trans ?_⟩
    change I op (fun i => p.trace I x (wires i)) = _
    simp only [hw]

/-- Combine a finite family of target sets, retaining all earlier results. -/
theorem biUnion (indices : Finset ι) (targets : ι → Set ((Fin n → U) → U))
    (cost : ι → ℕ) (h : ∀ i ∈ indices, Synthesis I s (targets i) (cost i)) :
    Synthesis I s (⋃ i ∈ indices, targets i) (∑ i ∈ indices, cost i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => exact of_subset (by simp)
  | @insert i indices hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (by simp)).union (ih (fun j hj => h j (by simp [hj])))

/-- Combine target sets indexed by a finite type. -/
theorem iUnion [Fintype ι] (targets : ι → Set ((Fin n → U) → U)) (cost : ι → ℕ)
    (h : ∀ i, Synthesis I s (targets i) (cost i)) :
    Synthesis I s (⋃ i, targets i) (∑ i, cost i) := by
  simpa using biUnion Finset.univ targets cost (fun i _ => h i)

/-- Simultaneously synthesize an indexed finite family of functions. -/
theorem family [Fintype ι] (f : ι → (Fin n → U) → U) (cost : ι → ℕ)
    (h : ∀ i, Synthesis I s {f i} (cost i)) :
    Synthesis I s (Set.range f) (∑ i, cost i) := by
  simpa using iUnion (fun i => {f i}) cost h

/-- Synthesize every argument, then apply an operation with one further gate. -/
theorem gate_of_syntheses (op : σ.Op) (args : Fin (σ.Arity op) → (Fin n → U) → U)
    (cost : Fin (σ.Arity op) → ℕ) (h : ∀ i, Synthesis I s {args i} (cost i)) :
    Synthesis I s {fun x => I op (fun i => args i x)} ((∑ i, cost i) + 1) :=
  (family args cost h).trans (gate op args (fun i => Set.mem_union_right _ ⟨i, rfl⟩))

/-- A nullary operation supplies its interpreted constant with one gate. -/
theorem nullary (op : σ.Op) (arity : σ.Arity op = 0) :
    Synthesis I s {fun _ => I op (fun i => Fin.elim0 (Fin.cast arity i))} 1 :=
  gate op (fun i _ => Fin.elim0 (Fin.cast arity i)) (fun i => Fin.elim0 (Fin.cast arity i))

/-- Feed a synthesized function to every argument of an operation, using one further gate.
In particular, this applies a unary operation. -/
theorem unary (h : Synthesis I s {f} a) (op : σ.Op) :
    Synthesis I s {fun x => I op (fun _ => f x)} (a + 1) :=
  h.trans (gate op (fun _ => f) (by simp))

/-- Feed `f` to argument zero and `g` to the remaining arguments, using one further gate.
For a binary operation, these are its two arguments. -/
theorem binary (hf : Synthesis I s {f} a) (hg : Synthesis I s {g} b) (op : σ.Op) :
    Synthesis I s {fun x => I op (fun i => if i.val = 0 then f x else g x)}
      (a + b + 1) := by
  simpa only [ite_apply] using (hf.union hg).trans
    (gate op (fun i => if i.val = 0 then f else g) (fun i => by split <;> simp))

/-- Apply a synthesis bound to two previously synthesized arguments. The combining
construction can use several gates and can reuse either argument. -/
theorem combine {result : (Fin n → U) → U} {c : ℕ}
    (hf : Synthesis I s {f} a) (hg : Synthesis I s {g} b)
    (h : Synthesis I {f, g} {result} c) : Synthesis I s {result} (a + b + c) := by
  apply (hf.union hg).trans
  apply h.mono ?_ Set.Subset.rfl le_rfl
  intro k hk
  exact Set.mem_union_right _ (by simpa [or_comm] using hk)

/-- Fold an ordered list of synthesized functions. No algebraic laws are needed for the
combining operation. The seed and the combining construction have their own gate budgets. -/
theorem foldr (op : U → U → U) (combineCost : ℕ)
    (hop : ∀ f g : (Fin n → U) → U,
      Synthesis I {f, g} {fun x => op (f x) (g x)} combineCost)
    (indices : List ι) {f : ι → (Fin n → U) → U} {cost : ι → ℕ}
    {seed : (Fin n → U) → U} (hseed : Synthesis I s {seed} a)
    (h : ∀ i ∈ indices, Synthesis I s {f i} (cost i)) :
    Synthesis I s {fun x => indices.foldr (fun i acc => op (f i x) acc) (seed x)}
      ((indices.map fun i => cost i + combineCost).sum + a) := by
  induction indices with
  | nil => simpa using hseed
  | cons i indices ih =>
    have step := (h i (by simp)).combine
      (ih (fun j hj => h j (by simp [hj]))) (hop _ _)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

/-- Fold a finite set of synthesized functions with a commutative associative operation.
The seed need not be an identity or a constant, and the combining construction may use
several gates. -/
theorem finset_fold (op : U → U → U) [Std.Commutative op] [Std.Associative op]
    (combineCost : ℕ) (hop : ∀ f g : (Fin n → U) → U,
      Synthesis I {f, g} {fun x => op (f x) (g x)} combineCost)
    (indices : Finset ι) {f : ι → (Fin n → U) → U} {cost : ι → ℕ}
    {seed : (Fin n → U) → U} (hseed : Synthesis I s {seed} a)
    (h : ∀ i ∈ indices, Synthesis I s {f i} (cost i)) :
    Synthesis I s {fun x => indices.fold op (seed x) (fun i => f i x)}
      ((∑ i ∈ indices, (cost i + combineCost)) + a) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using hseed
  | @insert i indices hi ih =>
    have step := (h i (by simp)).combine
      (ih (fun j hj => h j (by simp [hj]))) (hop _ _)
    simpa [Finset.fold_insert hi, Finset.sum_insert hi,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step

/-- Select a tuple of outputs from a synthesis bound. Selecting outputs, including repeated
outputs or none at all, requires no additional gates. -/
theorem exists_circuit_outputs {m cost : ℕ} {f : Fin m → (Fin n → U) → U}
    (h : Synthesis I (inputs n) (Set.range f) cost) :
    ∃ c : Circuit σ n m, c.Computes I (fun x j => f j x) ∧ c.size ≤ cost := by
  obtain ⟨g, p, hg, _, hout⟩ := h 0 .empty (inputs_subset_available _)
  choose wires hw using fun j => mem_available.mp (hout ⟨j, rfl⟩)
  exact ⟨⟨p, wires⟩, fun x => funext fun j => hw j x, by simpa using hg⟩

/-- Extract a single-output circuit from a synthesis bound on the input projections. -/
theorem exists_circuit {cost : ℕ} (h : Synthesis I (inputs n) {f} cost) :
    ∃ c : Circuit σ n 1, c.Computes I (single f) ∧ c.size ≤ cost := by
  have h' : Synthesis I (inputs n) (Set.range fun _ : Fin 1 => f) cost := by
    simpa using h
  exact h'.exists_circuit_outputs

end Synthesis
end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Complexity; normalized SHA-256 399db8b746adbf3da82ae69427ca86563edeba4a533a31ad3bf12200969ea561. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Circuit complexity

The complexity of a function `f` on a support `S`, written `C^S(f)`, is the least number of gates
in a circuit whose outputs agree with `f` on every input in `S`. The function may have several
values, one for each output of the circuit, and nothing is asked of the circuit outside `S`, so
`C^S(f)` depends only on the restriction of `f` to `S`. The complexity `C(f)` of `f` is its
complexity on all inputs, and the complexity of `f` relative to a function `g`, in
`Cslib.Computability.Circuit.RelativeComplexity`, is a complexity on the graph of `g`.

Over an arbitrary signature and interpretation some functions have no circuit at all. We represent
`C^S(f)` by `ecomplexityOn I S f` and `C(f)` by `ecomplexity I f`, taking values in `ℕ∞` with
`⊤` when no circuit exists. The prefix `e` stands for "extended". Over a complete basis, one over
which every function has a circuit, `complexityOn I S f` and `complexity I f` give the corresponding
natural-number values.

Support complexity obeys a small calculus from which the rules for complexity and relative
complexity follow. It grows with the support and ignores the function outside the support.
Wiring, which only selects, permutes, or duplicates inputs, costs nothing. The composite `g ∘ f`
costs at most the complexity of `f` on `S` plus that of `g` on the image of `S`, and computing two
functions side by side costs at most the sum of their complexities.

See [Jukna, Chapter 1][Jukna2012] for the Boolean case.

## References

* [Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/


namespace Cslib.Circuits

universe v u
variable {σ : Signature.{v}} {U : Type u} {n m p : ℕ}

/-- Following [Jukna, Section 1.1][Jukna2012], a basis is complete when every single-valued
function, on every number of inputs, is computed by some circuit over it. Circuits here have no
constant inputs, so this includes the constants, which is why NAND alone is not complete in this
sense. Functions with several values then have circuits too, built by running circuits for their
values side by side. -/
class Interpretation.IsComplete (I : Interpretation σ U) : Prop where
  /-- Every single-valued function has a circuit. -/
  exists_computes_single :
    ∀ {n : ℕ} (f : (Fin n → U) → U), ∃ c : Circuit σ n 1, c.Computes I (single f)

/-- Over a complete basis every function, with any number of values, has a circuit. -/
theorem Interpretation.IsComplete.exists_computes {I : Interpretation σ U} [I.IsComplete] :
    ∀ {n m : ℕ} (f : (Fin n → U) → Fin m → U), ∃ c : Circuit σ n m, c.Computes I f
  | _, 0, _ => ⟨Circuit.wiring σ Fin.elim0, fun _ => funext fun i => i.elim0⟩
  | _, m + 1, f => by
    obtain ⟨c, hc⟩ := exists_computes (I := I) fun x => f x ∘ Fin.castSucc
    obtain ⟨d, hd⟩ := exists_computes_single (I := I) fun x => f x (Fin.last m)
    refine ⟨c.append d, fun x => ?_⟩
    rw [Circuit.eval_append, hc x, hd x, Fin.append_right_eq_snoc]
    exact Fin.snoc_init_self (f x)

/-- The complexity `C^S(f)` of `f` on the support `S`: the least size of a circuit computing `f`
on `S` under `I`, or `⊤` if there is none. -/
noncomputable def ecomplexityOn (I : Interpretation σ U) (S : Set (Fin n → U))
    (f : (Fin n → U) → Fin m → U) : ℕ∞ :=
  ⨅ c : {c : Circuit σ n m // c.ComputesOn I S f}, (c.val.size : ℕ∞)

/-- The complexity `C(f)` of `f`: its complexity on all inputs. -/
noncomputable def ecomplexity (I : Interpretation σ U) (f : (Fin n → U) → Fin m → U) : ℕ∞ :=
  ecomplexityOn I Set.univ f

variable {I : Interpretation σ U} {S T : Set (Fin n → U)} {f f' : (Fin n → U) → Fin m → U}
  {k : ℕ}

/-! ### Complexity on a support -/

theorem ecomplexityOn_le_of_computesOn (c : Circuit σ n m) (hc : c.ComputesOn I S f) :
    ecomplexityOn I S f ≤ c.size :=
  iInf_le (fun c : {c // c.ComputesOn I S f} => (c.val.size : ℕ∞)) ⟨c, hc⟩

theorem ecomplexityOn_ne_top_iff :
    ecomplexityOn I S f ≠ ⊤ ↔ ∃ c : Circuit σ n m, c.ComputesOn I S f := by
  rw [ecomplexityOn, ENat.iInf_natCast_ne_top, nonempty_subtype]

/-- When some circuit computes `f` on `S`, the least size is attained by some
(potentially different) circuit. -/
theorem exists_computesOn_size_eq_ecomplexityOn (h : ∃ c : Circuit σ n m, c.ComputesOn I S f) :
    ∃ c : Circuit σ n m, c.ComputesOn I S f ∧ (c.size : ℕ∞) = ecomplexityOn I S f := by
  have : Nonempty {c : Circuit σ n m // c.ComputesOn I S f} := nonempty_subtype.mpr h
  obtain ⟨⟨c, hc⟩, hmin⟩ := ENat.exists_eq_iInf
    (fun c : {c : Circuit σ n m // c.ComputesOn I S f} => (c.val.size : ℕ∞))
  exact ⟨c, hc, hmin⟩

theorem ecomplexityOn_le_iff :
    ecomplexityOn I S f ≤ k ↔ ∃ c : Circuit σ n m, c.ComputesOn I S f ∧ c.size ≤ k := by
  constructor
  · intro h
    have hne : ecomplexityOn I S f ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) h
    obtain ⟨c, hc, hsize⟩ :=
      exists_computesOn_size_eq_ecomplexityOn (ecomplexityOn_ne_top_iff.mp hne)
    exact ⟨c, hc, by exact_mod_cast hsize.trans_le h⟩
  · rintro ⟨c, hc, hk⟩
    exact (ecomplexityOn_le_of_computesOn c hc).trans (by exact_mod_cast hk)

/-- Lower bounds on support complexity are exactly lower bounds on the size of every circuit
computing the function on the support, including when no such circuit exists. -/
theorem le_ecomplexityOn_iff {k : ℕ∞} :
    k ≤ ecomplexityOn I S f ↔
      ∀ c : Circuit σ n m, c.ComputesOn I S f → k ≤ c.size := by
  simp only [ecomplexityOn, le_iInf_iff, Subtype.forall]

/-- A larger support is harder to compute on. -/
theorem ecomplexityOn_mono (h : S ⊆ T) : ecomplexityOn I S f ≤ ecomplexityOn I T f :=
  le_iInf fun c => iInf_le_of_le ⟨c.val, c.property.mono h⟩ le_rfl

/-- Complexity on a support depends only on the values of the function on the support. -/
theorem ecomplexityOn_congr (h : Set.EqOn f f' S) : ecomplexityOn I S f = ecomplexityOn I S f' :=
  le_antisymm (le_iInf fun c => iInf_le_of_le ⟨c.val, c.property.trans h.symm⟩ le_rfl)
    (le_iInf fun c => iInf_le_of_le ⟨c.val, c.property.trans h⟩ le_rfl)

theorem ecomplexityOn_le_ecomplexity : ecomplexityOn I S f ≤ ecomplexity I f :=
  ecomplexityOn_mono (Set.subset_univ S)

/-- Selecting, permuting, or duplicating inputs costs nothing. -/
@[simp] theorem ecomplexityOn_wiring (select : Fin m → Fin n) :
    ecomplexityOn I S (fun x => x ∘ select) = 0 :=
  nonpos_iff_eq_zero.mp <| (ecomplexityOn_le_of_computesOn _
    ((Circuit.wiring_computes select I).computesOn S)).trans (by simp)

/-- The composition rule: computing `g ∘ f` on `S` costs at most computing `f` on `S` and then
`g` on the values `f` takes there. -/
theorem ecomplexityOn_comp_le (f : (Fin n → U) → Fin m → U) (g : (Fin m → U) → Fin p → U) :
    ecomplexityOn I S (g ∘ f) ≤ ecomplexityOn I S f + ecomplexityOn I (f '' S) g := by
  by_cases hF : ecomplexityOn I S f = ⊤
  · simp [hF]
  by_cases hH : ecomplexityOn I (f '' S) g = ⊤
  · simp [hH]
  obtain ⟨c, hc, hcs⟩ := exists_computesOn_size_eq_ecomplexityOn (ecomplexityOn_ne_top_iff.mp hF)
  obtain ⟨d, hd, hds⟩ := exists_computesOn_size_eq_ecomplexityOn (ecomplexityOn_ne_top_iff.mp hH)
  refine (ecomplexityOn_le_of_computesOn _ (hc.comp hd)).trans_eq ?_
  rw [← hcs, ← hds, Circuit.size_comp, Nat.cast_add]

/-- The pairing rule: computing `f` and `g` side by side on `S` costs at most the sum of their
complexities on `S`. -/
theorem ecomplexityOn_append_le (f : (Fin n → U) → Fin m → U) (g : (Fin n → U) → Fin p → U) :
    ecomplexityOn I S (fun x => Fin.append (f x) (g x)) ≤
      ecomplexityOn I S f + ecomplexityOn I S g := by
  by_cases hF : ecomplexityOn I S f = ⊤
  · simp [hF]
  by_cases hG : ecomplexityOn I S g = ⊤
  · simp [hG]
  obtain ⟨c, hc, hcs⟩ := exists_computesOn_size_eq_ecomplexityOn (ecomplexityOn_ne_top_iff.mp hF)
  obtain ⟨d, hd, hds⟩ := exists_computesOn_size_eq_ecomplexityOn (ecomplexityOn_ne_top_iff.mp hG)
  refine (ecomplexityOn_le_of_computesOn _ (hc.append hd)).trans_eq ?_
  rw [← hcs, ← hds, Circuit.size_append, Nat.cast_add]

/-- Reading the inputs through a wiring costs nothing beyond computing `f` on the rewired
support. -/
theorem ecomplexityOn_comp_wiring_le {S : Set (Fin p → U)} (select : Fin n → Fin p)
    (f : (Fin n → U) → Fin m → U) :
    ecomplexityOn I S (fun x => f (x ∘ select)) ≤ ecomplexityOn I ((· ∘ select) '' S) f := by
  have h := ecomplexityOn_comp_le (I := I) (S := S) (fun x => x ∘ select) f
  rw [ecomplexityOn_wiring, zero_add] at h
  exact h

/-- Selecting, permuting, or duplicating the values of `f` costs nothing. -/
theorem ecomplexityOn_wiring_comp_le (select : Fin p → Fin m) (f : (Fin n → U) → Fin m → U) :
    ecomplexityOn I S (fun x => f x ∘ select) ≤ ecomplexityOn I S f := by
  have h := ecomplexityOn_comp_le (I := I) (S := S) f (fun y => y ∘ select)
  rw [ecomplexityOn_wiring, add_zero] at h
  exact h

/-- Computing `f` alongside `g` on `S` is at least as hard as computing `f` on `S`. -/
theorem ecomplexityOn_le_ecomplexityOn_append_left (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    ecomplexityOn I S f ≤ ecomplexityOn I S (fun x => Fin.append (f x) (g x)) := by
  simpa only [Fin.append_comp_castAdd] using
    ecomplexityOn_wiring_comp_le (I := I) (S := S) (Fin.castAdd p)
      (fun x => Fin.append (f x) (g x))

/-- Computing `g` alongside `f` on `S` is at least as hard as computing `g` on `S`. -/
theorem ecomplexityOn_le_ecomplexityOn_append_right (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    ecomplexityOn I S g ≤ ecomplexityOn I S (fun x => Fin.append (f x) (g x)) := by
  simpa only [Fin.append_comp_natAdd] using
    ecomplexityOn_wiring_comp_le (I := I) (S := S) (Fin.natAdd m)
      (fun x => Fin.append (f x) (g x))

/-! ### Complexity on all inputs -/

theorem ecomplexity_le_of_computes (c : Circuit σ n m) (hc : c.Computes I f) :
    ecomplexity I f ≤ c.size :=
  ecomplexityOn_le_of_computesOn c (hc.computesOn _)

theorem ecomplexity_ne_top_iff : ecomplexity I f ≠ ⊤ ↔ ∃ c : Circuit σ n m, c.Computes I f := by
  simp [ecomplexity, ecomplexityOn_ne_top_iff]

/-- When some circuit computes `f`, the least size is attained by some (potentially different)
circuit. -/
theorem exists_computes_size_eq_ecomplexity (h : ∃ c : Circuit σ n m, c.Computes I f) :
    ∃ c : Circuit σ n m, c.Computes I f ∧ (c.size : ℕ∞) = ecomplexity I f := by
  have hOn : ∃ c : Circuit σ n m, c.ComputesOn I Set.univ f := by
    simpa using h
  simpa [ecomplexity] using exists_computesOn_size_eq_ecomplexityOn hOn

theorem ecomplexity_le_iff :
    ecomplexity I f ≤ k ↔ ∃ c : Circuit σ n m, c.Computes I f ∧ c.size ≤ k := by
  simp [ecomplexity, ecomplexityOn_le_iff]

/-- Lower bounds on complexity are exactly lower bounds on the size of every circuit computing
the function, including when no such circuit exists. -/
theorem le_ecomplexity_iff {k : ℕ∞} :
    k ≤ ecomplexity I f ↔ ∀ c : Circuit σ n m, c.Computes I f → k ≤ c.size := by
  simp [ecomplexity, le_ecomplexityOn_iff]

/-- Selecting, permuting, or duplicating inputs costs nothing. -/
@[simp] theorem ecomplexity_wiring (select : Fin m → Fin n) :
    ecomplexity I (fun x => x ∘ select) = 0 :=
  ecomplexityOn_wiring select

theorem ecomplexity_comp_le (f : (Fin n → U) → Fin m → U) (g : (Fin m → U) → Fin p → U) :
    ecomplexity I (g ∘ f) ≤ ecomplexity I f + ecomplexity I g :=
  (ecomplexityOn_comp_le f g).trans (add_le_add le_rfl ecomplexityOn_le_ecomplexity)

theorem ecomplexity_append_le (f : (Fin n → U) → Fin m → U) (g : (Fin n → U) → Fin p → U) :
    ecomplexity I (fun x => Fin.append (f x) (g x)) ≤ ecomplexity I f + ecomplexity I g :=
  ecomplexityOn_append_le f g

/-- Computing `f` alongside `g` is at least as hard as computing `f`. -/
theorem ecomplexity_le_ecomplexity_append_left (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    ecomplexity I f ≤ ecomplexity I (fun x => Fin.append (f x) (g x)) :=
  ecomplexityOn_le_ecomplexityOn_append_left f g

/-- Computing `g` alongside `f` is at least as hard as computing `g`. -/
theorem ecomplexity_le_ecomplexity_append_right (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    ecomplexity I g ≤ ecomplexity I (fun x => Fin.append (f x) (g x)) :=
  ecomplexityOn_le_ecomplexityOn_append_right f g

/-- A synthesis bound on the input projections bounds the extended complexity. -/
theorem Synthesis.ecomplexity_le {f : (Fin n → U) → U} {cost : ℕ}
    (h : Synthesis I (inputs n) {f} cost) : ecomplexity I (single f) ≤ cost :=
  ecomplexity_le_iff.mpr h.exists_circuit

/-! ### Over a complete basis -/

section Complete

theorem ecomplexityOn_ne_top [I.IsComplete] : ecomplexityOn I S f ≠ ⊤ :=
  ecomplexityOn_ne_top_iff.mpr <|
    (Interpretation.IsComplete.exists_computes f).imp fun _ hc => hc.computesOn S

theorem ecomplexity_ne_top [I.IsComplete] : ecomplexity I f ≠ ⊤ :=
  ecomplexityOn_ne_top

/-- The complexity `C^S(f)` of `f` on the support `S` over a complete basis, as a natural
number. -/
noncomputable def complexityOn (I : Interpretation σ U) [I.IsComplete] (S : Set (Fin n → U))
    (f : (Fin n → U) → Fin m → U) : ℕ :=
  (ecomplexityOn I S f).untop ecomplexityOn_ne_top

/-- The complexity `C(f)` of `f` over a complete basis, as a natural number. -/
noncomputable def complexity (I : Interpretation σ U) [I.IsComplete]
    (f : (Fin n → U) → Fin m → U) : ℕ :=
  complexityOn I Set.univ f

variable [I.IsComplete]

@[simp] theorem natCast_complexityOn : (complexityOn I S f : ℕ∞) = ecomplexityOn I S f :=
  WithTop.coe_untop _ _

@[simp] theorem natCast_complexity : (complexity I f : ℕ∞) = ecomplexity I f :=
  natCast_complexityOn

/-- A circuit computing `f` on `S` bounds its support complexity. -/
theorem complexityOn_le_of_computesOn (c : Circuit σ n m) (hc : c.ComputesOn I S f) :
    complexityOn I S f ≤ c.size := by
  have := ecomplexityOn_le_of_computesOn c hc
  rw [← natCast_complexityOn] at this
  exact_mod_cast this

/-- Over a complete basis the least size on a support is attained. -/
theorem exists_computesOn_size_eq_complexityOn :
    ∃ c : Circuit σ n m, c.ComputesOn I S f ∧ c.size = complexityOn I S f := by
  obtain ⟨c, hc, hsize⟩ := exists_computesOn_size_eq_ecomplexityOn
    (ecomplexityOn_ne_top_iff.mp (ecomplexityOn_ne_top (I := I)))
  exact ⟨c, hc, by exact_mod_cast hsize.trans (natCast_complexityOn (I := I)).symm⟩

/-- Support complexity is at most `k` exactly when some circuit of size at most `k` computes
the function on the support. -/
theorem complexityOn_le_iff :
    complexityOn I S f ≤ k ↔ ∃ c : Circuit σ n m, c.ComputesOn I S f ∧ c.size ≤ k := by
  rw [← ecomplexityOn_le_iff, ← natCast_complexityOn (I := I) (S := S) (f := f)]
  exact_mod_cast Iff.rfl

/-- Over a complete basis, lower bounds on support complexity are exactly lower bounds on the
size of every circuit computing the function on the support. -/
theorem le_complexityOn_iff :
    k ≤ complexityOn I S f ↔ ∀ c : Circuit σ n m, c.ComputesOn I S f → k ≤ c.size := by
  have h := le_ecomplexityOn_iff (I := I) (S := S) (f := f) (k := k)
  rw [← natCast_complexityOn] at h
  exact_mod_cast h

theorem complexity_le_of_computes (c : Circuit σ n m) (hc : c.Computes I f) :
    complexity I f ≤ c.size :=
  complexityOn_le_of_computesOn c (hc.computesOn _)

/-- A lower bound on the complexity is a lower bound on the size of every circuit. -/
theorem le_size_of_le_complexity (h : k ≤ complexity I f) {c : Circuit σ n m}
    (hc : c.Computes I f) : k ≤ c.size :=
  h.trans (complexity_le_of_computes c hc)

/-- Over a complete basis the least size is attained. -/
theorem exists_computes_size_eq_complexity :
    ∃ c : Circuit σ n m, c.Computes I f ∧ c.size = complexity I f := by
  simpa [complexity] using
    exists_computesOn_size_eq_complexityOn (I := I) (S := Set.univ) (f := f)

theorem complexity_le_iff :
    complexity I f ≤ k ↔ ∃ c : Circuit σ n m, c.Computes I f ∧ c.size ≤ k := by
  simpa [complexity] using complexityOn_le_iff (I := I) (S := Set.univ) (f := f) (k := k)

/-- Over a complete basis, lower bounds on complexity are exactly lower bounds on the size
of every circuit. -/
theorem le_complexity_iff :
    k ≤ complexity I f ↔ ∀ c : Circuit σ n m, c.Computes I f → k ≤ c.size := by
  simpa [complexity] using le_complexityOn_iff (I := I) (S := Set.univ) (f := f) (k := k)

theorem complexityOn_mono (h : S ⊆ T) : complexityOn I S f ≤ complexityOn I T f := by
  have := ecomplexityOn_mono (I := I) (f := f) h
  rw [← natCast_complexityOn, ← natCast_complexityOn] at this
  exact_mod_cast this

/-- Complexity on a support depends only on the values of the function on the support. -/
theorem complexityOn_congr (h : Set.EqOn f f' S) : complexityOn I S f = complexityOn I S f' := by
  have := ecomplexityOn_congr (I := I) h
  rw [← natCast_complexityOn, ← natCast_complexityOn] at this
  exact_mod_cast this

/-- Restricting the inputs to a support cannot increase complexity. -/
theorem complexityOn_le_complexity : complexityOn I S f ≤ complexity I f :=
  complexityOn_mono (Set.subset_univ S)

/-- Selecting, permuting, or duplicating inputs costs nothing. -/
@[simp] theorem complexityOn_wiring (select : Fin m → Fin n) :
    complexityOn I S (fun x => x ∘ select) = 0 := by
  have := ecomplexityOn_wiring (I := I) (S := S) select
  rw [← natCast_complexityOn] at this
  exact_mod_cast this

theorem complexityOn_comp_le (f : (Fin n → U) → Fin m → U) (g : (Fin m → U) → Fin p → U) :
    complexityOn I S (g ∘ f) ≤ complexityOn I S f + complexityOn I (f '' S) g := by
  have := ecomplexityOn_comp_le (I := I) (S := S) f g
  rw [← natCast_complexityOn, ← natCast_complexityOn, ← natCast_complexityOn] at this
  exact_mod_cast this

theorem complexityOn_append_le (f : (Fin n → U) → Fin m → U) (g : (Fin n → U) → Fin p → U) :
    complexityOn I S (fun x => Fin.append (f x) (g x)) ≤
      complexityOn I S f + complexityOn I S g := by
  have := ecomplexityOn_append_le (I := I) (S := S) f g
  rw [← natCast_complexityOn, ← natCast_complexityOn, ← natCast_complexityOn] at this
  exact_mod_cast this

/-- Computing `f` alongside `g` on `S` is at least as hard as computing `f` on `S`. -/
theorem complexityOn_le_complexityOn_append_left (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    complexityOn I S f ≤ complexityOn I S (fun x => Fin.append (f x) (g x)) := by
  have := ecomplexityOn_le_ecomplexityOn_append_left (I := I) (S := S) f g
  rw [← natCast_complexityOn, ← natCast_complexityOn] at this
  exact_mod_cast this

/-- Computing `g` alongside `f` on `S` is at least as hard as computing `g` on `S`. -/
theorem complexityOn_le_complexityOn_append_right (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    complexityOn I S g ≤ complexityOn I S (fun x => Fin.append (f x) (g x)) := by
  have := ecomplexityOn_le_ecomplexityOn_append_right (I := I) (S := S) f g
  rw [← natCast_complexityOn, ← natCast_complexityOn] at this
  exact_mod_cast this

/-- Selecting, permuting, or duplicating inputs costs nothing. -/
@[simp] theorem complexity_wiring (select : Fin m → Fin n) :
    complexity I (fun x => x ∘ select) = 0 :=
  complexityOn_wiring select

/-- Computing a composite costs at most the sum of the complexities of its two functions. -/
theorem complexity_comp_le (f : (Fin n → U) → Fin m → U) (g : (Fin m → U) → Fin p → U) :
    complexity I (g ∘ f) ≤ complexity I f + complexity I g :=
  (complexityOn_comp_le f g).trans (add_le_add le_rfl complexityOn_le_complexity)

/-- Computing two functions side by side costs at most the sum of their complexities. -/
theorem complexity_append_le (f : (Fin n → U) → Fin m → U) (g : (Fin n → U) → Fin p → U) :
    complexity I (fun x => Fin.append (f x) (g x)) ≤ complexity I f + complexity I g :=
  complexityOn_append_le f g

/-- Computing `f` alongside `g` is at least as hard as computing `f`. -/
theorem complexity_le_complexity_append_left (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    complexity I f ≤ complexity I (fun x => Fin.append (f x) (g x)) :=
  complexityOn_le_complexityOn_append_left f g

/-- Computing `g` alongside `f` is at least as hard as computing `g`. -/
theorem complexity_le_complexity_append_right (f : (Fin n → U) → Fin m → U)
    (g : (Fin n → U) → Fin p → U) :
    complexity I g ≤ complexity I (fun x => Fin.append (f x) (g x)) :=
  complexityOn_le_complexityOn_append_right f g

/-- A synthesis bound on the input projections bounds the complexity. -/
theorem Synthesis.complexity_le {f : (Fin n → U) → U} {cost : ℕ}
    (h : Synthesis I (inputs n) {f} cost) : complexity I (single f) ≤ cost :=
  complexity_le_iff.mpr h.exists_circuit

end Complete

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Simulation; normalized SHA-256 1cc4beab74c7ce3fa43cfbb9985e30aa94489de4ae9933e77d9859c93f06ebd1. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Simulation between circuit bases with gate budgets

`J.Simulates I` means that every operation of `I` can be computed by a circuit over `J`.
`J.SimulatesWithCost I cost` also bounds the number of gates used for each operation.
Replacing each gate of a program preserves all input and intermediate wire values, with
total gate count at most `Program.cost`. The interpretations share a carrier, but their
signatures and gate arities may differ. A budget may be zero when wiring suffices.

`Program.simulate` constructs the replacement program and wire map from supplied circuits.
`Program.simulateProgram` and `Program.simulateRenaming` name these two components.
`Program.trace_simulate` proves that this construction preserves every wire value.

Gate replacement yields equivalent circuits and preserves computation on any support.
Simulations compose, multiplying uniform gate budgets, and transfer functional completeness
from the simulated basis to the simulating basis.
-/


namespace Cslib.Circuits

universe v w z u

variable {σ : Signature.{v}} {τ : Signature.{w}} {U : Type u}
variable {I : Interpretation σ U} {J : Interpretation τ U} {n g : ℕ}
variable {υ : Signature.{z}} {K : Interpretation υ U} {m : ℕ}

/-- A simulation with a gate budget for each primitive operation. -/
def Interpretation.SimulatesWithCost (J : Interpretation τ U) (I : Interpretation σ U)
    (cost : σ.Op → ℕ) : Prop :=
  ∀ op : σ.Op, ∃ c : Circuit τ (σ.Arity op) 1,
    c.Computes J (single (I op)) ∧ c.size ≤ cost op

/-- `J` simulates `I` if it can compute every primitive operation of `I`, with some gate budget. -/
def Interpretation.Simulates (J : Interpretation τ U) (I : Interpretation σ U) : Prop :=
  ∃ cost, J.SimulatesWithCost I cost

theorem Interpretation.SimulatesWithCost.simulates {cost : σ.Op → ℕ}
    (h : J.SimulatesWithCost I cost) : J.Simulates I :=
  ⟨cost, h⟩

theorem Interpretation.simulates_iff :
    J.Simulates I ↔ ∀ op : σ.Op, ∃ c : Circuit τ (σ.Arity op) 1,
      c.Computes J (single (I op)) := by
  constructor
  · rintro ⟨cost, h⟩ op
    exact (h op).imp fun _ hc => hc.1
  · intro h
    choose impl himpl using h
    exact ⟨fun op => (impl op).size, fun op => ⟨impl op, himpl op, le_rfl⟩⟩

/-- Given a cost per operation, this is the sum of the costs along a straight-line program. -/
def Program.cost {g : ℕ} (p : Program σ n g) (cost : σ.Op → ℕ) : ℕ :=
  p.foldl (fun total line => total + cost line.op) 0

@[simp] theorem Program.cost_empty (cost : σ.Op → ℕ) :
    (Program.empty : Program σ n 0).cost cost = 0 := rfl

@[simp] theorem Program.cost_gate (p : Program σ n g) (line : Line σ n g)
    (cost : σ.Op → ℕ) : (p.gate line).cost cost = p.cost cost + cost line.op := rfl

@[simp] theorem Program.cost_const (p : Program σ n g) (b : ℕ) :
    p.cost (fun _ => b) = b * g := by
  induction p <;> simp_all [Nat.mul_add]

theorem Program.cost_mono (p : Program σ n g) {cost cost' : σ.Op → ℕ}
    (h : ∀ op, cost op ≤ cost' op) : p.cost cost ≤ p.cost cost' :=
  p.foldl_rel (· ≤ ·) le_rfl fun line htotal => Nat.add_le_add htotal (h line.op)

/-- Replace each operation by its supplied circuit, returning the resulting program and
a map from the original wires to their replacements. The gate count is the sum of the
sizes of the replacement circuits. -/
def Program.simulate {g : ℕ} (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    Program τ n (p.cost fun op => (impl op).size) ×
      Wire.Renaming n g (p.cost fun op => (impl op).size) :=
  match p with
  | .empty => ⟨.empty, .id⟩
  | .gate q line =>
    let (r, ρ) := q.simulate impl
    let c := impl line.op
    let feed := ρ ∘ line.wires
    let prior : Wire.Renaming n _ _ := ⟨fun j => (ρ.gates j).castAdd c.size⟩
    ⟨r.append feed c.program, prior.skipLast (Program.appendedWire feed (c.outputs 0))⟩

/-- The program obtained by replacing each operation by its supplied circuit. -/
abbrev Program.simulateProgram (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    Program τ n (p.cost fun op => (impl op).size) :=
  (p.simulate impl).1

/-- The map from original wires to their replacements in `Program.simulateProgram`. -/
abbrev Program.simulateRenaming (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    Wire.Renaming n g (p.cost fun op => (impl op).size) :=
  (p.simulate impl).2

/-- Replacing each operation by a circuit computing it preserves every wire value. -/
theorem Program.trace_simulate (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (h : ∀ op, (impl op).Computes J (single (I op))) (x : Fin n → U) :
    (p.simulateProgram impl).trace J x ∘ p.simulateRenaming impl = p.trace I x := by
  induction p with
  | empty =>
    funext w
    cases w <;> rfl
  | gate q line ih =>
    let r := q.simulateProgram impl
    let ρ := q.simulateRenaming impl
    let c := impl line.op
    let feed := ρ ∘ line.wires
    funext w
    dsimp only [simulateProgram, simulateRenaming, simulate, cost_gate, Function.comp_apply]
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Wire.Renaming.apply_gate, Wire.Renaming.skipLast_gates_last]
      rw [Program.trace_append_appendedWire]
      change c.eval J _ 0 = _
      rw [h line.op]
      change I line.op ((r.trace J x ∘ ρ) ∘ line.wires) = _
      rw [ih]
      exact (Program.eval_gate_last q line I x).symm
    · rw [Wire.Renaming.skipLast_castSucc, Program.trace_gate_castSucc]
      have hold := (Program.trace_append_castAdd r feed J x c.program (ρ w)).trans
        (congrFun ih w)
      cases w <;> exact hold

/-- Simulate a program over `σ` by a program over `τ`, with a bound on the number of gates.

Assume that each operation `op` under `I` is computed by a circuit under `J` using at most
`cost op` gates. Replacing the gates of `p : Program σ n g` by these circuits produces a
program `q : Program τ n k` with `k ≤ p.cost cost`.

The returned map `ρ : Wire.Renaming n g k` fixes the input wires and maps every gate wire of
`p` to a wire of `q` carrying the same value. For every input `x`, the equality
`q.trace J x ∘ ρ = p.trace I x` says that all input and intermediate values are preserved. -/
theorem Program.exists_simulationWithCost (p : Program σ n g) (cost : σ.Op → ℕ)
    (h : J.SimulatesWithCost I cost) :
    ∃ k : ℕ, ∃ q : Program τ n k, ∃ ρ : Wire.Renaming n g k,
      k ≤ p.cost cost ∧ ∀ x : Fin n → U, q.trace J x ∘ ρ = p.trace I x := by
  choose impl himpl hsize using h
  use p.cost fun op => (impl op).size, p.simulateProgram impl, p.simulateRenaming impl,
    p.cost_mono hsize, p.trace_simulate impl himpl

/-- Replace the gates of a program, preserving every input and intermediate value. -/
theorem Program.exists_simulation (p : Program σ n g) (h : J.Simulates I) :
    ∃ k : ℕ, ∃ q : Program τ n k, ∃ ρ : Wire.Renaming n g k,
      ∀ x : Fin n → U, q.trace J x ∘ ρ = p.trace I x := by
  obtain ⟨cost, hcost⟩ := h
  obtain ⟨k, q, ρ, _, hρ⟩ := p.exists_simulationWithCost cost hcost
  exact ⟨k, q, ρ, hρ⟩

/-- The total replacement cost bounds the size of an equivalent circuit. -/
theorem Circuit.exists_simulationWithCost (c : Circuit σ n m) (cost : σ.Op → ℕ)
    (h : J.SimulatesWithCost I cost) :
    ∃ d : Circuit τ n m, d.eval J = c.eval I ∧ d.size ≤ c.program.cost cost := by
  obtain ⟨k, q, ρ, hcost, hρ⟩ := c.program.exists_simulationWithCost cost h
  exact ⟨⟨q, ρ ∘ c.outputs⟩, funext fun x => congrArg (· ∘ c.outputs) (hρ x), hcost⟩

/-- A uniform per-gate simulation budget gives a multiplicative circuit-size bound. -/
theorem Circuit.exists_simulation_le (c : Circuit σ n m) {b : ℕ}
    (h : J.SimulatesWithCost I (fun _ => b)) :
    ∃ d : Circuit τ n m, d.eval J = c.eval I ∧ d.size ≤ b * c.size := by
  simpa only [Program.cost_const] using c.exists_simulationWithCost (fun _ => b) h

/-- Every basis simulates itself with a one-gate budget for each operation. -/
theorem Interpretation.SimulatesWithCost.refl (I : Interpretation σ U) :
    I.SimulatesWithCost I (fun _ => 1) :=
  fun op => ⟨⟨.gate .empty ⟨op, .input⟩, fun _ => .gate 0⟩, fun _ => rfl, le_rfl⟩

/-- Uniform simulation budgets multiply under composition. -/
theorem Interpretation.SimulatesWithCost.trans {b c : ℕ}
    (hK : K.SimulatesWithCost J (fun _ => b)) (hJ : J.SimulatesWithCost I (fun _ => c)) :
    K.SimulatesWithCost I (fun _ => b * c) := by
  intro op
  obtain ⟨d, hd, hsize⟩ := hJ op
  obtain ⟨e, he, hcost⟩ := d.exists_simulation_le hK
  exact ⟨e, fun x => (congrFun he x).trans (hd x),
    hcost.trans (Nat.mul_le_mul_left b hsize)⟩

/-- Gate replacement gives an equivalent circuit over the simulating basis. -/
theorem Circuit.exists_simulation (c : Circuit σ n m) (h : J.Simulates I) :
    ∃ d : Circuit τ n m, d.eval J = c.eval I := by
  obtain ⟨k, q, ρ, hρ⟩ := c.program.exists_simulation h
  exact ⟨⟨q, ρ ∘ c.outputs⟩, funext fun x => congrArg (· ∘ c.outputs) (hρ x)⟩

/-- Simulation preserves computation on any support. -/
theorem Circuit.ComputesOn.simulation {c : Circuit σ n m} {S : Set (Fin n → U)}
    {f : (Fin n → U) → Fin m → U} (hc : c.ComputesOn I S f) (h : J.Simulates I) :
    ∃ d : Circuit τ n m, d.ComputesOn J S f := by
  obtain ⟨d, hd⟩ := c.exists_simulation h
  exact ⟨d, by simpa only [Circuit.ComputesOn, hd] using hc⟩

/-- Simulation preserves computation on all inputs. -/
theorem Circuit.Computes.simulation {c : Circuit σ n m} {f : (Fin n → U) → Fin m → U}
    (hc : c.Computes I f) (h : J.Simulates I) :
    ∃ d : Circuit τ n m, d.Computes J f := by
  obtain ⟨d, hd⟩ := c.exists_simulation h
  exact ⟨d, by simpa only [Circuit.Computes, hd] using hc⟩

/-- Every basis simulates itself. -/
@[refl] theorem Interpretation.Simulates.refl (I : Interpretation σ U) : I.Simulates I :=
  (Interpretation.SimulatesWithCost.refl I).simulates

/-- Compose simulations by replacing the gates of each implementing circuit. -/
theorem Interpretation.Simulates.trans (hK : K.Simulates J) (hJ : J.Simulates I) :
    K.Simulates I := by
  rw [Interpretation.simulates_iff] at hJ ⊢
  intro op
  obtain ⟨c, hc⟩ := hJ op
  exact hc.simulation hK

/-- A basis that simulates a complete basis is itself complete. -/
theorem Interpretation.Simulates.isComplete (h : J.Simulates I) [I.IsComplete] :
    J.IsComplete where
  exists_computes_single f := by
    obtain ⟨c, hc⟩ := Interpretation.IsComplete.exists_computes_single (I := I) f
    exact hc.simulation h

/-- A complete basis simulates every interpretation on the same carrier. -/
theorem Interpretation.IsComplete.simulates [J.IsComplete] (I : Interpretation σ U) :
    J.Simulates I :=
  Interpretation.simulates_iff.mpr fun op => Interpretation.IsComplete.exists_computes_single (I op)

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Simulation; normalized SHA-256 ffbe113953cc79af18810d53798a0b8b5037bea13d29b7b5d5308747076a3302. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (addition to `Cslib/Computability/Circuit/Simulation.lean`)


/-!
# Circuit simulation and exact costs

The cost of a program is the sum of the costs of its lines (`Program.cost_eq_sum`), so a bound on
the cost of every operation bounds the cost of the program by the number of gates
(`Program.cost_le_mul`). Costs add up along the composition of circuits
(`Circuit.cost_program_comp`, `Circuit.cost_program_append`, `Circuit.cost_program_pi`).
Replacing each gate by a supplied circuit also preserves costs exactly, charging the source
operation the entire cost of its replacement (`Circuit.cost_program_simulate`).

## Main definitions

* `Cslib.Circuits.Circuit.simulate`: replace every gate by its implementation circuit.

## Main results

* `Cslib.Circuits.Circuit.eval_simulate`: simulation preserves all circuit outputs.
* `Cslib.Circuits.Program.cost_simulateProgram`, `Cslib.Circuits.Circuit.cost_program_simulate`:
  exact arbitrary weighted cost under simulation.
* `Cslib.Circuits.Program.cost_eq_sum`: program cost as a sum over gates.
* `Cslib.Circuits.Circuit.cost_program_comp`, `Cslib.Circuits.Circuit.cost_program_append`,
  `Cslib.Circuits.Circuit.cost_program_pi`: exact composition costs.
-/


namespace Cslib.Circuits

universe v w u

variable {σ : Signature.{v}} {τ : Signature.{w}} {U : Type u} {n g : ℕ}

/-- The cost of a program is the sum of the costs of its lines. -/
theorem Program.cost_eq_sum (p : Program σ n g) (cost : σ.Op → ℕ) :
    p.cost cost = ∑ k, cost (p.lines k).op := by
  induction p with
  | empty => simp
  | gate p line ih =>
    rw [Program.cost_gate, ih, Fin.sum_univ_castSucc]
    simp [Program.lines_gate_last, Program.lines_gate_castSucc]

/-- If every operation costs at most `b`, a program with `g` gates costs at most `b * g`. -/
theorem Program.cost_le_mul (p : Program σ n g) {cost : σ.Op → ℕ} {b : ℕ}
    (h : ∀ op, cost op ≤ b) : p.cost cost ≤ b * g :=
  (p.cost_mono h).trans_eq (p.cost_const b)

/-- Continuing a program adds the costs. -/
@[simp] theorem Program.cost_append {k g₂ : ℕ} (p : Program σ n g) (feed : Fin k → Wire n g)
    (q : Program σ k g₂) (cost : σ.Op → ℕ) :
    (p.append feed q).cost cost = p.cost cost + q.cost cost := by
  induction q with
  | empty => rfl
  | gate q line ih => rw [Program.append, Program.cost_gate, Program.cost_gate, ih,
      Line.mapWires_op, Nat.add_assoc]

/-- Weighted simulation cost is exactly the sum of the replacement-circuit costs. -/
theorem Program.cost_simulateProgram (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) (cost : τ.Op → ℕ) :
    (p.simulateProgram impl).cost cost = p.cost fun op => (impl op).program.cost cost := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    change ((p.simulateProgram impl).append _ (impl line.op).program).cost cost = _
    rw [cost_append, cost_gate, ih]

variable {m : ℕ}

/-- The circuit with every gate replaced by the circuit `impl op` for its operation. -/
def Circuit.simulate (c : Circuit σ n m) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    Circuit τ n m :=
  ⟨c.program.simulateProgram impl, c.program.simulateRenaming impl ∘ c.outputs⟩

/-- The size of `c.simulate impl` is the program cost weighted by replacement circuit sizes. -/
@[simp] theorem Circuit.size_simulate (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (c.simulate impl).size = c.program.cost fun op => (impl op).size :=
  rfl

/-- Replacing the gates by circuits computing their operations computes the same function. -/
theorem Circuit.eval_simulate {I : Interpretation σ U} {J : Interpretation τ U}
    (c : Circuit σ n m) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (h : ∀ op, (impl op).Computes J (single (I op))) : (c.simulate impl).eval J = c.eval I :=
  funext fun x => congrArg (· ∘ c.outputs) (c.program.trace_simulate impl h x)

namespace Circuit

/-! The costs of circuits built from smaller ones. They are not `simp` lemmas: `simp` would first
rewrite the number of gates, an implicit argument of `Program.cost`, by `Circuit.size_comp` and the
like, after which they no longer match. They apply with `rw` and `simp only`. -/

variable {p : ℕ}

/-- A pure wiring circuit has zero program cost under any operation weight. -/
theorem cost_program_wiring (select : Fin m → Fin n) (cost : σ.Op → ℕ) :
    (Circuit.wiring σ select).program.cost cost = 0 :=
  rfl

/-- A single-gate circuit has program cost equal to the cost of its operation. -/
theorem cost_program_oneGate (op : σ.Op) (args : Fin (σ.Arity op) → Fin n)
    (cost : σ.Op → ℕ) : (oneGate op args).program.cost cost = cost op :=
  Nat.zero_add _

/-- Sequential composition adds the costs. -/
theorem cost_program_comp (d : Circuit σ m p) (c : Circuit σ n m) (cost : σ.Op → ℕ) :
    (d.comp c).program.cost cost = c.program.cost cost + d.program.cost cost :=
  Program.cost_append _ _ _ cost

/-- Parallel composition adds the costs. -/
theorem cost_program_append (c : Circuit σ n m) (d : Circuit σ n p) (cost : σ.Op → ℕ) :
    (c.append d).program.cost cost = c.program.cost cost + d.program.cost cost :=
  Program.cost_append _ _ _ cost

/-- Gate replacement preserves arbitrary weighted costs exactly. -/
theorem cost_program_simulate (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) (cost : τ.Op → ℕ) :
    (c.simulate impl).program.cost cost =
      c.program.cost fun op => (impl op).program.cost cost :=
  c.program.cost_simulateProgram impl cost

/-- The cost of `pi cs` is the sum of the costs. -/
theorem cost_program_pi (cs : Fin m → Circuit σ n 1) (cost : σ.Op → ℕ) :
    (pi cs).program.cost cost = ∑ j, (cs j).program.cost cost := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pi, cost_program_append, ih, Fin.sum_univ_castSucc]

end Circuit

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Formula; normalized SHA-256 4a302984dda4e3cbc187bfd455dca901dd689e97c0191fe0792efb8296001e1f. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Formulas

A formula over a signature is a tree of operation symbols with inputs at its leaves, that is, a
circuit in which every gate is read once. It is evaluated under an interpretation like a circuit
(`Formula.eval`). Formulas are the free monad on the polynomial functor of the signature; a
dedicated inductive type gives them readable constructors and structural induction. Equality of
formulas is decidable, constructively, when equality of operation symbols is
(`Formula.decidableEq`), so concrete formulas can be compared by `decide`.

The *leaf size* `Formula.leafSize` counts the input leaves, the measure of formula lower bounds
[Jukna, Chapter 6][Jukna2012]. Nullary operations, such as constants, are not counted: constants
can be eliminated from a formula for a nonconstant function, so this changes no lower bound, and
it gives constant functions leaf size zero. The *leaf count* `Formula.leafCount` counts a nullary
operation as a leaf too, for bounds that charge for constants (`Formula.leafSize_le_leafCount`).
`Formula.size` counts the operation nodes, constants included. A formula of depth `d` whose
operation nodes have arity at most `r` (`Formula.FanInAtMost`) has at most `r ^ d` leaves
(`Formula.leafSize_le_pow_depth`) and, for
`r ≥ 2`, fewer than `r ^ d` operation nodes (`Formula.size_lt_pow_depth`); with operations of
arity at most `r` and `s` operation nodes it has at most `(r - 1) s + 1` leaves
(`Formula.leafSize_le`, and `Formula.leafCount_le` for the leaf count). The least depth of a
formula computing a function, with given costs of the
operations, is `Formula.minDepthWith`; it is `⊤` when no formula computes the function, as happens
for monotone formulas. A formula is a circuit with one gate for each operation node and at most
its depth (`Formula.toCircuit`). Counting only the leaves labelled by inputs of a set `Y`
(`Formula.leafSizeIn`) splits the leaf size among disjoint blocks of inputs
(`Formula.sum_leafSizeIn_le_leafSize`), and a formula with no leaf in `Y` depends only on the
inputs outside `Y` (`Formula.dependsOn_eval_of_leafSizeIn_eq_zero`), so a formula with one leaf
depends on one input (`Formula.exists_dependsOn_eval_of_leafSize_eq_one`). An operation of arity two
folds a list of `k` formulas into a balanced tree (`Formula.balanced`, by `List.balancedFold`) of
depth `⌈log₂ k⌉` above them, the usual way to replace a gate of unbounded fan-in.

## Main definitions

* `Cslib.Circuits.Formula`: formulas over a signature.
* `Cslib.Circuits.Formula.eval`, `Cslib.Circuits.Formula.Computes`: evaluation.
* `Cslib.Circuits.Formula.leafSize`, `Cslib.Circuits.Formula.size`,
  `Cslib.Circuits.Formula.depth`: the number of input leaves, the number of operation nodes, and
  the depth.
* `Cslib.Circuits.Formula.leafCount`: the number of input leaves and nullary operations.
* `Cslib.Circuits.Formula.leafSizeIn`: the number of input leaves in a set of inputs.
* `Cslib.Circuits.Formula.FanInAtMost`: every operation node has arity at most `r`.
* `Cslib.Circuits.Formula.cost`: the sum of operation weights, with input leaves free.
* `Cslib.Circuits.Formula.depthWith`: the depth when each operation costs a given number of levels.
* `Cslib.Circuits.Formula.minDepthWith`: the least depth with costs of a formula computing a
  function, in `ℕ∞`.
* `Cslib.Circuits.Formula.gate₂`, `Cslib.Circuits.Formula.balanced`: an operation of arity two
  applied to two formulas, and the balanced tree of such an operation over a list of formulas.
* `Cslib.Circuits.Formula.bind`: substitution of formulas for the inputs; `Formula.rename`
  renames the inputs, and `Formula.lift` and `Formula.substLast` add an input and substitute for
  it.
* `Cslib.Circuits.Formula.toCircuit`: a formula as a single-output circuit.

## Main results

* `Cslib.Circuits.Formula.map_eval`: evaluation commutes with homomorphisms.
* `Cslib.Circuits.Formula.minDepthWith_le`, `Cslib.Circuits.Formula.le_minDepthWith_iff`,
  `Cslib.Circuits.Formula.exists_depthWith_eq_minDepthWith`: upper and lower bounds on the least
  depth, which is attained when some formula computes the function.
* `Cslib.Circuits.Formula.leafSize_le_pow_depth`, `Cslib.Circuits.Formula.leafSize_le`: leaf size
  under bounded fan-in.
* `Cslib.Circuits.Formula.leafSize_le_leafCount`, `Cslib.Circuits.Formula.leafCount_le`: the leaf
  count is at least the leaf size, and under bounded fan-in at most `(r - 1) s + 1`.
* `Cslib.Circuits.Formula.size_lt_pow_depth`: size under bounded fan-in.
* `Cslib.Circuits.Formula.depth_bind_le`, `Cslib.Circuits.Formula.size_bind_le`: depth and size
  after substitution.
* `Cslib.Circuits.Formula.size_balanced_add_one`, `Cslib.Circuits.Formula.depthWith_balanced_le`:
  a balanced tree over `k ≥ 1` formulas adds `k - 1` nodes and `⌈log₂ k⌉` levels.
* `Cslib.Circuits.Formula.Computes.toCircuit`, `Cslib.Circuits.Formula.size_toCircuit`,
  `Cslib.Circuits.Formula.depth_toCircuit_le`: a formula is a circuit computing the same function,
  of the same size and at most the same depth.
* `Cslib.Circuits.Formula.cost_toCircuit`: compilation preserves arbitrary operation weights.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/


namespace Cslib.Circuits

universe v

/-- A formula over the signature `σ` with inputs `Fin n`: an input, or an operation applied to
formulas. -/
inductive Formula (σ : Signature.{v}) (n : ℕ) : Type v where
  /-- An input. -/
  | input (i : Fin n)
  /-- An operation applied to formulas for its arguments. -/
  | gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n)

namespace Formula

variable {σ : Signature.{v}} {n : ℕ} {U V : Type*}

/-- Formulas have decidable equality when operation symbols do: compare the operations at the
roots, then the arguments pointwise. -/
instance decidableEq [DecidableEq σ.Op] : DecidableEq (Formula σ n)
  | input i, input j => decidable_of_iff (i = j) (by simp)
  | input _, gate _ _ => isFalse fun h => by cases h
  | gate _ _, input _ => isFalse fun h => by cases h
  | gate op args, gate op' args' =>
    if hop : op = op' then by
      subst hop
      letI (j : Fin (σ.Arity op)) : Decidable (args j = args' j) := decidableEq (args j) (args' j)
      exact decidable_of_iff (∀ j, args j = args' j) (by simp [funext_iff])
    else isFalse fun h => by cases h; exact hop rfl

/-- Evaluate a formula under an interpretation. -/
def eval (F : Formula σ n) (I : Interpretation σ U) (x : Fin n → U) : U :=
  match F with
  | input i => x i
  | gate op args => I op fun j => (args j).eval I x

/-- An input leaf `input i` evaluates to `x i`. -/
@[simp] theorem eval_input (I : Interpretation σ U) (i : Fin n) (x : Fin n → U) :
    (input i : Formula σ n).eval I x = x i :=
  rfl

/-- An operation node `gate op args` evaluates by applying `I op` to the values of its
arguments. -/
@[simp] theorem eval_gate (I : Interpretation σ U) (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) (x : Fin n → U) :
    (gate op args).eval I x = I op fun j => (args j).eval I x :=
  rfl

/-- Evaluating a formula commutes with a homomorphism. -/
theorem map_eval {I₁ : Interpretation σ U} {I₂ : Interpretation σ V} (h : Homomorphism I₁ I₂)
    (F : Formula σ n) (x : Fin n → U) : h.map (F.eval I₁ x) = F.eval I₂ (h.map ∘ x) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    rw [eval_gate, h.homomorphic, eval_gate]
    congr 1 with j : 1
    exact ih j

/-- A formula computes `f` when it agrees with `f` on every input. -/
def Computes (F : Formula σ n) (I : Interpretation σ U) (f : (Fin n → U) → U) : Prop :=
  ∀ x, F.eval I x = f x

/-- A formula computes `f` exactly when its evaluation is `f`. -/
theorem computes_iff {F : Formula σ n} {I : Interpretation σ U} {f : (Fin n → U) → U} :
    F.Computes I f ↔ F.eval I = f :=
  funext_iff.symm

/-- The leaf size: the number of input leaves. Nullary operations, such as constants, are not
counted (`Cslib.Circuits.Formula.leafCount` counts them). -/
def leafSize : Formula σ n → ℕ
  | input _ => 1
  | gate _ args => ∑ j, (args j).leafSize

/-- The leaf count: the number of leaves of the tree, input leaves and nullary operations (such as
constants) alike. An operation of positive arity has the leaves of its arguments. Unlike
`Cslib.Circuits.Formula.leafSize`, which counts the input leaves only, it charges for constants:
`F.leafSize ≤ F.leafCount` (`Cslib.Circuits.Formula.leafSize_le_leafCount`). -/
def leafCount : Formula σ n → ℕ
  | input _ => 1
  | gate op args => if σ.Arity op = 0 then 1 else ∑ j, (args j).leafCount

/-- The number of operation nodes, nullary ones included. -/
def size : Formula σ n → ℕ
  | input _ => 0
  | gate _ args => (∑ j, (args j).size) + 1

/-- The sum of operation weights, including nullary operations; input leaves are free. -/
def cost (weight : σ.Op → ℕ) : Formula σ n → ℕ
  | input _ => 0
  | gate op args => (∑ j, (args j).cost weight) + weight op

/-- The depth: inputs have depth zero, and an operation node is one deeper than its arguments, so
nullary operations have depth one, as gates do in circuits. -/
def depth : Formula σ n → ℕ
  | input _ => 0
  | gate _ args => (Finset.univ.sup fun j => (args j).depth) + 1

/-- An input leaf has leaf size `1`. -/
@[simp] theorem leafSize_input (i : Fin n) : (input i : Formula σ n).leafSize = 1 :=
  rfl

/-- The leaf size of an operation node is the sum of the leaf sizes of its arguments. -/
@[simp] theorem leafSize_gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).leafSize = ∑ j, (args j).leafSize :=
  rfl

/-- An input leaf has leaf count `1`. -/
@[simp] theorem leafCount_input (i : Fin n) : (input i : Formula σ n).leafCount = 1 :=
  rfl

/-- A nullary operation has leaf count `1`, and any other operation node has the sum of the leaf
counts of its arguments. -/
@[simp] theorem leafCount_gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).leafCount = if σ.Arity op = 0 then 1 else ∑ j, (args j).leafCount :=
  rfl

/-- An input leaf has `0` operation nodes. -/
@[simp] theorem size_input (i : Fin n) : (input i : Formula σ n).size = 0 :=
  rfl

/-- The size of an operation node is the sum of the sizes of its arguments plus `1`. -/
@[simp] theorem size_gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).size = (∑ j, (args j).size) + 1 :=
  rfl

/-- An input leaf has cost `0`. -/
@[simp] theorem cost_input (weight : σ.Op → ℕ) (i : Fin n) :
    (input i : Formula σ n).cost weight = 0 := rfl

/-- The cost of an operation node is the sum of the costs of its arguments plus `weight op`. -/
@[simp] theorem cost_gate (weight : σ.Op → ℕ) (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).cost weight = (∑ j, (args j).cost weight) + weight op := rfl

/-- Unit operation weights count all operation nodes. -/
@[simp] theorem cost_one (F : Formula σ n) : F.cost (fun _ => 1) = F.size := by
  induction F with
  | input => rfl
  | gate op args ih => simp [cost, ih]

/-- An input leaf has depth `0`. -/
@[simp] theorem depth_input (i : Fin n) : (input i : Formula σ n).depth = 0 :=
  rfl

/-- The depth of an operation node is one more than the maximum depth of its arguments. -/
@[simp] theorem depth_gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).depth = (Finset.univ.sup fun j => (args j).depth) + 1 :=
  rfl

/-- Every operation node of the formula has arity at most `r`. -/
def FanInAtMost (r : ℕ) : Formula σ n → Prop
  | input _ => True
  | gate op args => σ.Arity op ≤ r ∧ ∀ j, (args j).FanInAtMost r

/-- Over a basis of fan-in at most `r`, every formula has fan-in at most `r`. -/
theorem fanInAtMost_of_arity_le {r : ℕ} (hr : ∀ op, σ.Arity op ≤ r) :
    ∀ F : Formula σ n, F.FanInAtMost r
  | input _ => trivial
  | gate op args => ⟨hr op, fun j => fanInAtMost_of_arity_le hr (args j)⟩

/-- With operations of arity at most `r`, a formula of depth `d` has at most `r ^ d` leaves. -/
theorem leafSize_le_pow_depth {r : ℕ} {F : Formula σ n} (hF : F.FanInAtMost r) :
    F.leafSize ≤ r ^ F.depth := by
  induction F with
  | input i => simp
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    set d := Finset.univ.sup fun j => (args j).depth
    rw [leafSize_gate, depth_gate, pow_succ]
    calc ∑ j, (args j).leafSize ≤ ∑ j, r ^ (args j).depth :=
          Finset.sum_le_sum fun j _ => ih j (hargs j)
      _ ≤ Fintype.card (Fin (σ.Arity op)) • r ^ d :=
          Finset.sum_le_card_nsmul _ _ _ fun j _ => Nat.pow_le_pow_right
            (Nat.pos_of_ne_zero fun h => absurd (j.isLt.trans_le hop) (by omega))
            (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ j))
      _ ≤ r ^ d * r := by
          rw [Fintype.card_fin, smul_eq_mul, mul_comm]
          exact Nat.mul_le_mul_left _ hop

/-- With operations of arity at most `r`, where `2 ≤ r`, a formula of depth `d` has fewer than
`r ^ d` operation nodes. -/
theorem size_lt_pow_depth {r : ℕ} {F : Formula σ n} (hF : F.FanInAtMost r) (hr₂ : 2 ≤ r) :
    F.size < r ^ F.depth := by
  induction F with
  | input i => simp
  | gate op args ih =>
    obtain ⟨hk, hargs⟩ := hF
    set d := Finset.univ.sup fun j => (args j).depth
    have hd : 1 ≤ r ^ d := Nat.one_le_pow _ _ (by omega)
    have hsum : ∑ j, ((args j).size + 1) ≤ σ.Arity op * r ^ d := by
      calc ∑ j, ((args j).size + 1) ≤ ∑ _j : Fin (σ.Arity op), r ^ d :=
            Finset.sum_le_sum fun j _ => (ih j (hargs j)).trans_le (Nat.pow_le_pow_right
              (by omega) (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ j)))
        _ = σ.Arity op * r ^ d := by simp
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum
    rw [size_gate, depth_gate, pow_succ, mul_comm]
    rcases Nat.lt_or_ge (σ.Arity op) 2 with hk₂ | hk₂
    · calc (∑ j, (args j).size) + 1 ≤ r ^ d := by
            obtain h | h : σ.Arity op = 0 ∨ σ.Arity op = 1 := by omega
            · have : σ.Arity op * r ^ d = 0 := by rw [h, zero_mul]
              omega
            · have : σ.Arity op * r ^ d = r ^ d := by rw [h, one_mul]
              omega
        _ < 2 * r ^ d := by omega
        _ ≤ r * r ^ d := Nat.mul_le_mul_right _ hr₂
    · calc (∑ j, (args j).size) + 1 < (∑ j, (args j).size) + σ.Arity op := by omega
        _ ≤ σ.Arity op * r ^ d := hsum
        _ ≤ r * r ^ d := Nat.mul_le_mul_right _ hk

/-- The leaf count is at least the leaf size: it counts the nullary operations too. -/
theorem leafSize_le_leafCount (F : Formula σ n) : F.leafSize ≤ F.leafCount := by
  induction F with
  | input i => simp
  | gate op args ih =>
    rw [leafSize_gate, leafCount_gate]
    split_ifs with h
    · rw [Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)]
      exact Nat.zero_le _
    · exact Finset.sum_le_sum fun j _ => ih j

/-- A formula has at least one leaf. -/
theorem one_le_leafCount (F : Formula σ n) : 1 ≤ F.leafCount := by
  induction F with
  | input i => simp
  | gate op args ih =>
    rw [leafCount_gate]
    split_ifs with h
    · exact le_rfl
    · exact (ih ⟨0, by omega⟩).trans (Finset.single_le_sum (f := fun j => (args j).leafCount)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

/-- With operations of arity at most `r`, a formula with `s` operation nodes has at most
`(r - 1) s + 1` leaves, nullary operations counted. With `r = 2`, `F.leafCount ≤ F.size + 1`. -/
theorem leafCount_le {r : ℕ} (hr : ∀ op, σ.Arity op ≤ r) (F : Formula σ n) :
    F.leafCount ≤ (r - 1) * F.size + 1 := by
  induction F with
  | input i => simp
  | gate op args ih =>
    rw [leafCount_gate, size_gate]
    split_ifs with h
    · exact Nat.le_add_left _ _
    · calc ∑ j, (args j).leafCount ≤ ∑ j, ((r - 1) * (args j).size + 1) :=
            Finset.sum_le_sum fun j _ => ih j
        _ = (r - 1) * ∑ j, (args j).size + σ.Arity op := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            simp
        _ ≤ (r - 1) * ((∑ j, (args j).size) + 1) + 1 := by
            have := hr op
            rw [Nat.mul_succ]
            omega

/-- With operations of arity at most `r`, a formula with `s` operation nodes has at most
`(r - 1) s + 1` leaves. This is `Cslib.Circuits.Formula.leafCount_le`, since the leaf size is at
most the leaf count (`Cslib.Circuits.Formula.leafSize_le_leafCount`). -/
theorem leafSize_le {r : ℕ} (hr : ∀ op, σ.Arity op ≤ r) (F : Formula σ n) :
    F.leafSize ≤ (r - 1) * F.size + 1 :=
  (leafSize_le_leafCount F).trans (leafCount_le hr F)

/-- The number of input leaves labelled by inputs in `Y`. -/
def leafSizeIn (Y : Finset (Fin n)) : Formula σ n → ℕ
  | input i => if i ∈ Y then 1 else 0
  | gate _ args => ∑ j, (args j).leafSizeIn Y

/-- An input leaf `input i` has `1` leaf in `Y` when `i ∈ Y` and `0` otherwise. -/
@[simp] theorem leafSizeIn_input (Y : Finset (Fin n)) (i : Fin n) :
    (input i : Formula σ n).leafSizeIn Y = if i ∈ Y then 1 else 0 :=
  rfl

/-- The number of leaves of `gate op args` in `Y` is the sum over its arguments. -/
@[simp] theorem leafSizeIn_gate (Y : Finset (Fin n)) (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).leafSizeIn Y = ∑ j, (args j).leafSizeIn Y :=
  rfl

/-- Disjoint blocks of inputs share out the leaves. -/
theorem sum_leafSizeIn_le_leafSize {ι : Type*} {s : Finset ι} {Y : ι → Finset (Fin n)}
    (hY : (s : Set ι).PairwiseDisjoint Y) (F : Formula σ n) :
    ∑ i ∈ s, F.leafSizeIn (Y i) ≤ F.leafSize := by
  induction F with
  | input j =>
    simp only [leafSizeIn_input, leafSize_input, ← Finset.card_filter]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    exact Finset.disjoint_left.1 (hY (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab)
      (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  | gate op args ih =>
    simp only [leafSizeIn_gate, leafSize_gate]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Counting leaves in the set of all inputs gives the leaf size. -/
@[simp] theorem leafSizeIn_univ (F : Formula σ n) : F.leafSizeIn Finset.univ = F.leafSize := by
  induction F with
  | input i => simp
  | gate op args ih => simp [ih]

/-- No leaves lie in the empty set of inputs. -/
@[simp] theorem leafSizeIn_empty (F : Formula σ n) : F.leafSizeIn ∅ = 0 := by
  induction F with
  | input i => simp
  | gate op args ih => simp [ih]

/-- The leaves in a set of inputs are at most all leaves. -/
theorem leafSizeIn_le_leafSize (Y : Finset (Fin n)) (F : Formula σ n) :
    F.leafSizeIn Y ≤ F.leafSize := by
  simpa using F.sum_leafSizeIn_le_leafSize (s := {Y}) (Y := id) (by simp)

/-- The leaves in a set of inputs are the leaves at each of its inputs. -/
theorem sum_leafSizeIn_singleton (S : Finset (Fin n)) (F : Formula σ n) :
    ∑ i ∈ S, F.leafSizeIn {i} = F.leafSizeIn S := by
  induction F with
  | input j =>
    simp only [leafSizeIn_input, Finset.mem_singleton]
    rw [Finset.sum_ite_eq]
  | gate op args ih =>
    simp only [leafSizeIn_gate]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ih j

/-- Every leaf reads an input in a set or in its complement. -/
theorem leafSizeIn_add_leafSizeIn_compl (S : Finset (Fin n)) (F : Formula σ n) :
    F.leafSizeIn S + F.leafSizeIn Sᶜ = F.leafSize := by
  induction F with
  | input j => by_cases h : j ∈ S <;> simp [h]
  | gate op args ih =>
    simp only [leafSizeIn_gate, leafSize_gate, ← Finset.sum_add_distrib, ih]

/-- A formula with no leaf in `Y` depends only on the inputs outside `Y`. -/
theorem dependsOn_eval_of_leafSizeIn_eq_zero {Y : Finset (Fin n)} {F : Formula σ n}
    (hF : F.leafSizeIn Y = 0) (I : Interpretation σ U) :
    DependsOn (F.eval I) (↑Y)ᶜ := by
  induction F with
  | input i =>
    have hi : i ∉ Y := by simpa using hF
    exact fun x y h => h i hi
  | gate op args ih =>
    rw [leafSizeIn_gate, Finset.sum_eq_zero_iff] at hF
    intro x y h
    simp only [eval_gate]
    congr 1 with j : 1
    exact ih j (hF j (Finset.mem_univ j)) h

/-- A formula with no leaf in `Y` ignores the inputs in `Y`. -/
theorem eval_piecewise_eq_of_leafSizeIn_eq_zero {Y : Finset (Fin n)} {F : Formula σ n}
    (hF : F.leafSizeIn Y = 0) (I : Interpretation σ U) (x x' z : Fin n → U) :
    F.eval I (Y.piecewise x z) = F.eval I (Y.piecewise x' z) :=
  dependsOn_eval_of_leafSizeIn_eq_zero hF I fun i hi => by simp [show i ∉ Y by simpa using hi]

/-- A formula without input leaves computes a constant. -/
theorem eval_eq_of_leafSize_eq_zero {F : Formula σ n} (hF : F.leafSize = 0) (I : Interpretation σ U)
    (x y : Fin n → U) : F.eval I x = F.eval I y :=
  DependsOn.empty (by
    simpa using dependsOn_eval_of_leafSizeIn_eq_zero (Y := Finset.univ) (by simpa using hF) I) x y

/-- A formula with exactly one input leaf depends on a single input. -/
theorem exists_dependsOn_eval_of_leafSize_eq_one {F : Formula σ n} (hF : F.leafSize = 1)
    (I : Interpretation σ U) : ∃ i, DependsOn (F.eval I) {i} := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun i => F.leafSizeIn {i})
    (by rw [sum_leafSizeIn_singleton, leafSizeIn_univ, hF]; exact one_ne_zero)
  have hrest : F.leafSizeIn {i}ᶜ = 0 := by
    have := F.leafSizeIn_add_leafSizeIn_compl {i}
    omega
  exact ⟨i, by simpa using dependsOn_eval_of_leafSizeIn_eq_zero hrest I⟩

/-- The depth when an operation node costs `cost op` levels instead of one: `depthWith 1` is the
depth, and charging nothing for negations gives the depth of formulas with free negations. -/
def depthWith (cost : σ.Op → ℕ) : Formula σ n → ℕ
  | input _ => 0
  | gate op args => (Finset.univ.sup fun j => (args j).depthWith cost) + cost op

/-- An input leaf has weighted depth `0`. -/
@[simp] theorem depthWith_input (cost : σ.Op → ℕ) (i : Fin n) :
    (input i : Formula σ n).depthWith cost = 0 :=
  rfl

/-- The weighted depth of `gate op args` is the maximum weighted depth of its arguments plus
`cost op`. -/
@[simp] theorem depthWith_gate (cost : σ.Op → ℕ) (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (gate op args).depthWith cost = (Finset.univ.sup fun j => (args j).depthWith cost) + cost op :=
  rfl

/-- With unit operation costs, `depthWith` is `depth`. -/
@[simp] theorem depthWith_one (F : Formula σ n) : F.depthWith 1 = F.depth := by
  induction F with
  | input i => rfl
  | gate op args ih => simp [ih]

/-- Cheaper operations give a smaller depth. -/
theorem depthWith_mono {cost cost' : σ.Op → ℕ} (h : ∀ op, cost op ≤ cost' op) (F : Formula σ n) :
    F.depthWith cost ≤ F.depthWith cost' := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    exact Nat.add_le_add (Finset.sup_mono_fun fun j _ => ih j) (h op)

/-- Costs of at most one never make a formula deeper. -/
theorem depthWith_le_depth {cost : σ.Op → ℕ} (hcost : ∀ op, cost op ≤ 1) (F : Formula σ n) :
    F.depthWith cost ≤ F.depth :=
  (F.depthWith_mono (cost' := 1) hcost).trans_eq F.depthWith_one

/-! ### Balanced trees -/

section Balanced

/-- An operation of arity two applied to two formulas. -/
def gate₂ (op : σ.Op) (hop : σ.Arity op = 2) (F G : Formula σ n) : Formula σ n :=
  gate op fun j => ![F, G] (j.cast hop)

variable {op : σ.Op} {hop : σ.Arity op = 2}

private theorem apply_vecCons_two {M N : Type*} (g : M → N) (a b : M) (i : Fin 2) :
    g (![a, b] i) = ![g a, g b] i := by
  match i with
  | 0 => rfl
  | 1 => rfl

/-- Evaluating `gate₂ op hop F G` applies `I op` to the values of `F` and `G`. -/
@[simp] theorem eval_gate₂ (I : Interpretation σ U) (F G : Formula σ n) (x : Fin n → U) :
    (gate₂ op hop F G).eval I x = I op fun j => ![F.eval I x, G.eval I x] (j.cast hop) := by
  rw [gate₂, eval_gate]
  exact congrArg (I op) (funext fun j => apply_vecCons_two (eval · I x) F G _)

private theorem sum_cast_two {k : ℕ} (h : k = 2) (a b : ℕ) :
    ∑ j : Fin k, ![a, b] (j.cast h) = a + b := by
  subst h
  simp [Fin.sum_univ_two]

private theorem sup_cast_two {k : ℕ} (h : k = 2) (a b : ℕ) :
    (Finset.univ.sup fun j : Fin k => ![a, b] (j.cast h)) = max a b := by
  subst h
  simp [Fin.univ_succ]

/-- The size of `gate₂ op hop F G` is `F.size + G.size + 1`. -/
@[simp] theorem size_gate₂ (F G : Formula σ n) :
    (gate₂ op hop F G).size = F.size + G.size + 1 := by
  rw [gate₂, size_gate, ← sum_cast_two hop F.size G.size]
  simp only [apply_vecCons_two size]

/-- The cost of `gate₂ op hop F G` is `F.cost weight + G.cost weight + weight op`. -/
@[simp] theorem cost_gate₂ (weight : σ.Op → ℕ) (F G : Formula σ n) :
    (gate₂ op hop F G).cost weight = F.cost weight + G.cost weight + weight op := by
  rw [gate₂, cost_gate, ← sum_cast_two hop (F.cost weight) (G.cost weight)]
  simp only [apply_vecCons_two (cost weight)]

/-- The leaf size of `gate₂ op hop F G` is `F.leafSize + G.leafSize`. -/
@[simp] theorem leafSize_gate₂ (F G : Formula σ n) :
    (gate₂ op hop F G).leafSize = F.leafSize + G.leafSize := by
  rw [gate₂, leafSize_gate, ← sum_cast_two hop]
  simp only [apply_vecCons_two leafSize]

/-- The weighted depth of `gate₂ op hop F G` is the maximum of the weighted depths of `F` and `G`
plus `cost op`. -/
@[simp] theorem depthWith_gate₂ (cost : σ.Op → ℕ) (F G : Formula σ n) :
    (gate₂ op hop F G).depthWith cost = max (F.depthWith cost) (G.depthWith cost) + cost op := by
  rw [gate₂, depthWith_gate, ← sup_cast_two hop]
  simp only [apply_vecCons_two (depthWith cost)]

/-- The balanced tree of an operation of arity two over a list of formulas
(`List.balancedFold`): `unit` for the empty list, the formula for a singleton, and for `k ≥ 2`
formulas the operation applied to the trees of the first `⌊k / 2⌋` formulas and of the others. -/
def balanced (op : σ.Op) (hop : σ.Arity op = 2) (unit : Formula σ n) (l : List (Formula σ n)) :
    Formula σ n :=
  l.balancedFold (gate₂ op hop) unit id

/-- The balanced tree over the empty list is `unit`. -/
@[simp] theorem balanced_nil (unit : Formula σ n) : balanced op hop unit [] = unit :=
  List.balancedFold_nil

/-- The balanced tree over a singleton list `[F]` is `F`. -/
@[simp] theorem balanced_singleton (unit F : Formula σ n) : balanced op hop unit [F] = F :=
  List.balancedFold_singleton F

/-- A balanced tree evaluates to the balanced fold of the values of its formulas. -/
theorem eval_balanced (I : Interpretation σ U) (unit : Formula σ n) (l : List (Formula σ n))
    (x : Fin n → U) :
    (balanced op hop unit l).eval I x =
      l.balancedFold (fun a b => I op fun j => ![a, b] (j.cast hop)) (unit.eval I x)
        (·.eval I x) :=
  List.balancedFold_hom (·.eval I x) (fun F G => eval_gate₂ I F G x) l

/-- A balanced tree over `k ≥ 1` formulas has `k - 1` operation nodes besides theirs. -/
theorem size_balanced_add_one (unit : Formula σ n) {l : List (Formula σ n)} (hl : l ≠ []) :
    (balanced op hop unit l).size + 1 = (l.map size).sum + l.length := by
  refine List.balancedFold_induction (p := fun (l : List (Formula σ n)) (F : Formula σ n) =>
      l ≠ [] → F.size + 1 = (l.map size).sum + l.length) (fun h => absurd rfl h)
    (fun F _ => by simp)
    (fun l₁ l₂ F G h₁ h₂ hF hG _ => ?_) l hl
  have := hF h₁
  have := hG h₂
  simp only [size_gate₂, List.map_append, List.sum_append, List.length_append]
  omega

/-- A balanced tree over `k ≥ 1` formulas has their leaves. -/
theorem leafSize_balanced (unit : Formula σ n) {l : List (Formula σ n)} (hl : l ≠ []) :
    (balanced op hop unit l).leafSize = (l.map leafSize).sum := by
  refine List.balancedFold_induction (p := fun (l : List (Formula σ n)) (F : Formula σ n) =>
      l ≠ [] → F.leafSize = (l.map leafSize).sum) (fun h => absurd rfl h) (fun F _ => by simp)
    (fun l₁ l₂ F G h₁ h₂ hF hG _ => ?_) l hl
  simp only [leafSize_gate₂, List.map_append, List.sum_append, hF h₁, hG h₂]

/-- A balanced tree is deeper than its formulas by `⌈log₂⌉` of their number times the cost of the
operation; `unit` only matters for the empty list. -/
theorem depthWith_balanced_le {cost : σ.Op → ℕ} (unit : Formula σ n) {l : List (Formula σ n)}
    {d : ℕ} (hl : ∀ F ∈ l, F.depthWith cost ≤ d) (hunit : l = [] → unit.depthWith cost ≤ d) :
    (balanced op hop unit l).depthWith cost ≤ d + cost op * Nat.clog 2 l.length :=
  List.apply_balancedFold_le (depthWith cost) (fun F G => (depthWith_gate₂ cost F G).le) hl hunit

end Balanced

/-! ### Least depth -/

section MinDepthWith

variable {I : Interpretation σ U} {cost : σ.Op → ℕ} {f : (Fin n → U) → U}

variable (I cost) in
/-- The least depth with costs `cost` of a formula computing `f` under `I`, or `⊤` if no formula
computes `f`. -/
noncomputable def minDepthWith (f : (Fin n → U) → U) : ℕ∞ :=
  ⨅ F : {F : Formula σ n // F.Computes I f}, (F.val.depthWith cost : ℕ∞)

/-- The least depth is at most the depth of every formula computing the function. -/
theorem minDepthWith_le {F : Formula σ n} (hF : F.Computes I f) :
    minDepthWith I cost f ≤ F.depthWith cost :=
  iInf_le_of_le ⟨F, hF⟩ le_rfl

/-- Lower bounds on the least depth are lower bounds on the depth of every formula computing the
function, including when there is none. -/
theorem le_minDepthWith_iff {k : ℕ∞} :
    k ≤ minDepthWith I cost f ↔ ∀ F : Formula σ n, F.Computes I f → k ≤ F.depthWith cost := by
  simp only [minDepthWith, le_iInf_iff, Subtype.forall]

/-- The least depth is finite exactly when some formula computes the function. -/
theorem minDepthWith_ne_top_iff :
    minDepthWith I cost f ≠ ⊤ ↔ ∃ F : Formula σ n, F.Computes I f := by
  rw [minDepthWith, ENat.iInf_natCast_ne_top, nonempty_subtype]

/-- When some formula computes the function, the least depth is attained. -/
theorem exists_depthWith_eq_minDepthWith (h : ∃ F : Formula σ n, F.Computes I f) :
    ∃ F : Formula σ n, F.Computes I f ∧ (F.depthWith cost : ℕ∞) = minDepthWith I cost f := by
  have : Nonempty {F : Formula σ n // F.Computes I f} := nonempty_subtype.2 h
  obtain ⟨⟨F, hF⟩, hmin⟩ := ENat.exists_eq_iInf
    fun F : {F : Formula σ n // F.Computes I f} => (F.val.depthWith cost : ℕ∞)
  exact ⟨F, hF, hmin⟩

end MinDepthWith

/-- A formula is synthesized with one gate for each operation node. -/
theorem synthesis_eval (I : Interpretation σ U) (F : Formula σ n) :
    Synthesis I (inputs n) {F.eval I} F.size := by
  induction F with
  | input i => exact Synthesis.of_mem ⟨i, rfl⟩
  | gate op args ih => exact Synthesis.gate_of_syntheses op _ _ ih

/-! ### Substitution -/

/-- Substitute the formula `s i` for every leaf labelled by input `i`: the bind of formulas as a
free monad. -/
def bind {m : ℕ} : Formula σ n → (Fin n → Formula σ m) → Formula σ m
  | input i, s => s i
  | gate op args, s => gate op fun j => (args j).bind s

variable {m : ℕ}

/-- Substituting `s` into an input leaf `input i` yields `s i`. -/
@[simp] theorem input_bind (i : Fin n) (s : Fin n → Formula σ m) : (input i).bind s = s i :=
  rfl

/-- Substituting `s` into an operation node substitutes `s` into each argument. -/
@[simp] theorem gate_bind (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n)
    (s : Fin n → Formula σ m) : (gate op args).bind s = gate op fun j => (args j).bind s :=
  rfl

/-- Evaluating `F.bind s` on `x` evaluates `F` on the values of the substituted formulas `s i`. -/
@[simp] theorem eval_bind (I : Interpretation σ U) (F : Formula σ n) (s : Fin n → Formula σ m)
    (x : Fin m → U) : (F.bind s).eval I x = F.eval I fun i => (s i).eval I x := by
  induction F with
  | input i => rfl
  | gate op args ih => simp only [gate_bind, eval_gate, ih]

/-- Substituting each input leaf for itself leaves a formula unchanged. -/
@[simp] theorem bind_input (F : Formula σ n) : F.bind input = F := by
  induction F with
  | input i => rfl
  | gate op args ih => simp only [gate_bind, ih]

/-- Substitution of formulas is associative. -/
@[simp] theorem bind_assoc {k : ℕ} (F : Formula σ n) (s : Fin n → Formula σ m)
    (t : Fin m → Formula σ k) : (F.bind s).bind t = F.bind fun i => (s i).bind t := by
  induction F with
  | input i => rfl
  | gate op args ih => simp only [gate_bind, ih]

/-- Substituting for each input a formula with at most one leaf does not raise the leaf size. -/
theorem leafSize_bind_le {s : Fin n → Formula σ m} (hs : ∀ i, (s i).leafSize ≤ 1)
    (F : Formula σ n) : (F.bind s).leafSize ≤ F.leafSize := by
  induction F with
  | input i => exact hs i
  | gate op args ih =>
    rw [gate_bind, leafSize_gate, leafSize_gate]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Substituting formulas of depth at most `c` for the inputs raises the depth by at most `c`. -/
theorem depth_bind_le {s : Fin n → Formula σ m} {c : ℕ} (hs : ∀ i, (s i).depth ≤ c)
    (F : Formula σ n) : (F.bind s).depth ≤ F.depth + c := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [gate_bind, depth_gate, depth_gate]
    have : (Finset.univ.sup fun j => ((args j).bind s).depth) ≤
        (Finset.univ.sup fun j => (args j).depth) + c :=
      Finset.sup_le fun j _ => (ih j).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ j)) c)
    omega

/-- Substituting formulas of at most `c` operation nodes for the inputs adds at most `c` nodes for
each leaf. -/
theorem size_bind_le {s : Fin n → Formula σ m} {c : ℕ} (hs : ∀ i, (s i).size ≤ c)
    (F : Formula σ n) : (F.bind s).size ≤ F.size + F.leafSize * c := by
  induction F with
  | input i => simpa using hs i
  | gate op args ih =>
    rw [gate_bind, size_gate, size_gate, leafSize_gate, Finset.sum_mul]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => ih j
    rw [Finset.sum_add_distrib] at this
    omega

/-- The formula reading input `f i` where `F` reads input `i`. -/
def rename (f : Fin n → Fin m) (F : Formula σ n) : Formula σ m :=
  F.bind fun i => input (f i)

/-- Renaming the inputs of `F` by `f` evaluates `F` on `x ∘ f`. -/
@[simp] theorem eval_rename (I : Interpretation σ U) (f : Fin n → Fin m) (F : Formula σ n)
    (x : Fin m → U) : (F.rename f).eval I x = F.eval I (x ∘ f) := by
  simp [rename, Function.comp_def]

/-- Renaming the inputs keeps the leaf size. -/
@[simp] theorem leafSize_rename (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).leafSize = F.leafSize := by
  induction F with
  | input i => rfl
  | gate op args ih => simp only [rename, gate_bind, leafSize_gate] at ih ⊢; simp only [ih]

/-- Renaming the inputs preserves the sum of arbitrary operation weights. -/
@[simp] theorem cost_rename (weight : σ.Op → ℕ) (f : Fin n → Fin m) (F : Formula σ n) :
    (F.rename f).cost weight = F.cost weight := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [rename, gate_bind, cost_gate] at ih ⊢
    simp only [ih]

/-- Renaming the inputs by `f` and then by `g` renames them by `g ∘ f`. -/
@[simp] theorem rename_rename {k : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin k) (F : Formula σ n) :
    (F.rename f).rename g = F.rename (g ∘ f) := by
  simp [rename]

/-- A formula on `n` inputs as one on `n + 1` inputs that ignores the last. -/
def lift (F : Formula σ n) : Formula σ (n + 1) :=
  F.rename Fin.castSucc

/-- `C` with the formula `K` in place of its last input. -/
def substLast (C : Formula σ (n + 1)) (K : Formula σ n) : Formula σ n :=
  C.bind (Fin.snoc (α := fun _ => Formula σ n) input K)

/-- `F.lift` evaluates on `y` by restricting `y` to the first `n` inputs. -/
@[simp] theorem eval_lift (I : Interpretation σ U) (F : Formula σ n) (y : Fin (n + 1) → U) :
    F.lift.eval I y = F.eval I fun i => y i.castSucc :=
  eval_rename I _ F y

/-- Lifting a formula to `n + 1` inputs preserves its leaf size. -/
@[simp] theorem leafSize_lift (F : Formula σ n) : F.lift.leafSize = F.leafSize :=
  leafSize_rename _ F

/-- `C.substLast K` evaluates on `x` by extending `x` with `K.eval I x` at the last input. -/
@[simp] theorem eval_substLast (I : Interpretation σ U) (C : Formula σ (n + 1)) (K : Formula σ n)
    (x : Fin n → U) : (C.substLast K).eval I x = C.eval I (Fin.snoc x (K.eval I x)) := by
  rw [substLast, eval_bind]
  congr 1 with i : 1
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- Substituting for the last input of `F.lift` recovers `F`. -/
@[simp] theorem lift_substLast (F : Formula σ n) (K : Formula σ n) : F.lift.substLast K = F := by
  simp [lift, rename, substLast]

/-- Substituting `K` for the last input in `input (Fin.last n)` yields `K`. -/
@[simp] theorem input_last_substLast (K : Formula σ n) : (input (Fin.last n)).substLast K = K := by
  simp [substLast]

/-- Substituting for the last input leaves an earlier input leaf `input i.castSucc` as `input i`. -/
@[simp] theorem input_castSucc_substLast (i : Fin n) (K : Formula σ n) :
    (input i.castSucc).substLast K = input i := by
  simp [substLast]

/-- Substituting into an operation node substitutes into its arguments. -/
theorem gate_substLast (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ (n + 1))
    (K : Formula σ n) : (gate op args).substLast K = gate op fun j => (args j).substLast K :=
  rfl

/-! ### Formulas as circuits -/

/-- A formula as a circuit: an input leaf is a wire, and an operation node is a gate on the
circuits of its arguments, side by side. -/
def toCircuit : Formula σ n → Circuit σ n 1
  | input i => Circuit.wiring σ fun _ => i
  | gate op args => (Circuit.oneGate op id).comp (Circuit.pi fun a => (args a).toCircuit)

/-- The single output of `F.toCircuit` evaluates to `F.eval I x`. -/
@[simp] theorem eval_toCircuit (I : Interpretation σ U) (F : Formula σ n) (x : Fin n → U)
    (j : Fin 1) : F.toCircuit.eval I x j = F.eval I x := by
  induction F generalizing j with
  | input i => rfl
  | gate op args ih =>
    rw [toCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, eval_gate]
    exact congrArg (I op) (funext fun a => ih a 0)

/-- The circuit of a formula computes what the formula computes. -/
theorem Computes.toCircuit {I : Interpretation σ U} {F : Formula σ n} {f : (Fin n → U) → U}
    (hF : F.Computes I f) : F.toCircuit.Computes I (single f) := fun x => by
  funext j
  rw [eval_toCircuit, computes_iff.1 hF]
  rfl

/-- Compilation preserves the sum of arbitrary operation weights exactly. -/
theorem cost_toCircuit (weight : σ.Op → ℕ) (F : Formula σ n) :
    F.toCircuit.program.cost weight = F.cost weight := by
  induction F with
  | input => rfl
  | gate op args ih =>
    rw [toCircuit, Circuit.cost_program_comp, Circuit.cost_program_pi,
      Circuit.cost_program_oneGate, cost_gate]
    simp only [ih]

/-- The circuit of a formula has one gate for each operation node. -/
@[simp] theorem size_toCircuit (F : Formula σ n) : F.toCircuit.size = F.size := by
  simpa only [Program.cost_const, one_mul, cost_one] using F.cost_toCircuit (fun _ => 1)

/-- With costs, the circuit of a formula is no deeper than the formula. -/
theorem depthWith_toCircuit_le (cost : σ.Op → ℕ) (F : Formula σ n) :
    F.toCircuit.depthWith cost ≤ F.depthWith cost := by
  induction F with
  | input i => exact (Circuit.depthWith_le_iff cost _).2 fun _ => le_rfl
  | gate op args ih =>
    rw [toCircuit, depthWith_gate, add_comm]
    exact (Circuit.depthWith_comp_le _ _ _).trans (Nat.add_le_add
      (Circuit.depthWith_oneGate _ _ _).le (Circuit.depthWith_pi_le _ _ fun a => (ih a).trans
        (Finset.le_sup (f := fun a => (args a).depthWith cost) (Finset.mem_univ a))))

/-- The circuit of a formula is no deeper than the formula. -/
theorem depth_toCircuit_le (F : Formula σ n) : F.toCircuit.depth ≤ F.depth := by
  simpa only [Circuit.depthWith_one, depthWith_one] using depthWith_toCircuit_le 1 F

end Formula

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.MapLines; normalized SHA-256 bcc3a82bdc165cae7ad53dbd9b20afb721ebbd0ced9924e4f0e702f5bcc89f0d. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (additions to `Circuit/{Program,Simulation,Depth}.lean`)


/-!
# Transforming circuits line by line

`Program.mapLines f` replaces every line of a program by its image under `f`, a map of lines over
one signature to lines over another that keeps the number of earlier gates, so the program keeps
its shape and its size. If `f` keeps the value of every line, the transformed program computes the
same gate values (`Program.eval_mapLines`), and if `f` never makes a line deeper, no gate becomes
deeper (`Program.depths_mapLines_le`); if it keeps the depth of every line, it keeps the depth of
every gate (`Program.depths_mapLines`). Translating the operations along a map of signatures
(`Program.mapOp`) is the special case changing only the operations; removing repeated arguments
of idempotent gates is another.

## Main definitions

* `Cslib.Circuits.Program.mapLines`, `Cslib.Circuits.Circuit.mapLines`: the program or circuit with
  every line transformed.

## Main results

* `Cslib.Circuits.Program.eval_mapLines`, `Cslib.Circuits.Circuit.eval_mapLines`: transforming
  lines that keep their values keeps the function computed. Their `_at` variants need the
  line condition only at the given input, permitting interpretations with fixed context.
* `Cslib.Circuits.Program.cost_mapLines`: transforming lines with matching operation costs
  preserves total program cost.
* `Cslib.Circuits.Program.arity_lines_mapLines_le`: transforming lines of bounded arity bounds the
  arity of every gate.
* `Cslib.Circuits.Program.depths_mapLines_le`, `Cslib.Circuits.Circuit.depth_mapLines_le`:
  transforming lines that get no deeper keeps the depth bounded.
* `Cslib.Circuits.Program.depths_mapLines`, `Cslib.Circuits.Circuit.depth_mapLines`: transforming
  lines that keep their depth keeps the depth.
-/


namespace Cslib.Circuits

universe v w u

variable {σ : Signature.{v}} {τ : Signature.{w}} {n g m : ℕ} {U : Type u}

/-- The program with every line `line` replaced by `f line`. -/
def Program.mapLines (f : ∀ {g : ℕ}, Line σ n g → Line τ n g) :
    {g : ℕ} → Program σ n g → Program τ n g
  | _, .empty => .empty
  | _, .gate p line => (p.mapLines f).gate (f line)

/-- The circuit with every line `line` of its program replaced by `f line`. -/
def Circuit.mapLines (f : ∀ {g : ℕ}, Line σ n g → Line τ n g) (c : Circuit σ n m) :
    Circuit τ n m :=
  ⟨c.program.mapLines f, c.outputs⟩

variable {f : ∀ {g : ℕ}, Line σ n g → Line τ n g}

/-- Transforming the lines of the empty program gives the empty program. -/
@[simp] theorem Program.mapLines_empty : (Program.empty : Program σ n 0).mapLines f = .empty :=
  rfl

/-- Transforming the lines of a program transforms its last line and the lines before it. -/
@[simp] theorem Program.mapLines_gate (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).mapLines f = (p.mapLines f).gate (f line) :=
  rfl

/-- The program of the transformed circuit is the transformed program. -/
@[simp] theorem Circuit.mapLines_program (c : Circuit σ n m) :
    (c.mapLines f).program = c.program.mapLines f :=
  rfl

/-- Transforming the lines keeps the outputs. -/
@[simp] theorem Circuit.mapLines_outputs (c : Circuit σ n m) :
    (c.mapLines f).outputs = c.outputs :=
  rfl

/-- Transforming the lines keeps the size. -/
@[simp] theorem Circuit.size_mapLines (c : Circuit σ n m) : (c.mapLines f).size = c.size :=
  rfl

/-- Transforming lines with matching operation costs preserves total cost. -/
theorem Program.cost_mapLines {cost : σ.Op → ℕ} {cost' : τ.Op → ℕ}
    (hf : ∀ {g : ℕ} (line : Line σ n g), cost' (f line).op = cost line.op)
    (p : Program σ n g) : (p.mapLines f).cost cost' = p.cost cost := by
  induction p with
  | empty => rfl
  | gate p line ih => rw [mapLines_gate, cost_gate, cost_gate, ih, hf]

/-- Transforming lines whose arity is at most `B (n + g)` on `n` inputs and `g` earlier gates, for a
monotone `B`, gives gates of arity at most `B (n + g)`. -/
theorem Program.arity_lines_mapLines_le {B : ℕ → ℕ} (hB : Monotone B)
    (hf : ∀ {g : ℕ} (line : Line σ n g), τ.Arity (f line).op ≤ B (n + g))
    (p : Program σ n g) (k : Fin g) : τ.Arity ((p.mapLines f).lines k).op ≤ B (n + g) := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [mapLines_gate, lines_gate_last, Line.mapWires_op]
      exact (hf line).trans (hB (Nat.le_succ _))
    | cast k =>
      rw [mapLines_gate, lines_gate_castSucc, Line.mapWires_op]
      exact (ih k).trans (hB (Nat.le_succ _))

section eval

variable {I : Interpretation σ U} {J : Interpretation τ U}

/-- At a fixed input, preserving every line value preserves every gate value. -/
theorem Program.eval_mapLines_at (x : Fin n → U)
    (hf : ∀ {g : ℕ} (line : Line σ n g) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (p : Program σ n g) : (p.mapLines f).eval J x = p.eval I x := by
  induction p with
  | empty => funext k; exact k.elim0
  | gate p line ih =>
    funext k
    induction k using Fin.lastCases with
    | last => rw [mapLines_gate, eval_gate_last, eval_gate_last, ih, hf]
    | cast k => rw [mapLines_gate, eval_gate_castSucc, eval_gate_castSucc, ih]

/-- Transforming lines that keep their values keeps the value of every gate. -/
theorem Program.eval_mapLines
    (hf : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (p : Program σ n g) (x : Fin n → U) : (p.mapLines f).eval J x = p.eval I x :=
  p.eval_mapLines_at x (fun line gates => hf line x gates)

/-- At a fixed input, preserving every line value preserves every output value. -/
theorem Circuit.eval_mapLines_at (x : Fin n → U)
    (hf : ∀ {g : ℕ} (line : Line σ n g) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (c : Circuit σ n m) : (c.mapLines f).eval J x = c.eval I x :=
  congrArg (fun gates => Wire.elim x gates ∘ c.outputs) (c.program.eval_mapLines_at x hf)

/-- **Transforming lines that keep their values keeps the function computed.** -/
theorem Circuit.eval_mapLines
    (hf : ∀ {g : ℕ} (line : Line σ n g) (x : Fin n → U) (gates : Fin g → U),
      (f line).eval J x gates = line.eval I x gates)
    (c : Circuit σ n m) : (c.mapLines f).eval J = c.eval I :=
  funext fun x => congrArg (fun gates => Wire.elim x gates ∘ c.outputs)
    (c.program.eval_mapLines hf x)

end eval

section depth

variable (hf : ∀ {g : ℕ} (line : Line σ n g) (depths : Wire n g → ℕ),
  (f line).depth depths ≤ line.depth depths)
include hf

/-- Transforming lines that get no deeper makes no gate deeper. -/
theorem Program.depths_mapLines_le (p : Program σ n g) (k : Fin g) :
    (p.mapLines f).depths k ≤ p.depths k := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    have hw (w : Wire n g) : (p.mapLines f).wireDepths w ≤ p.wireDepths w := by
      cases w with
      | input i => exact le_rfl
      | gate j => exact ih j
    induction k using Fin.lastCases with
    | last =>
      rw [mapLines_gate, depths_gate_last, depths_gate_last]
      refine le_trans ?_ (hf line p.wireDepths)
      simpa using (f line).depthWith_mono (cost := 1) (cost' := 1) (fun _ => le_rfl) hw
    | cast k => simpa using ih k

/-- Transforming lines that get no deeper makes no wire deeper. -/
theorem Program.wireDepths_mapLines_le (p : Program σ n g) (w : Wire n g) :
    (p.mapLines f).wireDepths w ≤ p.wireDepths w := by
  cases w with
  | input i => exact le_rfl
  | gate j => exact p.depths_mapLines_le hf j

/-- **Transforming lines that get no deeper keeps the depth bounded.** -/
theorem Circuit.depth_mapLines_le (c : Circuit σ n m) : (c.mapLines f).depth ≤ c.depth :=
  (Circuit.depth_le_iff _).2 fun j =>
    (c.program.wireDepths_mapLines_le hf (c.outputs j)).trans (c.outputDepths_le_depth j)

end depth

section depth_eq

variable (hf : ∀ {g : ℕ} (line : Line σ n g) (depths : Wire n g → ℕ),
  (f line).depth depths = line.depth depths)
include hf

/-- Transforming lines that keep their depth keeps the depth of every gate. -/
theorem Program.depths_mapLines (p : Program σ n g) : (p.mapLines f).depths = p.depths := by
  induction p with
  | empty => funext k; exact k.elim0
  | gate p line ih =>
    funext k
    induction k using Fin.lastCases with
    | last => simp only [mapLines_gate, depths_gate_last, wireDepths, ih, hf]
    | cast k => simp only [mapLines_gate, depths_gate_castSucc, ih]

/-- Transforming lines that keep their depth keeps the depth of every wire. -/
theorem Program.wireDepths_mapLines (p : Program σ n g) :
    (p.mapLines f).wireDepths = p.wireDepths := by
  simp only [wireDepths, p.depths_mapLines hf]

/-- Transforming lines that keep their depth keeps the depth of every output. -/
theorem Circuit.outputDepths_mapLines (c : Circuit σ n m) :
    (c.mapLines f).outputDepths = c.outputDepths :=
  funext fun j => congrFun (c.program.wireDepths_mapLines hf) (c.outputs j)

/-- **Transforming lines that keep their depth keeps the depth.** -/
theorem Circuit.depth_mapLines (c : Circuit σ n m) : (c.mapLines f).depth = c.depth := by
  rw [Circuit.depth, Circuit.depth, c.outputDepths_mapLines hf]

end depth_eq

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.SignatureHom; normalized SHA-256 99945a76ea19fb1fff5bd1a25b2ec64d5e475c415bc73433ef8c206514239a59. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Maps of signatures

A map of signatures `φ : σ.Hom τ` sends each operation of `σ` to an operation of `τ` of the same
arity. It is a map of the operation symbols, unlike cslib's `Homomorphism`, which maps the carriers
of two interpretations of one signature. `Signature.Hom.Preserves` asks that `φ` keep the meaning of
every operation. Circuits and formulas are translated along such maps in
`Cslib.Circuits.Circuit.mapOp`; word-RAM programs in `Cslib.WordRAM.Program.mapOp`.

## Main definitions

* `Cslib.Circuits.Signature.Hom`: an arity-preserving map of operations, with `Hom.id` and
  `Hom.comp`.
* `Cslib.Circuits.Signature.Hom.Preserves`: a map of operations keeps their meaning.

## Main results

* `Cslib.Circuits.Signature.Hom.comp_assoc`, `Cslib.Circuits.Signature.Hom.id_comp`,
  `Cslib.Circuits.Signature.Hom.comp_id`: maps of signatures form a category.
* `Cslib.Circuits.Signature.Hom.Preserves.comp`: meaning-preserving maps compose.
-/


namespace Cslib.Circuits

/-- A map of signatures: an arity-preserving map of operations. -/
structure Signature.Hom (σ τ : Signature) where
  /-- The image of each operation. -/
  toFun : σ.Op → τ.Op
  /-- Operations keep their arity. -/
  arity_eq : ∀ op, τ.Arity (toFun op) = σ.Arity op


variable {σ τ υ : Signature} {U : Type*}

namespace Signature.Hom

/-- Maps of signatures are applied like functions. -/
instance : FunLike (σ.Hom τ) σ.Op τ.Op where
  coe φ := φ.toFun
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr

/-- `φ.toFun` is equal to the `FunLike` coercion `⇑φ`. -/
@[simp] theorem toFun_eq_coe (φ : σ.Hom τ) : φ.toFun = ⇑φ :=
  rfl

/-- Two maps of signatures agreeing on every operation are equal. -/
@[ext] theorem ext {φ ψ : σ.Hom τ} (h : ∀ op, φ op = ψ op) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- The identity map of a signature. -/
protected def id (σ : Signature) : σ.Hom σ :=
  ⟨_root_.id, fun _ => rfl⟩

/-- The composition of maps of signatures. -/
def comp (ψ : τ.Hom υ) (φ : σ.Hom τ) : σ.Hom υ :=
  ⟨ψ ∘ φ, fun op => (ψ.arity_eq (φ op)).trans (φ.arity_eq op)⟩

/-- Applying the identity signature map returns the operation unchanged. -/
@[simp] theorem id_apply (op : σ.Op) : Hom.id σ op = op :=
  rfl

/-- Applying a composition of signature maps applies them in turn. -/
@[simp] theorem comp_apply (ψ : τ.Hom υ) (φ : σ.Hom τ) (op : σ.Op) : ψ.comp φ op = ψ (φ op) :=
  rfl

/-- Composing a signature map with the identity on the left gives the same map. -/
@[simp] theorem id_comp (φ : σ.Hom τ) : (Hom.id τ).comp φ = φ :=
  rfl

/-- Composing a signature map with the identity on the right gives the same map. -/
@[simp] theorem comp_id (φ : σ.Hom τ) : φ.comp (Hom.id σ) = φ :=
  rfl

/-- Composition of maps of signatures is associative. -/
theorem comp_assoc {ω : Signature} (χ : υ.Hom ω) (ψ : τ.Hom υ) (φ : σ.Hom τ) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  rfl

/-- `φ` keeps the meaning of every operation: `op` means under `I` what `φ op` means under `J`. -/
class Preserves (φ : σ.Hom τ) (I : Interpretation σ U) (J : Interpretation τ U) : Prop where
  /-- The operation `φ op` means under `J` what `op` means under `I`. -/
  interpret_eq : ∀ op (x : Fin (σ.Arity op) → U),
    J (φ op) (fun a => x (Fin.cast (φ.arity_eq op) a)) = I op x

/-- The identity signature map preserves every interpretation. -/
instance preserves_id (I : Interpretation σ U) : (Hom.id σ).Preserves I I :=
  ⟨fun _ _ => rfl⟩

/-- A composition of meaning-preserving maps preserves meaning. -/
theorem Preserves.comp {I : Interpretation σ U} {J : Interpretation τ U}
    {K : Interpretation υ U} {ψ : τ.Hom υ} {φ : σ.Hom τ} (hψ : ψ.Preserves J K)
    (hφ : φ.Preserves I J) : (ψ.comp φ).Preserves I K :=
  ⟨fun op x => (hψ.interpret_eq (φ op) _).trans (hφ.interpret_eq op x)⟩

end Signature.Hom

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.MapOp; normalized SHA-256 2d253c68d2ab600adf2cf9eef438a5934bfb219617f86beb56959412687ec195. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Translating circuits and formulas between signatures

A map of signatures `φ : σ.Hom τ` (`Cslib.Circuits.Signature.Hom`) sends each operation of `σ` to
an operation of `τ` of the same
arity. It is a map of the operation symbols, unlike cslib's `Homomorphism`, which maps the carriers
of two interpretations of one signature. It translates programs and circuits over `σ` into
programs and circuits over `τ` gate by gate (`Circuit.mapOp`), keeping the size and the depth
(`Circuit.size_mapOp`, `Circuit.depth_mapOp`), and when `φ` keeps the meaning of every operation
(`Signature.Hom.Preserves`) the translated circuit computes the same function
(`Circuit.eval_mapOp`). This embeds circuits over a basis into circuits over a larger basis; it is
analogous to cslib's `Program.simulate` with a budget of one gate for every operation. Formulas
are translated likewise (`Formula.mapOp`), keeping their function, size, leaves and depth.

## Main definitions

* `Cslib.Circuits.Line.mapOp`, `Cslib.Circuits.Program.mapOp`, `Cslib.Circuits.Circuit.mapOp`,
  `Cslib.Circuits.Formula.mapOp`: the translation along a map of signatures.

## Main results

* `Cslib.Circuits.Circuit.eval_mapOp`, `Cslib.Circuits.Circuit.Computes.mapOp`: the translation
  computes the same function along a meaning-preserving map.
* `Cslib.Circuits.Circuit.size_mapOp`, `Cslib.Circuits.Circuit.depth_mapOp`: size and depth are
  kept.
* `Cslib.Circuits.Program.wireSupport_mapOp`: translating operation symbols keeps wire supports.
* `Cslib.Circuits.Circuit.mapOp_id`, `Cslib.Circuits.Circuit.mapOp_comp`: translation is
  functorial.
* `Cslib.Circuits.Program.lines_mapOp`: the lines of a translated program are the translated lines.
* `Cslib.Circuits.Program.cost_mapOp`, `Cslib.Circuits.Circuit.depthWith_mapOp`: under weights
  `cost`, the translation costs and is as deep as the original under `cost ∘ φ`.
* `Cslib.Circuits.Formula.eval_mapOp`, `Cslib.Circuits.Formula.depthWith_mapOp`: a translated
  formula computes the same function, with depth measured by the costs of the images.
-/


namespace Cslib.Circuits

variable {σ τ υ : Signature} {n g m : ℕ} {U : Type*}

variable (φ : σ.Hom τ)

/-- The line performing `φ op` on the wires of `line`. -/
def Line.mapOp (line : Line σ n g) : Line τ n g :=
  ⟨φ line.op, fun a => line.wires (Fin.cast (φ.arity_eq line.op) a)⟩

/-- The program performing `φ op` in place of each operation `op`: its lines translated by
`Line.mapOp`. -/
def Program.mapOp (p : Program σ n g) : Program τ n g :=
  p.mapLines (Line.mapOp φ)

/-- The circuit performing `φ op` in place of each operation `op`. -/
def Circuit.mapOp (c : Circuit σ n m) : Circuit τ n m :=
  c.mapLines (Line.mapOp φ)

variable {φ}

/-- Translating a line along `φ` applies `φ` to its operation symbol. -/
@[simp] theorem Line.mapOp_op (line : Line σ n g) : (line.mapOp φ).op = φ line.op :=
  rfl

/-- Translating a line along `φ` casts its argument wires along `φ.arity_eq`. -/
@[simp] theorem Line.mapOp_wires (line : Line σ n g) (a : Fin (τ.Arity (φ line.op))) :
    (line.mapOp φ).wires a = line.wires (Fin.cast (φ.arity_eq line.op) a) :=
  rfl

/-- Translating the empty program yields the empty program. -/
@[simp] theorem Program.mapOp_empty : (Program.empty : Program σ n 0).mapOp φ = .empty :=
  rfl

/-- Translating a program extended by a gate translates both the prefix and the gate line. -/
@[simp] theorem Program.mapOp_gate (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).mapOp φ = (p.mapOp φ).gate (line.mapOp φ) :=
  rfl

/-- The program of a translated circuit is the translated program. -/
@[simp] theorem Circuit.mapOp_program (c : Circuit σ n m) :
    (c.mapOp φ).program = c.program.mapOp φ :=
  rfl

/-- Translating a circuit preserves its output wires. -/
@[simp] theorem Circuit.mapOp_outputs (c : Circuit σ n m) : (c.mapOp φ).outputs = c.outputs :=
  rfl

/-- The line of a translated program at a gate is the translation of the program's line there. -/
@[simp] theorem Program.lines_mapOp (p : Program σ n g) (k : Fin g) :
    (p.mapOp φ).lines k = (p.lines k).mapOp φ := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [mapOp_gate, lines_gate_last, lines_gate_last]
      rfl
    | cast k =>
      rw [mapOp_gate, lines_gate_castSucc, lines_gate_castSucc, ih]
      rfl

/-- Translating operation symbols preserves every fan-in bound. -/
@[simp] theorem Program.fanInAtMost_mapOp (p : Program σ n g) (r : ℕ) :
    (p.mapOp φ).FanInAtMost r ↔ p.FanInAtMost r := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [Program.mapOp_gate, Program.FanInAtMost, Line.mapOp_op, ih]
    have h : τ.Arity (φ line.op) = σ.Arity line.op := φ.arity_eq line.op
    rw [h]

/-- Translating operation symbols preserves every circuit fan-in bound. -/
@[simp] theorem Circuit.fanInAtMost_mapOp (c : Circuit σ n m) (r : ℕ) :
    (c.mapOp φ).FanInAtMost r ↔ c.FanInAtMost r :=
  Program.fanInAtMost_mapOp c.program r

/-- Translating a line along the identity signature homomorphism leaves it unchanged. -/
@[simp] theorem Line.mapOp_id (line : Line σ n g) : line.mapOp (Signature.Hom.id σ) = line :=
  rfl

/-- Translating a line along a composition translates it twice. -/
theorem Line.mapOp_comp (ψ : τ.Hom υ) (line : Line σ n g) :
    line.mapOp (ψ.comp φ) = (line.mapOp φ).mapOp ψ :=
  rfl

/-- Translating a program along the identity signature homomorphism leaves it unchanged. -/
@[simp] theorem Program.mapOp_id (p : Program σ n g) : p.mapOp (Signature.Hom.id σ) = p := by
  induction p with
  | empty => rfl
  | gate p line ih => rw [mapOp_gate, ih, Line.mapOp_id]

/-- Translating a program along a composition translates it twice. -/
theorem Program.mapOp_comp (ψ : τ.Hom υ) (p : Program σ n g) :
    p.mapOp (ψ.comp φ) = (p.mapOp φ).mapOp ψ := by
  induction p with
  | empty => rfl
  | gate p line ih => rw [mapOp_gate, ih, Line.mapOp_comp, mapOp_gate, mapOp_gate]

/-- Translating a circuit along the identity signature homomorphism leaves it unchanged. -/
@[simp] theorem Circuit.mapOp_id (c : Circuit σ n m) : c.mapOp (Signature.Hom.id σ) = c := by
  change (⟨c.program.mapOp _, c.outputs⟩ : Circuit σ n m) = c
  rw [Program.mapOp_id]

/-- Translating a circuit along a composition translates it twice. -/
theorem Circuit.mapOp_comp (ψ : τ.Hom υ) (c : Circuit σ n m) :
    c.mapOp (ψ.comp φ) = (c.mapOp φ).mapOp ψ := by
  change (⟨c.program.mapOp (ψ.comp φ), c.outputs⟩ : Circuit υ n m) =
    ⟨(c.program.mapOp φ).mapOp ψ, c.outputs⟩
  rw [Program.mapOp_comp]

/-- Translating operation symbols preserves circuit size. -/
@[simp] theorem Circuit.size_mapOp (c : Circuit σ n m) : (c.mapOp φ).size = c.size :=
  rfl

/-- Reindexing along `Fin.cast` keeps a supremum. -/
private theorem sup_cast {α : Type*} [SemilatticeSup α] [OrderBot α] {k l : ℕ}
    (h : k = l) (f : Fin l → α) :
    (Finset.univ.sup fun a : Fin k => f (Fin.cast h a)) = Finset.univ.sup f := by
  subst h
  rfl

/-- A translated line has the same depth. -/
theorem Line.depth_mapOp (line : Line σ n g) (depths : Wire n g → ℕ) :
    (line.mapOp φ).depth depths = line.depth depths := by
  simp only [Line.depth, Fin.foldl_max_eq_max_sup, Nat.zero_max, Line.mapOp_op, Line.mapOp_wires]
  exact congrArg Nat.succ (sup_cast (φ.arity_eq line.op) fun a => depths (line.wires a))

/-- The translated program has the same gate depths. -/
theorem Program.depths_mapOp (p : Program σ n g) : (p.mapOp φ).depths = p.depths :=
  p.depths_mapLines Line.depth_mapOp

/-- Translating operation symbols preserves circuit depth. -/
@[simp] theorem Circuit.depth_mapOp (c : Circuit σ n m) : (c.mapOp φ).depth = c.depth :=
  c.depth_mapLines Line.depth_mapOp

variable {I : Interpretation σ U} {J : Interpretation τ U}

/-- The translated program computes the same gate values along a meaning-preserving map. -/
theorem Program.eval_mapOp [hφ : φ.Preserves I J] (p : Program σ n g) (x : Fin n → U) :
    (p.mapOp φ).eval J x = p.eval I x :=
  p.eval_mapLines (f := Line.mapOp φ)
    (fun line x gates => hφ.interpret_eq line.op (Wire.elim x gates ∘ line.wires)) x

/-- **The translated circuit computes the same function** along a meaning-preserving map. -/
theorem Circuit.eval_mapOp [hφ : φ.Preserves I J] (c : Circuit σ n m) (x : Fin n → U) :
    (c.mapOp φ).eval J x = c.eval I x :=
  congrFun (c.eval_mapLines (f := Line.mapOp φ)
    (fun line x gates => hφ.interpret_eq line.op (Wire.elim x gates ∘ line.wires))) x

/-- A circuit translated along a meaning-preserving map computes what the circuit computes. -/
theorem Circuit.Computes.mapOp [φ.Preserves I J] {c : Circuit σ n m}
    {f : (Fin n → U) → Fin m → U} (hc : c.Computes I f) : (c.mapOp φ).Computes J f :=
  fun x => (Circuit.eval_mapOp c x).trans (hc x)

/-- The support interpretation depends only on the arities of the operations. -/
private instance Signature.Hom.preserves_supportInterpretation (φ : σ.Hom τ) (n : ℕ) :
    φ.Preserves (supportInterpretation σ n) (supportInterpretation τ n) where
  interpret_eq op x := by
    simp only [supportInterpretation, ← Finset.sup_eq_biUnion]
    exact sup_cast (φ.arity_eq op) x

/-- Relabeling operations leaves the original inputs supporting each wire unchanged. -/
theorem Program.wireSupport_mapOp (p : Program σ n g) (w : Wire n g) :
    (p.mapOp φ).wireSupport w = p.wireSupport w := by
  cases w with
  | input => rfl
  | gate k => exact congrFun (p.eval_mapOp (φ := φ) (I := supportInterpretation σ n)
      (J := supportInterpretation τ n) (fun i => {i})) k

/-! ### Costs and weighted depths -/

/-- Reindexing along `Fin.cast` keeps a sum. -/
private theorem sum_cast {k l : ℕ} (h : k = l) (f : Fin l → ℕ) :
    ∑ a : Fin k, f (Fin.cast h a) = ∑ j, f j := by
  subst h
  rfl

/-- The translated program costs, under `cost`, what the program costs under `cost ∘ φ`. -/
theorem Program.cost_mapOp (p : Program σ n g) (cost : τ.Op → ℕ) :
    (p.mapOp φ).cost cost = p.cost (cost ∘ φ) :=
  p.cost_mapLines (f := Line.mapOp φ) (cost := cost ∘ φ) (cost' := cost) fun _ => rfl

/-- The depth interpretation of `cost` is preserved along `φ` from that of `cost ∘ φ`. -/
instance Signature.Hom.preserves_depthInterpretation (cost : τ.Op → ℕ) :
    φ.Preserves (depthInterpretation (cost ∘ φ)) (depthInterpretation cost) where
  interpret_eq op x := by
    simp only [depthInterpretation, Fin.foldl_max_eq_max_sup, Function.comp_apply]
    congr 2
    exact sup_cast (φ.arity_eq op) x

/-- The translated program has, under `cost`, the gate depths of the program under `cost ∘ φ`. -/
theorem Program.depthsWith_mapOp (p : Program σ n g) (cost : τ.Op → ℕ) :
    (p.mapOp φ).depthsWith cost = p.depthsWith (cost ∘ φ) :=
  by unfold Program.depthsWith; exact p.eval_mapOp (fun _ => 0)

/-- The translated circuit has, under `cost`, the depth of the circuit under `cost ∘ φ`. -/
@[simp] theorem Circuit.depthWith_mapOp (c : Circuit σ n m) (cost : τ.Op → ℕ) :
    (c.mapOp φ).depthWith cost = c.depthWith (cost ∘ φ) :=
  congrArg (fun d =>
      Fin.foldl m (fun depth k => max depth (Wire.elim (fun _ => 0) d (c.outputs k))) 0)
    (c.program.depthsWith_mapOp cost)

/-! ### Formulas -/

variable (φ) in
/-- The formula performing `φ op` in place of each operation `op`. -/
def Formula.mapOp : Formula σ n → Formula τ n
  | .input i => .input i
  | .gate op args => .gate (φ op) fun a => (args (Fin.cast (φ.arity_eq op) a)).mapOp

/-- Translating an input leaf formula yields the same input leaf. -/
@[simp] theorem Formula.mapOp_input (i : Fin n) :
    (Formula.input i : Formula σ n).mapOp φ = .input i :=
  rfl

/-- Translating a gate formula translates its operation symbol and recursively translates its
arguments. -/
@[simp] theorem Formula.mapOp_gate (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (Formula.gate op args).mapOp φ =
      .gate (φ op) fun a => (args (Fin.cast (φ.arity_eq op) a)).mapOp φ :=
  rfl

/-- The translated formula has the same depth when `φ op` costs what `op` does. -/
@[simp] theorem Formula.depthWith_mapOp (cost : τ.Op → ℕ) (F : Formula σ n) :
    (F.mapOp φ).depthWith cost = F.depthWith (cost ∘ φ) := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.mapOp_gate, Formula.depthWith_gate, ih, Function.comp_apply]
    exact congrArg (· + cost (φ op))
      (sup_cast (φ.arity_eq op) fun j => (args j).depthWith (cost ∘ φ))

/-- The translated formula has the same size. -/
@[simp] theorem Formula.size_mapOp (F : Formula σ n) : (F.mapOp φ).size = F.size := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.mapOp_gate, Formula.size_gate, ih]
    exact congrArg (· + 1) (sum_cast (φ.arity_eq op) fun j => (args j).size)

/-- The translated formula has the same leaves. -/
@[simp] theorem Formula.leafSize_mapOp (F : Formula σ n) : (F.mapOp φ).leafSize = F.leafSize := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.mapOp_gate, Formula.leafSize_gate, ih]
    exact sum_cast (φ.arity_eq op) fun j => (args j).leafSize

/-- **The translated formula computes the same function** along a meaning-preserving map. -/
theorem Formula.eval_mapOp [hφ : φ.Preserves I J] (F : Formula σ n) (x : Fin n → U) :
    (F.mapOp φ).eval J x = F.eval I x := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    simp only [Formula.mapOp_gate, Formula.eval_gate, ih]
    exact hφ.interpret_eq op fun j => (args j).eval I x

/-- A formula translated along a meaning-preserving map computes what the formula computes. -/
theorem Formula.Computes.mapOp [φ.Preserves I J] {F : Formula σ n} {f : (Fin n → U) → U}
    (hF : F.Computes I f) : (F.mapOp φ).Computes J f :=
  fun x => (Formula.eval_mapOp F x).trans (hF x)

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Support; normalized SHA-256 bf58017084b12ee8aed559977339b2251a4ef267d6a5b2a99dcbcafe2ec53e92. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (additions to `Cslib/Computability/Circuit/Program.lean` and `Basic.lean`)

/-!
# Circuit input support

cslib computes the original inputs that can affect each wire
(`Cslib.Circuits.Program.wireSupport`, `Cslib.Circuits.Circuit.inputSupport`) and proves that
circuit evaluation depends only on those inputs (`Cslib.Circuits.Circuit.dependsOn_eval`); these
were upstreamed from this file in cslib#1181. This file keeps the additions cslib does not have:
the support of a gate and of a designated output, and essential coordinates. An input on which a
function depends essentially (`EssentialAt`) reaches an output of every circuit computing it.

## Main definitions

* `Cslib.Circuits.EssentialAt`: coordinates whose change can change a function.
* `Cslib.Circuits.Program.gateSupport`, `Cslib.Circuits.Circuit.outputSupport`: the structural
  input supports of gates and of designated outputs.

## Main results

* `Cslib.Circuits.EssentialAt.mem_support`: an essential coordinate belongs to every support.
* `Cslib.Circuits.Circuit.Computes.dependsOn`: a computed function depends only on the circuit's
  input support.
-/


namespace Cslib.Circuits

variable {σ : Signature} {U V : Type*} {n m g : ℕ}

/-- Changing only coordinate `i` can change the value of `f`. -/
def EssentialAt (f : (Fin n → U) → V) (i : Fin n) : Prop :=
  ∃ x y, (∀ k, k ≠ i → x k = y k) ∧ f x ≠ f y

/-- Every essential coordinate belongs to any support of the function. -/
theorem EssentialAt.mem_support {f : (Fin n → U) → V} {support : Finset (Fin n)} {i : Fin n}
    (h : EssentialAt f i) (hf : DependsOn f (support : Set (Fin n))) : i ∈ support := by
  obtain ⟨x, y, hxy, hne⟩ := h
  by_contra hi
  exact hne (hf fun k hk => hxy k fun e => hi (e ▸ hk))

/-- A coordinate is essential exactly when the function does not depend only on the others. -/
theorem essentialAt_iff_not_dependsOn {f : (Fin n → U) → V} {i : Fin n} :
    EssentialAt f i ↔ ¬DependsOn f {i}ᶜ := by
  simp only [EssentialAt, DependsOn, Set.mem_compl_iff, Set.mem_singleton_iff, not_forall,
    exists_prop]


/-- The input support of every gate in a program. -/
def Program.gateSupport (program : Program σ n g) : Fin g → Finset (Fin n) :=
  program.eval (supportInterpretation σ n) (fun i => {i})


/-- A gate-output wire has the support of that gate. -/
@[simp] theorem Program.wireSupport_gate
    (program : Program σ n g)
    (gate : Fin g) :
    program.wireSupport (Wire.gate gate) =
      program.gateSupport gate := rfl


/-- The new gate is supported by precisely the inputs supporting the new line. -/
@[simp] theorem Program.gateSupport_gate_last
    (program : Program σ n g)
    (line : Line σ n g) :
    (program.gate line).gateSupport (Fin.last g) =
      line.inputSupport program.wireSupport :=
  program.eval_gate_last line (supportInterpretation σ n) (fun i => {i})


/-- The input support of every designated output wire in a circuit. -/
def Circuit.outputSupport
    (c : Circuit σ n m) : Fin m → Finset (Fin n) :=
  c.program.wireSupport ∘ c.outputs


/-- Program gates agree whenever their supporting inputs agree. -/
theorem Program.eval_congr
    (program : Program σ n g)
    (interpretation : Interpretation σ U)
    (left right : Fin n → U)
    (k : Fin g)
    (agree : ∀ i ∈ program.gateSupport k, left i = right i) :
    program.eval interpretation left k = program.eval interpretation right k :=
  program.trace_congr interpretation left right (.gate k) agree


/-- A computed function depends only on the circuit's structural input support. -/
theorem Circuit.Computes.dependsOn
    {c : Circuit σ n m}
    {interpretation : Interpretation σ U}
    {target : (Fin n → U) → Fin m → U}
    (computes : c.Computes interpretation target) :
    DependsOn target (c.inputSupport : Set (Fin n)) := by
  intro left right agree
  rw [← computes left, ← computes right]
  exact c.dependsOn_eval interpretation agree


end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.FanIn; normalized SHA-256 016b99f6eb3432e58bf4f3e728b637a92665475aea91bc1c75b7bfc3e91efe56. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate

/-!
# Size lower bounds from bounded fan-in

Unfolding a frontier through a bounded-fan-in program controls how many
original inputs can reach the outputs. Essential inputs therefore give a
lower bound on circuit size.

## Main results

* `Cslib.Circuits.Program.card_biUnion_wireSupport_le_cost`: supporting inputs are bounded by the
  frontier size plus the program cost under any weight bounding arities by `1 + w op`.
* `Cslib.Circuits.Circuit.card_inputSupport_le_cost`: the same bound for the inputs supporting a
  circuit with `m` outputs, with `m` in place of the frontier size.
* `Cslib.Circuits.Circuit.card_inputSupport_le_size`: a circuit of fan-in `r` with `m` outputs has
  at most `m + (r - 1) size` supporting inputs.
* `Cslib.Circuits.Circuit.essential_le_size`: the same bound for essential inputs of the computed
  function.
* `Cslib.Circuits.Circuit.card_inputSupport_le_depth`, `Cslib.Circuits.Circuit.essential_le_depth`:
  at depth `d`, an output of a circuit of fan-in `r` depends on at most `r ^ d` inputs.
* `Cslib.Circuits.Program.FanInAtMost.mono`, `Cslib.Circuits.Circuit.FanInAtMost.mono`: fan-in
  bounds are monotone in the bound.
* `Cslib.Circuits.Program.FanInAtMost.append`, `Cslib.Circuits.Circuit.FanInAtMost.comp`,
  `Cslib.Circuits.Circuit.FanInAtMost.append`: fan-in bounds of composed programs and circuits.
* `Cslib.Circuits.Circuit.fanInAtMost_pi`: single-output circuits side by side keep a common
  fan-in bound.
* `Cslib.Circuits.Program.fanInAtMost_of_arity_le`,
  `Cslib.Circuits.Circuit.fanInAtMost_of_arity_le`: a bound on the arities is a fan-in bound.
* `Cslib.Circuits.Circuit.exists_fanInAtMost`: over a signature with finitely many operations,
  every circuit has fan-in at most a constant.
* `Cslib.Circuits.Circuit.totalFanIn`, `Cslib.Circuits.Circuit.totalFanIn_wiring`,
  `Cslib.Circuits.Circuit.totalFanIn_oneGate`, `Cslib.Circuits.Circuit.totalFanIn_comp`,
  `Cslib.Circuits.Circuit.totalFanIn_append`, `Cslib.Circuits.Circuit.totalFanIn_pi`,
  `Cslib.Circuits.Circuit.totalFanIn_simulate`, `Cslib.Circuits.Circuit.totalFanIn_mapOp`,
  `Cslib.Circuits.Circuit.fanInAtMost_totalFanIn`:
  total incoming wire count (sum of gate arities) across all gates.
-/


namespace Cslib.Circuits

variable {σ : Signature} {U V : Type*} {n m g : ℕ}

/-- The original circuit inputs reachable backwards from a frontier of wires in a program. -/
private def Program.reachableInputs :
    ∀ {g : ℕ}, Program σ n g → Finset (Wire n g) → Finset (Fin n)
  | _, .empty, frontier => Finset.univ.filter fun input => Wire.input input ∈ frontier
  | _, @Program.gate _ _ g program line, frontier =>
      let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
      let opened :=
        if Wire.gate (Fin.last g) ∈ frontier then
          prior ∪ Finset.univ.image line.wires
        else
          prior
      program.reachableInputs opened

/-- Embedding a wire into a widened program by `Wire.castSucc` is injective. -/
theorem Wire.castSucc_injective :
    Function.Injective (Wire.castSucc : Wire n g → Wire n (g + 1)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Wire.castSucc]

/-- Every input supporting a wire in the frontier is reachable from the frontier. -/
private theorem Program.support_subset_reachableInputs
    (program : Program σ n g) :
    ∀ frontier : Finset (Wire n g),
      frontier.biUnion program.wireSupport ⊆
        program.reachableInputs frontier := by
  induction program with
  | empty =>
    intro frontier i hi
    rcases Finset.mem_biUnion.mp hi with ⟨input | impossible, wireSelected, hi⟩
    · simpa [Cslib.Circuits.Program.reachableInputs, Finset.mem_singleton.mp hi] using wireSelected
    · exact impossible.elim0
  | @gate g program line ih =>
    intro frontier i hi
    refine ih _ (Finset.mem_biUnion.mpr ?_)
    obtain ⟨wire, wireSelected, hi⟩ := Finset.mem_biUnion.mp hi
    cases wire using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last] at hi
      obtain ⟨argument, hi⟩ := Line.mem_inputSupport.mp hi
      exact ⟨line.wires argument, by simp [wireSelected], hi⟩
    | castSucc wire =>
      rw [Program.wireSupport_gate_castSucc] at hi
      refine ⟨wire, ?_, hi⟩
      by_cases lastSelected : Wire.gate (Fin.last g) ∈ frontier <;>
        simp [lastSelected, wireSelected]

/-- Opening the last gate `g` along `line` increases the frontier size by at most `w line.op`
whenever `σ.Arity line.op ≤ 1 + w line.op`. -/
private theorem Line.card_opened_le (line : Line σ n g) (w : σ.Op → ℕ)
    (hw : σ.Arity line.op ≤ 1 + w line.op) (frontier : Finset (Wire n (g + 1))) :
    (let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
     if Wire.gate (Fin.last g) ∈ frontier then
       prior ∪ Finset.univ.image line.wires
     else prior).card ≤ frontier.card + w line.op := by
  dsimp only
  let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
  let lineInputs := Finset.univ.image line.wires
  split_ifs with lastSelected
  · have priorEraseBound : prior.card ≤ (frontier.erase (Wire.gate (Fin.last g))).card := by
      refine Finset.card_le_card_of_injOn Wire.castSucc (fun wire present => ?_)
        Wire.castSucc_injective.injOn
      rw [Finset.mem_coe, Finset.mem_erase]
      refine ⟨?_, by simpa [prior] using present⟩
      cases wire <;> simp [Fin.castSucc_ne_last]
    have lineBound : lineInputs.card ≤ 1 + w line.op :=
      (Finset.card_image_le.trans_eq (by simp)).trans hw
    calc (prior ∪ lineInputs).card
        ≤ prior.card + lineInputs.card := Finset.card_union_le _ _
      _ ≤ (frontier.erase (Wire.gate (Fin.last g))).card + (1 + w line.op) := by gcongr
      _ = frontier.card + w line.op := by
          rw [← add_assoc, Finset.card_erase_add_one lastSelected]
  · exact (Finset.card_le_card_of_injOn Wire.castSucc
      (fun wire present => by simpa [prior] using present)
      Wire.castSucc_injective.injOn).trans (Nat.le_add_right _ _)

/-- In any circuit program, the number of reachable inputs from a frontier of wires is bounded
by the size of the frontier plus the cost of the program, for any weight function that bounds gate
arities by `1 + w op`. -/
private theorem Program.card_reachableInputs_le_cost
    (program : Program σ n g)
    (w : σ.Op → ℕ)
    (hw : ∀ op, σ.Arity op ≤ 1 + w op)
    (frontier : Finset (Wire n g)) :
    (program.reachableInputs frontier).card ≤
      frontier.card + program.cost w := by
  induction program with
  | empty =>
    simp only [Program.reachableInputs, Program.cost_empty, Nat.add_zero]
    exact Finset.card_le_card_of_injOn Wire.input (fun _ h => by simpa using h)
      fun _ _ _ _ => Wire.input.inj
  | @gate g program line ih =>
    let prior := Finset.univ.filter fun wire : Wire n g => wire.castSucc ∈ frontier
    let opened :=
      if Wire.gate (Fin.last g) ∈ frontier then prior ∪ Finset.univ.image line.wires else prior
    calc (program.reachableInputs opened).card
        ≤ opened.card + program.cost w := ih opened
      _ ≤ frontier.card + w line.op + program.cost w :=
          Nat.add_le_add_right (line.card_opened_le w (hw line.op) frontier) _
      _ = frontier.card + (program.gate line).cost w := by rw [Program.cost_gate]; omega

/-- The inputs supporting a frontier of wires in a program are bounded by the size of the frontier
plus the cost of the program, for any weight function that bounds gate arities by `1 + w op`. -/
theorem Program.card_biUnion_wireSupport_le_cost
    (program : Program σ n g)
    (w : σ.Op → ℕ)
    (hw : ∀ op, σ.Arity op ≤ 1 + w op)
    (frontier : Finset (Wire n g)) :
    (frontier.biUnion program.wireSupport).card ≤
      frontier.card + program.cost w :=
  (Finset.card_le_card (program.support_subset_reachableInputs frontier)).trans
    (program.card_reachableInputs_le_cost w hw frontier)

/-- The inputs supporting a circuit with `m` outputs are bounded by `m` plus the program cost, for
any weight function that bounds gate arities by `1 + w op`. -/
theorem Circuit.card_inputSupport_le_cost (c : Circuit σ n m) (w : σ.Op → ℕ)
    (hw : ∀ op, σ.Arity op ≤ 1 + w op) : c.inputSupport.card ≤ m + c.program.cost w := by
  have hsub : c.inputSupport ⊆ (Finset.univ.image c.outputs).biUnion c.program.wireSupport := by
    intro i hi
    obtain ⟨o, ho⟩ := Circuit.mem_inputSupport.mp hi
    exact Finset.mem_biUnion.mpr ⟨c.outputs o, Finset.mem_image_of_mem _ (Finset.mem_univ o), ho⟩
  calc c.inputSupport.card
      ≤ ((Finset.univ.image c.outputs).biUnion c.program.wireSupport).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image c.outputs).card + c.program.cost w :=
        c.program.card_biUnion_wireSupport_le_cost w hw _
    _ ≤ m + c.program.cost w :=
        Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin m)) _

private theorem Program.cost_le_of_fanInAtMost (p : Program σ n g) {r : ℕ} (h : p.FanInAtMost r) :
    p.cost (fun op => max (r - 1) (σ.Arity op - 1)) ≤ (r - 1) * g := by
  induction p with
  | empty => simp
  | gate p line ih =>
    rw [Program.cost_gate, Nat.mul_succ, max_eq_left (Nat.sub_le_sub_right h.2 1)]
    exact Nat.add_le_add (ih h.1) le_rfl

/-- A fan-in-`r` circuit has at most `m + (r - 1) * c.size`
supporting inputs. -/
theorem Circuit.card_inputSupport_le_size
    (c : Circuit σ n m)
    {r : Nat}
    (bounded : c.FanInAtMost r) :
    c.inputSupport.card ≤ m + (r - 1) * c.size :=
  (c.card_inputSupport_le_cost _ fun _ => by omega).trans
    (Nat.add_le_add_left (c.program.cost_le_of_fanInAtMost bounded) _)


/-- If a circuit has fan-in at most `r`, computes `target`, and every input in
`selected` is essential to `target`, then `selected` has at most
`m + (r - 1) * c.size` elements. -/
theorem Circuit.essential_le_size
    (c : Circuit σ n m)
    {interpretation : Interpretation σ U}
    {target : (Fin n → U) → Fin m → U}
    {selected : Finset (Fin n)}
    {r : Nat}
    (computes : c.Computes interpretation target)
    (essential : ∀ k ∈ selected, EssentialAt target k)
    (bounded : c.FanInAtMost r) :
    selected.card ≤ m + (r - 1) * c.size :=
  (Finset.card_le_card fun k hk => (essential k hk).mem_support computes.dependsOn).trans
    (c.card_inputSupport_le_size bounded)


/-! ### Depth -/

/-- In a program of fan-in `r`, a wire of depth `d` is supported by at most `max 1 r ^ d`
inputs. -/
theorem Program.card_wireSupport_le_pow {r : ℕ} :
    ∀ {g : ℕ} {p : Program σ n g}, p.FanInAtMost r →
      ∀ w : Wire n g, (p.wireSupport w).card ≤ max 1 r ^ p.wireDepths w
  | _, .empty, _, .input i => by simp
  | _, .empty, _, .gate j => j.elim0
  | _, @Program.gate _ _ g p line, ⟨hp, hline⟩, w => by
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireSupport_gate_last]
      change _ ≤ max 1 r ^ (p.gate line).depths (Fin.last g)
      rw [Program.depths_gate_last]
      obtain ⟨d, hd⟩ : ∃ d, line.depth p.wireDepths = d + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (line.depth_pos _)).symm⟩
      have hargs := (line.depth_le_add_one_iff p.wireDepths).1 hd.le
      calc (line.inputSupport p.wireSupport).card
          ≤ (Finset.univ : Finset (Fin (σ.Arity line.op))).card * max 1 r ^ d :=
            Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
              (card_wireSupport_le_pow hp _).trans
                (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r)) (hargs i))
        _ ≤ max 1 r * max 1 r ^ d := by
            rw [Finset.card_univ, Fintype.card_fin]
            exact Nat.mul_le_mul_right _ (hline.trans (le_max_right _ _))
        _ = max 1 r ^ line.depth p.wireDepths := by rw [hd, pow_succ, Nat.mul_comm]
    | castSucc w =>
      rw [Program.wireSupport_gate_castSucc, Program.wireDepths_gate_castSucc]
      exact card_wireSupport_le_pow hp w

/-- A circuit of fan-in `r` with `m` outputs and depth `d` has at most `m (max 1 r) ^ d`
supporting inputs. -/
theorem Circuit.card_inputSupport_le_depth (c : Circuit σ n m) {r : ℕ} (hc : c.FanInAtMost r) :
    c.inputSupport.card ≤ m * max 1 r ^ c.depth := by
  simpa [Circuit.inputSupport] using Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m))
    (fun o => c.program.wireSupport (c.outputs o)) (max 1 r ^ c.depth) fun o _ =>
      (c.program.card_wireSupport_le_pow hc (c.outputs o)).trans
        (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 r))
          (c.outputDepths_le_depth o))

/-- If a circuit of fan-in `r` and depth `d` computes `target`, and every input in `selected` is
essential to `target`, then `selected` has at most `m (max 1 r) ^ d` elements. -/
theorem Circuit.essential_le_depth (c : Circuit σ n m) {I : Interpretation σ U}
    {target : (Fin n → U) → Fin m → U} {selected : Finset (Fin n)} {r : ℕ}
    (hc : c.Computes I target) (h : ∀ k ∈ selected, EssentialAt target k)
    (hr : c.FanInAtMost r) : selected.card ≤ m * max 1 r ^ c.depth :=
  (Finset.card_le_card fun k hk => (h k hk).mem_support hc.dependsOn).trans
    (c.card_inputSupport_le_depth hr)

/-! ### Composition -/

/-- A fan-in bound holds for every larger bound. -/
theorem Program.FanInAtMost.mono {p : Program σ n g} {r s : ℕ} (h : p.FanInAtMost r)
    (hrs : r ≤ s) : p.FanInAtMost s :=
  Program.fanInAtMost_iff.2 fun k => (Program.fanInAtMost_iff.1 h k).trans hrs

/-- Continuing a program by another keeps a common fan-in bound. -/
theorem Program.FanInAtMost.append {k g₁ g₂ r : ℕ} {p : Program σ n g₁}
    {feed : Fin k → Wire n g₁} {q : Program σ k g₂} (hp : p.FanInAtMost r)
    (hq : q.FanInAtMost r) : (p.append feed q).FanInAtMost r := by
  induction q with
  | empty => exact hp
  | gate q line ih => exact ⟨ih hq.1, hq.2⟩

/-- A fan-in bound of a circuit holds for every larger bound. -/
theorem Circuit.FanInAtMost.mono {c : Circuit σ n m} {r s : ℕ} (h : c.FanInAtMost r)
    (hrs : r ≤ s) : c.FanInAtMost s :=
  Program.FanInAtMost.mono h hrs

/-- Sequential composition keeps a common fan-in bound. -/
theorem Circuit.FanInAtMost.comp {p : ℕ} {d : Circuit σ m p} {c : Circuit σ n m} {r : ℕ}
    (hd : d.FanInAtMost r) (hc : c.FanInAtMost r) : (d.comp c).FanInAtMost r :=
  Program.FanInAtMost.append hc hd

/-- Parallel composition keeps a common fan-in bound. -/
theorem Circuit.FanInAtMost.append {p : ℕ} {c : Circuit σ n m} {d : Circuit σ n p} {r : ℕ}
    (hc : c.FanInAtMost r) (hd : d.FanInAtMost r) : (c.append d).FanInAtMost r :=
  Program.FanInAtMost.append hc hd

/-- Single-output circuits side by side keep a common fan-in bound. -/
theorem Circuit.fanInAtMost_pi {m r : ℕ} {cs : Fin m → Circuit σ n 1}
    (h : ∀ j, (cs j).FanInAtMost r) : (Circuit.pi cs).FanInAtMost r := by
  induction m with
  | zero => exact Circuit.fanInAtMost_wiring _ _
  | succ m ih => exact (ih fun j => h _).append (h _)

/-! ### Bounded arity -/

/-- If every operation has arity at most `r`, every program has fan-in at most `r`. -/
theorem Program.fanInAtMost_of_arity_le {r : ℕ} (h : ∀ op, σ.Arity op ≤ r)
    (p : Program σ n g) : p.FanInAtMost r :=
  Program.fanInAtMost_iff.2 fun _ => h _

/-- If every operation has arity at most `r`, every circuit has fan-in at most `r`. -/
theorem Circuit.fanInAtMost_of_arity_le {r : ℕ} (h : ∀ op, σ.Arity op ≤ r)
    (c : Circuit σ n m) : c.FanInAtMost r :=
  Program.fanInAtMost_of_arity_le h c.program

/-- Over a signature with finitely many operations, every circuit has fan-in at most the largest
arity. -/
theorem Circuit.exists_fanInAtMost (σ : Signature) [Finite σ.Op] :
    ∃ r, ∀ {n m : ℕ} (c : Circuit σ n m), c.FanInAtMost r := by
  obtain ⟨r, hr⟩ := (Set.finite_range σ.Arity).bddAbove
  exact ⟨r, fun c => Circuit.fanInAtMost_of_arity_le (fun op => hr ⟨op, rfl⟩) c⟩

/-! ### Total wire count -/

/-- **Wire count** of a circuit: the total number of incoming wire occurrences across all gates,
equal to the sum of gate arities. -/
def Circuit.totalFanIn {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : ℕ :=
  c.program.cost σ.Arity

/-- A pure wiring circuit has zero wire count. -/
@[simp] theorem Circuit.totalFanIn_wiring {σ : Signature} {n m : ℕ} (f : Fin m → Fin n) :
    (Circuit.wiring σ f).totalFanIn = 0 :=
  Circuit.cost_program_wiring f σ.Arity

/-- A single-gate circuit has wire count equal to the gate's arity. -/
@[simp] theorem Circuit.totalFanIn_oneGate {σ : Signature} {n : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Fin n) :
    (Circuit.oneGate op args).totalFanIn = σ.Arity op :=
  Circuit.cost_program_oneGate op args σ.Arity

/-- Wire count of sequential composition is the sum of the wire counts. -/
@[simp] theorem Circuit.totalFanIn_comp {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).totalFanIn = c.totalFanIn + d.totalFanIn :=
  Circuit.cost_program_comp d c σ.Arity

/-- Wire count of parallel composition is the sum of the wire counts. -/
@[simp] theorem Circuit.totalFanIn_append {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).totalFanIn = c.totalFanIn + d.totalFanIn :=
  Circuit.cost_program_append c d σ.Arity

/-- Wire count of a tuple of single-output circuits is the sum of their wire counts. -/
@[simp] theorem Circuit.totalFanIn_pi {σ : Signature} {n m : ℕ} (cs : Fin m → Circuit σ n 1) :
    (Circuit.pi cs).totalFanIn = ∑ j, (cs j).totalFanIn :=
  Circuit.cost_program_pi cs σ.Arity

/-- Wire count under gate simulation sums the wire counts of the replacement circuits. -/
theorem Circuit.totalFanIn_simulate {σ τ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) :
    (c.simulate impl).totalFanIn = c.program.cost fun op => (impl op).totalFanIn :=
  c.cost_program_simulate impl τ.Arity

/-- An arity-preserving map of signatures leaves wire count unchanged. -/
@[simp] theorem Circuit.totalFanIn_mapOp {σ τ : Signature} {n m : ℕ} (φ : σ.Hom τ)
    (c : Circuit σ n m) : (c.mapOp φ).totalFanIn = c.totalFanIn := by
  change (c.program.mapOp φ).cost τ.Arity = c.program.cost σ.Arity
  rw [Program.cost_mapOp]
  congr 1 with op : 1
  exact φ.arity_eq op

/-- Every gate's fan-in is bounded by the total wire count of the circuit. -/
theorem Circuit.fanInAtMost_totalFanIn {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.FanInAtMost c.totalFanIn := by
  rw [Circuit.FanInAtMost, Program.fanInAtMost_iff, totalFanIn, Program.cost_eq_sum]
  exact fun k => Finset.single_le_sum (f := fun j => σ.Arity (c.program.lines j).op)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

end Cslib.Circuits

end

/- Source Cslib.Computability.Circuit.Boolean.Basic; normalized SHA-256 9cb804af6d52dcf67f67b26043576930c943dc664a74d6b74cc726dfe8f8cf64. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/


/-!
# Boolean circuits

The De Morgan basis consists of binary AND and OR, unary NOT, and Boolean constants.
Every gate has fan-in at most two, so these are the usual bounded fan-in Boolean circuits
(`Program.fanInAtMost_two`). Circuit size counts every gate, including constants;
designated output wires are free.
-/


namespace Cslib.Circuits
namespace Boolean

/-- Operations of the De Morgan basis, including constants. -/
inductive Op where
  /-- A Boolean constant. -/
  | const (value : Bool)
  /-- Negation. -/
  | not
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq, Fintype

/-- The De Morgan basis has five operation symbols, counting its two constants. -/
@[simp] theorem Op.card : Fintype.card Op = 5 := rfl

/-- The De Morgan signature. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .not => 1
    | .and | .or => 2

/-- The usual Boolean interpretation. -/
def interpretation : Interpretation signature Bool
  | .const b, _ => b
  | .not, x => !x 0
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1

end Boolean

/-- Every De Morgan program has fan-in at most two. -/
theorem Program.fanInAtMost_two {n g : ℕ} (p : Program Boolean.signature n g) :
    p.FanInAtMost 2 := by
  induction p with
  | empty => trivial
  | gate p line ih => exact And.intro ih (by cases line.op <;> simp)

/-- Every De Morgan circuit has fan-in at most two. -/
theorem Circuit.fanInAtMost_two {n o : ℕ} (c : Circuit Boolean.signature n o) :
    c.FanInAtMost 2 :=
  c.program.fanInAtMost_two

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Boolean.BinaryCost; normalized SHA-256 70b89a0a8d38d8b90edc88f8395dc9435d5cacc0d07bb6e556c3335789e779b2. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Counting the binary gates of De Morgan circuits

The size of a De Morgan circuit counts every gate. The usual measure for lower bounds charges only
the AND and OR gates and lets negations and constants be free [Jukna, Section 1.2][Jukna2012]. It
is the cost of a program for `binaryCost`, and it is at most the size
(`Program.cost_binaryCost_le`).

Because only binary AND and OR gates have arity two while constants have arity zero and negations
have arity one (`Boolean.arity_le_one_add_binaryCost`), only binary gates increase the number of
supporting inputs in the backward cone of a frontier
(`Program.card_biUnion_wireSupport_le_cost_binaryCost`). Every De Morgan circuit with `m` outputs
therefore depends on at most `m + c.program.cost binaryCost` inputs
(`Circuit.card_inputSupport_le_cost_binaryCost`).

## Main definitions

* `Cslib.Circuits.Boolean.Op.IsBinary`: AND and OR, the operations of arity two.
* `Cslib.Circuits.Boolean.binaryCost`: the cost function charging one for each AND and OR gate.

## Main results

* `Cslib.Circuits.Boolean.arity_le_one_add_binaryCost`: every De Morgan operation has arity at most
  `1 + binaryCost op`.
* `Cslib.Circuits.Program.cost_binaryCost_le`: the number of binary gates is at most the size.
* `Cslib.Circuits.Program.cost_binaryCost_eq_iff_forall_isBinary`: `p.cost binaryCost = g` iff every
  line of `p` is a binary AND or OR gate.
* `Cslib.Circuits.Program.card_biUnion_wireSupport_le_cost_binaryCost`: the number of inputs
  supporting a frontier of wires is at most `frontier.card + p.cost binaryCost`.
* `Cslib.Circuits.Circuit.card_inputSupport_le_cost_binaryCost`,
  `Cslib.Circuits.Circuit.essential_le_cost_binaryCost`: a De Morgan circuit with `m` outputs has at
  most `m + c.program.cost binaryCost` supporting (or essential) inputs.
* `Cslib.Circuits.Circuit.cost_binaryCost_eq_size_of_size_le`: a one-output De Morgan circuit with
  all `n` inputs in its support and `c.size + 1 ≤ n` has
  `c.program.cost binaryCost = c.size = n - 1` and consists solely of binary AND/OR gates.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/


namespace Cslib.Circuits

variable {n m g : ℕ}

namespace Boolean

/-- The binary operations of the De Morgan basis, AND and OR. -/
def Op.IsBinary (op : Op) : Prop :=
  signature.Arity op = 2

/-- Decidability of whether a De Morgan operation is binary. -/
instance : DecidablePred Op.IsBinary :=
  fun op => inferInstanceAs (Decidable (signature.Arity op = 2))

/-- A De Morgan operation is binary if and only if it is `.and` or `.or`. -/
theorem Op.isBinary_iff {op : Op} : op.IsBinary ↔ op = .and ∨ op = .or := by
  cases op <;> simp [Op.IsBinary]

/-- The conjunction operation `.and` is binary. -/
theorem Op.isBinary_and : Op.and.IsBinary :=
  rfl

/-- The disjunction operation `.or` is binary. -/
theorem Op.isBinary_or : Op.or.IsBinary :=
  rfl

/-- The arguments of a binary operation are numbered `0` and `1`. -/
theorem Op.IsBinary.val_lt_two {op : Op} (h : op.IsBinary) (s : Fin (signature.Arity op)) :
    (s : ℕ) < 2 :=
  s.isLt.trans_eq h

/-- Two different arguments of a binary operation are all of its arguments. -/
theorem Op.IsBinary.eq_or_eq {op : Op} (h : op.IsBinary) {s t : Fin (signature.Arity op)}
    (hst : s ≠ t) (u : Fin (signature.Arity op)) : u = s ∨ u = t := by
  have hs := h.val_lt_two s
  have ht := h.val_lt_two t
  have hu := h.val_lt_two u
  omega

/-- The cost function charging one for each AND and OR gate and nothing for negations and
constants. Its counterparts for the other bases are `Monotone.binaryCost`, its restriction to the
monotone basis (`Monotone.binaryCost_toDeMorgan`), and `Unbounded.andOrCost`, which also charges
the constants of the unbounded fan-in basis, its AND and OR gates of no arguments. -/
def binaryCost : Op → ℕ
  | .and | .or => 1
  | .const _ | .not => 0

/-- A conjunction gate has binary cost `1`. -/
@[simp] theorem binaryCost_and : binaryCost .and = 1 :=
  rfl

/-- A disjunction gate has binary cost `1`. -/
@[simp] theorem binaryCost_or : binaryCost .or = 1 :=
  rfl

/-- A negation gate has binary cost `0`. -/
@[simp] theorem binaryCost_not : binaryCost .not = 0 :=
  rfl

/-- A constant gate has binary cost `0`. -/
@[simp] theorem binaryCost_const (b : Bool) : binaryCost (.const b) = 0 :=
  rfl

/-- Every De Morgan operation has binary cost at most `1`. -/
theorem binaryCost_le_one (op : Op) : binaryCost op ≤ 1 := by
  cases op <;> simp

/-- The binary cost of an operation is `1` if it is binary and `0` otherwise. -/
theorem binaryCost_eq_ite (op : Op) : binaryCost op = if op.IsBinary then 1 else 0 := by
  cases op <;> simp [Op.IsBinary]

/-- Every operation in the De Morgan basis has arity at most `1 + binaryCost op`: constants have
arity `0`, negations have arity `1`, and binary AND/OR gates have arity `2 = 1 + 1`. -/
theorem arity_le_one_add_binaryCost (op : Op) :
    signature.Arity op ≤ 1 + binaryCost op := by
  cases op <;> simp [binaryCost]

end Boolean

open Boolean

/-- The number of binary gates of a program is at most its number of gates. -/
theorem Program.cost_binaryCost_le (p : Program Boolean.signature n g) :
    p.cost Boolean.binaryCost ≤ g :=
  (p.cost_le_mul Boolean.binaryCost_le_one).trans_eq (one_mul g)

/-- In a De Morgan program, the number of inputs supporting a frontier of wires is at most the size
of the frontier plus the number of binary (AND/OR) gates in the program. -/
theorem Program.card_biUnion_wireSupport_le_cost_binaryCost
    (p : Program signature n g) (frontier : Finset (Wire n g)) :
    (frontier.biUnion p.wireSupport).card ≤ frontier.card + p.cost binaryCost :=
  p.card_biUnion_wireSupport_le_cost binaryCost arity_le_one_add_binaryCost frontier

/-- A De Morgan circuit with `m` outputs has at most `m + c.program.cost binaryCost` supporting
inputs, since only binary AND and OR gates increase the number of reachable inputs. -/
theorem Circuit.card_inputSupport_le_cost_binaryCost (c : Circuit signature n m) :
    c.inputSupport.card ≤ m + c.program.cost binaryCost :=
  c.card_inputSupport_le_cost binaryCost arity_le_one_add_binaryCost

/-- If a De Morgan circuit computes `target` and every coordinate in `selected` is essential to
`target`, then `selected.card ≤ m + c.program.cost binaryCost`. -/
theorem Circuit.essential_le_cost_binaryCost (c : Circuit signature n m)
    {target : (Fin n → Bool) → Fin m → Bool} {selected : Finset (Fin n)}
    (hc : c.Computes interpretation target) (h : ∀ k ∈ selected, EssentialAt target k) :
    selected.card ≤ m + c.program.cost binaryCost :=
  (Finset.card_le_card fun k hk => (h k hk).mem_support hc.dependsOn).trans
    c.card_inputSupport_le_cost_binaryCost

/-- A De Morgan program has `binaryCost` equal to its gate count `g` if and only if every gate in
the program is a binary AND or OR gate. -/
theorem Program.cost_binaryCost_eq_iff_forall_isBinary {p : Program signature n g} :
    p.cost binaryCost = g ↔ ∀ k : Fin g, (p.lines k).op.IsBinary := by
  induction p with
  | empty =>
    simp only [Program.cost_empty, true_iff]
    exact fun k => k.elim0
  | @gate g p line ih =>
    rw [Program.cost_gate]
    have hp := p.cost_binaryCost_le
    have hline := binaryCost_le_one line.op
    constructor
    · intro h k
      have hp_eq : p.cost binaryCost = g := by omega
      have hline_eq : binaryCost line.op = 1 := by omega
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Program.lines_gate_last, Line.mapWires_op]
        rw [binaryCost_eq_ite] at hline_eq
        split_ifs at hline_eq with hb
        exact hb
      · rw [Program.lines_gate_castSucc, Line.mapWires_op]
        exact ih.mp hp_eq j
    · intro h
      have hp_eq : p.cost binaryCost = g := ih.mpr fun j => by
        simpa [Program.lines_gate_castSucc, Line.mapWires_op] using h j.castSucc
      have hbin : line.op.IsBinary := by
        simpa [Program.lines_gate_last, Line.mapWires_op] using h (Fin.last g)
      have hline_eq : binaryCost line.op = 1 := by
        simp [binaryCost_eq_ite, hbin]
      omega

/-- In a one-output De Morgan circuit whose input support has size at least `n`, if `c.size + 1 ≤ n`
then `c` has size `n - 1`, binary cost `n - 1`, and every gate of `c` is a binary AND or OR gate. -/
theorem Circuit.cost_binaryCost_eq_size_of_size_le {c : Circuit signature n 1}
    (hsupp : n ≤ c.inputSupport.card) (hsize : c.size + 1 ≤ n) :
    c.program.cost binaryCost = c.size ∧ c.size = n - 1 ∧
      ∀ k : Fin c.size, (c.program.lines k).op.IsBinary := by
  have hbin := c.card_inputSupport_le_cost_binaryCost
  have hle := c.program.cost_binaryCost_le
  have hcost_eq : c.program.cost binaryCost = c.size := by omega
  exact ⟨hcost_eq, by omega, Program.cost_binaryCost_eq_iff_forall_isBinary.mp hcost_eq⟩

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Basic; normalized SHA-256 73d5aca302467c344f583caf9adccaa18e0acb601bce58a0c34bd844fac971b1. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Monotone circuits

The monotone basis has the Boolean constants, binary conjunction and binary disjunction: the De
Morgan basis (`Cslib.Circuits.Boolean.signature`) without negation. Each of its operations is
monotone (`interpretation_mono`), and so is every function computed by a monotone circuit. The
depth of monotone formulas charges AND and OR gates and lets constants be free (`binaryCost`), as
for De Morgan formulas, and the monotone basis maps into the De Morgan basis (`toDeMorgan`)
keeping meanings and these costs (`binaryCost_toDeMorgan`).

## Main definitions

* `Cslib.Circuits.Monotone.Op`, `Cslib.Circuits.Monotone.signature`,
  `Cslib.Circuits.Monotone.interpretation`.
* `Cslib.Circuits.Monotone.binaryCost`: the cost function charging one for each AND and OR gate.
* `Cslib.Circuits.Monotone.andCost`: the cost function charging only AND gates.
* `Cslib.Circuits.Monotone.orCost`: the cost function charging only OR gates.
* `Cslib.Circuits.Monotone.toDeMorgan`: the monotone basis inside the De Morgan basis.

## Main results

* `Cslib.Circuits.Monotone.arity_le_two`: the monotone basis has fan-in at most two.
* `Cslib.Circuits.Monotone.interpretation_mono`: the operations are monotone.
* `Cslib.Circuits.Monotone.Program.trace_mono`, `Cslib.Circuits.Monotone.Circuit.eval_mono`:
  wire traces and circuit outputs are monotone in the input vector.
* `Cslib.Circuits.Monotone.Program.cost_andCost_add_cost_orCost`,
  `Cslib.Circuits.Monotone.Circuit.cost_binaryCost_le_size`: AND/OR cost partition and size bound.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/


namespace Cslib.Circuits.Monotone

/-- Operations of the monotone basis. -/
inductive Op where
  /-- A Boolean constant. -/
  | const (b : Bool)
  /-- Binary conjunction. -/
  | and
  /-- Binary disjunction. -/
  | or
  deriving DecidableEq

/-- Finite enumeration of the monotone basis operations `Op`. -/
instance : Fintype Op :=
  ⟨{.const false, .const true, .and, .or}, fun op => by rcases op with (_ | _) | _ | _ <;> simp⟩

/-- The monotone signature: constants, binary conjunction and binary disjunction. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .const _ => 0
    | .and | .or => 2

/-- The monotone basis has fan-in at most two. -/
theorem arity_le_two (op : Op) : signature.Arity op ≤ 2 := by
  cases op <;> simp

/-- The Boolean interpretation of the monotone basis. -/
def interpretation : Interpretation signature Bool
  | .const b, _ => b
  | .and, x => x 0 && x 1
  | .or, x => x 0 || x 1

/-- Under `interpretation`, `.const b` evaluates to `b`. -/
@[simp] theorem interpretation_const (b : Bool) (x : Fin 0 → Bool) :
    interpretation (.const b) x = b := rfl

/-- Under `interpretation`, `.and` evaluates to `x 0 && x 1`. -/
@[simp] theorem interpretation_and (x : Fin 2 → Bool) : interpretation .and x = (x 0 && x 1) :=
  rfl

/-- Under `interpretation`, `.or` evaluates to `x 0 || x 1`. -/
@[simp] theorem interpretation_or (x : Fin 2 → Bool) : interpretation .or x = (x 0 || x 1) :=
  rfl

/-- The operations of the monotone basis are monotone. -/
theorem interpretation_mono (op : Op) {x y : Fin (signature.Arity op) → Bool}
    (h : ∀ i, x i ≤ y i) : interpretation op x ≤ interpretation op y := by
  cases op with
  | const b => exact Bool.le_refl b
  | and | or =>
    have h0 := h 0
    have h1 := h 1
    revert h0 h1
    simp only [interpretation]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide

/-- The cost function charging one for each AND and OR gate and nothing for constants, the
monotone counterpart of `Boolean.binaryCost` (`binaryCost_toDeMorgan`). -/
def binaryCost : Op → ℕ
  | .and | .or => 1
  | .const _ => 0

/-- An AND gate costs one level. -/
@[simp] theorem binaryCost_and : binaryCost .and = 1 :=
  rfl

/-- An OR gate costs one level. -/
@[simp] theorem binaryCost_or : binaryCost .or = 1 :=
  rfl

/-- Constants are free. -/
@[simp] theorem binaryCost_const (b : Bool) : binaryCost (.const b) = 0 :=
  rfl

/-- Count AND gates, with constants and OR gates free. -/
def andCost : Op → ℕ
  | .and => 1
  | _ => 0

/-- An AND gate has `andCost` equal to `1`. -/
@[simp] theorem andCost_and : andCost .and = 1 := rfl

/-- An OR gate has `andCost` equal to `0`. -/
@[simp] theorem andCost_or : andCost .or = 0 := rfl

/-- A constant gate has `andCost` equal to `0`. -/
@[simp] theorem andCost_const (b : Bool) : andCost (.const b) = 0 := rfl

/-- Count OR gates, with constants and AND gates free. -/
def orCost : Op → ℕ
  | .or => 1
  | _ => 0

/-- An OR gate has `orCost` equal to `1`. -/
@[simp] theorem orCost_or : orCost .or = 1 := rfl

/-- An AND gate has `orCost` equal to `0`. -/
@[simp] theorem orCost_and : orCost .and = 0 := rfl

/-- A constant gate has `orCost` equal to `0`. -/
@[simp] theorem orCost_const (b : Bool) : orCost (.const b) = 0 := rfl

/-- `andCost` and `orCost` partition `binaryCost`. -/
theorem andCost_add_orCost (op : Op) : andCost op + orCost op = binaryCost op := by
  cases op <;> rfl

/-- Every operation in the monotone basis has `binaryCost` at most `1`. -/
theorem binaryCost_le_one (op : Op) : binaryCost op ≤ 1 := by
  cases op <;> simp [binaryCost]

/-- For any monotone program, `andCost` plus `orCost` equals `binaryCost`. -/
theorem Program.cost_andCost_add_cost_orCost {n g : ℕ} (P : Program signature n g) :
    P.cost andCost + P.cost orCost = P.cost binaryCost := by
  rw [Program.cost_eq_sum, Program.cost_eq_sum, Program.cost_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => andCost_add_orCost (P.lines k).op

/-- Every monotone program has `binaryCost` at most its gate count. -/
theorem Program.cost_binaryCost_le {n g : ℕ} (P : Program signature n g) :
    P.cost binaryCost ≤ g := by
  simpa using P.cost_le_mul binaryCost_le_one

/-- For any monotone circuit, `andCost` plus `orCost` equals `binaryCost`. -/
theorem Circuit.cost_andCost_add_cost_orCost {n o : ℕ} (C : Circuit signature n o) :
    C.program.cost andCost + C.program.cost orCost = C.program.cost binaryCost :=
  Program.cost_andCost_add_cost_orCost C.program

/-- Every monotone circuit has `binaryCost` at most its size. -/
theorem Circuit.cost_binaryCost_le_size {n o : ℕ} (C : Circuit signature n o) :
    C.program.cost binaryCost ≤ C.size :=
  Program.cost_binaryCost_le C.program

/-- Every wire trace of a monotone program is monotone in the Boolean input vector. -/
theorem Program.trace_mono {n g : ℕ} (P : Program signature n g) {x y : Fin n → Bool}
    (h : x ≤ y) (w : Wire n g) :
    P.trace interpretation x w ≤ P.trace interpretation y w :=
  P.trace_rel (· ≤ ·) h (fun _ _ _ hab => interpretation_mono _ hab) w

/-- Every output of a monotone circuit is monotone in the Boolean input vector. -/
theorem Circuit.eval_mono {n o : ℕ} (C : Circuit signature n o) :
    Monotone (C.eval interpretation) :=
  fun _ _ h out => Program.trace_mono C.program h (C.outputs out)

/-! ### The monotone basis inside the De Morgan basis -/

/-- The monotone basis is the De Morgan basis without negation. -/
def toDeMorgan : signature.Hom Boolean.signature where
  toFun
    | .const b => .const b
    | .and => .and
    | .or => .or
  arity_eq op := by cases op <;> rfl

/-- `toDeMorgan` maps `.const b` to `.const b`. -/
@[simp] theorem toDeMorgan_const (b : Bool) : toDeMorgan (.const b) = .const b :=
  rfl

/-- `toDeMorgan` maps `.and` to `.and`. -/
@[simp] theorem toDeMorgan_and : toDeMorgan .and = .and :=
  rfl

/-- `toDeMorgan` maps `.or` to `.or`. -/
@[simp] theorem toDeMorgan_or : toDeMorgan .or = .or :=
  rfl

/-- The monotone operations mean what their De Morgan images mean. -/
instance : toDeMorgan.Preserves interpretation Boolean.interpretation :=
  ⟨fun op _ => by cases op <;> rfl⟩

/-- The De Morgan image of an operation costs what it costs in the monotone basis. -/
@[simp] theorem binaryCost_toDeMorgan (op : Op) :
    Boolean.binaryCost (toDeMorgan op) = binaryCost op := by
  cases op <;> rfl

/-- The monotone operations embed injectively into the De Morgan basis. -/
theorem toDeMorgan_injective : Function.Injective toDeMorgan := by
  intro a b h
  rcases a with (_ | _) | _ | _ <;> rcases b with (_ | _) | _ | _ <;> first | rfl | cases h


end Cslib.Circuits.Monotone

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Clique.Essential; normalized SHA-256 51583bc0766b53b5f962421d112a236ba0ea23371777cd8b4290bcfe8867c9f9. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Every edge is essential to the clique function

For `2 ≤ k ≤ n`, every edge is essential to every Boolean function separating the graphs with a
`k`-clique from the `(k - 1)`-colourable graphs (`Cslib.Circuits.Clique.Separates.essentialAt`).
Colour a `k`-set through the edge injectively, except that the two endpoints share a colour: the
complete multipartite graph of that colouring is `(k - 1)`-colourable, and adding the edge completes
the `k`-clique on the set. In particular the `k`-clique function depends on every edge
(`essentialAt_clique`). A monotone circuit has fan-in at most two, so a separating one has at least
`n.choose 2 - 1` gates (`edgeCount_le_succ_size_of_separates`, `edgeCount_le_succ_size`). This
settles small clique sizes, where the method of approximations says nothing.

It also records that monotone circuits compute the clique function at all, as the disjunction over
the `k`-sets of the conjunction of their edges (`exists_computes_clique`), so that the lower bounds
for it are not vacuous.

## Main results

* `Cslib.Circuits.Monotone.exists_computes_clique`: some monotone circuit computes `k`-clique.
* `Cslib.Circuits.Clique.Separates.essentialAt`: every edge is essential to a function separating
  the graphs with a `k`-clique from the `(k - 1)`-colourable graphs.
* `Cslib.Circuits.Monotone.essentialAt_clique`: every edge is essential to `k`-clique.
* `Cslib.Circuits.Monotone.edgeCount_le_succ_size_of_separates`,
  `Cslib.Circuits.Monotone.edgeCount_le_two_pow_depth_of_separates`,
  `Cslib.Circuits.Monotone.edgeCount_le_succ_size`,
  `Cslib.Circuits.Monotone.edgeCount_le_two_pow_depth`: the resulting size and depth bounds, for
  separating circuits and for circuits computing `k`-clique.
-/

open Cslib.BitString.Graph

namespace Cslib.Circuits

open Finset

variable {n k : ℕ}

namespace Clique

/-- For `2 ≤ k ≤ n`, every edge is essential to a function separating the graphs with a `k`-clique
from the `(k - 1)`-colourable graphs. Choose a `k`-set `t` through the edge `{u, v}` and colour
`t \ {v}` injectively with `k - 1` colours, giving `v` (and every vertex outside `t`) the colour of
`u`. The complete multipartite graph of this colouring is `(k - 1)`-colourable, and adding the edge
`{u, v}` makes `t` a `k`-clique. -/
theorem Separates.essentialAt (hk : 2 ≤ k) (hkn : k ≤ n) {f : BooleanFunction (edgeCount n)}
    (hf : Separates k (k - 1) f) (i : Fin (edgeCount n)) : EssentialAt f i := by
  classical
  obtain ⟨⟨e, he⟩, rfl⟩ := (edgeEquiv n).surjective i
  induction e using Sym2.ind with | h u v => ?_
  have huv : u ≠ v := by simpa using he
  have hcard : (s(u, v) : Sym2 (Fin n)).toFinset.card ≤ k :=
    (Sym2.card_toFinset_of_not_isDiag _ he).trans_le hk
  obtain ⟨t, hut, -, ht⟩ := exists_subsuperset_card_eq (subset_univ _) hcard (by simpa using hkn)
  have hv : v ∈ t := hut (by simp)
  have hu : u ∈ t.erase v := mem_erase.2 ⟨huv, hut (by simp)⟩
  let ρ : Fin n → t.erase v := fun w => if h : w ∈ t.erase v then ⟨w, h⟩ else ⟨u, hu⟩
  let φ : t.erase v ≃ Fin (k - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_erase_of_mem hv, ht])
  let c : Fin n → Fin (k - 1) := fun w => φ (ρ w)
  -- Only the endpoints of `{u, v}` share a colour inside `t`.
  have hc : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → c a = c b → s(a, b) = s(u, v) := by
    have hρ (w : Fin n) (hw : w ∈ t) : (ρ w : Fin n) = if w = v then u else w := by grind
    intro a ha b hb hab hab'
    have h := congrArg Subtype.val (φ.injective hab')
    rw [hρ a ha, hρ b hb] at h
    split_ifs at h with ha' hb' hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha', ← h]
      exact Sym2.eq_swap
    · rw [hb', h]
    · exact absurd h hab
  have htrue : f (Function.update (ofColoring c) (edgeEquiv n ⟨s(u, v), he⟩) true) = true := by
    refine hf.1 _ (decide_eq_true ⟨t, ht, fun e' he' => ?_⟩)
    by_cases hee : e' = ⟨s(u, v), he⟩
    · rw [hee, Function.update_self]
    · rw [Function.update_of_ne ((edgeEquiv n).injective.ne hee)]
      simp only [ofColoring, Equiv.symm_apply_apply, decide_eq_true_iff]
      intro a ha b hb hab'
      by_contra hab
      refine hee (Subtype.ext ?_)
      rw [Sym2.mem_toFinset] at ha hb
      rw [(Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩]
      exact hc a (he' (Sym2.mem_toFinset.2 ha)) b (he' (Sym2.mem_toFinset.2 hb)) hab hab'
  refine ⟨ofColoring c, Function.update (ofColoring c) (edgeEquiv n ⟨s(u, v), he⟩) true,
    fun j hj => (Function.update_of_ne hj _ _).symm, ?_⟩
  rw [hf.ofColoring_eq_false c, htrue]
  exact Bool.false_ne_true

end Clique

namespace Monotone

open Clique

/-- Monotone programs have fan-in at most two. -/
theorem program_fanInAtMost_two {g : ℕ} (p : Program signature n g) : p.FanInAtMost 2 := by
  induction p with
  | empty => trivial
  | gate p line ih => exact ⟨ih, by cases line.op <;> simp⟩

private theorem fold_and_eq_true {ι : Type*} (t : Finset ι) (f : ι → Bool) :
    t.fold (· && ·) true f = true ↔ ∀ i ∈ t, f i = true := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.fold_insert hi, ih]

private theorem fold_or_eq_true {ι : Type*} (t : Finset ι) (f : ι → Bool) :
    t.fold (· || ·) false f = true ↔ ∃ i ∈ t, f i = true := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.fold_insert hi, ih]

/-- **Monotone circuits compute cliques**: the disjunction over the `k`-sets of the conjunction
of their edges. -/
theorem exists_computes_clique (n k : ℕ) :
    ∃ C : Circuit signature (edgeCount n) 1, C.Computes interpretation (single (clique n k)) := by
  classical
  have hand (f g : BooleanFunction (edgeCount n)) :
      Synthesis interpretation {f, g} {fun x => f x && g x} 1 := by
    simpa [interpretation] using Synthesis.gate (I := interpretation) (s := {f, g}) Op.and
      (fun i => if (i : ℕ) = 0 then f else g) fun i => by split <;> simp
  have hor (f g : BooleanFunction (edgeCount n)) :
      Synthesis interpretation {f, g} {fun x => f x || g x} 1 := by
    simpa [interpretation] using Synthesis.gate (I := interpretation) (s := {f, g}) Op.or
      (fun i => if (i : ℕ) = 0 then f else g) fun i => by split <;> simp
  have hconst (b : Bool) : Synthesis interpretation (inputs (edgeCount n)) {fun _ => b} 1 := by
    simpa [interpretation] using Synthesis.nullary (I := interpretation)
      (s := inputs (edgeCount n)) (.const b) rfl
  have h := Synthesis.finset_fold (· || ·) 1 hor ((univ : Finset (Fin n)).powersetCard k)
    (f := fun t x => (univ.filter fun e : Edge n => e.val.toFinset ⊆ t).fold (· && ·) true
      fun e => x (edgeEquiv n e)) (hconst false) fun t _ =>
      Synthesis.finset_fold (· && ·) 1 hand _ (hconst true) fun e _ =>
        Synthesis.of_mem ⟨edgeEquiv n e, rfl⟩
  obtain ⟨C, hC, -⟩ := h.exists_circuit
  refine ⟨C, fun x => (hC x).trans (funext fun _ => ?_)⟩
  change (univ.powersetCard k).fold (· || ·) false (fun t =>
    (univ.filter fun e : Edge n => e.val.toFinset ⊆ t).fold (· && ·) true
      fun e => x (edgeEquiv n e)) = clique n k x
  rw [Bool.eq_iff_iff, fold_or_eq_true, clique, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, (mem_powersetCard.1 ht).2, fun e he =>
      (fold_and_eq_true _ _).1 h e (mem_filter.2 ⟨mem_univ _, he⟩)⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, mem_powersetCard.2 ⟨subset_univ _, ht⟩,
      (fold_and_eq_true _ _).2 fun e he => h e (mem_filter.1 he).2⟩

/-- The monotone circuit complexity of `k`-clique is finite. -/
theorem ecomplexity_clique_ne_top (n k : ℕ) :
    ecomplexity interpretation (single (clique n k)) ≠ ⊤ :=
  ecomplexity_ne_top_iff.2 (exists_computes_clique n k)

/-- For `2 ≤ k ≤ n`, every edge is essential to `k`-clique. -/
theorem essentialAt_clique (hk : 2 ≤ k) (hkn : k ≤ n) (i : Fin (edgeCount n)) :
    EssentialAt (single (clique n k)) i := by
  obtain ⟨x, y, hxy, hne⟩ := (separates_clique (r := k - 1) (by omega)).essentialAt hk hkn i
  exact ⟨x, y, hxy, fun h => hne (by simpa using congrFun h 0)⟩

/-- Every edge is essential to the output of a circuit separating the graphs with a `k`-clique from
the `(k - 1)`-colourable graphs. -/
private theorem essentialAt_eval_of_separates (hk : 2 ≤ k) (hkn : k ≤ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) (i : Fin (edgeCount n)) :
    EssentialAt (C.eval interpretation) i := by
  obtain ⟨x, y, hxy, hne⟩ := hC.essentialAt hk hkn i
  exact ⟨x, y, hxy, fun h => hne (congrFun h 0)⟩

/-- For `2 ≤ k ≤ n`, a monotone circuit separating the graphs with a `k`-clique from the
`(k - 1)`-colourable graphs has at least `n.choose 2 - 1` gates. -/
theorem edgeCount_le_succ_size_of_separates (hk : 2 ≤ k) (hkn : k ≤ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) : edgeCount n ≤ 1 + C.size := by
  simpa using C.essential_le_size (target := C.eval interpretation) (fun _ => rfl)
    (selected := univ) (fun i _ => essentialAt_eval_of_separates hk hkn hC i)
    (program_fanInAtMost_two C.program)

/-- For `2 ≤ k ≤ n`, a monotone circuit separating the graphs with a `k`-clique from the
`(k - 1)`-colourable graphs has depth at least `log₂ C(n, 2)`. -/
theorem edgeCount_le_two_pow_depth_of_separates (hk : 2 ≤ k) (hkn : k ≤ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) :
    edgeCount n ≤ 2 ^ C.depth := by
  simpa using C.essential_le_depth (target := C.eval interpretation) (fun _ => rfl)
    (selected := univ) (fun i _ => essentialAt_eval_of_separates hk hkn hC i)
    (program_fanInAtMost_two C.program)

/-- For `2 ≤ k ≤ n`, a monotone circuit computing `k`-clique has at least `n.choose 2 - 1`
gates. -/
theorem edgeCount_le_succ_size (hk : 2 ≤ k) (hkn : k ≤ n) {C : Circuit signature (edgeCount n) 1}
    (hC : C.Computes interpretation (single (clique n k))) : edgeCount n ≤ 1 + C.size := by
  simpa using C.essential_le_size hC (selected := univ) (fun i _ => essentialAt_clique hk hkn i)
    (program_fanInAtMost_two C.program)

/-- For `2 ≤ k ≤ n`, a monotone circuit computing `k`-clique has depth at least `log₂ C(n, 2)`. -/
theorem edgeCount_le_two_pow_depth (hk : 2 ≤ k) (hkn : k ≤ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : C.Computes interpretation (single (clique n k))) : edgeCount n ≤ 2 ^ C.depth := by
  simpa using C.essential_le_depth hC (selected := univ) (fun i _ => essentialAt_clique hk hkn i)
    (program_fanInAtMost_two C.program)

/-- There are at least `(n / 2) ^ 2` possible edges. -/
theorem sq_half_le_edgeCount (n : ℕ) : (n / 2) ^ 2 ≤ edgeCount n := by
  rw [edgeCount_eq_choose, Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
  have h := Nat.div_mul_le_self n 2
  set m := n / 2
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simp [hm]
  · nlinarith [Nat.sub_add_cancel (show 1 ≤ n by omega)]

end Monotone

end Cslib.Circuits

end

/- Source CslibFrontier.Computability.Circuit.Approximation; normalized SHA-256 571402e536fe693e28733708d402efd85fbefeb759c9a73b957d63b51bafb6c1. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# The approximation method

A *local approximation scheme* compares a circuit evaluated exactly with the same circuit evaluated
in an approximate interpretation, on a finite space of samples. It gives, for every gate, a finite
set of samples on which replacing the exact operation by the approximate one may go wrong, of
bounded size. Evaluating the circuit approximately, the approximate value of every wire is then
correct on every sample outside the union of the exception sets of the gates (`program_correct`),
and so a circuit computing a target fails on at most as many samples as the total cost of its
gates (`card_failures_le_cost`). Each gate is charged once, however often its value is reused.

Correctness is a relation between exact values, so that it can be one-sided, as in Razborov's
method of approximations for monotone circuits [Jukna, Chapter 9][Jukna2012].

## Main definitions

* `Cslib.Circuits.Approximation.Scheme`: a local approximation scheme.
* `Cslib.Circuits.Approximation.Scheme.programExceptions`: the exceptions of all gates.
* `Cslib.Circuits.Approximation.Scheme.failures`: the samples on which an approximate value is
  wrong.

## Main results

* `Cslib.Circuits.Approximation.Scheme.program_correct`: the approximate values are correct away
  from the exceptions.
* `Cslib.Circuits.Approximation.Scheme.card_failures_le_cost`: the number of failures is at most
  the total cost.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/


namespace Cslib.Circuits.Approximation

variable {σ : Signature} {U A Sample : Type*} {n : ℕ}

/-- A local approximation scheme for the exact interpretation `exact` by the approximate
interpretation `approx`, on samples `Sample`: `decode a s` reads an approximate value `a` on the
sample `s`, the exact circuit inputs on a sample are `exactInput s`, and the approximate ones are
`approxInput`. -/
structure Scheme (exact : Interpretation σ U) (approx : Interpretation σ A)
    (decode : A → Sample → U) (exactInput : Sample → Fin n → U) (approxInput : Fin n → A) where
  /-- Correctness of a decoded approximate value with respect to an exact value. -/
  relation : U → U → Prop
  relation_trans : ∀ {u v w}, relation u v → relation v w → relation u w
  /-- The exact operations preserve correctness. -/
  map_relation : ∀ op (u v : Fin (σ.Arity op) → U), (∀ i, relation (u i) (v i)) →
    relation (exact op u) (exact op v)
  /-- The number of exceptions charged to each operation. -/
  errorCost : σ.Op → ℕ
  /-- The samples on which applying an approximate operation to given arguments may go wrong. -/
  exceptions : ∀ op : σ.Op, (Fin (σ.Arity op) → A) → Finset Sample
  /-- The approximate inputs are correct on every sample. -/
  input_correct : ∀ s i, relation (exactInput s i) (decode (approxInput i) s)
  /-- An approximate operation is correct away from its exceptions. -/
  gate_correct : ∀ op (a : Fin (σ.Arity op) → A) s, s ∉ exceptions op a →
    relation (exact op fun i => decode (a i) s) (decode (approx op a) s)
  exceptions_card_le : ∀ op a, (exceptions op a).card ≤ errorCost op

namespace Scheme

variable {exact : Interpretation σ U} {approx : Interpretation σ A} {decode : A → Sample → U}
  {exactInput : Sample → Fin n → U} {approxInput : Fin n → A} [DecidableEq Sample]
  (S : Scheme exact approx decode exactInput approxInput)

/-- The exceptions of all gates of a program, applied to their approximate arguments. -/
def programExceptions : ∀ {g : ℕ}, Program σ n g → Finset Sample
  | _, .empty => ∅
  | _, .gate p line =>
    programExceptions p ∪ S.exceptions line.op (p.trace approx approxInput ∘ line.wires)

/-- The empty program has no gate exceptions. -/
@[simp] theorem programExceptions_empty :
    S.programExceptions (Program.empty : Program σ n 0) = ∅ := rfl

/-- Appending a gate adds its exceptions on its approximate wire values to those of the prefix. -/
@[simp] theorem programExceptions_gate {g : ℕ} (p : Program σ n g) (line : Line σ n g) :
    S.programExceptions (p.gate line) =
      S.programExceptions p ∪ S.exceptions line.op (p.trace approx approxInput ∘ line.wires) :=
  rfl

/-- There are at most as many exceptions as the total cost of the gates. -/
theorem card_programExceptions_le {g : ℕ} (p : Program σ n g) :
    (S.programExceptions p).card ≤ p.cost S.errorCost := by
  induction p with
  | empty => simp
  | gate p line ih =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (S.exceptions_card_le _ _))

/-- Away from the exceptions, the approximate value of every wire is correct. -/
theorem program_correct {g : ℕ} (p : Program σ n g) {s : Sample}
    (hs : s ∉ S.programExceptions p) :
    ∀ w : Wire n g, S.relation (p.trace exact (exactInput s) w)
      (decode (p.trace approx approxInput w) s) := by
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => exact S.input_correct s i
    | gate i => exact i.elim0
  | @gate g p line ih =>
    simp only [programExceptions_gate, Finset.mem_union, not_or] at hs
    intro w
    induction w using Wire.lastCases with
    | last =>
      change S.relation ((p.gate line).eval exact (exactInput s) (Fin.last g))
        (decode ((p.gate line).eval approx approxInput (Fin.last g)) s)
      rw [Program.eval_gate_last, Program.eval_gate_last]
      exact S.relation_trans (S.map_relation line.op _ _ fun i => ih hs.1 (line.wires i))
        (S.gate_correct line.op _ s hs.2)
    | castSucc w => simpa only [Program.trace_gate_castSucc] using ih hs.1 w

/-- Away from the exceptions, every output of a circuit is correct. -/
theorem circuit_correct {m : ℕ} (C : Circuit σ n m) (o : Fin m) {s : Sample}
    (hs : s ∉ S.programExceptions C.program) :
    S.relation (C.eval exact (exactInput s) o) (decode (C.eval approx approxInput o) s) :=
  S.program_correct C.program hs (C.outputs o)

end Scheme

namespace Scheme

variable {exact : Interpretation σ U} {approx : Interpretation σ A} {decode : A → Sample → U}
  {exactInput : Sample → Fin n → U} {approxInput : Fin n → A}
  (S : Scheme exact approx decode exactInput approxInput) [DecidableRel S.relation]

/-- The samples of `samples` on which the approximate value `a` is not correct for `target`. -/
def failures (samples : Finset Sample) (a : A) (target : Sample → U) : Finset Sample :=
  samples.filter fun s => ¬S.relation (target s) (decode a s)

/-- A sample is a failure when it belongs to `samples` and the decoded approximate value is not
related to the target value. -/
@[simp] theorem mem_failures {samples : Finset Sample} {a : A} {target : Sample → U}
    {s : Sample} : s ∈ S.failures samples a target ↔ s ∈ samples ∧
      ¬S.relation (target s) (decode a s) := by
  simp [failures]

/-- A circuit computing `target` exactly on the samples fails, approximately, only on
exceptions. -/
theorem failures_subset_programExceptions [DecidableEq Sample] (samples : Finset Sample)
    (C : Circuit σ n 1) {target : Sample → U}
    (hC : ∀ s ∈ samples, C.eval exact (exactInput s) 0 = target s) :
    S.failures samples (C.eval approx approxInput 0) target ⊆
      S.programExceptions C.program := fun s hs => by
  by_contra h
  obtain ⟨hs, hfail⟩ := (S.mem_failures).1 hs
  exact hfail (hC s hs ▸ S.circuit_correct C 0 h)

/-- **The approximation method.** A circuit computing `target` exactly on the samples fails,
approximately, on at most as many of them as the total cost of its gates. -/
theorem card_failures_le_cost (samples : Finset Sample) (C : Circuit σ n 1) {target : Sample → U}
    (hC : ∀ s ∈ samples, C.eval exact (exactInput s) 0 = target s) :
    (S.failures samples (C.eval approx approxInput 0) target).card ≤
      C.program.cost S.errorCost := by
  classical
  exact (Finset.card_le_card (S.failures_subset_programExceptions samples C hC)).trans
    (S.card_programExceptions_le C.program)

end Scheme

end Cslib.Circuits.Approximation

end

/- Source CslibFrontier.Foundations.Combinatorics.Sunflower; normalized SHA-256 0080cf6125aecb30469ce52252b2e2893e3392f7f982a121aa4b0caa10a57652. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# The sunflower lemma

A family of sets is a *sunflower* with core `K` when every member contains `K` and any two distinct
members intersect in `K`. The Erdős–Rado sunflower lemma says that a family of more than
`(p - 1) ^ w * w!` sets, each of at most `w` elements, contains a sunflower with `p` petals
[Erdős and Rado][ErdosRado1960].

The proof takes a maximal subfamily of pairwise disjoint sets. If it has `p` members, it is a
sunflower with empty core. Otherwise its union is small and meets every nonempty set of the family,
so some point lies in many sets; removing that point from them and applying the lemma for size
`w - 1` gives a sunflower, and putting the point back gives one for the family.

## Main definitions

* `Cslib.IsSunflower`, `Cslib.ContainsSunflower`.
* `Cslib.sunflowerBound`: `(p - 1) ^ w * w!`.

## Main results

* `Cslib.containsSunflower_of_forall_card_le`: the sunflower lemma.

## References

* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
-/


namespace Cslib

open Finset

variable {α : Type*} [DecidableEq α]

/-- `S` is a sunflower with core `K`: every member of `S` contains `K`, and any two distinct
members of `S` intersect in `K`. -/
def IsSunflower (S : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ s ∈ S, K ⊆ s) ∧ (S : Set (Finset α)).Pairwise fun s t => s ∩ t = K

/-- `F` contains a sunflower with `p` petals. -/
def ContainsSunflower (p : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ S ⊆ F, S.card = p ∧ ∃ K, IsSunflower S K

/-- The bound of the sunflower lemma for sets of size at most `w`: `(p - 1) ^ w * w!`. -/
def sunflowerBound (p w : ℕ) : ℕ := (p - 1) ^ w * w.factorial

/-- The sunflower bound is positive when `2 ≤ p`. -/
theorem sunflowerBound_pos {p : ℕ} (hp : 2 ≤ p) (w : ℕ) : 0 < sunflowerBound p w :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos w)

/-- A subfamily of a sunflower with core `K` is a sunflower with core `K`. -/
theorem IsSunflower.mono {S T : Finset (Finset α)} {K : Finset α} (h : IsSunflower T K)
    (hST : S ⊆ T) : IsSunflower S K :=
  ⟨fun s hs => h.1 s (hST hs), h.2.mono (coe_subset.2 hST)⟩

/-- The core of a sunflower is contained in every petal. -/
theorem IsSunflower.subset_of_mem {S : Finset (Finset α)} {K s : Finset α} (h : IsSunflower S K)
    (hs : s ∈ S) : K ⊆ s :=
  h.1 s hs

/-- Pairwise disjoint sets form a sunflower with empty core. -/
theorem isSunflower_empty_of_pairwise_disjoint {S : Finset (Finset α)}
    (h : (S : Set (Finset α)).Pairwise Disjoint) : IsSunflower S ∅ :=
  ⟨fun _ _ => empty_subset _, h.mono' fun _ _ hd => disjoint_iff_inter_eq_empty.1 hd⟩

/-- Adding a point to every member and to the core of a sunflower gives a sunflower. -/
theorem IsSunflower.image_insert {S : Finset (Finset α)} {K : Finset α} (h : IsSunflower S K)
    (x : α) : IsSunflower (S.image (insert x)) (insert x K) := by
  refine ⟨forall_mem_image.2 fun s hs => insert_subset_insert x (h.subset_of_mem hs), ?_⟩
  rintro _ hs' _ ht' hne
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
  obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
  rw [← insert_inter_distrib, h.2 hs ht (ne_of_apply_ne _ hne)]

private theorem containsSunflower_aux {p : ℕ} (hp : 2 ≤ p) :
    ∀ (w : ℕ) (F : Finset (Finset α)), (∀ s ∈ F, s.card ≤ w) →
      sunflowerBound p w < F.card → ContainsSunflower p F
  | 0, F, hF, hlarge => by
    have : F ⊆ {∅} := fun s hs => mem_singleton.2 (card_eq_zero.1 (Nat.le_zero.1 (hF s hs)))
    have := card_le_card this
    simp only [sunflowerBound, pow_zero, Nat.factorial_zero, mul_one, card_singleton]
      at hlarge this
    omega
  | w + 1, F, hF, hlarge => by
    classical
    -- A maximal subfamily of pairwise disjoint sets.
    obtain ⟨D, hDmax⟩ := (F.powerset.filter fun D : Finset (Finset α) =>
      (D : Set (Finset α)).Pairwise Disjoint).exists_maximal ⟨∅, by simp⟩
    have hDF : D ⊆ F := mem_powerset.1 (mem_filter.1 hDmax.1).1
    have hD : (D : Set (Finset α)).Pairwise Disjoint := (mem_filter.1 hDmax.1).2
    have hmax : ∀ E ⊆ F, (E : Set (Finset α)).Pairwise Disjoint → D ⊆ E → E ⊆ D :=
      fun E hE hEd hDE => hDmax.2 (mem_filter.2 ⟨mem_powerset.2 hE, hEd⟩) hDE
    by_cases hpD : p ≤ D.card
    · obtain ⟨S, hSD, hS⟩ := exists_subset_card_eq hpD
      exact ⟨S, hSD.trans hDF, hS, ∅, isSunflower_empty_of_pairwise_disjoint (hD.mono hSD)⟩
    -- A set disjoint from the nonempty sets of `D` is in `D`.
    set U := (D.erase ∅).biUnion id
    have hmemD : ∀ s ∈ F, Disjoint s U → s ∈ D := by
      intro s hs hdisj
      by_contra hsD
      refine hsD (hmax (insert s D) (insert_subset hs hDF) ?_ (subset_insert s D)
        (mem_insert_self s D))
      rw [coe_insert]
      refine hD.insert fun t ht _ => ?_
      by_cases ht0 : t = ∅
      · subst ht0
        exact ⟨disjoint_empty_right s, disjoint_empty_left s⟩
      · have := hdisj.mono_right (subset_biUnion_of_mem id (mem_erase.2 ⟨ht0, ht⟩))
        exact ⟨this, this.symm⟩
    -- So every nonempty set of `F` meets `U`, which is small.
    have hmeet : ∀ s ∈ F, s ≠ ∅ → ∃ x ∈ U, x ∈ s := by
      intro s hs hne
      by_contra! h
      have hdisj : Disjoint s U := disjoint_left.2 fun x hxs hxU => h x hxU hxs
      exact hne (disjoint_self.1 (hdisj.mono_right
        (subset_biUnion_of_mem id (mem_erase.2 ⟨hne, hmemD s hs hdisj⟩))))
    have hU : U.card ≤ (D.erase ∅).card * (w + 1) :=
      card_biUnion_le_card_mul _ _ _ fun s hs => hF s (hDF (mem_of_mem_erase hs))
    -- Some point of `U` lies in more than `sunflowerBound p w` sets of `F`.
    set B := sunflowerBound p w
    have hB : 1 ≤ B := sunflowerBound_pos hp w
    obtain ⟨x, -, hx⟩ : ∃ x ∈ U, B < (F.filter (x ∈ ·)).card := by
      by_contra! h
      have hcover : F ⊆ F.filter (· = ∅) ∪ U.biUnion fun x => F.filter (x ∈ ·) := fun s hs => by
        by_cases hs0 : s = ∅
        · exact mem_union_left _ (mem_filter.2 ⟨hs, hs0⟩)
        · obtain ⟨x, hxU, hxs⟩ := hmeet s hs hs0
          exact mem_union_right _ (mem_biUnion.2 ⟨x, hxU, mem_filter.2 ⟨hs, hxs⟩⟩)
      have hF' : F.card ≤ (F.filter (· = ∅)).card + U.card * B :=
        (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left
          ((card_biUnion_le.trans (sum_le_card_nsmul _ _ _ h)).trans_eq (smul_eq_mul _ _)) _))
      have hUB : U.card * B ≤ (D.erase ∅).card * ((w + 1) * B) :=
        (Nat.mul_le_mul_right B hU).trans_eq (Nat.mul_assoc _ _ _)
      have hsucc : sunflowerBound p (w + 1) = (p - 1) * ((w + 1) * B) := by
        simp only [B, sunflowerBound, pow_succ, Nat.factorial_succ]
        ring
      -- The empty set, if present, lies in `D`, so at most `p - 1` sets are counted here.
      have hed : (F.filter (· = ∅)).card + (D.erase ∅).card ≤ p - 1 := by
        by_cases hE : ∅ ∈ F
        · rw [card_erase_of_mem (hmemD ∅ hE (disjoint_empty_left _))]
          simp only [filter_eq' F ∅, hE, ↓reduceIte, card_singleton]
          omega
        · simp only [filter_eq' F ∅, hE, ↓reduceIte, card_empty, zero_add]
          exact card_erase_le.trans (by omega)
      have h1 := Nat.mul_le_mul_right ((w + 1) * B) hed
      rw [Nat.add_mul] at h1
      have h2 := Nat.le_mul_of_pos_right (F.filter (· = ∅)).card
        (Nat.mul_pos w.succ_pos hB : 0 < (w + 1) * B)
      omega
    -- Remove `x`, apply the lemma for size `w`, and put `x` back.
    set G := F.filter (x ∈ ·)
    have hinj : Set.InjOn (fun s : Finset α => s.erase x) G := fun s hs t ht hst => by
      rw [← insert_erase (mem_filter.1 hs).2, ← insert_erase (mem_filter.1 ht).2]
      exact congrArg (insert x) hst
    obtain ⟨S, hSG, hS, K, hSK⟩ := containsSunflower_aux hp w (G.image (·.erase x))
      (forall_mem_image.2 fun t ht => by
        rw [card_erase_of_mem (mem_filter.1 ht).2]
        have := hF t (mem_filter.1 ht).1
        omega)
      (by rwa [card_image_of_injOn hinj])
    have hxS : ∀ s ∈ S, x ∉ s := fun s hs => by
      obtain ⟨t, -, rfl⟩ := mem_image.1 (hSG hs)
      exact notMem_erase x t
    refine ⟨S.image (insert x), forall_mem_image.2 fun s hs => ?_, ?_, insert x K,
      hSK.image_insert x⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 (hSG hs)
      simpa only [insert_erase (mem_filter.1 ht).2] using (mem_filter.1 ht).1
    · rw [card_image_of_injOn fun s hs t ht hst => by
        rw [← erase_insert (hxS s hs), ← erase_insert (hxS t ht)]
        exact congrArg (·.erase x) hst, hS]

/-- **The sunflower lemma** [Erdős and Rado][ErdosRado1960]. A family of more than
`(p - 1) ^ w * w!` sets of at most `w` elements contains a sunflower with `p` petals. -/
theorem containsSunflower_of_forall_card_le (p w : ℕ) (F : Finset (Finset α))
    (hF : ∀ s ∈ F, s.card ≤ w) (hlarge : sunflowerBound p w < F.card) :
    ContainsSunflower p F := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · -- At most one petal: any `p` sets with empty core will do.
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show p ≤ F.card by omega)
    exact ⟨S, hS, hcard, ∅, ⟨fun _ _ => empty_subset _, fun s hs t ht hne =>
      absurd (card_le_one.1 (show S.card ≤ 1 by omega) s hs t ht) hne⟩⟩
  exact containsSunflower_aux hp w F hF hlarge

end Cslib

end

/- Source Cslib.Foundations.Data.List.IsChainFromTo; normalized SHA-256 d71cca0f72db545d7a53c005716f7433ca2f79d7edbfd4f169b7161480da200b. -/
section

/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Thomas Waring
-/



/-! # Chains with a designated start and end

This file defines `List.IsChainFromTo`, a variant of `List.IsChain` that also fixes the first and
last element of the chain. Such a chain is an explicit witness for the fact that its end point is
reachable from its start point, and its length bounds the number of steps that are needed.

## Main definitions

* `List.IsChainFromTo r chain a b`: `chain` is a non-empty list whose adjacent elements are related
  by `r`, whose first element is `a` and whose last element is `b`.

## Main results

* `List.IsChainFromTo.reflTransGen`: the start and the end of a chain are related by
  `Relation.ReflTransGen`.
* `List.IsChainFromTo.head_induction_on`: induction on a chain, peeling off elements at the start.
* `List.IsChainFromTo.exists_length_lt_of_not_nodup`: a chain with duplicates can always be
  shortened.
* `List.IsChainFromTo.exists_nodup`: iterating the above yields a chain without duplicates.
-/


namespace List

variable {α : Type*} {r : α → α → Prop} {chain : List α} {a b c : α}

/-- A "chain from to" is a list of elements where adjacent elements relate to each other
(cf. `List.IsChain`) and start and end with specific elements. -/
structure IsChainFromTo {α : Type*} (r : α → α → Prop) (chain : List α) (a b : α) : Prop where
  isChain : chain.IsChain r
  ne_nil : chain ≠ []
  head_eq : chain.head ne_nil = a
  getLast_eq : chain.getLast ne_nil = b

attribute [scoped grind →] IsChainFromTo.head_eq IsChainFromTo.getLast_eq

/-- A chain has at least one element. -/
@[scoped grind →]
lemma IsChainFromTo.length_pos (hc : chain.IsChainFromTo r a b) : 0 < chain.length :=
  List.length_pos_iff.mpr hc.ne_nil

/-- The first element of an `r`-chain from `a` to `b` is `a`. -/
@[scoped grind →]
lemma IsChainFromTo.getElem_zero (hc : chain.IsChainFromTo r a b) :
    chain[0]'hc.length_pos = a := by
  rw [List.getElem_zero]
  exact hc.head_eq

/-- The last element of an `r`-chain from `a` to `b` is `b`. -/
@[scoped grind →]
lemma IsChainFromTo.getElem_length_sub_one (hc : chain.IsChainFromTo r a b) :
    chain[chain.length - 1]'(by have := hc.length_pos; lia) = b := by
  rw [List.getElem_length_sub_one_eq_getLast]
  exact hc.getLast_eq

/-- The start and the end of an `r`-chain are reflexively-transitively related by `r`. -/
theorem IsChainFromTo.reflTransGen (hc : chain.IsChainFromTo r a b) :
    Relation.ReflTransGen r a b := by
  simpa [hc.head_eq, hc.getLast_eq] using
    List.relationReflTransGen_of_exists_isChain chain hc.isChain hc.ne_nil

/-- Create a `List.IsChainFromTo` from a non-empty `List.IsChain`. -/
theorem IsChain.isChainFromTo_of_ne_nil
    {chain : List α} (hc : chain.IsChain r) (h_ne_nil : chain ≠ []) :
    List.IsChainFromTo r chain (chain.head h_ne_nil) (chain.getLast h_ne_nil) :=
  ⟨hc, h_ne_nil, rfl, rfl⟩

/-- A one-element list is an `r`-chain from that element to itself. -/
@[simp, scoped grind ←]
lemma isChainFromTo_singleton : List.IsChainFromTo r [a] a a :=
  ⟨List.IsChain.singleton a, by simp, rfl, rfl⟩

/-- Prepend an `r`-related element to the start of the chain. -/
lemma IsChainFromTo.cons (h : r a b) (hc : chain.IsChainFromTo r b c) :
    (a :: chain).IsChainFromTo r a c where
  isChain := hc.isChain.cons_of_ne_nil hc.ne_nil (hc.head_eq.symm ▸ h)
  ne_nil := cons_ne_nil a chain
  head_eq := head_cons
  getLast_eq := hc.getLast_eq ▸ chain.getLast_cons hc.ne_nil

@[simp, scoped grind =]
lemma isChainFromTo_pair_iff {a a' b b' : α} :
    List.IsChainFromTo r [a, b] a' b' ↔ r a b ∧ a = a' ∧ b = b' := by
  constructor
  · rintro ⟨hc, _, rfl, rfl⟩
    simpa using hc
  · rintro ⟨h, rfl, rfl⟩
    constructor <;> simp_all

/-- Removing the head yields a valid chain. -/
lemma IsChainFromTo.of_cons_cons {x y : α} (hc : (x :: y :: chain).IsChainFromTo r a b) :
    (y :: chain).IsChainFromTo r y b :=
  ⟨hc.isChain.of_cons, cons_ne_nil _ _, head_cons, by grind⟩

/-- Appending a chain and the tail of a second one whose start point equals the end point of the
first yields a valid chain. -/
lemma IsChainFromTo.append_tail (hc : chain.IsChainFromTo r a b) {chain' : List α}
    (hc' : chain'.IsChainFromTo r b c) : (chain ++ chain'.tail).IsChainFromTo r a c where
  isChain := by
    have hb : chain.dropLast ++ [b] = chain :=
      hc.getLast_eq ▸ chain.dropLast_append_getLast hc.ne_nil
    have hb' : [b] ++ chain'.tail = chain' := by simp [←hc'.head_eq]
    rw [←hb] at hc ⊢
    exact hc.isChain.append_overlap (l₃ := chain'.tail) (hb'.symm ▸ hc'.isChain) (cons_ne_nil b [])
  ne_nil := append_ne_nil_of_left_ne_nil hc.ne_nil _
  head_eq := head_append_left hc.ne_nil |>.trans hc.head_eq
  getLast_eq := by grind

/-- Add an `r`-related element to the end of the chain. -/
lemma IsChainFromTo.snoc (hc : chain.IsChainFromTo r a b) (h : r b c) :
    (chain ++ [c]).IsChainFromTo r a c :=
  append_tail hc (chain' := [b, c]) (by simpa)

/-- Appending a chain, dropping its last element and another chain whose start point equals
the end point of the first chain yields a valid chain. -/
lemma IsChainFromTo.append_dropLast (hc : chain.IsChainFromTo r a b) {chain' : List α}
    (hc' : chain'.IsChainFromTo r b c) : (chain.dropLast ++ chain').IsChainFromTo r a c := by
  convert hc.append_tail hc' using 1
  nth_rw 1 [←chain'.cons_head_tail hc'.ne_nil, hc'.head_eq, append_cons, ←hc.getLast_eq,
    dropLast_concat_getLast hc.ne_nil]

/-- Taking the first `i + 1` elements of a chain yields a chain from the same start point to
`chain[i]`. -/
lemma IsChainFromTo.take (hc : chain.IsChainFromTo r a b) {i : ℕ} (hi : i < chain.length) :
    (chain.take (i + 1)).IsChainFromTo r a chain[i] := by
  have : chain.take (i + 1) ≠ [] := by grind only [length_nil, min_def, length_take]
  exact ⟨hc.isChain.take _, this, by grind, by grind [chain.getLast_take this]⟩

/-- Dropping the first `i` elements of a chain yields a chain from `chain[i]` to the same end
point. -/
lemma IsChainFromTo.drop (hc : chain.IsChainFromTo r a b) {i : ℕ} (hi : i < chain.length) :
    (chain.drop i).IsChainFromTo r chain[i] b := by
  have : chain.drop i ≠ [] := ne_nil_iff_length_pos.mpr <| chain.lt_length_drop hi
  refine ⟨hc.isChain.drop _, this, chain.head_drop this, hc.getLast_eq ▸ chain.getLast_drop this⟩

@[elab_as_elim]
lemma IsChainFromTo.head_induction_on
    {motive : ∀ {chain : List α} {a b : α}, chain.IsChainFromTo r a b → Prop}
    (h_refl : ∀ {a : α}, motive (isChainFromTo_singleton (r := r) (a := a)))
    (h_head : ∀ {a b c : α} {chain : List α} (hab : r a b) (hc : chain.IsChainFromTo r b c),
      motive hc → motive (hc.cons hab))
    {chain : List α} {a b : α} (hc : chain.IsChainFromTo r a b) : motive hc := by
  induction htail : chain.tail generalizing chain a with
  | nil => grind => have : chain = [a]; finish
  | cons a' tail ih =>
    obtain rfl : chain = a :: a' :: tail := by grind
    obtain ⟨hrel, hchain⟩ := isChain_cons_cons.mp hc.isChain
    have : (a' :: tail).IsChainFromTo r a' b := hc.of_cons_cons
    exact h_head hrel this (ih this rfl)

/-- Any element of an `r`-chain from `a` to `b` is reflexively-transitively related from `a`. -/
lemma IsChainFromTo.reflTransGen_of_mem (hc : chain.IsChainFromTo r a b) {x : α} (mem : x ∈ chain) :
    Relation.ReflTransGen r a x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  exact (hc.take hi).reflTransGen

/-- Any element of an `r`-chain from `a` to `b` is reflexively-transitively related to `b`. -/
lemma IsChainFromTo.reflTransGen_of_mem' (hc : chain.IsChainFromTo r a b) {x : α}
    (mem : x ∈ chain) :
    Relation.ReflTransGen r x b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  exact (hc.drop hi).reflTransGen

/-- If there is an `r`-chain from `a` to `b` with duplicates, then there is a shorter `r`-chain
from `a` to `b` (the one that skips the part between the duplicates). -/
lemma IsChainFromTo.exists_length_lt_of_not_nodup
    (hc : chain.IsChainFromTo r a b)
    (h_dup : ¬ chain.Nodup) :
    ∃ chain' : List α, chain'.IsChainFromTo r a b ∧ chain'.length < chain.length := by
  simp only [nodup_iff_getElem?_ne_getElem?, not_forall, not_not] at h_dup
  obtain ⟨i, j, h_ij, h_lt, h_eq⟩ := h_dup
  use chain.take i ++ chain.drop j
  split_ands
  · apply IsChainFromTo.mk ..
    · apply (hc.isChain.take _).append (hc.isChain.drop _)
      grind [List.head?_drop, hc.isChain.getElem (i := i - 1)]
    · grind [append_eq_nil_iff, drop_eq_nil_iff]
    · grind
    · grind
  · grind

/-- For any `r`-chain from `a` to `b` there is one without duplicates. -/
lemma IsChainFromTo.exists_nodup (hc : chain.IsChainFromTo r a b) :
    ∃ chain' : List α, chain'.IsChainFromTo r a b ∧ chain'.Nodup := by
  induction hn : chain.length using Nat.strong_induction_on generalizing chain with
  | ind n ih =>
    by_cases h_dup : chain.Nodup
    · use chain, hc, h_dup
    · obtain ⟨chain', hc', hlen⟩ := hc.exists_length_lt_of_not_nodup h_dup
      exact ih chain'.length (hn ▸ hlen) hc' rfl

end List

end

/- Source Cslib.Foundations.Relation.RelatesInSteps; normalized SHA-256 1c6566f04bd88d1bbad15705b6dd7386c6a397903a8286d9c856ab569cf0c0b3. -/
section

/-
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/



/-! # Relations Across Steps

This file defines `Relation.RelatesInSteps` (and `Relation.RelatesWithinSteps`).
These are inductively defined propositions that communicate whether a relation forms a
chain of length `n` (or at most `n`) between two elements.

The lemma `RelatesInSteps.exists_isChainFromTo` allows to obtain a chain
(`List.IsChainFromTo`) of related elements that witness the reachability, and
`List.IsChainFromTo.relatesInSteps` is the converse direction.
`Relation.relatesInSteps_iff_exists_isChainFromTo` combines both.

Another result is `Relation.ReflTransGen.relatesInSteps_lt_encard`, which states that any element
reachable from `a` is reachable in fewer steps than there are elements reachable from `a`.
-/


variable {α : Type*} {r : α → α → Prop} {a b c : α} {n m : ℕ}

namespace Relation

/--
A relation `r` relates two elements of `α` in `n` steps
if there is a chain of `n` pairs `(t_i, t_{i+1})` such that `r t_i t_{i+1}` for each `i`,
starting from the first element and ending at the second.
-/
inductive RelatesInSteps (r : α → α → Prop) : α → α → ℕ → Prop
  | refl (a : α) : RelatesInSteps r a a 0
  | tail (t t' t'' : α) (n : ℕ) (h₁ : RelatesInSteps r t t' n) (h₂ : r t' t'') :
      RelatesInSteps r t t'' (n + 1)

theorem RelatesInSteps.reflTransGen (h : RelatesInSteps r a b n) : ReflTransGen r a b := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ h ih => exact .tail ih h

/-- If `b` is reachable from `a` via `r`, then they relate to each other for some number
of steps. -/
theorem ReflTransGen.relatesInSteps (h : ReflTransGen r a b) : ∃ n, RelatesInSteps r a b n := by
  induction h with
  | refl => exact ⟨0, .refl a⟩
  | tail _ _ ih =>
    obtain ⟨n, _⟩ := ih
    exact ⟨n + 1, by grind [RelatesInSteps]⟩

lemma RelatesInSteps.single {a b : α} (h : r a b) : RelatesInSteps r a b 1 :=
  tail a a b 0 (refl a) h

theorem RelatesInSteps.head (t t' t'' : α) (n : ℕ) (h₁ : r t t')
    (h₂ : RelatesInSteps r t' t'' n) : RelatesInSteps r t t'' (n+1) := by
  induction h₂ with
  | refl =>
    exact single h₁
  | tail _ _ n _ hcd hac =>
    exact tail _ _ _ (n + 1) hac hcd

@[elab_as_elim]
theorem RelatesInSteps.head_induction_on {motive : ∀ (a : α) (n : ℕ), RelatesInSteps r a b n → Prop}
    {a : α} {n : ℕ} (h : RelatesInSteps r a b n) (hrefl : motive b 0 (.refl b))
    (hhead : ∀ {a c n} (h' : r a c) (h : RelatesInSteps r c b n),
      motive c n h → motive a (n + 1) (h.head a c b n h')) :
    motive a n h := by
  induction h with
  | refl => exact hrefl
  | tail t' b' m hstep hrt'b' hstep_ih =>
    apply hstep_ih
    · exact hhead hrt'b' _ hrefl
    · exact fun h1 h2 ↦ hhead h1 (.tail _ t' b' _ h2 hrt'b')

lemma RelatesInSteps.zero {a b : α} (h : RelatesInSteps r a b 0) : a = b := by
  cases h
  rfl

@[simp]
lemma RelatesInSteps.zero_iff {a b : α} : RelatesInSteps r a b 0 ↔ a = b := by
  constructor
  · exact RelatesInSteps.zero
  · intro rfl
    exact RelatesInSteps.refl a

lemma RelatesInSteps.trans {a b c : α} {n m : ℕ}
    (h₁ : RelatesInSteps r a b n) (h₂ : RelatesInSteps r b c m) :
    RelatesInSteps r a c (n + m) := by
  induction h₂ generalizing a n with
  | refl => simp [h₁]
  | tail t' t'' k hsteps hstep ih =>
    rw [← Nat.add_assoc]
    exact .tail _ t' t'' (n + k) (ih h₁) hstep

lemma RelatesInSteps.succ {n : ℕ} (h : RelatesInSteps r a b (n + 1)) :
    ∃ t', RelatesInSteps r a t' n ∧ r t' b := by
  cases h with
  | tail t' _ _ hsteps hstep => exact ⟨t', hsteps, hstep⟩

lemma RelatesInSteps.succ_iff {a b : α} {n : ℕ} :
    RelatesInSteps r a b (n + 1) ↔ ∃ t', RelatesInSteps r a t' n ∧ r t' b := by
  constructor
  · exact RelatesInSteps.succ
  · rintro ⟨t', h_steps, h_red⟩
    exact .tail _ t' b n h_steps h_red

lemma RelatesInSteps.succ' {a b : α} {n : ℕ} (h : RelatesInSteps r a b (n + 1)) :
    ∃ t', r a t' ∧ RelatesInSteps r t' b n := by
  obtain ⟨t', hsteps, hstep⟩ := succ h
  cases n with
  | zero =>
    rw [zero_iff] at hsteps
    subst hsteps
    exact ⟨b, hstep, .refl _⟩
  | succ k' =>
    obtain ⟨t''', h_red''', h_steps'''⟩ := succ' hsteps
    exact ⟨t''', h_red''', .tail _ _ b k' h_steps''' hstep⟩

lemma RelatesInSteps.succ'_iff {a b : α} {n : ℕ} :
    RelatesInSteps r a b (n + 1) ↔ ∃ t', r a t' ∧ RelatesInSteps r t' b n := by
  constructor
  · exact succ'
  · rintro ⟨t', h_red, h_steps⟩
    exact h_steps.head a t' b n h_red

/--
If `h : α → ℕ` increases by at most 1 on each step of `r`,
then the value of `h` at the output is at most `h` at the input plus the number of steps.
-/
lemma RelatesInSteps.apply_le_apply_add {a b : α} {m : ℕ} (hevals : RelatesInSteps r a b m)
    (h : α → ℕ) (h_step : ∀ a b, r a b → h b ≤ h a + 1) :
    h b ≤ h a + m := by
  induction hevals with
  | refl => simp
  | tail t' t'' k _ hstep ih =>
    have h_step' := h_step t' t'' hstep
    lia

/--
If `g` is a homomorphism from `r` to `r'` (i.e., it preserves the reduction relation),
then `RelatesInSteps` is preserved under `g`.
-/
lemma RelatesInSteps.map {α α' : Type*}
    {r : α → α → Prop} {r' : α' → α' → Prop}
    (g : α → α') (hg : ∀ a b, r a b → r' (g a) (g b))
    {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    RelatesInSteps r' (g a) (g b) n := by
  induction h with
  | refl => exact RelatesInSteps.refl (g _)
  | tail t' t'' m _ hstep ih =>
    exact .tail (g _) (g t') (g t'') m ih (hg t' t'' hstep)

/-! ## Translating between `RelatesInSteps` and chains (`List.IsChainFromTo`) -/

/-- If `b` is related to `a` via `r` in `n` steps, then there is an `r`-chain of `n + 1` elements
starting at `a` and ending at `b`.
This is similar to `List.exists_isChain_ne_nil_of_relationReflTransGen`, but also provides
a length guarantee. -/
lemma RelatesInSteps.exists_isChainFromTo {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    ∃ chain : List α, chain.IsChainFromTo r a b ∧ chain.length = n + 1 := by
  induction h using RelatesInSteps.head_induction_on with
  | hrefl => exact ⟨[b], List.isChainFromTo_singleton, rfl⟩
  | @hhead a c n h' h ih =>
    obtain ⟨l, hchain, hlen⟩ := ih
    use a :: l, hchain.cons h'
    simpa

/-- Any two elements along an `r`-chain are related in as many steps as their distance in the
chain. -/
lemma _root_.List.IsChain.relatesInSteps_getElem {chain : List α} (hc : chain.IsChain r)
    (i k : ℕ) (hik : i + k < chain.length) :
    RelatesInSteps r chain[i] chain[i + k] k := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    apply RelatesInSteps.tail _ (chain[i + k]) _ k (ih (by lia))
    apply List.IsChain.getElem hc

/-- If there is an `r`-chain of `n + 1` elements from `a` to `b`, then `a` and `b` are related
to each other in `n` steps. -/
lemma _root_.List.IsChainFromTo.relatesInSteps {chain : List α} {n : ℕ}
    (hc : chain.IsChainFromTo r a b) (hlen : chain.length = n + 1) :
    RelatesInSteps r a b n := by
  have hrel := _root_.List.IsChain.relatesInSteps_getElem hc.isChain 0 n (by lia)
  have hlast : chain[n]'(by lia) = b := by simpa [hlen] using hc.getElem_length_sub_one
  simpa [hc.getElem_zero, hlast] using hrel

/-- `a` and `b` are related in `n` steps exactly when there is an `r`-chain of `n + 1` elements
from `a` to `b`. -/
lemma relatesInSteps_iff_exists_isChainFromTo :
    RelatesInSteps r a b n ↔ ∃ chain : List α, chain.IsChainFromTo r a b ∧ chain.length = n + 1 :=
  ⟨RelatesInSteps.exists_isChainFromTo, fun ⟨_, hc, hlen⟩ => hc.relatesInSteps hlen⟩

/-! ## RelatesWithinSteps - only requires an upper bound on the number of steps -/

/--
`RelatesWithinSteps` is a variant of `RelatesInSteps` that allows for a loose bound.
It states that `a` relates to `b` in *at most* `n` steps.
-/
def RelatesWithinSteps (r : α → α → Prop) (a b : α) (n : ℕ) : Prop :=
  ∃ m ≤ n, RelatesInSteps r a b m

/-- `RelatesInSteps` implies `RelatesWithinSteps` with the same bound. -/
lemma RelatesWithinSteps.of_relatesInSteps {a b : α} {n : ℕ} (h : RelatesInSteps r a b n) :
    RelatesWithinSteps r a b n :=
  ⟨n, Nat.le_refl n, h⟩

lemma RelatesWithinSteps.refl (a : α) : RelatesWithinSteps r a a 0 :=
  RelatesWithinSteps.of_relatesInSteps (RelatesInSteps.refl a)

lemma RelatesWithinSteps.single {a b : α} (h : r a b) : RelatesWithinSteps r a b 1 :=
  RelatesWithinSteps.of_relatesInSteps (RelatesInSteps.single h)

lemma RelatesWithinSteps.zero {a b : α} (h : RelatesWithinSteps r a b 0) : a = b := by
  obtain ⟨_, hm, hevals⟩ := h
  simp_all

@[simp]
lemma RelatesWithinSteps.zero_iff {a b : α} : RelatesWithinSteps r a b 0 ↔ a = b := by
  constructor
  · exact RelatesWithinSteps.zero
  · rintro rfl
    exact RelatesWithinSteps.refl a

/-- Transitivity of `RelatesWithinSteps` in the sum of the step bounds. -/
@[trans]
lemma RelatesWithinSteps.trans {a b c : α} {n₁ n₂ : ℕ}
    (h₁ : RelatesWithinSteps r a b n₁) (h₂ : RelatesWithinSteps r b c n₂) :
    RelatesWithinSteps r a c (n₁ + n₂) := by
  obtain ⟨m₁, hm₁, hevals₁⟩ := h₁
  obtain ⟨m₂, hm₂, hevals₂⟩ := h₂
  exact ⟨m₁ + m₂, by lia, hevals₁.trans hevals₂⟩

/-- If two elements `a` and `b` are related in at most `n₁` steps in the relation `r` and
`n₁ ≤ n₂`, then they are also related in at most `n₂` steps. -/
lemma RelatesWithinSteps.mono {a b : α} : Monotone (RelatesWithinSteps r a b ·) := by
  intro n₁ n₂ hn ⟨m, hm, hevals⟩
  exact ⟨m, Nat.le_trans hm hn, hevals⟩

/-- If `h : α → ℕ` increases by at most 1 on each step of `r`,
then the value of `h` at the output is at most `h` at the input plus the step bound. -/
lemma RelatesWithinSteps.apply_le_apply_add {a b : α} {m : ℕ}
    (hevals : RelatesWithinSteps r a b m)
    (h : α → ℕ)
    (h_step : ∀ a b, r a b → h b ≤ h a + 1) :
    h b ≤ h a + m := by
  obtain ⟨m, hm, hevals_m⟩ := hevals
  have := RelatesInSteps.apply_le_apply_add hevals_m h h_step
  lia

/--
If `g` is a homomorphism from `r` to `r'` (i.e., it preserves the reduction relation),
then `RelatesWithinSteps` is preserved under `g`.
-/
lemma RelatesWithinSteps.map {α α' : Type*} {r : α → α → Prop} {r' : α' → α' → Prop}
    (g : α → α') (hg : ∀ a b, r a b → r' (g a) (g b))
    {a b : α} {n : ℕ} (h : RelatesWithinSteps r a b n) :
    RelatesWithinSteps r' (g a) (g b) n := by
  obtain ⟨m, hm, hevals⟩ := h
  exact ⟨m, hm, RelatesInSteps.map g hg hevals⟩

/-! ## Reachability under a bound on the number of reachable elements -/

/-- A more precise version of `ReflTransGen.relatesInSteps`: if `b` is reachable from `a`, then it
is related to `a` in fewer steps than there are elements reachable from `a`.
Note that this cardinality is an `ℕ∞`, and if it is infinite, no bound on the number of steps
is stated. -/
theorem ReflTransGen.relatesInSteps_lt_encard {b : α} (h : ReflTransGen r a b) :
    ∃ n, RelatesInSteps r a b n ∧ (n : ℕ∞) < {x | ReflTransGen r a x}.encard := by
  classical
  -- Take any chain from `a` to `b` and remove its duplicates.
  obtain ⟨n₀, hn₀⟩ := h.relatesInSteps
  obtain ⟨chain₀, hc₀, -⟩ := hn₀.exists_isChainFromTo
  obtain ⟨chain, hc, h_nodup⟩ := hc₀.exists_nodup
  obtain ⟨n, hlen⟩ : ∃ n, chain.length = n + 1 := ⟨chain.length - 1, by have := hc.length_pos; lia⟩
  refine ⟨n, hc.relatesInSteps hlen, ?_⟩
  -- All elements of the chain are reachable from `a`, and they are pairwise distinct,
  -- so the chain has at most as many elements as there are reachable elements.
  have hsub : {x | x ∈ chain} ⊆ {x | ReflTransGen r a x} := fun _ hx => hc.reflTransGen_of_mem hx
  have h_le : (chain.length : ℕ∞) ≤ {x | ReflTransGen r a x}.encard := by
    rw [← List.coe_toFinset] at hsub
    have := Set.encard_le_encard hsub
    rwa [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup h_nodup] at this
  -- The chain has one more element than the number of steps.
  exact lt_of_lt_of_le (by rw [hlen]; exact_mod_cast Nat.lt_succ_self n) h_le

end Relation

end

/- Source CslibFrontier.Foundations.Combinatorics.Sunflower.Pluck; normalized SHA-256 3f4f2a3a9b033b67f08e6c19e0726fbbcc06b5335006f23bdd7cc4a46e353285. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Plucking sunflowers

To *pluck* a sunflower with `p ≥ 2` petals from a family of sets is to remove its petals and add
its core. The core is contained in every petal, so every set of the family still contains a set of
the plucked family (`Pluck.exists_subset`), and the family gets strictly smaller
(`Pluck.card_lt`). Plucking until no sunflower with `p` petals is left therefore terminates after
at most as many plucks as the family has sets, and, by the sunflower lemma, leaves a family of
sets of size at most `w` with at most `sunflowerBound p w` sets (`card_pluckNormalForm_le`). This
is the normalisation step of Razborov's method of approximations
[Jukna, Chapter 9][Jukna2012].

## Main definitions

* `Cslib.Pluck`: the relation of plucking one sunflower.
* `Cslib.pluckNormalForm`: a family reached by plucking that contains no sunflower with `p` petals.

## Main results

* `Cslib.relatesInSteps_pluckNormalForm`: the normal form is reached in at most as many plucks as
  the family has sets.
* `Cslib.card_pluckNormalForm_le`: the size of a normal form of a family of small sets.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/


namespace Cslib

open Finset Relation

variable {α : Type*} [DecidableEq α] {p w : ℕ} {F G : Finset (Finset α)}

/-- `G` is obtained from `F` by plucking a sunflower with `p ≥ 2` petals: removing the petals and
adding their core. -/
def Pluck (p : ℕ) (F G : Finset (Finset α)) : Prop :=
  2 ≤ p ∧ ∃ S ⊆ F, S.card = p ∧ ∃ K, IsSunflower S K ∧ G = insert K (F \ S)

namespace Pluck

/-- Plucking makes a family strictly smaller. -/
theorem card_lt (h : Pluck p F G) : G.card < F.card := by
  obtain ⟨hp, S, hSF, hS, K, -, rfl⟩ := h
  have := card_le_card hSF
  calc (insert K (F \ S)).card ≤ (F \ S).card + 1 := card_insert_le _ _
    _ = F.card - p + 1 := by rw [card_sdiff_of_subset hSF, hS]
    _ < F.card := by omega

/-- Every set of a plucked family is a set of the family or contained in one. -/
theorem exists_superset (h : Pluck p F G) {t : Finset α} (ht : t ∈ G) :
    ∃ s ∈ F, t ⊆ s := by
  obtain ⟨hp, S, hSF, hS, K, hSK, rfl⟩ := h
  rcases mem_insert.1 ht with rfl | ht
  · obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < S.card)
    exact ⟨s, hSF hs, hSK.subset_of_mem hs⟩
  · exact ⟨t, (mem_sdiff.1 ht).1, subset_rfl⟩

/-- Every set of a family contains a set of the plucked family. -/
theorem exists_subset (h : Pluck p F G) {s : Finset α} (hs : s ∈ F) :
    ∃ t ∈ G, t ⊆ s := by
  obtain ⟨-, S, -, -, K, hSK, rfl⟩ := h
  by_cases hsS : s ∈ S
  · exact ⟨K, mem_insert_self _ _, hSK.subset_of_mem hsS⟩
  · exact ⟨s, mem_insert_of_mem (mem_sdiff.2 ⟨hs, hsS⟩), subset_rfl⟩

/-- Plucking keeps the sets of size at most `w`. -/
theorem forall_card_le (h : Pluck p F G) (hF : ∀ s ∈ F, s.card ≤ w) :
    ∀ t ∈ G, t.card ≤ w := fun _ ht =>
  let ⟨s, hs, hts⟩ := h.exists_superset ht
  (card_le_card hts).trans (hF s hs)

end Pluck

/-- Plucking a family to the end takes at most as many plucks as it has sets. -/
theorem exists_relatesInSteps_not_containsSunflower (hp : 2 ≤ p) (F : Finset (Finset α)) :
    ∃ G m, m ≤ F.card ∧ RelatesInSteps (Pluck p) F G m ∧ ¬ContainsSunflower p G := by
  induction F using (measure Finset.card).wf.induction with
  | h F ih =>
    by_cases hF : ContainsSunflower p F
    · obtain ⟨S, hSF, hS, K, hSK⟩ := hF
      have hpl : Pluck p F (insert K (F \ S)) := ⟨hp, S, hSF, hS, K, hSK, rfl⟩
      have hlt := hpl.card_lt
      obtain ⟨G, m, hm, hG, hfree⟩ := ih _ hlt
      exact ⟨G, m + 1, by omega, RelatesInSteps.head _ _ _ _ hpl hG, hfree⟩
    · exact ⟨F, 0, Nat.zero_le _, RelatesInSteps.refl F, hF⟩

open scoped Classical in
/-- A family reached from `F` by plucking that contains no sunflower with `p` petals, for
`2 ≤ p`; for smaller `p` it is `F` itself. -/
noncomputable def pluckNormalForm (p : ℕ) (F : Finset (Finset α)) : Finset (Finset α) :=
  if hp : 2 ≤ p then (exists_relatesInSteps_not_containsSunflower hp F).choose else F

/-- The normal form of `F` is reached from `F` in at most `F.card` plucks. -/
theorem relatesInSteps_pluckNormalForm (F : Finset (Finset α)) :
    ∃ m ≤ F.card, RelatesInSteps (Pluck p) F (pluckNormalForm p F) m := by
  by_cases hp : 2 ≤ p
  · simp only [pluckNormalForm, hp, dite_true]
    obtain ⟨m, hm, hG, -⟩ := (exists_relatesInSteps_not_containsSunflower hp F).choose_spec
    exact ⟨m, hm, hG⟩
  · simp only [pluckNormalForm, hp, dite_false]
    exact ⟨0, Nat.zero_le _, RelatesInSteps.refl F⟩

/-- For `2 ≤ p`, the normal form contains no sunflower with `p` petals. -/
theorem not_containsSunflower_pluckNormalForm (hp : 2 ≤ p) (F : Finset (Finset α)) :
    ¬ContainsSunflower p (pluckNormalForm p F) := by
  simp only [pluckNormalForm, hp, dite_true]
  exact (exists_relatesInSteps_not_containsSunflower hp F).choose_spec.choose_spec.2.2

/-- Plucking repeatedly keeps the sets of size at most `w`. -/
theorem forall_card_le_of_relatesInSteps_pluck {m : ℕ}
    (h : RelatesInSteps (Pluck p) F G m) (hF : ∀ s ∈ F, s.card ≤ w) : ∀ t ∈ G, t.card ≤ w := by
  induction h with
  | refl => exact hF
  | tail _ _ _ _ h ih => exact h.forall_card_le ih

/-- After plucking repeatedly, every set of the family contains a set of the result. -/
theorem exists_subset_of_relatesInSteps_pluck {m : ℕ}
    (h : RelatesInSteps (Pluck p) F G m) {s : Finset α} (hs : s ∈ F) : ∃ t ∈ G, t ⊆ s := by
  induction h with
  | refl => exact ⟨s, hs, subset_rfl⟩
  | tail _ _ _ _ h ih =>
    obtain ⟨t, ht, hts⟩ := ih
    obtain ⟨u, hu, hut⟩ := h.exists_subset ht
    exact ⟨u, hu, hut.trans hts⟩

/-- If every set of `F` has size at most `w`, so does every set of its normal form. -/
theorem forall_card_le_pluckNormalForm (hF : ∀ s ∈ F, s.card ≤ w) :
    ∀ t ∈ pluckNormalForm p F, t.card ≤ w :=
  let ⟨_, _, h⟩ := relatesInSteps_pluckNormalForm (p := p) F
  forall_card_le_of_relatesInSteps_pluck h hF

/-- Every set of `F` contains a set of its normal form. -/
theorem exists_subset_of_mem_pluckNormalForm {s : Finset α} (hs : s ∈ F) :
    ∃ t ∈ pluckNormalForm p F, t ⊆ s :=
  let ⟨_, _, h⟩ := relatesInSteps_pluckNormalForm (p := p) F
  exists_subset_of_relatesInSteps_pluck h hs

/-- A normal form of a family of sets of size at most `w` has at most `sunflowerBound p w` sets. -/
theorem card_pluckNormalForm_le (hp : 2 ≤ p) (hF : ∀ s ∈ F, s.card ≤ w) :
    (pluckNormalForm p F).card ≤ sunflowerBound p w :=
  not_lt.1 fun h => not_containsSunflower_pluckNormalForm hp F
    (containsSunflower_of_forall_card_le p w _ (forall_card_le_pluckNormalForm hF) h)

end Cslib

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Clique.Approximator; normalized SHA-256 570482d5641f702f7dcf78e7a8dc686de1cc51964f01513a2e1e375d38495bf5. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Clique approximators

Razborov's method of approximations for the clique function replaces the value of every gate of a
monotone circuit by an *approximator*: a family of at most `sunflowerBound p w` sets of at most `w`
vertices, read as the disjunction of the indicators "all edges inside `s`"
(`Cslib.Circuits.Monotone.Approximator.decode`). An input variable is approximated by its edge, a
disjunction by the union of the families, and a conjunction by the pairwise unions of their sets;
sets of more than `w` vertices are dropped, and sunflowers with `p` petals are plucked
(`Cslib.pluckNormalForm`) to keep the family small. Sets of at most one vertex contain no edges
and so stand for `true`; they are dropped from a pairwise union rather than joined
(`Cslib.Circuits.Monotone.join`).

The approximate interpretation (`Cslib.Circuits.Monotone.Approximator.interpretation`) makes errors
on the two kinds of test inputs, counted in
`CslibFrontier/Computability/Circuit/Monotone/Clique/Positive.lean` and
`CslibFrontier/Computability/Circuit/Monotone/Clique/Negative.lean`.

## Main definitions

* `Cslib.Circuits.Monotone.Accepts`: a family of vertex sets accepts an input.
* `Cslib.Circuits.Monotone.gateTerms`: the vertex sets produced at a gate before plucking.
* `Cslib.Circuits.Monotone.Approximator`, `Cslib.Circuits.Monotone.Approximator.input`,
  `Cslib.Circuits.Monotone.Approximator.interpretation`.

## References

* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/


open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone

open Cslib.Circuits.Clique Finset

variable {n p w : ℕ}

/-- A family of vertex sets accepts an input when the input contains all edges inside one of the
sets. -/
def Accepts (F : Finset (Finset (Fin n))) (x : Fin (edgeCount n) → Bool) : Prop :=
  ∃ s ∈ F, Contains x s

/-- Whether a family of vertex sets accepts an input is decidable. -/
noncomputable instance (F : Finset (Finset (Fin n))) (x : Fin (edgeCount n) → Bool) :
    Decidable (Accepts F x) :=
  inferInstanceAs (Decidable (∃ s ∈ F, Contains x s))

/-- A family accepts whatever a family whose every set contains one of its sets accepts. -/
theorem Accepts.of_forall_exists_subset {F G : Finset (Finset (Fin n))}
    {x : Fin (edgeCount n) → Bool} (hF : Accepts F x) (h : ∀ s ∈ F, ∃ t ∈ G, t ⊆ s) :
    Accepts G x :=
  let ⟨s, hs, hxs⟩ := hF
  let ⟨t, ht, hts⟩ := h s hs
  ⟨t, ht, hxs.mono hts⟩

/-- A set of at most one vertex contains no edge. -/
theorem contains_of_card_le_one (x : Fin (edgeCount n) → Bool) {s : Finset (Fin n)}
    (hs : s.card ≤ 1) : Contains x s := fun e he => by
  have := card_le_card he
  rw [Sym2.card_toFinset_of_not_isDiag _ e.property] at this
  omega

/-- The input `x` contains all edges inside the vertices of an edge exactly when it has the
edge. -/
theorem contains_toFinset_iff {x : Fin (edgeCount n) → Bool} {e : Edge n} :
    Contains x e.val.toFinset ↔ x (edgeEquiv n e) = true := by
  refine ⟨fun h => h e subset_rfl, fun h e' he' => ?_⟩
  have heq : e'.val.toFinset = e.val.toFinset := eq_of_subset_of_card_le he' (by
    rw [Sym2.card_toFinset_of_not_isDiag _ e.property,
      Sym2.card_toFinset_of_not_isDiag _ e'.property])
  have : e' = e := Subtype.ext (Sym2.ext fun v => by
    rw [← Sym2.mem_toFinset, heq, Sym2.mem_toFinset])
  rwa [this]

/-- The vertex set standing for the conjunction of two sets: a set of at most one vertex stands for
`true` and is dropped. -/
def join (s t : Finset (Fin n)) : Finset (Fin n) :=
  if s.card ≤ 1 then t else if t.card ≤ 1 then s else s ∪ t

/-- An input containing all edges inside the join of two sets contains all edges inside each. -/
theorem Contains.of_join {x : Fin (edgeCount n) → Bool} {s t : Finset (Fin n)}
    (h : Contains x (join s t)) : Contains x s ∧ Contains x t := by
  unfold join at h
  split_ifs at h with hs ht
  · exact ⟨contains_of_card_le_one x hs, h⟩
  · exact ⟨h, contains_of_card_le_one x ht⟩
  · exact ⟨h.mono subset_union_left, h.mono subset_union_right⟩

/-- On the complete graph on `c`, the join of two sets with all edges inside has all edges
inside. -/
theorem contains_join_ofFinset {c s t : Finset (Fin n)} (hs : Contains (ofFinset c) s)
    (ht : Contains (ofFinset c) t) : Contains (ofFinset c) (join s t) := by
  unfold join
  split_ifs with hs' ht'
  · exact ht
  · exact hs
  · exact (contains_ofFinset c).mono (union_subset (subset_of_contains_ofFinset (by omega) hs)
      (subset_of_contains_ofFinset (by omega) ht))

/-- The sets produced at a gate from the sets of its arguments, before plucking: `{∅}` or `∅` for
the constants, the union for a disjunction, and the pairwise joins for a conjunction, dropping the
sets of more than `w` vertices. -/
def gateTerms (w : ℕ) :
    (op : Op) → (Fin (signature.Arity op) → Finset (Finset (Fin n))) → Finset (Finset (Fin n))
  | .const b, _ => if b then {∅} else ∅
  | .or, F => (F 0 ∪ F 1).filter (·.card ≤ w)
  | .and, F => ((F 0 ×ˢ F 1).image fun st => join st.1 st.2).filter (·.card ≤ w)

/-- Every set in `gateTerms w op F` has at most `w` vertices. -/
theorem card_le_of_mem_gateTerms {op : Op} {F : Fin (signature.Arity op) → Finset (Finset (Fin n))}
    {s : Finset (Fin n)} (hs : s ∈ gateTerms w op F) : s.card ≤ w := by
  cases op with
  | const b => cases b <;> simp_all [gateTerms]
  | and | or => exact (mem_filter.1 hs).2

/-- An approximator: a family of at most `sunflowerBound p w` sets of at most `w` vertices. -/
structure Approximator (n p w : ℕ) where
  /-- The vertex sets. -/
  terms : Finset (Finset (Fin n))
  card_le_of_mem : ∀ s ∈ terms, s.card ≤ w
  card_le : terms.card ≤ sunflowerBound p w

namespace Approximator

/-- The truth value of an approximator on an input: whether one of its sets has all edges
inside. -/
noncomputable def decode (A : Approximator n p w) (x : Fin (edgeCount n) → Bool) : Bool :=
  decide (Accepts A.terms x)

/-- An approximator `A` decodes to `true` on `x` if and only if `Accepts A.terms x`. -/
@[simp] theorem decode_eq_true {A : Approximator n p w} {x : Fin (edgeCount n) → Bool} :
    A.decode x = true ↔ Accepts A.terms x :=
  decide_eq_true_iff

variable [Fact (2 ≤ p)]

/-- The approximator of an input variable: its edge, if `2 ≤ w`. -/
noncomputable def input (i : Fin (edgeCount n)) : Approximator n p w where
  terms := ({((edgeEquiv n).symm i).val.toFinset} : Finset (Finset (Fin n))).filter (·.card ≤ w)
  card_le_of_mem _ hs := (mem_filter.1 hs).2
  card_le := (card_filter_le _ _).trans ((card_singleton _).trans_le
    (sunflowerBound_pos Fact.out w))

/-- When `2 ≤ w`, the input approximator `input i` decodes to `x i`. -/
theorem decode_input (hw : 2 ≤ w) (i : Fin (edgeCount n)) (x : Fin (edgeCount n) → Bool) :
    (input i : Approximator n p w).decode x = x i := by
  have hcard : (((edgeEquiv n).symm i).val.toFinset).card ≤ w := by
    rw [Sym2.card_toFinset_of_not_isDiag _ ((edgeEquiv n).symm i).property]
    exact hw
  rw [Bool.eq_iff_iff, decode_eq_true, Accepts]
  simp only [input, filter_singleton, hcard, ite_true, mem_singleton, exists_eq_left,
    contains_toFinset_iff, Equiv.apply_symm_apply]

/-- The approximate interpretation of the monotone basis: compute the sets at the gate
(`gateTerms`) and pluck sunflowers with `p` petals. -/
noncomputable def interpretation : Interpretation signature (Approximator n p w) := fun op A =>
  { terms := pluckNormalForm p (gateTerms w op fun i => (A i).terms)
    card_le_of_mem := forall_card_le_pluckNormalForm fun _ => card_le_of_mem_gateTerms
    card_le := card_pluckNormalForm_le Fact.out fun _ => card_le_of_mem_gateTerms }

/-- The vertex sets of `interpretation op A` are the plucked sets of `gateTerms w op`. -/
theorem terms_interpretation (op : Op) (A : Fin (signature.Arity op) → Approximator n p w) :
    (interpretation op A).terms = pluckNormalForm p (gateTerms w op fun i => (A i).terms) :=
  rfl

end Approximator

end Cslib.Circuits.Monotone

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Clique.Positive; normalized SHA-256 060b11e71a8c2022d8da9eec34c3286adc4e12b5914ccbcbad7b3a5fdaf446b1. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Positive errors of clique approximators

On the complete graph on a set of `k` vertices, the approximate interpretation is wrong only when
the exact value is `true` and the approximator says `false`. Plucking only adds acceptance, so such
an error can only come from a conjunction whose two sets join to more than `w` vertices, all inside
the `k`-set. Each such joined set lies inside at most `C(n - w - 1, k - w - 1)` of the `k`-sets, and
a conjunction of two approximators has at most `sunflowerBound p w ^ 2` pairs of sets
(`Cslib.Circuits.Monotone.Positive.scheme`).

## Main definitions

* `Cslib.Circuits.Monotone.Positive.superCliques`,
  `Cslib.Circuits.Monotone.Positive.andExceptions`,
  `Cslib.Circuits.Monotone.Positive.errorCap`,
  `Cslib.Circuits.Monotone.Positive.errorCost`,
  `Cslib.Circuits.Monotone.Positive.exceptions`: the `k`-sets containing a set, the positive
  conjunction-step exceptions, the per-conjunction error cap, the per-operation error cost, and
  the positive exceptions at a gate.
* `Cslib.Circuits.Monotone.Positive.scheme`: the approximation scheme on complete graphs.

## Main results

* `Cslib.Circuits.Monotone.Positive.card_superCliques`: the number of `k`-sets containing a set.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/


open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone.Positive

open Cslib.Circuits.Clique Finset Approximator

variable {n k p w : ℕ}

/-- The `k`-sets of vertices containing `s`. -/
def superCliques (n k : ℕ) (s : Finset (Fin n)) : Finset (CliqueSet n k) :=
  univ.filter fun c => s ⊆ c.val

/-- A `k`-set `c` belongs to `superCliques n k s` if and only if `s ⊆ c.1`. -/
@[simp] theorem mem_superCliques {s : Finset (Fin n)} {c : CliqueSet n k} :
    c ∈ superCliques n k s ↔ s ⊆ c.val := by
  simp [superCliques]

/-- The number of `k`-sets containing a set `s` of at most `k` vertices. -/
theorem card_superCliques {s : Finset (Fin n)} (hs : s.card ≤ k) :
    (superCliques n k s).card = (n - s.card).choose (k - s.card) := by
  have e : superCliques n k s = (((univ : Finset (Fin n)).powersetCard k).filter (s ⊆ ·)).attach.map
      ⟨fun c => ⟨c.val, (mem_filter.1 c.property).1⟩,
        fun a b h => Subtype.ext (by simpa using h)⟩ := by
    ext c
    simp only [mem_superCliques, mem_map, mem_attach, true_and]
    exact ⟨fun h => ⟨⟨c.val, mem_filter.2 ⟨c.property, h⟩⟩, rfl⟩,
      fun ⟨d, hd⟩ => hd ▸ (mem_filter.1 d.property).2⟩
  rw [e, card_map, card_attach]
  simpa using card_filter_powersetCard_subset s (univ : Finset (Fin n)) k (by simp) hs

/-- A set of more than `w` vertices lies inside at most `C(n - w - 1, k - w - 1)` of the
`k`-sets. -/
private theorem card_superCliques_le (hk : w + 1 ≤ k) {s : Finset (Fin n)} (hs : w < s.card) :
    (superCliques n k s).card ≤ (n - (w + 1)).choose (k - (w + 1)) := by
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (s := s) (n := w + 1) (by omega)
  calc (superCliques n k s).card ≤ (superCliques n k t).card :=
        card_le_card fun c hc => (mem_superCliques.2 (hts.trans (mem_superCliques.1 hc)))
    _ = (n - (w + 1)).choose (k - (w + 1)) := by rw [card_superCliques (by omega), ht]

/-- The positive errors of a conjunction of two families: the `k`-sets containing a joined pair of
more than `w` vertices. -/
def andExceptions (n k w : ℕ) (F G : Finset (Finset (Fin n))) : Finset (CliqueSet n k) :=
  ((F ×ˢ G).filter fun st => w < (join st.1 st.2).card).biUnion fun st =>
    superCliques n k (join st.1 st.2)

private theorem card_andExceptions_le (hk : w + 1 ≤ k) (F G : Finset (Finset (Fin n))) :
    (andExceptions n k w F G).card ≤ F.card * G.card * (n - (w + 1)).choose (k - (w + 1)) := by
  calc (andExceptions n k w F G).card
      ≤ ∑ st ∈ (F ×ˢ G).filter fun st => w < (join st.1 st.2).card,
          (superCliques n k (join st.1 st.2)).card := card_biUnion_le
    _ ≤ ∑ _st ∈ F ×ˢ G, (n - (w + 1)).choose (k - (w + 1)) :=
        (sum_le_sum fun st hst => card_superCliques_le hk (mem_filter.1 hst).2).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _)
    _ = F.card * G.card * (n - (w + 1)).choose (k - (w + 1)) := by
        rw [sum_const, card_product, smul_eq_mul]

/-- The number of positive errors charged to a conjunction. -/
def errorCap (n k p w : ℕ) : ℕ :=
  sunflowerBound p w ^ 2 * (n - (w + 1)).choose (k - (w + 1))

/-- Only conjunctions make positive errors. -/
def errorCost (n k p w : ℕ) : signature.Op → ℕ
  | .and => errorCap n k p w
  | _ => 0

/-- The positive errors of a gate. -/
def exceptions (n k : ℕ) :
    (op : Op) → (Fin (signature.Arity op) → Approximator n p w) → Finset (CliqueSet n k)
  | .and, A => andExceptions n k w (A 0).terms (A 1).terms
  | _, _ => ∅

/-- When `w + 1 ≤ k`, the number of positive exceptions at an `op` gate is at most
`errorCost n k p w op`. -/
theorem card_exceptions_le (hk : w + 1 ≤ k) (op : Op)
    (A : Fin (signature.Arity op) → Approximator n p w) :
    (exceptions n k op A).card ≤ errorCost n k p w op := by
  cases op with
  | and =>
    refine (card_andExceptions_le hk _ _).trans ?_
    rw [errorCost, errorCap, pow_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (A 0).card_le (A 1).card_le)
  | const | or => simp [exceptions]

variable [Fact (2 ≤ p)]

/-- Away from its exceptions, a gate is positively correct on complete graphs. -/
theorem gate_correct (hw : 1 ≤ w) (op : Op) (A : Fin (signature.Arity op) → Approximator n p w)
    (c : CliqueSet n k) (hc : c ∉ exceptions n k op A) :
    Monotone.interpretation op (fun i => (A i).decode (ofFinset c.val)) ≤
      (Approximator.interpretation op A).decode (ofFinset c.val) := by
  rw [Bool.le_iff_imp]
  intro h
  rw [decode_eq_true, terms_interpretation]
  refine Accepts.of_forall_exists_subset ?_ fun _ hs => exists_subset_of_mem_pluckNormalForm hs
  cases op with
  | const b =>
    rw [interpretation_const] at h
    subst h
    exact ⟨∅, by simp [gateTerms], contains_of_card_le_one _ (by simp)⟩
  | or =>
    rw [interpretation_or, Bool.or_eq_true, decode_eq_true, decode_eq_true] at h
    rcases h with ⟨s, hs, hcs⟩ | ⟨s, hs, hcs⟩
    · exact ⟨s, mem_filter.2 ⟨mem_union_left _ hs, (A 0).card_le_of_mem s hs⟩, hcs⟩
    · exact ⟨s, mem_filter.2 ⟨mem_union_right _ hs, (A 1).card_le_of_mem s hs⟩, hcs⟩
  | and =>
    rw [interpretation_and, Bool.and_eq_true, decode_eq_true, decode_eq_true] at h
    obtain ⟨⟨s, hs, hcs⟩, ⟨t, ht, hct⟩⟩ := h
    have hjoin := contains_join_ofFinset hcs hct
    have hjw : (join s t).card ≤ w := by
      by_contra hjw
      have hsub : join s t ⊆ c.val := subset_of_contains_ofFinset (by omega) hjoin
      exact hc (mem_biUnion.2 ⟨(s, t), mem_filter.2 ⟨mem_product.2 ⟨hs, ht⟩, not_le.1 hjw⟩,
        mem_superCliques.2 hsub⟩)
    exact ⟨join s t, mem_filter.2 ⟨mem_image.2 ⟨(s, t), mem_product.2 ⟨hs, ht⟩, rfl⟩, hjw⟩, hjoin⟩

/-- **Positive errors.** The approximation scheme on the complete graphs on `k`-sets: the
approximate value is at least the exact one away from the exceptions of the conjunctions. -/
def scheme (hw : 2 ≤ w) (hk : w + 1 ≤ k) :
    Approximation.Scheme Monotone.interpretation (Approximator.interpretation (n := n) (p := p))
      (fun (A : Approximator n p w) (c : CliqueSet n k) => A.decode (ofFinset c.val))
      (fun c => ofFinset c.val) Approximator.input where
  relation := (· ≤ ·)
  relation_trans := le_trans
  map_relation op _ _ h := interpretation_mono op h
  errorCost := errorCost n k p w
  exceptions := exceptions n k
  input_correct c i := by rw [decode_input hw]
  gate_correct := gate_correct (by omega)
  exceptions_card_le := card_exceptions_le hk

end Cslib.Circuits.Monotone.Positive

end

/- Source CslibFrontier.Foundations.Data.Finset.CardCover; normalized SHA-256 fa23f39aed02d5b6e584620b7ca1f7a1ea17adb4006c2c3a562e3b6f42ccfc72. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate (Mathlib, Mathlib/Algebra/Order/BigOperators/Group/Finset.lean)


/-!
# Cardinality Bounds for Covered and Filtered Finsets

Elementary cardinality upper bounds derived directly from pointwise covering or predicate
implication hypotheses, avoiding manual `Finset.mem_filter` / `Finset.mem_union` /
`Finset.mem_biUnion` subset plumbing and unnecessary `[DecidableEq α]` requirements.

## Main results

* `Finset.card_filter_le_card_filter`: pointwise predicate implication on `s` implies
  `#{x ∈ s | p x} ≤ #{x ∈ s | q x}`.
* `Finset.card_le_card_add_card`: a binary cover `∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂` implies
  `#s ≤ #t₁ + #t₂`.
* `Finset.card_le_sum_card`: an indexed cover `∀ x ∈ s, ∃ i ∈ t, x ∈ f i` implies
  `#s ≤ ∑ i ∈ t, #(f i)`.
* `Finset.card_le_sum_of_forall_exists`: an indexed cover with pointwise size bounds
  `#(f i) ≤ g i` implies `#s ≤ ∑ i ∈ t, g i`.
* `Finset.card_le_card_mul_of_forall_exists`: an indexed cover with uniform size bound
  `#(f i) ≤ n` implies `#s ≤ #t * n`.
-/


namespace Finset

/-- If `p x → q x` for every `x ∈ s`, then `#{x ∈ s | p x} ≤ #{x ∈ s | q x}`. -/
theorem card_filter_le_card_filter {α : Type*} {s : Finset α} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    #{x ∈ s | p x} ≤ #{x ∈ s | q x} :=
  card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩

/-- If every `x ∈ s` belongs to `t₁` or `t₂`, then `#s ≤ #t₁ + #t₂`. -/
theorem card_le_card_add_card {α : Type*} {s t₁ t₂ : Finset α}
    (h : ∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂) : #s ≤ #t₁ + #t₂ := by
  classical exact (card_le_card fun x hx => mem_union.mpr (h x hx)).trans (card_union_le t₁ t₂)

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t`, then `#s ≤ ∑ i ∈ t, #(f i)`. -/
theorem card_le_sum_card {α ι : Type*} {s : Finset α} {t : Finset ι} {f : ι → Finset α}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) : #s ≤ ∑ i ∈ t, #(f i) := by
  classical exact (card_le_card fun x hx => mem_biUnion.mpr (h x hx)).trans card_biUnion_le

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t` and each `#(f i) ≤ g i`, then
`#s ≤ ∑ i ∈ t, g i`. -/
theorem card_le_sum_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {g : ι → ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hg : ∀ i ∈ t, #(f i) ≤ g i) : #s ≤ ∑ i ∈ t, g i :=
  (card_le_sum_card h).trans (sum_le_sum hg)

/-- If every `x ∈ s` belongs to `f i` for some `i ∈ t` and each `#(f i) ≤ n`, then
`#s ≤ #t * n`. -/
theorem card_le_card_mul_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {n : ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hn : ∀ i ∈ t, #(f i) ≤ n) : #s ≤ #t * n :=
  (card_le_sum_of_forall_exists f h hn).trans_eq (sum_const_nat fun _ _ => rfl)

end Finset

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Clique.Negative; normalized SHA-256 6bf18ad69a716e000f107fde1ec0bcfb893974b6d6433ec9f73a212fc203ecae. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Negative errors of clique approximators

On the complete multipartite graph of a colouring `c` with `r` colours, a set of vertices has all
edges inside exactly when `c` is injective on it (`Cslib.Circuits.Clique.contains_ofColoring_iff`).
The approximate interpretation is wrong on such an input only when the approximator says `true`
and the exact value is `false`. Disjunctions and conjunctions of sets make no such errors; only
plucking does, when the colouring is injective on the core of a sunflower but on none of its
petals.

For such a colouring, every petal contains two vertices of the same colour, one of them outside the
core and so private to the petal. Choosing such a pair for every petal fixes the colour of one
private vertex per petal in terms of the colours of the others, which leaves at most
`(w ^ 2) ^ p * r ^ (n - p)` colourings (`card_sunflowerBad_le`). A plucking normalisation makes at
most as many plucks as the family has sets (`Cslib.relatesInSteps_pluckNormalForm`), which bounds
the errors of a gate (`Cslib.Circuits.Monotone.Negative.scheme`).

On the other hand, a nonempty approximator accepts at least half of the colourings when `r` is at
least twice the number `w ^ 2` of pairs inside a set (`half_le_card_acceptedColorings`).

## Main definitions

* `Cslib.Circuits.Monotone.Negative.collisionPairs`,
  `Cslib.Circuits.Monotone.Negative.Profile`: collision pairs in a petal and profiles of collision
  pairs across a sunflower.
* `Cslib.Circuits.Monotone.Negative.sunflowerBad`,
  `Cslib.Circuits.Monotone.Negative.pluckErrorCap`: colourings injective on a sunflower core but on
  none of its petals, and the per-pluck negative error bound.
* `Cslib.Circuits.Monotone.Negative.stepExceptions`,
  `Cslib.Circuits.Monotone.Negative.errorCost`,
  `Cslib.Circuits.Monotone.Negative.exceptions`: negative errors of a step, per-operation negative
  error cost, and negative gate exceptions.
* `Cslib.Circuits.Monotone.Negative.scheme`: the approximation scheme on multipartite graphs.
* `Cslib.Circuits.Monotone.Negative.acceptedColorings`: colourings accepted by a family of vertex
  sets.

## Main results

* `Cslib.Circuits.Monotone.Negative.card_sunflowerBad_le`: the colourings injective on the core of
  a sunflower but on none of its petals.
* `Cslib.Circuits.Monotone.Negative.half_le_card_acceptedColorings`: a nonempty approximator
  accepts many colourings.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/


open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone.Negative

open Cslib.Circuits.Clique Finset Relation Approximator

variable {n r p w : ℕ}

/-! ### Colourings bad for a sunflower -/

/-- The ordered pairs of distinct vertices of `s` whose first vertex is outside `K`. -/
def collisionPairs (K s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ((s \ K) ×ˢ s).filter fun uv => uv.1 ≠ uv.2

/-- An ordered pair of vertices belongs to `collisionPairs K s` if and only if its first vertex lies
in `s \ K`, its second vertex lies in `s`, and the two vertices are distinct. -/
@[simp] theorem mem_collisionPairs {K s : Finset (Fin n)} {uv : Fin n × Fin n} :
    uv ∈ collisionPairs K s ↔ uv.1 ∈ s ∧ uv.1 ∉ K ∧ uv.2 ∈ s ∧ uv.1 ≠ uv.2 := by
  simp [collisionPairs, and_assoc]

private theorem card_collisionPairs_le {K s : Finset (Fin n)} (hs : s.card ≤ w) :
    (collisionPairs K s).card ≤ w ^ 2 :=
  calc (collisionPairs K s).card ≤ ((s \ K) ×ˢ s).card := card_le_card (filter_subset _ _)
    _ = (s \ K).card * s.card := card_product _ _
    _ ≤ w * w := Nat.mul_le_mul ((card_le_card sdiff_subset).trans hs) hs
    _ = w ^ 2 := (pow_two w).symm

/-- A choice of a collision pair in every petal. -/
abbrev Profile (S : Finset (Finset (Fin n))) (K : Finset (Fin n)) : Type :=
  ∀ s : S, collisionPairs K s.val

private theorem card_profile_le {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hS : ∀ s ∈ S, s.card ≤ w) : Fintype.card (Profile S K) ≤ (w ^ 2) ^ S.card := by
  rw [Fintype.card_pi]
  calc ∏ s : S, Fintype.card (collisionPairs K s.val) ≤ ∏ _s : S, w ^ 2 :=
        prod_le_prod fun s _ =>
          (Fintype.card_coe _).trans_le (card_collisionPairs_le (hS s s.property))
    _ = (w ^ 2) ^ S.card := by simp

/-- The first vertices of the pairs of a profile. -/
private def selected {S : Finset (Finset (Fin n))} {K : Finset (Fin n)} (π : Profile S K) :
    Finset (Fin n) :=
  univ.image fun s => (π s).val.1

/-- When distinct members of `S` meet only inside `K`, as the petals of a sunflower with core `K`
do, the first vertex of a collision pair is private to its petal. -/
theorem fst_injective {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hS : (S : Set (Finset (Fin n))).Pairwise fun s t => s ∩ t ⊆ K)
    (π : Profile S K) : Function.Injective fun s : S => (π s).val.1 := fun s t hst => by
  by_contra hne
  have hst' : (π s).val.1 = (π t).val.1 := hst
  have hs := mem_collisionPairs.1 (π s).property
  exact hs.2.1 (hS s.property t.property (fun e => hne (Subtype.ext e))
    (mem_inter.2 ⟨hs.1, hst' ▸ (mem_collisionPairs.1 (π t).property).1⟩))

private theorem card_selected {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hS : (S : Set (Finset (Fin n))).Pairwise fun s t => s ∩ t ⊆ K)
    (π : Profile S K) : (selected π).card = S.card := by
  rw [selected, card_image_of_injective _ (fst_injective hS π), card_univ, Fintype.card_coe]

/-- The second vertex of a collision pair is not selected. -/
private theorem snd_notMem_selected {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hS : (S : Set (Finset (Fin n))).Pairwise fun s t => s ∩ t ⊆ K)
    (π : Profile S K) (s : S) : (π s).val.2 ∉ selected π := by
  intro h
  obtain ⟨t, -, hts⟩ := mem_image.1 h
  have hs := mem_collisionPairs.1 (π s).property
  have ht := mem_collisionPairs.1 (π t).property
  by_cases hst : s = t
  · subst hst
    exact hs.2.2.2 hts
  · exact ht.2.1 (hS s.property t.property (fun e => hst (Subtype.ext e))
      (mem_inter.2 ⟨hts ▸ hs.2.2.1, ht.1⟩))

/-- The colourings giving both vertices of every pair of a profile the same colour. -/
private def profileColorings (r : ℕ) {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (π : Profile S K) : Finset (Coloring n r) :=
  univ.filter fun c => ∀ s, c (π s).val.1 = c (π s).val.2

/-- The colourings of a profile are determined by their colours outside the selected vertices. -/
private theorem card_profileColorings_le {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hS : (S : Set (Finset (Fin n))).Pairwise fun s t => s ∩ t ⊆ K) (π : Profile S K) :
    (profileColorings r π).card ≤ r ^ (n - S.card) := by
  let O := univ \ selected π
  have hf : Function.Injective
      (fun (c : profileColorings r π) (v : O) => c.val v.val) := fun c d hcd =>
    Subtype.ext <| funext fun v => by
      by_cases hv : v ∈ selected π
      · obtain ⟨s, -, rfl⟩ := mem_image.1 hv
        rw [(mem_filter.1 c.property).2 s, (mem_filter.1 d.property).2 s]
        exact congrFun hcd ⟨_, mem_sdiff.2 ⟨mem_univ _, snd_notMem_selected hS π s⟩⟩
      · exact congrFun hcd ⟨v, mem_sdiff.2 ⟨mem_univ _, hv⟩⟩
  simpa only [O, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, card_univ_sdiff,
    card_selected hS π] using Fintype.card_le_of_injective _ hf

/-- A colouring injective on `K` but not on `s` has a collision pair in `s`. -/
private theorem exists_collisionPair {c : Coloring n r} {K s : Finset (Fin n)}
    (hK : Set.InjOn c K) (hs : ¬Set.InjOn c s) :
    ∃ uv : collisionPairs K s, c uv.val.1 = c uv.val.2 := by
  simp only [Set.InjOn, not_forall] at hs
  obtain ⟨u, hu, v, hv, hc, huv⟩ := hs
  by_cases huK : u ∈ K
  · exact ⟨⟨(v, u), mem_collisionPairs.2 ⟨hv, fun hvK => huv (hK huK hvK hc), hu, Ne.symm huv⟩⟩,
      hc.symm⟩
  · exact ⟨⟨(u, v), mem_collisionPairs.2 ⟨hu, huK, hv, huv⟩⟩, hc⟩

/-- The colourings injective on the core of a sunflower but on none of its petals. -/
def sunflowerBad (r : ℕ) (S : Finset (Finset (Fin n))) (K : Finset (Fin n)) :
    Finset (Coloring n r) :=
  univ.filter fun c => Set.InjOn c K ∧ ∀ s ∈ S, ¬Set.InjOn c s

/-- The number of negative errors charged to one pluck. -/
def pluckErrorCap (n r p w : ℕ) : ℕ := (w ^ 2) ^ p * r ^ (n - p)

/-- **Bad colourings of a sunflower.** At most `(w ^ 2) ^ p * r ^ (n - p)` colourings are injective
on the core of a sunflower with `p` petals of at most `w` vertices but on none of the petals. The
petals need only meet inside the core, not exactly in it. -/
theorem card_sunflowerBad_le {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hSp : S.card = p) (hS : (S : Set (Finset (Fin n))).Pairwise fun s t => s ∩ t ⊆ K)
    (hSw : ∀ s ∈ S, s.card ≤ w) :
    (sunflowerBad r S K).card ≤ pluckErrorCap n r p w := by
  classical
  have hle : (sunflowerBad r S K).card ≤ Fintype.card (Profile S K) * r ^ (n - S.card) :=
    (card_le_card_mul_of_forall_exists (t := (univ : Finset (Profile S K))) (profileColorings r)
      (fun c hc => by
        obtain ⟨hK, hs⟩ := (mem_filter.1 hc).2
        choose π hπ using fun s : S => exists_collisionPair hK (hs s.val s.property)
        exact ⟨π, mem_univ _, mem_filter.2 ⟨mem_univ _, hπ⟩⟩)
      fun π _ => card_profileColorings_le hS π).trans_eq (by rw [card_univ])
  exact hle.trans (hSp ▸ Nat.mul_le_mul_right _ (card_profile_le hSw))

/-! ### Errors of plucking -/

/-- The colourings accepted by `G` but not by `F`. -/
noncomputable def stepExceptions (r : ℕ) (F G : Finset (Finset (Fin n))) : Finset (Coloring n r) :=
  univ.filter fun c => Accepts G (ofColoring c) ∧ ¬Accepts F (ofColoring c)

/-- A colouring belongs to `stepExceptions r F G` if and only if `ofColoring c` is accepted by `G`
and rejected by `F`. -/
@[simp] theorem mem_stepExceptions {F G : Finset (Finset (Fin n))} {c : Coloring n r} :
    c ∈ stepExceptions r F G ↔ Accepts G (ofColoring c) ∧ ¬Accepts F (ofColoring c) := by
  simp [stepExceptions]

/-- One pluck makes at most `pluckErrorCap n r p w` negative errors. -/
private theorem card_stepExceptions_le_of_pluck {F G : Finset (Finset (Fin n))} (h : Pluck p F G)
    (hF : ∀ s ∈ F, s.card ≤ w) : (stepExceptions r F G).card ≤ pluckErrorCap n r p w := by
  obtain ⟨-, S, hSF, hSp, K, hSK, rfl⟩ := h
  refine (card_le_card fun c hc => ?_).trans
    (card_sunflowerBad_le hSp (hSK.2.imp fun _ _ h => h.subset) fun s hs => hF s (hSF hs))
  obtain ⟨⟨t, ht, hct⟩, hF'⟩ := mem_stepExceptions.1 hc
  refine mem_filter.2 ⟨mem_univ _, ?_, fun s hs hcs =>
    hF' ⟨s, hSF hs, contains_ofColoring_iff.2 hcs⟩⟩
  rcases mem_insert.1 ht with rfl | ht
  · exact contains_ofColoring_iff.1 hct
  · exact absurd ⟨t, (mem_sdiff.1 ht).1, hct⟩ hF'

/-- The negative exceptions between `F` and `H` are contained in the union of those between `F` and
`G` and those between `G` and `H`. -/
theorem stepExceptions_subset (r : ℕ) (F G H : Finset (Finset (Fin n))) :
    stepExceptions r F H ⊆ stepExceptions r F G ∪ stepExceptions r G H := fun c hc => by
  obtain ⟨hH, hF⟩ := mem_stepExceptions.1 hc
  by_cases hG : Accepts G (ofColoring c)
  · exact mem_union_left _ (mem_stepExceptions.2 ⟨hG, hF⟩)
  · exact mem_union_right _ (mem_stepExceptions.2 ⟨hH, hG⟩)

/-- `m` plucks make at most `m` times `pluckErrorCap n r p w` negative errors. -/
private theorem card_stepExceptions_le_of_relatesInSteps
    {F G : Finset (Finset (Fin n))}
    {m : ℕ} (h : RelatesInSteps (Pluck p) F G m) (hF : ∀ s ∈ F, s.card ≤ w) :
    (stepExceptions r F G).card ≤ m * pluckErrorCap n r p w := by
  induction h with
  | refl => simp [stepExceptions]
  | tail G H m hFG hGH ih =>
    calc (stepExceptions r F H).card
        ≤ (stepExceptions r F G ∪ stepExceptions r G H).card :=
          card_le_card (stepExceptions_subset r F G H)
      _ ≤ m * pluckErrorCap n r p w + pluckErrorCap n r p w :=
          (card_union_le _ _).trans (Nat.add_le_add ih (card_stepExceptions_le_of_pluck hGH
            (forall_card_le_of_relatesInSteps_pluck hFG hF)))
      _ = (m + 1) * pluckErrorCap n r p w := (Nat.succ_mul _ _).symm

/-- A plucking normalisation makes at most as many errors as `pluckErrorCap n r p w` times the
number of sets of the family. -/
theorem card_stepExceptions_pluckNormalForm_le {F : Finset (Finset (Fin n))}
    (hF : ∀ s ∈ F, s.card ≤ w) :
    (stepExceptions r F (pluckNormalForm p F)).card ≤ F.card * pluckErrorCap n r p w :=
  let ⟨_, hm, h⟩ := relatesInSteps_pluckNormalForm (p := p) F
  (card_stepExceptions_le_of_relatesInSteps h hF).trans (Nat.mul_le_mul_right _ hm)

/-! ### The approximation scheme -/

/-- The number of negative errors charged to each operation. -/
def errorCost (n r p w : ℕ) : signature.Op → ℕ
  | .const _ => pluckErrorCap n r p w
  | .or => 2 * sunflowerBound p w * pluckErrorCap n r p w
  | .and => sunflowerBound p w ^ 2 * pluckErrorCap n r p w

/-- The number of pre-plucked terms produced by `op`, multiplied by `pluckErrorCap n r p w`, is at
most `errorCost n r p w op`. -/
theorem card_gateTerms_le (op : Op) (A : Fin (signature.Arity op) → Approximator n p w) :
    (gateTerms w op fun i => (A i).terms).card * pluckErrorCap n r p w ≤
      errorCost n r p w op := by
  cases op with
  | const b =>
    exact (Nat.mul_le_mul_right _ (by cases b <;> simp [gateTerms])).trans_eq (one_mul _)
  | or =>
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (A 0).card_le (A 1).card_le).trans_eq (two_mul _).symm)))
  | and =>
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_image_le.trans <|
      (card_product _ _).trans_le <| (Nat.mul_le_mul (A 0).card_le (A 1).card_le).trans_eq
        (pow_two _).symm))

/-- The negative errors of a gate: those of plucking the sets produced at the gate. -/
noncomputable def exceptions (r : ℕ) (op : Op) (A : Fin (signature.Arity op) → Approximator n p w) :
    Finset (Coloring n r) :=
  stepExceptions r (gateTerms w op fun i => (A i).terms)
    (pluckNormalForm p (gateTerms w op fun i => (A i).terms))

variable [Fact (2 ≤ p)]

/-- Away from its exceptions, a gate is negatively correct on multipartite graphs. -/
theorem gate_correct (op : Op) (A : Fin (signature.Arity op) → Approximator n p w)
    (c : Coloring n r) (hc : c ∉ exceptions r op A) :
    (Approximator.interpretation op A).decode (ofColoring c) ≤
      Monotone.interpretation op fun i => (A i).decode (ofColoring c) := by
  rw [Bool.le_iff_imp, decode_eq_true, terms_interpretation]
  intro h
  obtain ⟨s, hs, hcs⟩ : Accepts (gateTerms w op fun i => (A i).terms) (ofColoring c) :=
    not_not.1 fun hG => hc (mem_stepExceptions.2 ⟨h, hG⟩)
  cases op with
  | const b => cases b <;> simp_all [gateTerms]
  | or =>
    rw [interpretation_or, Bool.or_eq_true, decode_eq_true, decode_eq_true]
    exact (mem_union.1 (mem_filter.1 hs).1).imp (fun h => ⟨s, h, hcs⟩) (fun h => ⟨s, h, hcs⟩)
  | and =>
    rw [interpretation_and, Bool.and_eq_true, decode_eq_true, decode_eq_true]
    obtain ⟨⟨t, u⟩, htu, rfl⟩ := mem_image.1 (mem_filter.1 hs).1
    have hj := Contains.of_join (x := ofColoring c) (s := t) (t := u) hcs
    exact ⟨⟨t, (mem_product.1 htu).1, hj.1⟩, ⟨u, (mem_product.1 htu).2, hj.2⟩⟩

/-- **Negative errors.** The approximation scheme on the complete multipartite graphs of
colourings with `r` colours: the approximate value is at most the exact one away from the errors
of plucking. -/
noncomputable def scheme (hw : 2 ≤ w) :
    Approximation.Scheme Monotone.interpretation (Approximator.interpretation (n := n) (p := p))
      (fun (A : Approximator n p w) (c : Coloring n r) => A.decode (ofColoring c))
      ofColoring Approximator.input where
  relation u v := v ≤ u
  relation_trans h h' := h'.trans h
  map_relation op _ _ h := interpretation_mono op h
  errorCost := errorCost n r p w
  exceptions := exceptions r
  input_correct c i := by rw [decode_input hw]
  gate_correct := gate_correct
  exceptions_card_le op A := (card_stepExceptions_pluckNormalForm_le
    fun _ => card_le_of_mem_gateTerms).trans (card_gateTerms_le op A)

/-! ### Approximators accept many colourings -/

/-- The colourings accepted by a family of vertex sets. -/
noncomputable def acceptedColorings (r : ℕ) (F : Finset (Finset (Fin n))) : Finset (Coloring n r) :=
  univ.filter fun c => Accepts F (ofColoring c)

/-- At most `w ^ 2 * r ^ (n - 1)` colourings are not injective on a set of at most `w`
vertices. -/
private theorem card_filter_not_injOn_le {s : Finset (Fin n)} (hs : s.card ≤ w) :
    (univ.filter fun c : Coloring n r => ¬Set.InjOn c s).card ≤ w ^ 2 * r ^ (n - 1) :=
  (card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, coe_empty ▸ Set.injOn_empty c, fun t ht =>
    (mem_singleton.1 ht) ▸ (mem_filter.1 hc).2⟩).trans ((card_sunflowerBad_le (K := ∅)
      (card_singleton s) (coe_singleton s ▸ Set.pairwise_singleton _ _)
      fun t ht => (mem_singleton.1 ht) ▸ hs).trans_eq (by rw [pluckErrorCap, pow_one]))

/-- **Approximators accept many colourings.** If `r` is at least twice `w ^ 2`, every nonempty
family of sets of at most `w` vertices accepts at least half of the colourings. -/
theorem half_le_card_acceptedColorings (hn : 0 < n) (hr : 2 * w ^ 2 ≤ r)
    {F : Finset (Finset (Fin n))} (hF : ∀ s ∈ F, s.card ≤ w) (hne : F.Nonempty) :
    r ^ n ≤ 2 * (acceptedColorings r F).card := by
  obtain ⟨s, hs⟩ := hne
  have hbad := card_filter_not_injOn_le (r := r) (hF s hs)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Coloring n r)))
    fun c => Set.InjOn c s
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsplit
  have hacc : (univ.filter fun c : Coloring n r => Set.InjOn c s).card ≤
      (acceptedColorings r F).card :=
    card_filter_le_card_filter fun _ _ hc => ⟨s, hs, contains_ofColoring_iff.2 hc⟩
  have hpow : 2 * (w ^ 2 * r ^ (n - 1)) ≤ r ^ n := by
    calc 2 * (w ^ 2 * r ^ (n - 1)) = 2 * w ^ 2 * r ^ (n - 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ r * r ^ (n - 1) := Nat.mul_le_mul_right _ hr
      _ = r ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

end Cslib.Circuits.Monotone.Negative

end

/- Source CslibFrontier.Computability.Circuit.Approximation.TwoSided; normalized SHA-256 a455e5485cce2bf78d40bb35d6b2c54c66e5ad2473aa2cae7132669faf9eeec1. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Two-sided approximation dichotomy

In Razborov's and Alon–Boppana's method of approximations [Razborov1985], [AlonBoppana1987],
[Jukna, Chapter 9][Jukna2012], a single approximate interpretation is paired with two one-sided
`Cslib.Circuits.Approximation.Scheme`s: a positive scheme on test inputs where the circuit outputs
`true` and a negative scheme on test inputs where it outputs `false`. If the circuit does not
exhaust the positive error budget, its approximate output is correct on at least one positive
sample (`Scheme.exists_mem_relation_of_cost_lt`). When every such approximate value also accepts a
large fraction of the negative samples, the circuit must instead exhaust the negative error budget
(`card_le_cost_or_le_mul_cost`, `card_le_mul_size_or_le_mul_size`).

## Main results

* `Cslib.Circuits.Approximation.Scheme.exists_mem_relation_of_cost_lt`: a circuit whose error cost
  is below `samples.card` is approximately correct on some sample.
* `Cslib.Circuits.Approximation.Scheme.card_filter_decode_eq_true_le_cost`: a circuit outputting
  `false` on `samples` has at most its negative error cost many samples decoding to `true`.
* `Cslib.Circuits.Approximation.card_le_cost_or_le_mul_cost`,
  `Cslib.Circuits.Approximation.card_le_mul_size_or_le_mul_size`: the two-sided separator
  dichotomy, in terms of `Program.cost` and in terms of `Circuit.size`.
* `Cslib.Circuits.Approximation.lt_of_le_mul_or_le_mul`: converts a two-sided linear budget
  dichotomy into a strict lower bound on size.

## References

* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
-/


namespace Cslib.Circuits.Approximation

open Finset

variable {σ : Signature} {A : Type*} {n : ℕ}

/-- If a circuit computes `target` on `samples` and its total error cost is strictly smaller than
`samples.card`, then its approximate output is correct on at least one sample in `samples`. -/
theorem Scheme.exists_mem_relation_of_cost_lt {U Sample : Type*}
    {exact : Interpretation σ U} {approx : Interpretation σ A} {decode : A → Sample → U}
    {exactInput : Sample → Fin n → U} {approxInput : Fin n → A}
    (S : Scheme exact approx decode exactInput approxInput)
    (samples : Finset Sample) (C : Circuit σ n 1) {target : Sample → U}
    (hC : ∀ s ∈ samples, C.eval exact (exactInput s) 0 = target s)
    (hcost : C.program.cost S.errorCost < samples.card) :
    ∃ s ∈ samples, S.relation (target s) (decode (C.eval approx approxInput 0) s) := by
  classical
  have hF := (S.card_failures_le_cost samples C hC).trans_lt hcost
  obtain ⟨s, hs, hns⟩ := exists_mem_notMem_of_card_lt_card hF
  exact ⟨s, hs, not_not.1 fun h => hns (S.mem_failures.2 ⟨hs, h⟩)⟩

/-- For a Boolean scheme rejecting the pair `(false, true)`, a circuit outputting `false` on every
sample of `samples` has at most `C.program.cost S.errorCost` samples in `samples` on which its
approximate output decodes to `true`. -/
theorem Scheme.card_filter_decode_eq_true_le_cost {Sample : Type*}
    {exact : Interpretation σ Bool} {approx : Interpretation σ A} {decode : A → Sample → Bool}
    {exactInput : Sample → Fin n → Bool} {approxInput : Fin n → A}
    (S : Scheme exact approx decode exactInput approxInput)
    (hrel : ¬S.relation false true) (samples : Finset Sample) (C : Circuit σ n 1)
    (hC : ∀ s ∈ samples, C.eval exact (exactInput s) 0 = false) :
    (samples.filter fun s => decode (C.eval approx approxInput 0) s = true).card ≤
      C.program.cost S.errorCost := by
  classical
  refine (card_le_card fun s hs => ?_).trans
    (S.card_failures_le_cost samples C (target := fun _ => false) hC)
  obtain ⟨hs, htrue⟩ := mem_filter.1 hs
  exact S.mem_failures.2 ⟨hs, htrue ▸ hrel⟩

variable {Pos Neg : Type*} {exact : Interpretation σ Bool} {approx : Interpretation σ A}
  {decodePos : A → Pos → Bool} {posInput : Pos → Fin n → Bool}
  {decodeNeg : A → Neg → Bool} {negInput : Neg → Fin n → Bool} {approxInput : Fin n → A}

/-- **Two-sided approximation dichotomy (by program cost).** Given a positive and a negative
scheme sharing the same approximate interpretation and inputs, if every approximate value
accepting some sample in `pos` accepts enough samples in `neg` that `M ≤ m * #accepted`, then any
circuit outputting `true` on `pos` and `false` on `neg` exhausts either the positive or the
negative error cost. -/
theorem card_le_cost_or_le_mul_cost
    (Spos : Scheme exact approx decodePos posInput approxInput)
    (Sneg : Scheme exact approx decodeNeg negInput approxInput)
    (hrelPos : ∀ {b}, Spos.relation true b → b = true)
    (hrelNeg : ¬Sneg.relation false true)
    (pos : Finset Pos) (neg : Finset Neg) {m M : ℕ} {C : Circuit σ n 1}
    (hCpos : ∀ x ∈ pos, C.eval exact (posInput x) 0 = true)
    (hCneg : ∀ y ∈ neg, C.eval exact (negInput y) 0 = false)
    (hsep : ∀ a : A, (∃ x ∈ pos, decodePos a x = true) →
      M ≤ m * (neg.filter fun y => decodeNeg a y = true).card) :
    pos.card ≤ C.program.cost Spos.errorCost ∨
      M ≤ m * C.program.cost Sneg.errorCost := by
  refine or_iff_not_imp_left.2 fun hpos => ?_
  obtain ⟨x, hx, hrel⟩ := Spos.exists_mem_relation_of_cost_lt pos C hCpos (not_le.1 hpos)
  exact (hsep _ ⟨x, hx, hrelPos hrel⟩).trans
    (Nat.mul_le_mul_left m (Sneg.card_filter_decode_eq_true_le_cost hrelNeg neg C hCneg))

/-- **Two-sided approximation dichotomy (by circuit size).** Specializing
`card_le_cost_or_le_mul_cost` to uniform per-gate error caps `δpos` and `δneg`, every separating
circuit satisfies either `pos.card ≤ δpos * C.size` or `M ≤ m * δneg * C.size`. -/
theorem card_le_mul_size_or_le_mul_size
    (Spos : Scheme exact approx decodePos posInput approxInput)
    (Sneg : Scheme exact approx decodeNeg negInput approxInput)
    (hrelPos : ∀ {b}, Spos.relation true b → b = true)
    (hrelNeg : ¬Sneg.relation false true)
    {δpos δneg m M : ℕ}
    (hδpos : ∀ op, Spos.errorCost op ≤ δpos)
    (hδneg : ∀ op, Sneg.errorCost op ≤ δneg)
    (pos : Finset Pos) (neg : Finset Neg) {C : Circuit σ n 1}
    (hCpos : ∀ x ∈ pos, C.eval exact (posInput x) 0 = true)
    (hCneg : ∀ y ∈ neg, C.eval exact (negInput y) 0 = false)
    (hsep : ∀ a : A, (∃ x ∈ pos, decodePos a x = true) →
      M ≤ m * (neg.filter fun y => decodeNeg a y = true).card) :
    pos.card ≤ δpos * C.size ∨ M ≤ m * δneg * C.size :=
  (card_le_cost_or_le_mul_cost Spos Sneg hrelPos hrelNeg pos neg hCpos hCneg hsep).imp
    (fun h => h.trans (C.program.cost_le_mul hδpos))
    fun h => (h.trans (Nat.mul_le_mul_left m (C.program.cost_le_mul hδneg))).trans_eq
      (Nat.mul_assoc _ _ _).symm

/-- If `s` meets at least one of the two linear lower bounds `B₁ ≤ δ₁ * s` or `B₂ ≤ δ₂ * s`, then
`s` strictly exceeds every `t` staying strictly below both budgets. -/
theorem lt_of_le_mul_or_le_mul {B₁ B₂ δ₁ δ₂ t s : ℕ}
    (h : B₁ ≤ δ₁ * s ∨ B₂ ≤ δ₂ * s) (h₁ : δ₁ * t < B₁) (h₂ : δ₂ * t < B₂) : t < s := by
  by_contra! hs
  rcases h with h' | h'
  · exact (h'.trans (Nat.mul_le_mul_left _ hs)).not_gt h₁
  · exact (h'.trans (Nat.mul_le_mul_left _ hs)).not_gt h₂

end Cslib.Circuits.Approximation

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Clique.LowerBound; normalized SHA-256 ad5df33527b5dec52f5bbd1c9c698d300bbee17f9be56102ebc678e6f5e3c9b1. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# Razborov's lower bound for monotone circuits computing cliques

Evaluate a monotone circuit computing `k`-clique in the approximate interpretation. On the
complete graphs on `k`-sets the circuit is right, so the approximator at its output is wrong on at
most `C(n, k)`-many of them only if the circuit is large (`Positive.scheme`); if it is right on one,
it is nonempty. A nonempty approximator accepts at least half of the colourings with `k - 1`
colours, on which the circuit is right and says `false`, so it is wrong on half of them, which
again needs a large circuit (`Negative.scheme`). Either way the circuit is large
(`choose_le_or_pow_le_mul_size`), with explicit bounds (`lt_size_of_computes_clique`)
[Razborov][Razborov1985], [Arora and Barak, Theorem 14.7][AroraBarak09].

The argument reads the circuit only on the two families of test inputs, so it applies to every
monotone circuit separating the graphs with a `k`-clique from the `(k - 1)`-colourable graphs
(`Cslib.Circuits.Clique.Separates`), not only to those computing `k`-clique
(`lt_size_of_separates`). Bounds on such separators transfer to resolution through monotone
feasible interpolation [Krajíček, Section 7][Krajicek1997].

## Main definitions

* `Cslib.Circuits.Monotone.negativeGateCap`: the bound on negative errors charged to any gate.
* `Cslib.Circuits.Monotone.outputApproximator`: the approximator at the output of a circuit.

## Main results

* `Cslib.Circuits.Monotone.separates_of_computes_clique`: a circuit computing `k`-clique separates
  the graphs with a `k`-clique from the `(k - 1)`-colourable graphs.
* `Cslib.Circuits.Monotone.choose_le_or_pow_le_mul_size`: the dichotomy, for separating circuits.
* `Cslib.Circuits.Monotone.lt_size_of_separates`,
  `Cslib.Circuits.Monotone.lt_size_of_computes_clique`: the lower bound with explicit parameters,
  for separating circuits and for circuits computing `k`-clique.

## References

* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 14.3][AroraBarak09]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 9][Jukna2012]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/


open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone

open Cslib.Circuits.Clique Finset Approximator

variable {n k p w : ℕ}

/-- The number of negative errors charged to any gate. -/
def negativeGateCap (n r p w : ℕ) : ℕ :=
  (2 * sunflowerBound p w + sunflowerBound p w ^ 2) * Negative.pluckErrorCap n r p w

private theorem Positive.errorCost_le (op : Op) :
    Positive.errorCost n k p w op ≤ Positive.errorCap n k p w := by
  cases op <;> simp [Positive.errorCost]

private theorem Negative.errorCost_le (hp : 2 ≤ p) (r : ℕ) (op : Op) :
    Negative.errorCost n r p w op ≤ negativeGateCap n r p w := by
  have hB := sunflowerBound_pos hp w
  unfold negativeGateCap
  cases op with
  | const => exact Nat.le_mul_of_pos_left _ (by omega)
  | or => exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  | and => exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

variable [Fact (2 ≤ p)]

/-- The approximator of the output of a circuit. -/
noncomputable def outputApproximator (C : Circuit signature (edgeCount n) 1) : Approximator n p w :=
  C.eval Approximator.interpretation Approximator.input 0

/-- If the circuit is small and accepts the complete graph on every `k`-set, the approximator of
its output is right on one of them, and so is nonempty. -/
theorem nonempty_outputApproximator (hw : 2 ≤ w) (hk : w + 1 ≤ k)
    {C : Circuit signature (edgeCount n) 1}
    (hC : ∀ s : Finset (Fin n), s.card = k → C.eval interpretation (ofFinset s) 0 = true)
    (hC' : Positive.errorCap n k p w * C.size < n.choose k) :
    (outputApproximator C : Approximator n p w).terms.Nonempty := by
  have hcard : (univ : Finset (CliqueSet n k)).card = n.choose k := by
    rw [card_univ, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  obtain ⟨_, -, hc⟩ := (Positive.scheme (n := n) (k := k) (p := p)
    hw hk).exists_mem_relation_of_cost_lt univ C
    (fun c _ => hC c.val (mem_powersetCard.1 c.property).2)
    (((C.program.cost_le_mul Positive.errorCost_le).trans_lt hC').trans_eq hcard.symm)
  obtain ⟨s, hs, -⟩ := decode_eq_true.1 (Bool.eq_true_of_true_le hc)
  exact ⟨s, hs⟩

/-- **Razborov's dichotomy.** A monotone circuit separating the graphs with a `k`-clique from the
`(k - 1)`-colourable graphs on `n` vertices, such as one computing `k`-clique, exhausts the positive
or the negative error budget of the approximators with `p` petals and width `w`. -/
theorem choose_le_or_pow_le_mul_size (hw : 2 ≤ w) (hk : w + 1 ≤ k) (hr : 2 * w ^ 2 ≤ k - 1)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) :
    n.choose k ≤ Positive.errorCap n k p w * C.size ∨
      (k - 1) ^ n ≤ 2 * negativeGateCap n (k - 1) p w * C.size := by
  have hcard : (univ : Finset (CliqueSet n k)).card = n.choose k := by
    rw [card_univ, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Approximation.card_le_mul_size_or_le_mul_size
    (Positive.scheme (n := n) (k := k) (p := p) hw hk)
    (Negative.scheme (n := n) (r := k - 1) (p := p) hw)
    Bool.eq_true_of_true_le (fun h => Bool.false_ne_true (h rfl))
    Positive.errorCost_le (Negative.errorCost_le Fact.out _) univ univ
    (fun c _ => hC.ofFinset_eq_true (mem_powersetCard.1 c.property).2)
    (fun c _ => hC.ofColoring_eq_false c)
    fun a ⟨c, _, hc⟩ => ?_
  have hn : 0 < n := by
    have := c.val.card_le_univ
    rw [(mem_powersetCard.1 c.property).2, Fintype.card_fin] at this
    omega
  obtain ⟨s, hs, -⟩ := decode_eq_true.1 hc
  refine (Negative.half_le_card_acceptedColorings (r := k - 1) hn hr a.card_le_of_mem
    ⟨s, hs⟩).trans (Nat.mul_le_mul_left 2 (card_le_card fun y hy => ?_))
  exact mem_filter.2 ⟨mem_univ _, decode_eq_true.2 (mem_filter.1 hy).2⟩

omit [Fact (2 ≤ p)] in
/-- **Razborov's lower bound for separating circuits.** Every monotone circuit separating the graphs
with a `k`-clique from the `(k - 1)`-colourable graphs on `n` vertices has more than `s` gates, for
every `s` below both error budgets of the approximators with `p ≥ 2` petals and width `w ≥ 2`, if
`w + 1 ≤ k` and `2 w ^ 2 ≤ k - 1`. -/
theorem lt_size_of_separates (hp : 2 ≤ p) (hw : 2 ≤ w) (hk : w + 1 ≤ k)
    (hr : 2 * w ^ 2 ≤ k - 1) {s : ℕ} (hpos : Positive.errorCap n k p w * s < n.choose k)
    (hneg : 2 * negativeGateCap n (k - 1) p w * s < (k - 1) ^ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) :
    s < C.size :=
  have : Fact (2 ≤ p) := ⟨hp⟩
  Approximation.lt_of_le_mul_or_le_mul (choose_le_or_pow_le_mul_size (p := p) hw hk hr hC)
    hpos hneg

omit [Fact (2 ≤ p)] in
/-- A circuit computing `k`-clique separates the graphs with a `k`-clique from the `r`-colourable
graphs, for `r < k`. -/
theorem separates_of_computes_clique {r : ℕ} (hr : r < k) {C : Circuit signature (edgeCount n) 1}
    (hC : C.Computes interpretation (single (clique n k))) :
    Separates k r fun x => C.eval interpretation x 0 := by
  rw [show (fun x => C.eval interpretation x 0) = clique n k from
    funext fun x => by rw [hC, single_apply]]
  exact separates_clique hr

omit [Fact (2 ≤ p)] in
/-- **Razborov's lower bound.** Every monotone circuit computing `k`-clique on `n` vertices has more
than `s` gates, for every `s` below both error budgets of the approximators with `p ≥ 2` petals and
width `w ≥ 2`, if `w + 1 ≤ k` and `2 w ^ 2 ≤ k - 1`. -/
theorem lt_size_of_computes_clique (hp : 2 ≤ p) (hw : 2 ≤ w) (hk : w + 1 ≤ k)
    (hr : 2 * w ^ 2 ≤ k - 1) {s : ℕ} (hpos : Positive.errorCap n k p w * s < n.choose k)
    (hneg : 2 * negativeGateCap n (k - 1) p w * s < (k - 1) ^ n)
    {C : Circuit signature (edgeCount n) 1} (hC : C.Computes interpretation (single (clique n k))) :
    s < C.size :=
  lt_size_of_separates hp hw hk hr hpos hneg (separates_of_computes_clique (by omega) hC)

end Cslib.Circuits.Monotone

end

/- Source CslibFrontier.Foundations.Data.Nat.Choose; normalized SHA-256 ce7a9187d623266a89c412267b4b9c64aed86aad7c2112ce78629b7dfbef278f. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Aviv Bar Natan
-/

-- upstream: candidate (to Mathlib's `Mathlib/Combinatorics/Choose/Bounds.lean` or cslib)


/-!
# Scaling bounds for binomial coefficients

Scaling the ground set by `q` scales the number of `d`-subsets by at least `q ^ d`
(`Nat.pow_mul_choose_le_choose_mul`). Consequently a fixed `d`-subset of the ground set lies in at
most a `q ^ (-d)` fraction of the `k`-subsets when the ground set has at least `q k` elements
(`Nat.pow_mul_choose_sub_le_choose`). Lowering `ℓ` by `s` scales the number of `ℓ`-subsets of an
`m`-set by at most `(ℓ / (m - ℓ + 1)) ^ s` (`Nat.choose_sub_mul_pow_le`), so by at most
`q ^ (-s)` when `(q + 1) ℓ ≤ m` (`Nat.pow_mul_choose_sub_le_choose_of_mul_le`). Conversely,
descending factorials and binomial coefficients grow at least as fast as powers on larger ground
sets (`Nat.descFactorial_mul_pow_le`, `Nat.choose_mul_pow_le`), which gives the block-avoidance
estimate `2 ^ r * C(b * m - m, b * r) ≤ C(b * m, b * r)` (`Nat.two_pow_mul_choose_sub_le`).
Shrinking the ground set from `m` to `d` shrinks the number of `s`-subsets by at most
`((m + 1 - s) / (d + 1 - s)) ^ s` (`Nat.pow_mul_choose_le_choose_mul_pow`), the estimate behind
the Kővári–Sós–Turán bound.

The exponent of two in `C(2n, n)` equals the sum of the binary digits of `n`
(`Nat.factorization_centralBinom_two`). This is the central-binomial case of Kummer's theorem.
The proof uses Mathlib's Legendre formula for `n!` and the identity
`C(2n, n) · n! · n! = (2n)!`.

The number `n.multichoose k` of multisets of size `k` in `n` elements satisfies
`n.multichoose (k + 1) * (k + 1) = n.multichoose k * (n + k)`. Iterating this recurrence
compares the coefficients at two sizes with a power of one ratio. These are the successive
ratio bounds for the dimensions of spaces of homogeneous polynomials in
[OpenAI, §3][OpenAI2026DepthFive].

## Main results

* `Nat.pow_mul_descFactorial_le`, `Nat.pow_mul_choose_le_choose_mul`,
  `Nat.pow_mul_choose_sub_le_choose`: scaling the ground set scales descending factorials and
  binomial coefficients.
* `Nat.choose_sub_mul_pow_le`, `Nat.pow_mul_choose_sub_le_choose_of_mul_le`: lowering the subset
  size scales the binomial coefficient.
* `Nat.pow_mul_choose_le_choose_mul_pow`: shrinking the ground set shrinks the binomial
  coefficient by at most a power.
* `Nat.descFactorial_mul_pow_le`, `Nat.choose_mul_pow_le`,
  `Nat.choose_mul_sub_mul_pow_le`, `Nat.two_mul_pred_pow_le`, `Nat.two_pow_mul_choose_sub_le`:
  power comparisons and the block-avoidance binomial estimate.
* `Nat.choose_le_two_pow_mul_choose_sub`, `Nat.choose_le_two_pow_mul_choose_sub_of_two_mul_le`:
  shrinking the ground set by `d` scales `U.choose k` by at most `2 ^ k * (U - d).choose k` (when
  `2 * d + k ≤ U + 1`) or `2 ^ d * (U - d).choose k` (when `2 * k ≤ U - d + 1`).
* `Nat.prod_choose_partition_mul_pow_factorial`: ordered equal-block partition identity
  `(∏ i : Fin F, ((F - i.val) * m).choose m) * m.factorial ^ F = (F * m).factorial`.
* `Nat.pow_four_add_one_eq_choose`: binomial expansion
  `(m + 1) ^ 4 = 1 + 15 * m + 50 * C(m, 2) + 60 * C(m, 3) + 24 * C(m, 4)`.
* `Nat.factorization_centralBinom_two`: the exponent of two in `C(2n, n)` is the binary digit
  sum of `n`.
* `Nat.multichoose_succ_mul`: the recurrence in the size.
* `Nat.multichoose_succ_sub_mul_pow_le`: lowering the size by `i` multiplies the coefficient
  by at most `(a / (a + n)) ^ i`.
* `Nat.multichoose_add_mul_pow_le`: raising the size by `j` multiplies the coefficient by at
  most `((b + n) / b) ^ j`.

## References

* [OpenAI, *Homogeneous depth-five lower bounds for iterated matrix
  multiplication*][OpenAI2026DepthFive], §3 (unrefereed preprint)
-/


section

open scoped BigOperators

namespace Nat

/-- Termwise comparison of descending factorials: if `A (x - i) ≤ (y - i) B` for every `i < k`,
then `A ^ k x^{(k)} ≤ y^{(k)} B ^ k`. -/
private theorem pow_mul_descFactorial_le_descFactorial_mul_pow {A B x y : ℕ} (k : ℕ)
    (h : ∀ i < k, A * (x - i) ≤ (y - i) * B) :
    A ^ k * x.descFactorial k ≤ y.descFactorial k * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descFactorial_succ, descFactorial_succ, pow_succ, pow_succ]
    calc A ^ k * A * ((x - k) * x.descFactorial k)
        = A ^ k * x.descFactorial k * (A * (x - k)) := by ring
      _ ≤ y.descFactorial k * B ^ k * ((y - k) * B) :=
          Nat.mul_le_mul (ih fun i hi => h i (by omega)) (h k (by omega))
      _ = (y - k) * y.descFactorial k * (B ^ k * B) := by ring

/-- The binomial form of `pow_mul_descFactorial_le_descFactorial_mul_pow`: if
`A (x - i) ≤ (y - i) B` for every `i < k`, then `A ^ k C(x, k) ≤ C(y, k) B ^ k`. -/
private theorem pow_mul_choose_le_choose_mul_pow_of_le {A B x y : ℕ} (k : ℕ)
    (h : ∀ i < k, A * (x - i) ≤ (y - i) * B) :
    A ^ k * x.choose k ≤ y.choose k * B ^ k := by
  have H := pow_mul_descFactorial_le_descFactorial_mul_pow k h
  rw [descFactorial_eq_factorial_mul_choose, descFactorial_eq_factorial_mul_choose] at H
  exact Nat.le_of_mul_le_mul_left (c := k.factorial) (by linarith) (factorial_pos k)

/-- One factor of `pow_mul_descFactorial_le`: `q (k - i) ≤ q k - i` for `1 ≤ q`, stated with a
factor `1` to fit `pow_mul_descFactorial_le_descFactorial_mul_pow`. -/
private theorem mul_sub_le_mul_sub {q : ℕ} (hq : 1 ≤ q) (k i : ℕ) :
    q * (k - i) ≤ (q * k - i) * 1 := by
  rw [Nat.mul_one, Nat.mul_sub_left_distrib]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left i (by omega)) (q * k)

/-- Scaling the ground set by `q ≥ 1` scales a descending factorial by at least `q ^ d`. -/
theorem pow_mul_descFactorial_le {q : ℕ} (hq : 1 ≤ q) (k d : ℕ) :
    q ^ d * k.descFactorial d ≤ (q * k).descFactorial d := by
  simpa using pow_mul_descFactorial_le_descFactorial_mul_pow d fun i _ => mul_sub_le_mul_sub hq k i

/-- Scaling the ground set by `q ≥ 1` scales the number of `d`-subsets by at least `q ^ d`. -/
theorem pow_mul_choose_le_choose_mul {q : ℕ} (hq : 1 ≤ q) (k d : ℕ) :
    q ^ d * k.choose d ≤ (q * k).choose d := by
  simpa using pow_mul_choose_le_choose_mul_pow_of_le d fun i _ => mul_sub_le_mul_sub hq k i

/-- A `d`-subset of an `n`-set lies in at most a `q ^ (-d)` fraction of its `k`-subsets when
`q k ≤ n`. -/
theorem pow_mul_choose_sub_le_choose {q n k d : ℕ} (hq : 1 ≤ q) (hd : d ≤ k) (hn : q * k ≤ n) :
    q ^ d * (n - d).choose (k - d) ≤ n.choose k := by
  have h := Nat.mul_le_mul_right ((n - d).choose (k - d))
    ((pow_mul_choose_le_choose_mul hq k d).trans (choose_le_choose d hn))
  rw [← choose_mul (n := n) hd] at h
  exact Nat.le_of_mul_le_mul_left (c := k.choose d) (by linarith) (choose_pos hd)

/-- Lowering `ℓ` by `s` scales the number of `ℓ`-subsets of an `m`-set by at most
`(ℓ / (m - ℓ + 1)) ^ s`. -/
theorem choose_sub_mul_pow_le {m ℓ s : ℕ} (hs : s ≤ ℓ) (hℓ : ℓ ≤ m) :
    m.choose (ℓ - s) * (m - ℓ + 1) ^ s ≤ m.choose ℓ * ℓ ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    -- one step down: `C(m, j) (m - j) = C(m, j + 1) (j + 1)` at `j = ℓ - s - 1`
    have hstep := choose_succ_right_eq m (ℓ - (s + 1))
    rw [show ℓ - (s + 1) + 1 = ℓ - s by omega] at hstep
    have h₁ : m.choose (ℓ - (s + 1)) * (m - ℓ + 1) ≤ m.choose (ℓ - s) * ℓ :=
      calc m.choose (ℓ - (s + 1)) * (m - ℓ + 1)
          ≤ m.choose (ℓ - (s + 1)) * (m - (ℓ - (s + 1))) := Nat.mul_le_mul_left _ (by omega)
        _ = m.choose (ℓ - s) * (ℓ - s) := hstep.symm
        _ ≤ m.choose (ℓ - s) * ℓ := Nat.mul_le_mul_left _ (by omega)
    calc m.choose (ℓ - (s + 1)) * (m - ℓ + 1) ^ (s + 1)
        = m.choose (ℓ - (s + 1)) * (m - ℓ + 1) * (m - ℓ + 1) ^ s := by ring
      _ ≤ m.choose (ℓ - s) * ℓ * (m - ℓ + 1) ^ s := Nat.mul_le_mul_right _ h₁
      _ = m.choose (ℓ - s) * (m - ℓ + 1) ^ s * ℓ := by ring
      _ ≤ m.choose ℓ * ℓ ^ s * ℓ := Nat.mul_le_mul_right _ (ih (by omega))
      _ = m.choose ℓ * ℓ ^ (s + 1) := by ring

/-- If `ℓ` and `q ℓ` together fit into `m`, lowering `ℓ` by `s ≤ ℓ` divides the number of
`ℓ`-subsets of an `m`-set by at least `q ^ s`. -/
theorem pow_mul_choose_sub_le_choose_of_mul_le {m ℓ s q : ℕ} (hs : s ≤ ℓ)
    (hℓ : (q + 1) * ℓ ≤ m) : q ^ s * m.choose (ℓ - s) ≤ m.choose ℓ := by
  have hℓm : ℓ ≤ m := (Nat.le_mul_of_pos_left ℓ (by omega)).trans hℓ
  have hqℓ : q * ℓ ≤ m - ℓ + 1 := by rw [Nat.add_mul, one_mul] at hℓ; omega
  refine Nat.le_of_mul_le_mul_right (c := (m - ℓ + 1) ^ s) ?_ (Nat.pow_pos (by omega))
  calc q ^ s * m.choose (ℓ - s) * (m - ℓ + 1) ^ s
      ≤ q ^ s * (m.choose ℓ * ℓ ^ s) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (choose_sub_mul_pow_le hs hℓm)
    _ = m.choose ℓ * (q * ℓ) ^ s := by rw [Nat.mul_pow]; ring
    _ ≤ m.choose ℓ * (m - ℓ + 1) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqℓ s)

/-- One factor of `descFactorial_mul_pow_le`: `n (s - i) ≤ (n - i) s` for `s ≤ n`. -/
private theorem mul_sub_le_sub_mul {s n : ℕ} (h : s ≤ n) (i : ℕ) : n * (s - i) ≤ (n - i) * s := by
  rcases le_or_gt i s with his | his
  · zify [his, his.trans h]
    nlinarith
  · simp [Nat.sub_eq_zero_of_le his.le]

/-- Descending factorials compare like powers: `s^{(k)} / n^{(k)} ≤ (s / n)^k` for `s ≤ n`. -/
theorem descFactorial_mul_pow_le {s n : ℕ} (h : s ≤ n) (k : ℕ) :
    s.descFactorial k * n ^ k ≤ s ^ k * n.descFactorial k := by
  rw [Nat.mul_comm, Nat.mul_comm (s ^ k)]
  exact pow_mul_descFactorial_le_descFactorial_mul_pow k fun i _ => mul_sub_le_sub_mul h i

/-- For `a ≤ s`, `C(a, k) * s ^ k ≤ C(s, k) * a ^ k`. -/
theorem choose_mul_pow_le {a s : ℕ} (has : a ≤ s) (k : ℕ) :
    a.choose k * s ^ k ≤ s.choose k * a ^ k := by
  rw [Nat.mul_comm]
  exact pow_mul_choose_le_choose_mul_pow_of_le k fun i _ => mul_sub_le_sub_mul has i

/-- Shrinking the ground set from `m` to `d ≤ m` shrinks the number of `s`-subsets by at most
`((m + 1 - s) / (d + 1 - s)) ^ s`: `(d + 1 - s) ^ s C(m, s) ≤ C(d, s) (m + 1 - s) ^ s`. -/
theorem pow_mul_choose_le_choose_mul_pow {d m s : ℕ} (hdm : d ≤ m) :
    (d + 1 - s) ^ s * m.choose s ≤ d.choose s * (m + 1 - s) ^ s := by
  rcases Nat.lt_or_ge d s with hds | hsd
  · rcases s with _ | s
    · simp
    · have h0 : d + 1 - (s + 1) = 0 := by omega
      simp [h0]
  -- for `i < s ≤ d ≤ m`: `(d + 1 - s) (m - i) ≤ (d - i) (m + 1 - s)`
  refine pow_mul_choose_le_choose_mul_pow_of_le s fun k hk => ?_
  zify [hsd.trans d.le_succ, hk.le.trans (hsd.trans hdm), hk.le.trans hsd,
    hsd.trans (hdm.trans m.le_succ)]
  nlinarith

/-- `C(b * m - m, k) * b ^ k ≤ C(b * m, k) * (b - 1) ^ k`. -/
theorem choose_mul_sub_mul_pow_le (b m k : ℕ) :
    (b * m - m).choose k * b ^ k ≤ (b * m).choose k * (b - 1) ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases k with _ | k <;> simp
  · rw [show b * m - m = (b - 1) * m by rw [Nat.sub_mul, one_mul]]
    have h := choose_mul_pow_le (Nat.mul_le_mul_right m (Nat.sub_le b 1)) k
    rw [Nat.mul_pow, Nat.mul_pow] at h
    exact Nat.le_of_mul_le_mul_right (c := m ^ k) (by linarith) (by positivity)

/-- Bernoulli's inequality in `ℕ`: for `1 ≤ n`, `d ^ n + n * d ^ (n - 1) ≤ (d + 1) ^ n`. -/
private theorem pow_add_mul_pow_sub_one_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    d ^ n + n * d ^ (n - 1) ≤ (d + 1) ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc d ^ (k + 2) + (k + 2) * d ^ (k + 1)
        = (d ^ (k + 1) + (k + 1) * d ^ k) * d + d ^ (k + 1) := by ring
      _ ≤ (d ^ (k + 1) + (k + 1) * d ^ k) * d + d ^ (k + 1) + (k + 1) * d ^ k :=
          Nat.le_add_right _ _
      _ = (d ^ (k + 1) + (k + 1) * d ^ k) * (d + 1) := by ring
      _ ≤ (d + 1) ^ (k + 1) * (d + 1) := Nat.mul_le_mul_right (d + 1) ih
      _ = (d + 1) ^ (k + 2) := by ring

/-- For `1 ≤ b`, `2 * (b - 1) ^ b ≤ b ^ b`. -/
theorem two_mul_pred_pow_le {b : ℕ} (hb : 1 ≤ b) :
    2 * (b - 1) ^ b ≤ b ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  calc 2 * d ^ (d + 1)
      = d ^ (d + 1) + d * d ^ d := by ring
    _ ≤ d ^ (d + 1) + (d + 1) * d ^ d :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (d ^ d) (Nat.le_succ d)) _
    _ ≤ (d + 1) ^ (d + 1) := pow_add_mul_pow_sub_one_le d (Nat.succ_pos d)

/-- For `1 ≤ b`, `2 ^ r * C(b * m - m, b * r) ≤ C(b * m, b * r)`. -/
theorem two_pow_mul_choose_sub_le {b m : ℕ} (hb : 1 ≤ b) (r : ℕ) :
    2 ^ r * (b * m - m).choose (b * r) ≤ (b * m).choose (b * r) := by
  have hpow : 2 ^ r * (b - 1) ^ (b * r) ≤ b ^ (b * r) :=
    calc 2 ^ r * (b - 1) ^ (b * r)
        = (2 * (b - 1) ^ b) ^ r := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ (b ^ b) ^ r := Nat.pow_le_pow_left (two_mul_pred_pow_le hb) r
      _ = b ^ (b * r) := by rw [← pow_mul]
  have hchoose := choose_mul_sub_mul_pow_le b m (b * r)
  refine Nat.le_of_mul_le_mul_right (c := b ^ (b * r)) ?_ (by positivity)
  calc 2 ^ r * (b * m - m).choose (b * r) * b ^ (b * r)
      = 2 ^ r * ((b * m - m).choose (b * r) * b ^ (b * r)) := by ring
    _ ≤ 2 ^ r * ((b * m).choose (b * r) * (b - 1) ^ (b * r)) := by gcongr
    _ = (b * m).choose (b * r) * (2 ^ r * (b - 1) ^ (b * r)) := by ring
    _ ≤ (b * m).choose (b * r) * b ^ (b * r) := by gcongr

/-- Shrinking `U` by `d` (`k ≤ U - d`, `2 * d + k ≤ U + 1`) multiplies `choose · k` by `≤ 2 ^ k`. -/
theorem choose_le_two_pow_mul_choose_sub {U d k : ℕ} (hk : k ≤ U - d) (h : 2 * d + k ≤ U + 1) :
    U.choose k ≤ 2 ^ k * (U - d).choose k := by
  refine Nat.le_of_mul_le_mul_left (c := (U - d + 1 - k) ^ k) ?_ (Nat.pow_pos (by omega))
  calc (U - d + 1 - k) ^ k * U.choose k
      ≤ (U - d).choose k * (U + 1 - k) ^ k :=
        Nat.pow_mul_choose_le_choose_mul_pow (d := U - d) (m := U) (s := k) (Nat.sub_le U d)
    _ ≤ (U - d).choose k * (2 * (U - d + 1 - k)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
    _ = (U - d + 1 - k) ^ k * (2 ^ k * (U - d).choose k) := by rw [Nat.mul_pow]; ring

/-- Shrinking `N` by `d` (`k ≤ N - d`, `2 * k ≤ N - d + 1`) multiplies `choose · k` by `≤ 2 ^ d`. -/
theorem choose_le_two_pow_mul_choose_sub_of_two_mul_le {N d k : ℕ}
    (hk : k ≤ N - d) (h2k : 2 * k ≤ N - d + 1) :
    N.choose k ≤ 2 ^ d * (N - d).choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using Nat.one_le_two_pow
  have h1 := choose_mul (n := N) (k := k + d) (s := k) (Nat.le_add_right k d)
  have h2 := choose_mul (n := N) (k := k + d) (s := d) (Nat.le_add_left d k)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel, ← choose_symm_add] at h2
  have hle := Nat.mul_le_mul_right ((N - d).choose k)
    (choose_le_two_pow_mul_choose_sub (U := N) (d := k) (k := d) (by omega) (by omega))
  exact Nat.le_of_mul_le_mul_right (c := (N - k).choose d)
    (by nlinarith [h1.symm.trans h2]) (choose_pos (by omega))

/-- Multinomial identity `(∏_{i < F} C((F - i) * m, m)) * (m!)^F = (F * m)!` counting ordered
partitions of an `(F * m)`-element set into `F` blocks of size `m`. -/
theorem prod_choose_partition_mul_pow_factorial (F m : ℕ) :
    (∏ i : Fin F, ((F - i.val) * m).choose m) * m.factorial ^ F = (F * m).factorial := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, pow_succ,
      show (∏ i : Fin F, ((F + 1 - (Fin.succ i).val) * m).choose m) =
        ∏ i : Fin F, ((F - i.val) * m).choose m from Finset.prod_congr rfl fun i _ => by simp]
    have hchoose := choose_mul_factorial_mul_factorial
      (show m ≤ (F + 1) * m from Nat.le_mul_of_pos_left m (Nat.succ_pos F))
    rw [show (F + 1) * m - m = F * m by rw [Nat.succ_mul, Nat.add_sub_cancel]] at hchoose
    calc ((F + 1) * m).choose m * (∏ i : Fin F, ((F - i.val) * m).choose m) *
          (m.factorial ^ F * m.factorial)
        = ((F + 1) * m).choose m * m.factorial * (F * m).factorial := by rw [← ih]; ring
      _ = ((F + 1) * m).factorial := hchoose

/-- Binomial expansion `(m + 1) ^ 4 = 1 + 15 * m + 50 * C(m, 2) + 60 * C(m, 3) + 24 * C(m, 4)`. -/
theorem pow_four_add_one_eq_choose (m : ℕ) :
    (m + 1) ^ 4 = 1 + 15 * m + 50 * m.choose 2 + 60 * m.choose 3 + 24 * m.choose 4 := by
  rcases m with _ | _ | _ | n
  · decide
  · decide
  · decide
  · have h2 : 2 * (n + 3).choose 2 = (n + 2) * (n + 3) := by
      simpa [Nat.descFactorial_succ, Nat.factorial] using
        ((n + 3).descFactorial_eq_factorial_mul_choose 2).symm
    have h3 : 6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) := by
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc] using
        ((n + 3).descFactorial_eq_factorial_mul_choose 3).symm
    have h4 : 24 * (n + 3).choose 4 = n * ((n + 1) * (n + 2) * (n + 3)) := by
      simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc] using
        ((n + 3).descFactorial_eq_factorial_mul_choose 4).symm
    nlinarith

end Nat

end

namespace Nat

/-- The exponent of two in the central binomial coefficient `C(2n, n)` is the sum of the binary
digits of `n`. This is the `p = 2`, `k = n` case of Mathlib's Kummer theorem
`sub_one_mul_multiplicity_choose_eq_sub_sum_digits'`, simplified using that `2 * n` and `n` have
the same binary digit sum. -/
theorem factorization_centralBinom_two (n : ℕ) :
    n.centralBinom.factorization 2 = (Nat.digits 2 n).sum := by
  have hprod : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [centralBinom_eq_two_mul_choose, two_mul] using
      add_choose_mul_factorial_mul_factorial n n
  have h := congrArg (fun a : ℕ => a.factorization 2) hprod
  rw [factorization_mul (mul_ne_zero (centralBinom_ne_zero n) (factorial_ne_zero n))
      (factorial_ne_zero n),
    factorization_mul (centralBinom_ne_zero n) (factorial_ne_zero n)] at h
  simp only [Finsupp.add_apply, factorization_factorial_mul prime_two] at h
  have hLegendre : n.factorial.factorization 2 = n - (Nat.digits 2 n).sum := by
    simpa using sub_one_mul_factorization_factorial (n := n) prime_two
  have hDigits := digit_sum_le 2 n
  omega

end Nat

namespace Nat

/-- The recurrence of multiset coefficients in the size of the multiset. -/
theorem multichoose_succ_mul (n k : ℕ) :
    n.multichoose (k + 1) * (k + 1) = n.multichoose k * (n + k) := by
  cases n with
  | zero => cases k <;> simp
  | succ n =>
    rw [multichoose_eq, multichoose_eq, show n + 1 + (k + 1) - 1 = n + k + 1 by lia,
      show n + 1 + k - 1 = n + k by lia, ← add_one_mul_choose_eq]
    ring

/-- Lowering the size from `a` to `a - i` multiplies a multiset coefficient in `n + 1` elements
by at most `(a / (a + n)) ^ i`. -/
theorem multichoose_succ_sub_mul_pow_le (n : ℕ) {a i : ℕ} (h : i ≤ a) :
    (n + 1).multichoose (a - i) * (a + n) ^ i ≤ (n + 1).multichoose a * a ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨c, rfl⟩ : ∃ c, a = c + (i + 1) := ⟨a - (i + 1), by lia⟩
    have ih := ih (by lia)
    rw [show c + (i + 1) - i = c + 1 by lia] at ih
    rw [show c + (i + 1) - (i + 1) = c by lia]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < n + 1 + c by lia)
    calc (n + 1).multichoose c * (c + (i + 1) + n) ^ (i + 1) * (n + 1 + c)
        = (n + 1).multichoose c * (n + 1 + c) * (c + (i + 1) + n) ^ (i + 1) := by ring
      _ = (n + 1).multichoose (c + 1) * (c + (i + 1) + n) ^ i *
            ((c + 1) * (c + (i + 1) + n)) := by rw [← multichoose_succ_mul]; ring
      _ ≤ (n + 1).multichoose (c + (i + 1)) * (c + (i + 1)) ^ i *
            ((c + (i + 1)) * (n + 1 + c)) := Nat.mul_le_mul ih (by nlinarith [Nat.zero_le (i * n)])
      _ = (n + 1).multichoose (c + (i + 1)) * (c + (i + 1)) ^ (i + 1) * (n + 1 + c) := by ring

/-- Raising the size from `b` to `b + j` multiplies a multiset coefficient in `n` elements by at
most `((b + n) / b) ^ j`. -/
theorem multichoose_add_mul_pow_le (n b j : ℕ) :
    n.multichoose (b + j) * b ^ j ≤ n.multichoose b * (b + n) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < b + j + 1 by lia)
    calc n.multichoose (b + (j + 1)) * b ^ (j + 1) * (b + j + 1)
        = n.multichoose (b + j + 1) * (b + j + 1) * b ^ (j + 1) := by ring_nf
      _ = n.multichoose (b + j) * b ^ j * (b * (n + (b + j))) := by
        rw [multichoose_succ_mul]; ring
      _ ≤ n.multichoose b * (b + n) ^ j * ((b + n) * (b + j + 1)) :=
        Nat.mul_le_mul ih (by nlinarith [Nat.zero_le (n * j), Nat.zero_le n, Nat.zero_le b])
      _ = n.multichoose b * (b + n) ^ (j + 1) * (b + j + 1) := by ring

end Nat

end

/- Source CslibFrontier.Computability.Circuit.Monotone.Clique.Asymptotic; normalized SHA-256 53b8344cb8a16ab74afc60f83c9933da85655be00479b6ce9ff0a59f1abbe734. -/
section

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate


/-!
# A `2 ^ √k` lower bound for monotone circuits computing cliques

With width `w` and `w ^ 2` petals, `sunflowerBound (w ^ 2) w ≤ (w + 1) w ^ (3 w)`, and the two error
budgets of Razborov's dichotomy (`Cslib.Circuits.Monotone.lt_size_of_computes_clique`) are
satisfied by the size `64 ^ w = 2 ^ (6 w)` as soon as `w ≥ 16`, `4 w ^ 2 ≤ k - 1` and
`64 w ^ 6 k ≤ n` (`pow_lt_size_of_computes_clique`). Taking `w = ⌊√(k - 1)⌋ / 2` handles
`k ≥ 1025`; for `2 ≤ k ≤ 1024`, every edge is essential (`edgeCount_le_succ_size_of_separates`),
which already forces `(n / 2) ^ 2 - 1` gates.

So for `2 ≤ k` with `k ^ 4 ≤ n`, every monotone circuit computing `k`-clique on `n` vertices has
more than `2 ^ (2 ⌊√k⌋)` gates (`two_pow_two_mul_sqrt_lt_size`), hence more than `2 ^ √k`
(`two_rpow_sqrt_lt_size`). This is the `2 ^ (ε √k)` bound of Razborov and of Alon and Boppana,
in the form of [Arora and Barak, Theorem 14.7][AroraBarak09], with `ε = 1`. The hypothesis
`2 ≤ k` is needed: for `k ≤ 1` and `n ≥ 1`, `k`-clique is constantly `true`, which one gate
computes.

[LogarithmicPetals](CslibFrontier/Computability/Circuit/Monotone/Clique/LogarithmicPetals.html)
gives stronger finite parameter bounds by choosing
`4 * w * t` petals for dyadic `w = 2 ^ t`: the lower bound becomes `w ^ w` when `k ^ 4 ≤ n`,
or remains `64 ^ w` with only `1024 * t ^ 2 * w ^ 4 * k ≤ n` vertices.

The closed approximators of Alon and Boppana give a `2 ^ l` bound under the much weaker
hypothesis `8 l (⌊log₂ n⌋ + 3) k ≤ n` (`Cslib.Circuits.Monotone.two_pow_lt_size_of_separates`), so
for cliques of size about `√n` as well.

Both the method of approximations and the essential-edge bound read a circuit only on graphs with a
`k`-clique and on `(k - 1)`-colourable graphs. So all of these bounds hold for every monotone
circuit separating the two classes (`pow_lt_size_of_separates`,
`two_pow_two_mul_sqrt_lt_size_of_separates`, `two_rpow_sqrt_lt_size_of_separates`), and the bounds
for circuits computing `k`-clique are their instances.

## Main results

* `Cslib.Circuits.Monotone.pow_lt_size_of_separates`,
  `Cslib.Circuits.Monotone.pow_lt_size_of_computes_clique`: the `64 ^ w` lower bound for
  separating circuits and for circuits computing `k`-clique.
* `Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size_of_separates`,
  `Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size`: the `2 ^ (2 ⌊√k⌋)` lower bound for
  separating circuits and for circuits computing `k`-clique.
* `Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_ecomplexity_clique`: the lower bound for the
  monotone circuit complexity of `k`-clique.
* `Cslib.Circuits.Monotone.two_rpow_sqrt_lt_size_of_separates`,
  `Cslib.Circuits.Monotone.two_rpow_sqrt_lt_size`: the real form.

## References

* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 14.3][AroraBarak09]
-/


open Cslib.BitString.Graph

namespace Cslib.Circuits.Monotone

open Cslib.Circuits.Clique

/-- The sunflower bound at `w ^ 2` petals is at most `(w + 1) w ^ (3 w)`. -/
private theorem sunflower_bound_le (w : ℕ) :
    sunflowerBound (w ^ 2) w ≤ (w + 1) * w ^ (3 * w) := by
  calc sunflowerBound (w ^ 2) w = (w ^ 2 - 1) ^ w * w.factorial := rfl
    _ ≤ (w ^ 2) ^ w * w ^ w := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le _ _) w)
        (Nat.factorial_le_pow w)
    _ = w ^ (3 * w) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ (w + 1) * w ^ (3 * w) := Nat.le_mul_of_pos_left _ (Nat.succ_pos w)

private theorem sunflowerBound_sq_mul_sixtyFour_pow_le (w : ℕ) :
    sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w ≤ (w + 1) ^ 2 * (64 * w ^ 6) ^ w := by
  have := sunflower_bound_le w
  calc sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w
      ≤ ((w + 1) * w ^ (3 * w)) ^ 2 * 64 ^ w := by gcongr
    _ = (w + 1) ^ 2 * (64 * w ^ 6) ^ w := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_right_comm 3 w 2]; ring

/-- A sixth power is eventually dominated by `4^w`. -/
private theorem mul_pow_six_le_four_pow
    (w : Nat)
    (sixteen_le : 16 ≤ w) :
    128 * w ^ 6 ≤ 4 ^ w := by
  induction w, sixteen_le using Nat.le_induction with
  | base => norm_num
  | succ w _ ih =>
    have hstep : 16 * (w + 1) ≤ 17 * w := by omega
    have powered := Nat.pow_le_pow_left hstep 6
    rw [mul_pow, mul_pow] at powered
    rw [pow_succ 4 w]
    omega

/-- A quadratic is eventually dominated by `2^w`. -/
private theorem six_mul_succ_sq_lt_two_pow
    (w : Nat)
    (sixteen_le : 16 ≤ w) :
    6 * (w + 1) ^ 2 < 2 ^ w := by
  induction w, sixteen_le using Nat.le_induction with
  | base => norm_num
  | succ w _ _ =>
    have : (w + 1 + 1) ^ 2 ≤ 2 * (w + 1) ^ 2 := by nlinarith
    rw [pow_succ 2 w]
    omega

/-- The positive sunflower factor `sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w` is strictly below
`(64 * w ^ 6) ^ (w + 1)` for `1 ≤ w`. -/
private theorem sunflowerBound_sq_mul_sixtyFour_pow_lt (w : Nat) (one_le : 1 ≤ w) :
    sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w < (64 * w ^ 6) ^ (w + 1) := by
  let ratio := 64 * w ^ 6
  have ratioPositive : 0 < ratio := by dsimp only [ratio]; positivity
  have successorSmall : (w + 1) ^ 2 < ratio := by
    have : 1 ≤ w ^ 6 := one_le_pow₀ one_le
    have : (w + 1) ^ 2 ≤ 4 * w ^ 6 :=
      calc (w + 1) ^ 2 ≤ (2 * w) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * w ^ 2 := by ring
        _ ≤ 4 * w ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right one_le (by decide))
    omega
  calc sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w
      ≤ (w + 1) ^ 2 * ratio ^ w := sunflowerBound_sq_mul_sixtyFour_pow_le w
    _ < ratio * ratio ^ w :=
        Nat.mul_lt_mul_of_pos_right successorSmall (pow_pos ratioPositive w)
    _ = ratio ^ (w + 1) := by ring

/-- The positive truncation budget at width `w`, `w^2` petals, and size
bound `64^w` is below the number of minimal positive clique graphs. -/
private theorem positive_budget
    (n k w : Nat)
    (one_le : 1 ≤ w)
    (width_succ_le_k : w + 1 ≤ k)
    (verticesLarge : 64 * w ^ 6 * k ≤ n) :
    Positive.errorCap n k (w ^ 2) w * 64 ^ w <
      Nat.choose n k := by
  let ratio := 64 * w ^ 6
  have ratioPositive : 0 < ratio := by dsimp only [ratio]; positivity
  have k_le_n : k ≤ n :=
    calc k ≤ 64 * w ^ 6 * k := Nat.le_mul_of_pos_left k ratioPositive
      _ ≤ n := verticesLarge
  calc Positive.errorCap n k (w ^ 2) w * 64 ^ w
      = (sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w) * Nat.choose (n - (w + 1)) (k - (w + 1)) := by
        simp only [Positive.errorCap]; ring
    _ < ratio ^ (w + 1) * Nat.choose (n - (w + 1)) (k - (w + 1)) :=
        Nat.mul_lt_mul_of_pos_right (sunflowerBound_sq_mul_sixtyFour_pow_lt w one_le)
          (Nat.choose_pos (Nat.sub_le_sub_right k_le_n _))
    _ ≤ Nat.choose n k :=
        Nat.pow_mul_choose_sub_le_choose ratioPositive width_succ_le_k verticesLarge

/-- Six times the squared sunflower bound times `64 ^ w` is strictly below `4 ^ (w ^ 2)` for
`16 ≤ w`. -/
private theorem six_mul_sunflowerBound_sq_mul_sixtyFour_pow_lt (w : Nat) (sixteen_le : 16 ≤ w) :
    6 * sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w < 4 ^ (w ^ 2) := by
  calc 6 * sunflowerBound (w ^ 2) w ^ 2 * 64 ^ w
      ≤ 6 * (w + 1) ^ 2 * (64 * w ^ 6) ^ w := by
        simpa only [← mul_assoc] using
          Nat.mul_le_mul_left 6 (sunflowerBound_sq_mul_sixtyFour_pow_le w)
    _ < 2 ^ w * (64 * w ^ 6) ^ w :=
        Nat.mul_lt_mul_of_pos_right (six_mul_succ_sq_lt_two_pow w sixteen_le)
          (pow_pos (by positivity) w)
    _ = (128 * w ^ 6) ^ w := by rw [← mul_pow]; ring_nf
    _ ≤ (4 ^ w) ^ w := Nat.pow_le_pow_left (mul_pow_six_le_four_pow w sixteen_le) w
    _ = 4 ^ (w ^ 2) := by rw [← pow_mul, pow_two]

/-- The negative plucking budget at width `w`, `w^2` petals, and size bound
`64^w` is below the number of colorings with `k - 1` colors. -/
private theorem negative_budget
    (n k w : Nat)
    (sixteen_le : 16 ≤ w)
    (widthSmall : 4 * w ^ 2 ≤ k - 1)
    (petals_le_n : w ^ 2 ≤ n) :
    2 * negativeGateCap n (k - 1) (w ^ 2) w * 64 ^ w <
      (k - 1) ^ n := by
  let fb := sunflowerBound (w ^ 2) w
  let colors := k - 1
  let petals := w ^ 2
  have familySum : 2 * (2 * fb + fb ^ 2) ≤ 6 * fb ^ 2 := by
    have := Nat.le_self_pow (by norm_num : 2 ≠ 0) fb
    omega
  have hcolors : 0 < colors := by
    have : 1 ≤ w ^ 2 := one_le_pow₀ (by omega)
    omega
  calc 2 * negativeGateCap n (k - 1) (w ^ 2) w * 64 ^ w
      = 2 * (2 * fb + fb ^ 2) * 64 ^ w * ((w ^ 2) ^ petals * colors ^ (n - petals)) := by
        simp only [negativeGateCap, Negative.pluckErrorCap, fb, colors, petals]; ring
    _ ≤ 6 * fb ^ 2 * 64 ^ w * ((w ^ 2) ^ petals * colors ^ (n - petals)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ familySum)
    _ < 4 ^ petals * ((w ^ 2) ^ petals * colors ^ (n - petals)) :=
        Nat.mul_lt_mul_of_pos_right
          (six_mul_sunflowerBound_sq_mul_sixtyFour_pow_lt w sixteen_le)
          (Nat.mul_pos (pow_pos (pow_pos (by omega) 2) _) (pow_pos hcolors _))
    _ = (4 * w ^ 2) ^ petals * colors ^ (n - petals) := by rw [mul_pow, mul_assoc]
    _ ≤ colors ^ petals * colors ^ (n - petals) := by
      gcongr
    _ = (k - 1) ^ n := by rw [← pow_add, Nat.add_sub_of_le petals_le_n]

/-- A monotone circuit separating the graphs with a `k`-clique from the `(k - 1)`-colourable graphs
on `n` vertices has more than `64 ^ w` gates, for every width `w ≥ 16` with `4 w ^ 2 ≤ k - 1` and
`64 w ^ 6 k ≤ n`. -/
theorem pow_lt_size_of_separates {n k w : ℕ} (hw : 16 ≤ w) (hk : 4 * w ^ 2 ≤ k - 1)
    (hn : 64 * w ^ 6 * k ≤ n) {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) : 64 ^ w < C.size := by
  have hsq : 256 ≤ w ^ 2 := by simpa using Nat.pow_le_pow_left hw 2
  have hww : w ≤ w ^ 2 := Nat.le_self_pow (by norm_num) w
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k (by positivity)).trans hn
  exact lt_size_of_separates (p := w ^ 2) (by omega) (by omega) (by omega) (by omega)
    (positive_budget n k w (by omega) (by omega) hn)
    (negative_budget n k w hw hk (by omega)) hC

/-- A monotone circuit computing `k`-clique on `n` vertices has more than `64 ^ w` gates, for every
width `w ≥ 16` with `4 w ^ 2 ≤ k - 1` and `64 w ^ 6 k ≤ n`. -/
theorem pow_lt_size_of_computes_clique {n k w : ℕ} (hw : 16 ≤ w) (hk : 4 * w ^ 2 ≤ k - 1)
    (hn : 64 * w ^ 6 * k ≤ n) {C : Circuit signature (edgeCount n) 1}
    (hC : C.Computes interpretation (single (clique n k))) : 64 ^ w < C.size := by
  have : 1 ≤ w ^ 2 := one_le_pow₀ (by omega)
  exact pow_lt_size_of_separates hw hk hn (separates_of_computes_clique (by omega) hC)

/-- For `1025 ≤ k` with `k ^ 4 ≤ n`, the width `⌊√(k - 1)⌋ / 2` gives the `2 ^ (2 ⌊√k⌋)` bound
through `pow_lt_size_of_separates`. -/
private theorem two_pow_two_mul_sqrt_lt_size_of_separates_of_large {n k : ℕ} (hk : 1025 ≤ k)
    (hn : k ^ 4 ≤ n) {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) :
    2 ^ (2 * Nat.sqrt k) < C.size := by
  let root := Nat.sqrt (k - 1)
  let w := root / 2
  have rootLarge : 32 ≤ root := Nat.le_sqrt.2 (by omega)
  have sqrtSmall : Nat.sqrt k < root + 2 := Nat.sqrt_lt'.2 <| by
    have : k - 1 < (root + 1) ^ 2 := Nat.lt_succ_sqrt' (k - 1)
    have : (root + 1) ^ 2 + 1 ≤ (root + 2) ^ 2 := by nlinarith
    omega
  have widthSmall : 4 * w ^ 2 ≤ k - 1 :=
    calc 4 * w ^ 2 = (2 * w) ^ 2 := by ring
      _ ≤ root ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ k - 1 := Nat.sqrt_le' (k - 1)
  have verticesLarge : 64 * w ^ 6 * k ≤ n :=
    calc 64 * w ^ 6 * k = (4 * w ^ 2) ^ 3 * k := by ring
      _ ≤ k ^ 3 * k := by gcongr; omega
      _ = k ^ 4 := by ring
      _ ≤ n := hn
  calc 2 ^ (2 * Nat.sqrt k) ≤ 2 ^ (6 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 64 ^ w := by rw [pow_mul]; norm_num
    _ < C.size := pow_lt_size_of_separates (by omega) widthSmall verticesLarge hC

/-- For `2 ≤ k ≤ 1024`, the edge count of `k^4` vertices exceeds
`4^⌊√k⌋ + 1`. -/
private theorem fourPow_sqrt_add_two_le
    (k : Nat)
    (two_le : 2 ≤ k)
    (k_le : k ≤ 1024) :
    4 ^ Nat.sqrt k + 2 ≤ (k ^ 4 / 2) ^ 2 := by
  have monotone (base : ℕ) (below : base ≤ k) : (base ^ 4 / 2) ^ 2 ≤ (k ^ 4 / 2) ^ 2 :=
    Nat.pow_le_pow_left (Nat.div_le_div_right (Nat.pow_le_pow_left below 4)) 2
  have sqrtSmall : Nat.sqrt k < 33 := Nat.sqrt_lt'.2 (by omega)
  have sqrtPositive : 1 ≤ Nat.sqrt k := Nat.le_sqrt.2 (by omega)
  have squareBelow : Nat.sqrt k ^ 2 ≤ k := Nat.sqrt_le' k
  generalize Nat.sqrt k = root at sqrtSmall sqrtPositive squareBelow ⊢
  interval_cases root
  · exact le_trans (by norm_num) (monotone 2 two_le)
  all_goals exact le_trans (by norm_num) (monotone _ squareBelow)

/-- **The monotone lower bound for separating circuits.** For `2 ≤ k` with `k ^ 4 ≤ n`, every
monotone circuit separating the graphs with a `k`-clique from the `(k - 1)`-colourable graphs on
`n` vertices has more than `2 ^ (2 ⌊√k⌋)` gates. -/
theorem two_pow_two_mul_sqrt_lt_size_of_separates {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    {C : Circuit signature (edgeCount n) 1}
    (hC : Separates k (k - 1) fun x => C.eval interpretation x 0) :
    2 ^ (2 * Nat.sqrt k) < C.size := by
  have hkn : k ≤ n := (Nat.le_self_pow (by norm_num) k).trans hn
  rcases Nat.lt_or_ge k 1025 with hk' | hk'
  · have := edgeCount_le_succ_size_of_separates hk hkn hC
    have := sq_half_le_edgeCount n
    have := (fourPow_sqrt_add_two_le k hk (by omega)).trans
      (by gcongr : (k ^ 4 / 2) ^ 2 ≤ (n / 2) ^ 2)
    rw [pow_mul]
    norm_num
    omega
  · exact two_pow_two_mul_sqrt_lt_size_of_separates_of_large hk' hn hC

/-- **The monotone lower bound for cliques.** For `2 ≤ k` with `k ^ 4 ≤ n`, every monotone circuit
computing `k`-clique on `n` vertices has more than `2 ^ (2 ⌊√k⌋)` gates. -/
theorem two_pow_two_mul_sqrt_lt_size {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    {C : Circuit signature (edgeCount n) 1} (hC : C.Computes interpretation (single (clique n k))) :
    2 ^ (2 * Nat.sqrt k) < C.size :=
  two_pow_two_mul_sqrt_lt_size_of_separates hk hn (separates_of_computes_clique (by omega) hC)

/-- **The monotone circuit complexity of cliques.** For `2 ≤ k` with `k ^ 4 ≤ n`, the monotone
circuit complexity of `k`-clique on `n` vertices exceeds `2 ^ (2 ⌊√k⌋)`. -/
theorem two_pow_two_mul_sqrt_lt_ecomplexity_clique {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n) :
    ((2 ^ (2 * Nat.sqrt k) : ℕ) : ℕ∞) < ecomplexity interpretation (single (clique n k)) := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top _), le_ecomplexity_iff]
  intro C hC
  exact_mod_cast two_pow_two_mul_sqrt_lt_size hk hn hC

end Cslib.Circuits.Monotone

end

#print axioms Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size

namespace PNeqNpCircuitDag.RazborovParameters

open Filter Topology

/-- The concrete CSLib lower bound dominates the locked polynomial size
after padding the threshold to half the vertices and adding two constant gates. -/
theorem choose_parameters (k : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ m r n : ℕ, 2 ≤ r ∧ r ^ 4 ≤ m ∧ 2 * r ≤ m ∧ 4 ≤ n ∧
      n = m + (m - 2 * r) ∧ C * (((n * n : ℕ) : ℝ) ^ k) + 2 < (2 : ℝ) ^ (2 * Nat.sqrt r) := by
  let D : ℝ := C * 4 ^ k + 2
  have hlim : Tendsto (fun t : ℕ => D * ((t : ℝ) ^ (16 * k) / 4 ^ t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt (16 * k) (show (1 : ℝ) < 4 by norm_num)).const_mul D
  have hev : ∀ᶠ t : ℕ in atTop, D * ((t : ℝ) ^ (16 * k) / 4 ^ t) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (2 : ℕ)).and hev).exists
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  let r := t ^ 2
  let m := r ^ 4
  let n := m + (m - 2 * r)
  have hr : 4 ≤ r := Nat.pow_le_pow_left ht 2
  have htwo : 2 * r ≤ m := by
    have hrr : r * r ≤ r ^ 4 := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.mul_le_mul_right r (show 2 ≤ r by omega)).trans hrr
  have hm : m = t ^ 8 := by simp [m, r, ← pow_mul]
  have hsize : n ≤ 2 * m := by dsimp [n]; omega
  have hmR : (m : ℝ) = (t : ℝ) ^ 8 := by exact_mod_cast hm
  have hreal : (n : ℝ) ≤ 2 * (t : ℝ) ^ 8 := by
    rw [← hmR]
    exact_mod_cast hsize
  have hsqrt : Nat.sqrt r = t := by
    dsimp [r]
    rw [pow_two, Nat.sqrt_eq]
  have hlt : D * (t : ℝ) ^ (16 * k) < 4 ^ t := by
    have hpos : 0 < (4 : ℝ) ^ t := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hpos, one_mul] at hsmall
    exact hsmall
  refine ⟨m, r, n, by omega, le_rfl, htwo, by dsimp [n]; omega, rfl, ?_⟩
  push_cast
  rw [hsqrt, pow_mul]
  norm_num
  calc
    C * ((n : ℝ) * (n : ℝ)) ^ k + 2 ≤ C * (((2 * (t : ℝ) ^ 8) ^ 2) ^ k) + 2 := by
      rw [sq]
      gcongr
    _ = (C * 4 ^ k) * (t : ℝ) ^ (16 * k) + 2 := by
      rw [mul_pow, ← pow_mul]
      norm_num
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ D * (t : ℝ) ^ (16 * k) := by
      dsimp [D]
      rw [add_mul]
      have : 1 ≤ (t : ℝ) ^ (16 * k) := one_le_pow₀ htR
      linarith
    _ < 4 ^ t := hlt

#print axioms choose_parameters

end PNeqNpCircuitDag.RazborovParameters

namespace PNeqNpCircuitDag.RazborovBridge

open Cslib.Circuits
open Cslib.Circuits.Monotone

variable {B S : ℕ} (op : Fin S → Fin 3) (i₁ i₂ : Fin S → Fin (B + S))

private def wireAt {b g : ℕ} (x : ℕ) (hx : x < b + g) : Wire b g :=
  if h : x < b then .input ⟨x, h⟩ else .gate ⟨x - b, by omega⟩

private def wireIndex {b g : ℕ} : Wire b g → Fin (b + g)
  | .input i => ⟨i.val, by have := i.isLt; omega⟩
  | .gate j => ⟨b + j.val, by have := j.isLt; omega⟩

@[simp] private theorem wireIndex_wireAt {b g : ℕ} (x : ℕ) (hx : x < b + g) :
    wireIndex (wireAt x hx) = ⟨x, hx⟩ := by
  unfold wireAt
  split <;> apply Fin.ext <;> simp only [wireIndex] <;> omega

private def flatLine (g : ℕ) (hg : g < S)
    (ht : ∀ j : Fin S, (i₁ j).val < B + j.val ∧ (i₂ j).val < B + j.val) :
    Line signature B g :=
  let j : Fin S := ⟨g, hg⟩
  let args : Fin 2 → Wire B g := fun a => if a = 0 then
    wireAt (i₁ j).val (ht j).1 else wireAt (i₂ j).val (ht j).2
  if (op j).val = 0 then ⟨.and, args⟩ else ⟨.or, args⟩

private def flatPrefix
    (ht : ∀ j : Fin S, (i₁ j).val < B + j.val ∧ (i₂ j).val < B + j.val) :
    (g : ℕ) → g ≤ S → Program signature B g
  | 0, _ => .empty
  | g + 1, hg => .gate (flatPrefix ht g (by omega)) (flatLine op i₁ i₂ g (by omega) ht)

private def flatCircuit (ht : ∀ j : Fin S, (i₁ j).val < B + j.val ∧ (i₂ j).val < B + j.val)
    (o : Fin (B + S)) : Circuit signature B 1 :=
  ⟨flatPrefix op i₁ i₂ ht S le_rfl, fun _ => wireAt o.val o.isLt⟩

private theorem flatPrefix_trace
    (ht : ∀ j : Fin S, (i₁ j).val < B + j.val ∧ (i₂ j).val < B + j.val)
    (hm : ∀ j : Fin S, (op j).val < 2)
    (inputs : Fin B → Bool) (w : Fin (B + S) → Bool)
    (hinput : ∀ v : Fin B, w (Fin.castLE (by omega) v) = inputs v)
    (hgate : ∀ j : Fin S, w (Fin.natAdd B j) =
        if (op j).val = 0 then w (i₁ j) && w (i₂ j)
        else if (op j).val = 1 then w (i₁ j) || w (i₂ j) else !(w (i₁ j))) :
    ∀ (g : ℕ) (hg : g ≤ S) (t : Wire B g),
      (flatPrefix op i₁ i₂ ht g hg).trace interpretation inputs t =
        w (Fin.castLE (by omega) (wireIndex t)) := by
  intro g
  induction g with
  | zero =>
    intro hg t
    cases t with
    | input v => exact (hinput v).symm
    | gate q => exact Fin.elim0 q
  | succ g ih =>
    intro hg t
    cases t with
    | input v => exact (hinput v).symm
    | gate q =>
      cases q using Fin.lastCases with
      | cast j =>
        change (Program.gate _ _).trace interpretation inputs
          (Wire.castSucc (Wire.gate j)) = _
        rw [Program.trace_gate_castSucc]
        exact ih (by omega) (.gate j)
      | last =>
        let j : Fin S := ⟨g, by omega⟩
        have hg' : g ≤ S := by omega
        rw [show Fin.castLE _ (wireIndex (Wire.gate (Fin.last g) : Wire B (g + 1))) =
          Fin.natAdd B j from rfl, hgate]
        change (Program.gate _ _).eval interpretation inputs (Fin.last g) = _
        rw [Program.eval_gate_last]
        have h₁ := ih hg' (wireAt (i₁ j).val (ht j).1)
        have h₂ := ih hg' (wireAt (i₂ j).val (ht j).2)
        simp only [wireIndex_wireAt] at h₁ h₂
        have h₁' : (flatPrefix op i₁ i₂ ht g hg').trace interpretation inputs
            (wireAt (i₁ j).val (ht j).1) = w (i₁ j) := h₁
        have h₂' : (flatPrefix op i₁ i₂ ht g hg').trace interpretation inputs
            (wireAt (i₂ j).val (ht j).2) = w (i₂ j) := h₂
        let q := flatPrefix op i₁ i₂ ht g hg'
        let args : Fin 2 → Wire B g := fun a => if a = 0 then
          wireAt (i₁ j).val (ht j).1 else wireAt (i₂ j).val (ht j).2
        change (if (op j).val = 0 then (⟨Op.and, args⟩ : Line signature B g)
            else ⟨Op.or, args⟩).eval interpretation inputs (q.eval interpretation inputs) = _
        by_cases h0 : (op j).val = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
          change (q.trace interpretation inputs (wireAt (i₁ j).val (ht j).1) &&
            q.trace interpretation inputs (wireAt (i₂ j).val (ht j).2)) = _
          rw [h₁', h₂']
        · have h1 : (op j).val = 1 := by have := hm j; omega
          rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left h1]
          change (q.trace interpretation inputs (wireAt (i₁ j).val (ht j).1) ||
            q.trace interpretation inputs (wireAt (i₂ j).val (ht j).2)) = _
          rw [h₁', h₂']

theorem flatCircuit_eval
    (ht : ∀ j : Fin S, (i₁ j).val < B + j.val ∧ (i₂ j).val < B + j.val)
    (hm : ∀ j : Fin S, (op j).val < 2) (o : Fin (B + S))
    (inputs : Fin B → Bool) (w : Fin (B + S) → Bool)
    (hinput : ∀ v : Fin B, w (Fin.castLE (by omega) v) = inputs v)
    (hgate : ∀ j : Fin S, w (Fin.natAdd B j) =
        if (op j).val = 0 then w (i₁ j) && w (i₂ j)
        else if (op j).val = 1 then w (i₁ j) || w (i₂ j) else !(w (i₁ j))) :
    (flatCircuit op i₁ i₂ ht o).eval interpretation inputs 0 = w o := by
  change (flatPrefix op i₁ i₂ ht S le_rfl).trace interpretation inputs (wireAt o.val o.isLt) = _
  rw [flatPrefix_trace op i₁ i₂ ht hm inputs w hinput hgate S le_rfl, wireIndex_wireAt]
  rfl

#print axioms flatCircuit_eval

end PNeqNpCircuitDag.RazborovBridge

namespace PNeqNpCircuitDag.RazborovPadding

open Cslib.BitString.Graph
open Cslib.Circuits

private noncomputable def oldTag {m : ℕ} (u v : Fin m) : Bool ⊕ Fin (edgeCount m) :=
  if h : u = v then .inl false else .inr (edgeEquiv m (edge h))

private noncomputable def padTag {m s : ℕ} :
    Fin (m + s) → Fin (m + s) → Bool ⊕ Fin (edgeCount m) :=
  Fin.addCases (fun u => Fin.addCases (oldTag u) (fun _ => .inl true))
    (fun u => Fin.addCases (fun _ => .inl true) (fun v => .inl (decide (u ≠ v))))

private noncomputable def padAdj {m s : ℕ} (x : Fin (edgeCount m) → Bool)
    (u v : Fin (m + s)) : Bool := (padTag u v).elim id x

private theorem padAdj_loop {m s : ℕ} (x : Fin (edgeCount m) → Bool) (u : Fin (m + s)) :
    padAdj x u u = false := by
  cases u using Fin.addCases <;> simp [padAdj, padTag, oldTag]

private theorem padAdj_symm {m s : ℕ} (x : Fin (edgeCount m) → Bool)
    (u v : Fin (m + s)) : padAdj x u v = padAdj x v u := by
  cases u using Fin.addCases <;> cases v using Fin.addCases
  · rename_i a b
    by_cases he : a = b
    · subst b
      rfl
    · simp [padAdj, padTag, oldTag, he, Ne.symm he, edge_comm he]
  · simp [padAdj, padTag]
  · simp [padAdj, padTag]
  · simp [padAdj, padTag, eq_comm]

private theorem padAdj_old {m s : ℕ} (x : Fin (edgeCount m) → Bool)
    {u v : Fin m} (h : u ≠ v) :
    padAdj x (Fin.castAdd s u) (Fin.castAdd s v) = true ↔ (graph x).Adj u v := by
  simp [padAdj, padTag, oldTag, h, graph_adj h]

private def oldEmbed (m s : ℕ) : Fin m ↪ Fin (m + s) :=
  ⟨Fin.castAdd s, Fin.castAdd_injective m s⟩

private def newEmbed (m s : ℕ) : Fin s ↪ Fin (m + s) :=
  ⟨Fin.natAdd m, fun _ _ h => Fin.ext (by have he := congrArg Fin.val h; simp at he; exact he)⟩

private theorem disjoint_embeds (m s : ℕ) (u : Fin m) (v : Fin s) :
    oldEmbed m s u ≠ newEmbed m s v := by
  intro he
  have hv := u.isLt
  have he' := congrArg Fin.val he
  change u.val = m + v.val at he'
  omega

private theorem padded_clique_iff {m s r : ℕ} (x : Fin (edgeCount m) → Bool) :
    (∃ K : Finset (Fin (m + s)), r + s ≤ K.card ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → padAdj x u v = true) ↔ clique m r x = true := by
  classical
  rw [clique_eq_true_iff]
  let padding : Finset (Fin (m + s)) := Finset.univ.map (newEmbed m s)
  have hpadding : padding.card = s := by simp [padding]
  constructor
  · rintro ⟨K, hK, hclique⟩
    let T : Finset (Fin m) := Finset.univ.filter (fun i => oldEmbed m s i ∈ K)
    have hsub : K ⊆ T.map (oldEmbed m s) ∪ padding := by
      intro y hy
      cases y using Fin.addCases with
      | left i =>
        exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
      | right j =>
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_map, hpadding] at hcard
    obtain ⟨T', hT', hTcard⟩ := Finset.exists_subset_card_eq (show r ≤ T.card by omega)
    refine ⟨T', ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, hTcard⟩
    intro u hu v hv hne
    exact (padAdj_old x hne).1 (hclique _ (Finset.mem_filter.mp (hT' hu)).2 _
      (Finset.mem_filter.mp (hT' hv)).2 (fun h => hne ((oldEmbed m s).injective h)))
  · rintro ⟨T, hT⟩
    let K := T.map (oldEmbed m s) ∪ padding
    have hdisj : Disjoint (T.map (oldEmbed m s)) padding := by
      refine Finset.disjoint_left.mpr ?_
      rintro i hi hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hj
      exact disjoint_embeds m s u v hv.symm
    refine ⟨K, ?_, ?_⟩
    · change r + s ≤ (T.map (oldEmbed m s) ∪ padding).card
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hpadding, hT.card_eq]
    · intro u hu v hv he
      have hu' := Finset.mem_union.mp hu
      have hv' := Finset.mem_union.mp hv
      rcases hu' with hu | hu <;> rcases hv' with hv | hv
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
        have hab : a ≠ b := fun h => he (congrArg (oldEmbed m s) h)
        exact (padAdj_old x hab).2 (hT.isClique ha hb hab)
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
        change padAdj x (Fin.castAdd s a) (Fin.natAdd m b) = true
        simp [padAdj, padTag]
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
        change padAdj x (Fin.natAdd m a) (Fin.castAdd s b) = true
        simp [padAdj, padTag]
      · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
        have hab : a ≠ b := fun h => he (congrArg (newEmbed m s) h)
        change padAdj x (Fin.natAdd m a) (Fin.natAdd m b) = true
        simp [padAdj, padTag, hab]

#print axioms padded_clique_iff

end PNeqNpCircuitDag.RazborovPadding

namespace PNeqNpCircuitDag.RazborovMonotoneSuperpolynomialEliminator

open PNeqNpCircuitDag.Specs
open PNeqNpCircuitDag.RazborovBridge
open PNeqNpCircuitDag.RazborovPadding
open PNeqNpCircuitDag.RazborovParameters
open Cslib.BitString.Graph
open Cslib.Circuits
open Cslib.Circuits.Monotone

private def projectionCircuit {e B : ℕ} (tag : Fin B → Bool ⊕ Fin e) :
    Circuit signature e B :=
  let p : Program signature e 0 := .empty
  ⟨(p.gate ⟨.const false, Fin.elim0⟩).gate ⟨.const true, Fin.elim0⟩,
    fun i => (tag i).elim (fun b => if b then .gate 1 else .gate 0) Wire.input⟩

private theorem eval_projectionCircuit {e B : ℕ} (tag : Fin B → Bool ⊕ Fin e)
    (x : Fin e → Bool) (i : Fin B) :
    (projectionCircuit tag).eval interpretation x i = (tag i).elim id x := by
  unfold projectionCircuit Circuit.eval
  simp only [Function.comp_apply]
  rcases tag i with (_ | _) | j <;> rfl

private theorem restrictedCircuit {m s r S : ℕ} (hr : (m + s) / 2 = r + s)
    (op : Fin S → Fin 3) (i₁ i₂ : Fin S → Fin ((m + s) * (m + s) + S))
    (o : Fin ((m + s) * (m + s) + S))
    (hm : ∀ j, (op j).val < 2)
    (ht : ∀ j, (i₁ j).val < (m + s) * (m + s) + j.val ∧
      (i₂ j).val < (m + s) * (m + s) + j.val)
    (hcomp : CircuitComputesHalfClique (m + s) S op i₁ i₂ o) :
    ∃ c : Circuit signature (edgeCount m) 1,
      c.size = S + 2 ∧ c.Computes interpretation (single (clique m r)) := by
  let tag (i : Fin ((m + s) * (m + s))) : Bool ⊕ Fin (edgeCount m) :=
    let q := finProdFinEquiv.symm i
    padTag q.1 q.2
  let p := projectionCircuit tag
  let q := flatCircuit op i₁ i₂ ht o
  refine ⟨q.comp p, by simp [p, q, flatCircuit, projectionCircuit, Nat.add_comm], ?_⟩
  intro x
  funext j
  have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
  subst j
  obtain ⟨w, hinput, hgate, hout⟩ := hcomp (padAdj x) (padAdj_loop x) (padAdj_symm x)
  have hregister : ∀ v : Fin ((m + s) * (m + s)),
      w (Fin.castLE (by omega) v) = p.eval interpretation x v := by
    intro v
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective v
    change _ = (projectionCircuit tag).eval interpretation x _
    rw [eval_projectionCircuit]
    simpa only [tag, Equiv.symm_apply_apply, padAdj] using
      hinput a b _ (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
  have heval := flatCircuit_eval op i₁ i₂ ht hm o (p.eval interpretation x) w hregister
    (fun g => hgate g _ rfl)
  rw [Circuit.eval_comp]
  change q.eval interpretation (p.eval interpretation x) 0 = clique m r x
  rw [heval]
  apply Bool.eq_iff_iff.mpr
  rw [hout, hr]
  exact padded_clique_iff x

theorem razborov_monotone_clique_ok : RazborovMonotoneSuperpolynomialEliminatorSpec := by
  intro k C hC
  obtain ⟨m, r, n, hr, hm, hmr, hn, rfl, hsize⟩ := choose_parameters k C hC
  let s := m - 2*r
  refine ⟨m+s, hn, ?_⟩
  intro S op i₁ i₂ o hmono hS ht hcomp
  have hfloor : (m + s) / 2 = r + s := by dsimp [s]; omega
  obtain ⟨c, hcsize, hc⟩ := restrictedCircuit hfloor op i₁ i₂ o hmono ht hcomp
  have hlarge := Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size hr hm hc
  rw [hcsize] at hlarge
  have hlargeR : (2 : ℝ) ^ (2 * Nat.sqrt r) < (S : ℝ) + 2 := by exact_mod_cast hlarge
  linarith only [hsize, hS, hlargeR]

#print axioms razborov_monotone_clique_ok

end PNeqNpCircuitDag.RazborovMonotoneSuperpolynomialEliminator
