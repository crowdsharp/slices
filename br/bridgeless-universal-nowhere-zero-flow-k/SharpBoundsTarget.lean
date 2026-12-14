import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-
Adapted from https://github.com/iiis-lean/SeymourSixFlow (publication release 1.0.0; source commit 4fa3a9f6e001eaa9e64fe45bf6719fd5763dece8).
Changes: Lean 4.36.0 compatibility fixes, standalone flattening, connected component adapter, CRT and integer lift.

IIIS Lean publication, 2026. Original mathematical authorship is unchanged.

Matt DeVos and Kathryn Nurse, *A short proof of Seymour's 6-flow theorem*, arXiv:2307.04768v1 (2023).

Lean code and original IIIS Lean documentation are licensed under Apache-2.0; see LICENSE. The bundled paper source is licensed under CC-BY-4.0 and retains its authorship; the license is reproduced in LICENSES/CC-BY-4.0.txt. Lean Constellation branding/assets retain the MIT license, reproduced in LICENSES/Lean-Constellation-MIT.txt.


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

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.FiniteDirectedMultigraphs
-/
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

A finite directed multigraph is a structure `FiniteDirectedMultigraph α β`, parameterized by a
vertex type `α` and a global edge type `β`, representing the paper's standing finite directed graph
\(G=(V,E)\) in which loops and multiple edges are allowed.

It comprises the following data and axioms, and nothing further:

- An underlying Mathlib `Graph α β`, written `toGraph`. The vertex set of \(G\) is the structure
field `toGraph.vertexSet`, the edge set is the structure field `toGraph.edgeSet`, and incidence of
an edge with a pair of ends is the structure field `toGraph.IsLink`. This `Graph` is the carrier;
the structure does not use `SimpleGraph`, `Digraph`, or `Quiver`.
- Maps `source : β → α` and `target : β → α` on the global edge type, recording the initial vertex
and the terminal vertex of each edge.
- Compatibility with undirected incidence: for every `e ∈ toGraph.edgeSet`, one has `toGraph.IsLink
e (source e) (target e)`.
- Finiteness: `Set.Finite toGraph.vertexSet` and `Set.Finite toGraph.edgeSet`.

Thus for each actual edge `e` of \(G\), the vertices `source e` and `target e` are the two ends of
`e` in `toGraph` (the same vertex when `e` is a loop). Distinct labels in `β` may share the same
ends, so multiple edges are allowed. Because `Graph.IsLink` is symmetric, the maps `source` and
`target` supply the orientation of \(G\). The maps are defined on all of `β`; the `IsLink`
constraint is required only on `toGraph.edgeSet`.

This structure is only the finite directed multigraph carrier: it does not include flow values,
connectivity or cut data, contraction, or the incidence sets \(\delta^+(v)\), \(\delta^-(v)\), and
\(\delta(u)\).
-/
structure FiniteDirectedMultigraph (α β : Type*) where
  toGraph : Graph α β
  source : β → α
  target : β → α
  isLink_source_target :
    ∀ e ∈ toGraph.edgeSet, toGraph.IsLink e (source e) (target e)
  vertexSet_finite : Set.Finite toGraph.vertexSet
  edgeSet_finite : Set.Finite toGraph.edgeSet
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.inStar -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. The in-star `δ⁻(v)`, written `inStar G
v`, is the set of edges of `G` whose terminal vertex is `v`:

`inStar G v = { e ∈ G.toGraph.edgeSet | G.target e = v }`.

This selects from the accepted carrier's underlying `Graph` edge set by the existing `target` map on
the global edge type (the paper's terminal vertex). It does not introduce a second orientation, and
it does not include flow or cut data.
-/
def inStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) : Set β :=
  { e ∈ G.toGraph.edgeSet | G.target e = v }
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.incidentEdges -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `u : α`. The incidence set `δ(u)`, written
`incidentEdges G u`, is the set of edges incident to vertex `u`:

`incidentEdges G u = G.toGraph.incidenceSet u`.

This is Mathlib's undirected incidence set `Graph.incidenceSet` of the accepted carrier's underlying
`Graph`, on the global edge type. It is not a directed construction from the source or target maps,
and it does not include contraction `G/S`.
-/
def incidentEdges {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α) : Set β :=
  G.toGraph.incidenceSet u
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.outStar -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. The out-star `δ⁺(v)`, written `outStar
G v`, is the set of edges of `G` whose initial vertex is `v`:

`outStar G v = { e ∈ G.toGraph.edgeSet | G.source e = v }`.

This selects from the accepted carrier's underlying `Graph` edge set by the existing `source` map on
the global edge type (the paper's initial vertex). It does not introduce a second orientation, and
it does not include flow or cut data.
-/
def outStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) : Set β :=
  { e ∈ G.toGraph.edgeSet | G.source e = v }
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.mem_inStar -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`, let `v : α`, and let `e : β`. Then

`e ∈ inStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.target e = v`.

That is, `e` lies in `δ⁻(v)` if and only if `e` is an edge of `G` whose terminal vertex is `v`,
unfolding the accepted `inStar` definition and the carrier's `target` map. This lemma does not
address finiteness or the out-star.
-/
lemma mem_inStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) (e : β) :
    e ∈ inStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.target e = v := by
  unfold inStar
  rfl
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.finite_inStar -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. Then

`Set.Finite (inStar G v)`.

That is, the in-star `δ⁻(v)` is a finite set of edges, using that all graphs in the paper are finite
and that `G` has a finite edge set. This lemma does not address finiteness of the out-star or of
`incidentEdges`.
-/
lemma finite_inStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) :
    Set.Finite (inStar G v) := by
  have hsub : inStar G v ⊆ G.toGraph.edgeSet := by
    intro e he
    exact ((mem_inStar G v e).mp he).1
  exact Set.Finite.subset G.edgeSet_finite hsub
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.finite_incidentEdges -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `u : α`. Then

`Set.Finite (incidentEdges G u)`.

That is, the incidence set `δ(u)` is a finite set of edges, using that all graphs in the paper are
finite and that `G` has a finite edge set. This lemma does not address finiteness of the out-star or
in-star.
-/
lemma finite_incidentEdges {α β : Type*} (G : FiniteDirectedMultigraph α β)
    (u : α) :
    Set.Finite (incidentEdges G u) := by
  have hsub : incidentEdges G u ⊆ G.toGraph.edgeSet := by
    unfold incidentEdges
    exact Graph.incidenceSet_subset_edgeSet (G := G.toGraph) u
  exact Set.Finite.subset G.edgeSet_finite hsub
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.mem_outStar -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`, let `v : α`, and let `e : β`. Then

`e ∈ outStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.source e = v`.

That is, `e` lies in `δ⁺(v)` if and only if `e` is an edge of `G` whose initial vertex is `v`,
unfolding the accepted `outStar` definition and the carrier's `source` map. This lemma does not
address finiteness or the in-star.
-/
lemma mem_outStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) (e : β) :
    e ∈ outStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.source e = v := by
  unfold outStar
  rfl
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.finite_outStar -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. Then

`Set.Finite (outStar G v)`.

That is, the out-star `δ⁺(v)` is a finite set of edges, using that all graphs in the paper are
finite and that `G` has a finite edge set. This lemma does not address finiteness of the in-star or
of `incidentEdges`.
-/
lemma finite_outStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) :
    Set.Finite (outStar G v) := by
  have hsub : outStar G v ⊆ G.toGraph.edgeSet := by
    intro e he
    exact ((mem_outStar G v e).mp he).1
  exact Set.Finite.subset G.edgeSet_finite hsub
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.mem_incidentEdges -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`, let `u : α`, and let `e : β`. Then

`e ∈ incidentEdges G u ↔ G.toGraph.Inc e u`,

and equivalently

`e ∈ incidentEdges G u ↔ e ∈ G.toGraph.incidenceSet u`.

That is, `e` lies in `δ(u)` if and only if `e` is incident to `u` in the accepted carrier's
underlying `Graph`, matching `Graph.mem_incidenceSet` on `incidentEdges G u = G.toGraph.incidenceSet
u`. This lemma does not address finiteness or containment between stars.
-/
lemma mem_incidentEdges {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (e : β) :
    (e ∈ incidentEdges G u ↔ G.toGraph.Inc e u) ∧
      (e ∈ incidentEdges G u ↔ e ∈ G.toGraph.incidenceSet u) := by
  unfold incidentEdges
  exact ⟨Graph.mem_incidenceSet u e, Iff.rfl⟩
end

/- Module SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.FiniteDirectedMultigraphs
-/
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.EdgeConnectivity
-/
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.cutEdges -/
section
-- lean-constellation: managed-imports-begin


-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `X Y : Set α`. The set of `X`--`Y` edges of `G`,
written `cutEdges G X Y`, is the set of edges `e : β` for which there exist vertices `x ∈ X` and `y
∈ Y` with `G.toGraph.IsLink e x y`:

`cutEdges G X Y = { e | ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ X ∧ y ∈ Y }`.

This is Diestel's `E(X,Y)` and the source notation `E(V_1,V_2)` at paper/short6flow.tex L116. The
sets `X` and `Y` are arbitrary sets of the vertex type: they are not required to be disjoint,
complementary, or a partition of `G.toGraph.vertexSet`. Membership is decided by the undirected
incidence predicate `Graph.IsLink` of the underlying `Graph`, which is symmetric, so the
construction is orientation-invariant and does not use `G.source` or `G.target`. It does not use
walks, `SimpleGraph`, or a connectivity predicate.
-/
def cutEdges {α β : Type*} (G : FiniteDirectedMultigraph α β) (X Y : Set α) : Set β :=
  { e | ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ X ∧ y ∈ Y }
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.IsOneEdgeCut -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `e : β`. The predicate `IsOneEdgeCut G e` holds
if and only if there exist nonempty disjoint sets `V1 V2 : Set α` whose union is
`G.toGraph.vertexSet` such that `cutEdges G V1 V2 = {e}`:

`IsOneEdgeCut G e ↔ ∃ V1 V2, V1.Nonempty ∧ V2.Nonempty ∧ Disjoint V1 V2 ∧ V1 ∪ V2 =
G.toGraph.vertexSet ∧ cutEdges G V1 V2 = {e}`.

This is the source 1-edge-cut `E(V_1,V_2)={e}` at paper/short6flow.tex L116 and Diestel's singleton
cut `F=E(V_1,V_2)` with `|F|=1`. It is the contract interface equivalently a cut-edge/bridge, stated
in this partition form from committed `cutEdges`. It does not require walks, that `e` is given as a
path-separator, or `SimpleGraph.IsBridge`. Because `cutEdges` uses undirected `Graph.IsLink`, the
predicate is orientation-invariant on the underlying `Graph`.
-/
def IsOneEdgeCut {α β : Type*} (G : FiniteDirectedMultigraph α β) (e : β) : Prop :=
  ∃ (V1 V2 : Set α),
    V1.Nonempty ∧ V2.Nonempty ∧ Disjoint V1 V2 ∧
      V1 ∪ V2 = G.toGraph.vertexSet ∧ cutEdges G V1 V2 = {e}
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.IsTwoEdgeConnected -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`. The predicate `IsTwoEdgeConnected G` holds if and only
if every pair of nonempty disjoint sets `V1 V2 : Set α` whose union is `G.toGraph.vertexSet`
satisfies `|cutEdges G V1 V2| ≥ 2`:

`IsTwoEdgeConnected G ↔ ∀ V1 V2, V1.Nonempty → V2.Nonempty → Disjoint V1 V2 → V1 ∪ V2 =
G.toGraph.vertexSet → 2 ≤ (cutEdges G V1 V2).ncard`.

This is the 2-edge-connected hypothesis of the Seymour theorem and of theorem main at
paper/short6flow.tex L100 and L110, in Diestel's `λ(G)≥2` partition form. If `G.toGraph.vertexSet`
is a singleton, no such pair `V1, V2` exists, so the predicate holds vacuously, matching the trivial
`|V|=1` base at L114; Diestel's side-condition `|G|>1` is not copied. The bound is at least two
cut-edges, not three. The predicate consumes committed `cutEdges` (undirected `Graph.IsLink`), so it
is orientation-invariant on the underlying `Graph`. It does not use walks or
`SimpleGraph.IsEdgeConnected`.
-/
def IsTwoEdgeConnected {α β : Type*} (G : FiniteDirectedMultigraph α β) : Prop :=
  ∀ (V1 V2 : Set α),
    V1.Nonempty → V2.Nonempty → Disjoint V1 V2 →
      V1 ∪ V2 = G.toGraph.vertexSet → 2 ≤ (cutEdges G V1 V2).ncard
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.deleteVertex -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `u : α`. The graph `G-u` obtained by deleting
the vertex `u`, written `deleteVertex G u`, is a `FiniteDirectedMultigraph α β` with the same global
edge type `β` whose underlying graph is Mathlib vertex deletion of the singleton `{u}` and whose
orientation maps are those of `G`:

`(deleteVertex G u).toGraph = G.toGraph.deleteVerts {u}`

`(deleteVertex G u).source = G.source`

`(deleteVertex G u).target = G.target`

Mathlib `Graph.deleteVerts {u}` is the induced subgraph on `V(G) \ {u}`, matching Diestel's `G-u :=
G[V \ {u}]` and the source `G-u` at paper/short6flow.tex L116: `u` and every edge incident with `u`
are removed, while remaining edges keep their identity in `β` and the source/target data of `G`. The
`FiniteDirectedMultigraph` axioms hold because remaining `IsLink` is `G.toGraph.IsLink` at ends
outside `{u}`, so `G.source` and `G.target` remain compatible on the remaining edge set, and because
the vertex and edge sets of `G` are finite. This is ordinary vertex deletion, not contraction `G/S`,
and it does not change the edge type.
-/
def deleteVertex {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α) :
    FiniteDirectedMultigraph α β where
  toGraph := G.toGraph.deleteVerts {u}
  source := G.source
  target := G.target
  isLink_source_target := by
    intro e he
    rw [Graph.edgeSet_deleteVerts] at he
    obtain ⟨x, y, hxy, hx, hy⟩ := he
    have hst := G.isLink_source_target e hxy.edge_mem
    rw [Graph.deleteVerts_isLink]
    rcases hxy.eq_and_eq_or_eq_and_eq hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hst, hx, hy⟩
    · exact ⟨hst, hy, hx⟩
  vertexSet_finite := by
    rw [Graph.vertexSet_deleteVerts]
    exact G.vertexSet_finite.sdiff
  edgeSet_finite := by
    refine Set.Finite.subset G.edgeSet_finite ?_
    intro e he
    rw [Graph.edgeSet_deleteVerts] at he
    obtain ⟨x, y, hxy, _, _⟩ := he
    exact hxy.edge_mem
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.EdgeConnectivity
-/
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.EdgeContraction
-/
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.IsParallelSet -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β`. The predicate `IsParallelSet G S`
holds if and only if all of the following are true:

- `S ⊆ G.toGraph.edgeSet`;
- `1 < S.ncard`;
- there exist vertices `u v : α` with `u ≠ v` such that every edge `e ∈ S` is incident to exactly
these two vertices: `G.toGraph.IsLink e u v`, equivalently `{G.source e, G.target e} = {u, v}`.
Because `u ≠ v`, each such edge is a non-loop at each end: `G.toGraph.IsNonloopAt e u` and
`G.toGraph.IsNonloopAt e v`.

Thus `S` is a set of at least two edges sharing the same two distinct ends (loops excluded). A
common orientation of the edges of `S` is not required: `Graph.IsLink` is undirected, and the maps
`source` and `target` of `G` may send different edges of `S` in either direction between `u` and
`v`.

`IsParallelSet` is a predicate on an existing graph and edge set; it does not construct a new graph.
-/
def IsParallelSet {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) : Prop :=
  S ⊆ G.toGraph.edgeSet ∧
    1 < S.ncard ∧
    ∃ u v : α, u ≠ v ∧ ∀ e ∈ S, G.toGraph.IsLink e u v
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsRel -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β`. Let `r : α → α → Prop` be the
generating relation on vertices given by the undirected ends of edges in `S`:

`r x y := ∃ e ∈ S, G.toGraph.IsLink e x y`.

For each `e ∈ S` that also lies in `G.toGraph.edgeSet`, `Graph.exists_isLink_of_mem_edgeSet`
supplies ends `x`, `y` with `G.toGraph.IsLink e x y`. Equivalently, `r x y` holds when some such `e`
has `{G.source e, G.target e} = {x, y}`.

The relation `identifyEndsRel G S` is `Relation.EqvGen r`, the equivalence closure of `r`.

This relation is defined for an arbitrary set `S` of edge labels, not only a parallel set. It
identifies both ends of each edge of `S` and is the smallest equivalence relation containing those
generating pairs. Labels in `S` that are not edges of `G` contribute no generating pairs.

`identifyEndsRel` is a relation on vertices. It is the vertex-identification used by the source
constructions \(G/S\), \(G_i = G/E_i\), and \(G_1 = G/E(H)\). It does not construct a quotient type,
a `Graph.map`, a rewrapped `FiniteDirectedMultigraph`, or the contracted graph itself.
-/
def identifyEndsRel {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) :
    α → α → Prop :=
  Relation.EqvGen fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β` be an arbitrary set of edge labels.
Let `Q(G,S)` be the `Quotient` of the vertex type `α` by the `Setoid` whose relation is exactly
`identifyEndsRel G S`, the equivalence relation generated by the two ends of each edge in `S`.

The private definition `identifyEndsMap G S` is the canonical quotient-class map
``identifyEndsMap G S : α → Q(G,S)``
that sends each vertex `v : α` to its quotient class `[v]` under `identifyEndsRel G S`.
Consequently, two vertices have the same image precisely when they are related by `identifyEndsRel G
S`.

This map is defined for every edge set `S`, not only for a parallel set. It is the shared
vertex-identification map for the source contractions \\(G/S\\), \\(G_i = G/E_i\\), and \\(G_1 =
G/E(H)\\). It only provides the quotient map on vertices: it does not construct a quotient graph,
`Graph.map`, `Graph.deleteEdges`, a `FiniteDirectedMultigraph` contraction, a flow, or a
connectivity predicate.
-/
def identifyEndsMap {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) :
    α → Quotient
      ⟨identifyEndsRel G S, by
        simpa [identifyEndsRel] using
          (Relation.EqvGen.is_equivalence
            (r := fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y))⟩ :=
  fun v => Quotient.mk _ v
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.contractEdgeSet -/
section
-- lean-constellation: managed-imports-begin








-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β` be an arbitrary set of edge labels.
The public definition `contractEdgeSet G S` is the `FiniteDirectedMultigraph` whose vertex type is
the quotient type supplied by `identifyEndsMap G S` and whose global edge type remains `β`.

Its underlying graph is exactly
```
Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S
```
The `Graph.map` step sends every endpoint of every edge through the canonical quotient map, so the
two ends of each edge in `S` are identified. The subsequent `Graph.deleteEdges` step removes the
original labels in `S` from the edge set, so those contracted edges are not retained as loops. The
source and target functions of the rewrapped directed multigraph are obtained by postcomposition:
```
e ↦ identifyEndsMap G S (G.source e)
e ↦ identifyEndsMap G S (G.target e)
```
respectively, on the retained global edge labels.

Thus `contractEdgeSet G S` preserves the original edge-label type and directed endpoint data while
implementing the source notation \\(G/S\\); the same construction applies to \\(G_i = G/E_i\\) and
to the nested contractions \\(G_1 = G/E(H)\\) and \\(G_2 = G_1/S\\). The definition is for arbitrary
`S`, not only for parallel sets. It is only this graph construction: it does not state incidence,
contracted-vertex, loop, or parallel-bundle lemmas, and it does not introduce flows,
2-edge-connectivity, or `G-u`.
-/
def contractEdgeSet {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) :
    FiniteDirectedMultigraph
      (Quotient
        ⟨identifyEndsRel G S, by
          simpa [identifyEndsRel] using
            (Relation.EqvGen.is_equivalence
              (r := fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y))⟩)
      β where
  toGraph := Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S
  source := fun e => identifyEndsMap G S (G.source e)
  target := fun e => identifyEndsMap G S (G.target e)
  isLink_source_target := by
    intro e he
    have he' :
        e ∈ (Graph.map (identifyEndsMap G S) G.toGraph).edgeSet ∧ e ∉ S := by
      simpa [Graph.deleteEdges] using he
    have heG : e ∈ G.toGraph.edgeSet := by
      simpa [Graph.map] using he'.1
    change
      (Graph.map (identifyEndsMap G S) G.toGraph).IsLink e
          (identifyEndsMap G S (G.source e))
          (identifyEndsMap G S (G.target e)) ∧ e ∉ S
    exact ⟨(G.isLink_source_target e heG).map (identifyEndsMap G S), he'.2⟩
  vertexSet_finite := by
    change Set.Finite ((identifyEndsMap G S) '' G.toGraph.vertexSet)
    exact G.vertexSet_finite.image (identifyEndsMap G S)
  edgeSet_finite := by
    change Set.Finite (G.toGraph.edgeSet \ S)
    exact G.edgeSet_finite.sdiff
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_edge_mem_iff -/
section
-- lean-constellation: managed-imports-begin







-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be arbitrary, and let `e : β`. Then
```
e ∈ (contractEdgeSet G S).toGraph.edgeSet ↔
  e ∈ G.toGraph.edgeSet ∧ e ∉ S
```

This is the exact retained-edge characterization of the accepted construction: `Graph.map` preserves
the original global edge labels, and the subsequent `Graph.deleteEdges` removes precisely the labels
in `S`. Unfolding the construction uses the accepted `identifyEndsMap G S`, induced by
`identifyEndsRel G S` and its `Relation.EqvGen` quotient semantics. The lemma makes no assertion
about incidence, endpoints, loops, parallel bundles, flows, or connectivity.
-/
lemma contractEdgeSet_edge_mem_iff {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (e : β) :
    e ∈ (contractEdgeSet G S).toGraph.edgeSet ↔
      e ∈ G.toGraph.edgeSet ∧ e ∉ S := by
  change
    (e ∈ (Graph.map (identifyEndsMap G S) G.toGraph).edgeSet ∧ e ∉ S) ↔
      e ∈ G.toGraph.edgeSet ∧ e ∉ S
  rw [Graph.edgeSet_map]
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_isLink_of_mem -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be arbitrary, and let `e : β`. If
```
e ∈ G.toGraph.edgeSet ∧ e ∉ S
```
then
```
(contractEdgeSet G S).toGraph.IsLink e
  (identifyEndsMap G S (G.source e))
  (identifyEndsMap G S (G.target e))
```

Thus every edge label of `G` that is not in the contracted set remains linked in the underlying
graph of `contractEdgeSet G S`, between the quotient images of its original directed source and
target. The result uses the accepted retained-edge characterization together with the
map-then-delete construction and applies to arbitrary `S`. It makes no assertion about parallel
sets, loops, flows, cuts, connectivity, or `G-u`.
-/
lemma contractEdgeSet_isLink_of_mem {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (e : β)
    (h : e ∈ G.toGraph.edgeSet ∧ e ∉ S) :
    (contractEdgeSet G S).toGraph.IsLink e
      (identifyEndsMap G S (G.source e))
      (identifyEndsMap G S (G.target e)) := by
  have he_survives : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
    (contractEdgeSet_edge_mem_iff G S e).2 h
  change
    e ∈ (Graph.map (identifyEndsMap G S) G.toGraph).edgeSet ∧ e ∉ S at he_survives
  change
    (Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S).IsLink e
      (identifyEndsMap G S (G.source e))
      (identifyEndsMap G S (G.target e))
  rw [Graph.deleteEdges_isLink]
  exact ⟨(G.isLink_source_target e h.1).map (identifyEndsMap G S), he_survives.2⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.identifyEndsMap_fiber_eq_of_closed -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be a set of edge labels, let `U : Set α`,
and let `w` be an element of the quotient vertex type that is the codomain of the accepted
quotient-class map `identifyEndsMap G S`, induced by the equivalence relation `identifyEndsRel G S`.

Assume:

- `U` is nonempty.
- For every edge label `s ∈ S`, `G.source s ∈ U` if and only if `G.target s ∈ U`.
- For every vertex `v ∈ U`, `identifyEndsMap G S v = w`.

Then, for every original vertex `v : α`,
`identifyEndsMap G S v = w` if and only if `v ∈ U`.

The statement applies to an arbitrary edge-label set `S`; it introduces no assumptions about
parallel edges, flows, connectivity, `G-u`, or finite sums.
-/
theorem identifyEndsMap_fiber_eq_of_closed {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (U : Set α)
    (w :
      Quotient
        (Relation.EqvGen.setoid
          (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)))
    (hU : U.Nonempty)
    (hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U)
    (hw : ∀ v ∈ U, identifyEndsMap G S v = w) :
    ∀ v, identifyEndsMap G S v = w ↔ v ∈ U := by
  have hrel : ∀ {x y : α},
      (∃ e ∈ S, G.toGraph.IsLink e x y) → (x ∈ U ↔ y ∈ U) := by
    intro x y hxy
    rcases hxy with ⟨e, heS, hxy⟩
    have heE : e ∈ G.toGraph.edgeSet := hxy.edge_mem
    have hsourceTarget := G.isLink_source_target e heE
    rcases hxy.eq_and_eq_or_eq_and_eq hsourceTarget with h | h
    · rcases h with ⟨rfl, rfl⟩
      exact hclosed e heS
    · rcases h with ⟨rfl, rfl⟩
      exact (hclosed e heS).symm
  have hclosure : ∀ {x y : α},
      Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y) x y →
        (x ∈ U ↔ y ∈ U) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        exact hrel hxy
    | refl x =>
        exact Iff.rfl
    | symm x y hxy ih =>
        exact ih.symm
    | trans x y z hxy hyz ihxy ihyz =>
        exact ihxy.trans ihyz
  have heqv_collapse : ∀ {x y : α},
      Relation.EqvGen
          (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) x y →
        Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y) x y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        exact hxy
    | refl x =>
        exact Relation.EqvGen.refl x
    | symm x y hxy ih =>
        exact Relation.EqvGen.symm _ _ ih
    | trans x y z hxy hyz ihxy ihyz =>
        exact Relation.EqvGen.trans _ _ _ ihxy ihyz
  have hquot : ∀ x y : α,
      identifyEndsMap G S x = identifyEndsMap G S y ↔
        Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y) x y := by
    intro x y
    constructor
    · intro hxy
      change
        Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) x =
          Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) y at hxy
      exact heqv_collapse (Quot.eqvGen_exact hxy)
    · intro hxy
      change
        Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) x =
          Quot.mk
            (Relation.EqvGen (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)) y
      exact Quot.eqvGen_sound (Relation.EqvGen.rel x y hxy)
  rcases hU with ⟨u, hu⟩
  intro v
  constructor
  · intro hv
    have hvu : identifyEndsMap G S v = identifyEndsMap G S u :=
      hv.trans (hw u hu).symm
    exact (hclosure ((hquot v u).mp hvu)).mpr hu
  · intro hv
    exact hw v hv
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_inStar_eq_of_fiber -/
section
-- lean-constellation: managed-imports-begin










-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be an arbitrary set of edge labels, let `U :
Set α`, and let `w` be an element of the quotient vertex type that is the codomain of the quotient
map `identifyEndsMap G S`.

Assume:

- `U` is nonempty.
- For every edge label `s ∈ S`, `G.source s ∈ U` if and only if `G.target s ∈ U`.
- For every vertex `v ∈ U`, `identifyEndsMap G S v = w`.

Then the in-star of `w` in the contracted graph is exactly the set of original global edge labels
whose target lies in `U` and that are not contracted:
```
(contractEdgeSet G S).inStar w =
  { e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U }
```

Equivalently, for every original global edge label `e : β`, membership in the in-star on the left is
equivalent to `e ∈ G.toGraph.edgeSet`, `e ∉ S`, and `G.target e ∈ U`. The equality therefore has
both directions, retains the original edge-label type `β`, and removes exactly `S`.

The statement is graph-only and introduces no assumptions about parallel edges, flows, connectivity,
`G-u`, `E1/E2`, or finite sums; the out-star transport result is separate.
-/
theorem contractEdgeSet_inStar_eq_of_fiber {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (U : Set α)
    (w :
      Quotient
        (Relation.EqvGen.setoid
          (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)))
    (hU : U.Nonempty)
    (hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U)
    (hw : ∀ v ∈ U, identifyEndsMap G S v = w) :
    inStar (contractEdgeSet G S) w =
      {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U} := by
  ext e
  constructor
  · intro he
    have he_star :
        e ∈ (contractEdgeSet G S).toGraph.edgeSet ∧
          (contractEdgeSet G S).target e = w :=
      (mem_inStar (contractEdgeSet G S) w e).mp he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S :=
      (contractEdgeSet_edge_mem_iff G S e).mp he_star.1
    have htarget : identifyEndsMap G S (G.target e) = w := by
      exact he_star.2
    have htargetU : G.target e ∈ U :=
      (identifyEndsMap_fiber_eq_of_closed G S U w hU hclosed hw (G.target e)).mp
        htarget
    exact ⟨he_retained.1, he_retained.2, htargetU⟩
  · intro he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S := ⟨he.1, he.2.1⟩
    have he_link :
        (contractEdgeSet G S).toGraph.IsLink e
          (identifyEndsMap G S (G.source e))
          (identifyEndsMap G S (G.target e)) :=
      contractEdgeSet_isLink_of_mem G S e he_retained
    have he_contract : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      he_link.edge_mem
    have htarget : identifyEndsMap G S (G.target e) = w :=
      hw (G.target e) he.2.2
    apply (mem_inStar (contractEdgeSet G S) w e).mpr
    exact ⟨he_contract, htarget⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_isParallelSet_of_surviving_ends -/
section
-- lean-constellation: managed-imports-begin









-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β` and let `P S : Set β`. Assume that `IsParallelSet G P`.
Suppose there are vertices `u v : α` witnessing the two common ends of `P`, so that
```
u ≠ v
∀ e ∈ P, G.toGraph.IsLink e u v
```
and suppose that the quotient images of these ends remain distinct:
```
identifyEndsMap G S u ≠ identifyEndsMap G S v
```
If the parallel edge set is disjoint from the contracted set,
```
P ∩ S = ∅
```
then
```
IsParallelSet (contractEdgeSet G S) P
```

In other words, every edge label in `P` survives deletion, and all of its edges still link the same
two distinct quotient vertices in `contractEdgeSet G S`. The theorem applies to arbitrary `S`; the
explicit distinctness of the quotient images prevents the common ends from collapsing into a loop.
It makes no unconditional parallel-preservation claim and introduces no flow, cut, connectivity, or
`G-u` conclusion.
-/
lemma contractEdgeSet_isParallelSet_of_surviving_ends {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (P S : Set β)
    (hP : IsParallelSet G P) (u v : α) (huv : u ≠ v)
    (hlinks : ∀ e ∈ P, G.toGraph.IsLink e u v)
    (hmap : identifyEndsMap G S u ≠ identifyEndsMap G S v)
    (hdisjoint : P ∩ S = ∅) :
    IsParallelSet (contractEdgeSet G S) P := by
  unfold IsParallelSet at hP ⊢
  rcases hP with ⟨hPsub, hPcard, _⟩
  have hnotS : ∀ e ∈ P, e ∉ S := by
    intro e heP heS
    have hePS : e ∈ P ∩ S := ⟨heP, heS⟩
    rw [hdisjoint] at hePS
    exact hePS
  have hmap' : identifyEndsMap G S u ≠ identifyEndsMap G S v := by
    intro hEq
    rcases eq_or_ne u v with huv' | huv'
    · exact (huv huv').elim
    · exact hmap hEq
  refine
    ⟨?_, hPcard, identifyEndsMap G S u, identifyEndsMap G S v, hmap', ?_⟩
  · intro e heP
    exact (contractEdgeSet_edge_mem_iff G S e).2
      ⟨hPsub heP, hnotS e heP⟩
  · intro e heP
    have heG : e ∈ G.toGraph.edgeSet := hPsub heP
    have heS : e ∉ S := hnotS e heP
    change
      (Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S).IsLink e
        (identifyEndsMap G S u) (identifyEndsMap G S v)
    rw [Graph.deleteEdges_isLink]
    exact ⟨(hlinks e heP).map (identifyEndsMap G S), heS⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_outStar_eq_of_fiber -/
section
-- lean-constellation: managed-imports-begin










-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be an arbitrary set of edge labels, let `U :
Set α`, and let `w` be an element of the quotient vertex type that is the codomain of the quotient
map `identifyEndsMap G S`.

Assume:

- `U` is nonempty.
- For every edge label `s ∈ S`, `G.source s ∈ U` if and only if `G.target s ∈ U`.
- For every vertex `v ∈ U`, `identifyEndsMap G S v = w`.

Then the out-star of `w` in the contracted graph is exactly the set of original global edge labels
whose source lies in `U` and that are not contracted:
```
(contractEdgeSet G S).outStar w =
  { e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U }
```

Equivalently, for every original global edge label `e : β`, membership in the out-star on the left
is equivalent to `e ∈ G.toGraph.edgeSet`, `e ∉ S`, and `G.source e ∈ U`. The equality therefore has
both directions, retains the original edge-label type `β`, and removes exactly `S`.

The statement is graph-only and introduces no assumptions about parallel edges, flows, connectivity,
`G-u`, `E1/E2`, or finite sums; the in-star dual is a separate result.
-/
theorem contractEdgeSet_outStar_eq_of_fiber {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (U : Set α)
    (w :
      Quotient
        (Relation.EqvGen.setoid
          (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)))
    (hU : U.Nonempty)
    (hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U)
    (hw : ∀ v ∈ U, identifyEndsMap G S v = w) :
    outStar (contractEdgeSet G S) w =
      {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U} := by
  ext e
  constructor
  · intro he
    have he_star :
        e ∈ (contractEdgeSet G S).toGraph.edgeSet ∧
          (contractEdgeSet G S).source e = w :=
      (mem_outStar (contractEdgeSet G S) w e).mp he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S :=
      (contractEdgeSet_edge_mem_iff G S e).mp he_star.1
    have hsource : identifyEndsMap G S (G.source e) = w := by
      exact he_star.2
    have hsourceU : G.source e ∈ U :=
      (identifyEndsMap_fiber_eq_of_closed G S U w hU hclosed hw (G.source e)).mp
        hsource
    exact ⟨he_retained.1, he_retained.2, hsourceU⟩
  · intro he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S := ⟨he.1, he.2.1⟩
    have he_link :
        (contractEdgeSet G S).toGraph.IsLink e
          (identifyEndsMap G S (G.source e))
          (identifyEndsMap G S (G.target e)) :=
      contractEdgeSet_isLink_of_mem G S e he_retained
    have he_contract : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      he_link.edge_mem
    have hsource : identifyEndsMap G S (G.source e) = w :=
      hw (G.source e) he.2.2
    apply (mem_outStar (contractEdgeSet G S) w e).mpr
    exact ⟨he_contract, hsource⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.identifyEndsMap_source_eq_target_of_mem -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be arbitrary, and let `e : β`. If
```
e ∈ G.toGraph.edgeSet ∧ e ∈ S
```
then
```
identifyEndsMap G S (G.source e) =
  identifyEndsMap G S (G.target e)
```

The two directed ends of every edge label in `S` that is an edge of `G` lie in the same equivalence
class for the accepted relation `identifyEndsRel G S`: the relation contains the generating pair
supplied by that edge, and `identifyEndsMap G S` sends related vertices to the same quotient class.
This holds for arbitrary `S`; it assumes neither a parallel set nor any condition about loops,
flows, or connectivity. The lemma does not refer to `contractEdgeSet`.
-/
lemma identifyEndsMap_source_eq_target_of_mem {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (e : β)
    (h : e ∈ G.toGraph.edgeSet ∧ e ∈ S) :
    identifyEndsMap G S (G.source e) =
      identifyEndsMap G S (G.target e) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ⟨e, h.2, G.isLink_source_target e h.1⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeContraction.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.EdgeContraction
-/
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.EdgeDisjointPaths
-/
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath -/
section
-- lean-constellation: managed-imports-begin


-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G with vertex type V and global edge-label type E, EdgePath G is
the type of finite edge-labelled vertex sequences consisting of a list of vertices v₀, …, vₙ and a
list of edge labels e₀, …, eₙ₋₁ with exactly one more vertex than edge label. For every i < n, the
underlying graph of G satisfies Graph.IsLink eᵢ vᵢ vᵢ₊₁. This step condition is
orientation-agnostic: because Graph.IsLink is symmetric, either ordering of the two consecutive
endpoints is allowed, independently of G's stored source and target functions. The edge entries are
the global labels of G, so distinct parallel edges remain distinct path data rather than being
identified by their endpoints. A loop is a valid step when vᵢ = vᵢ₊₁, and no condition requires the
first and last vertices to be different; hence coincident endpoints, including a zero-edge or closed
sequence when the length and step conditions hold, are allowed. The carrier records these finite
vertex and edge sequences without introducing a second graph type or any connectivity hypothesis.
-/
def EdgePath {α β : Type*} (G : FiniteDirectedMultigraph α β) :=
  {p : List α × List β //
    p.1.length = p.2.length + 1 ∧
      (∀ v ∈ p.1, v ∈ G.toGraph.vertexSet) ∧
        (∀ e ∈ p.2, e ∈ G.toGraph.edgeSet) ∧
          (p.2.zip (p.1.zip p.1.tail)).Forall
            (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2)}
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G and an EdgePath p over G, pathEdgeSet p is the finite set (a
Finset of G's global edge labels) consisting exactly of the edge labels occurring in p's edge-label
sequence. Thus membership means that the label is traversed somewhere by p. Distinct parallel edges
remain distinct elements because the set is formed from the global edge-label type rather than from
endpoint pairs; if the same label occurs more than once, the Finset records it once as a support
set. A traversed loop contributes its global edge label in the same way as any other traversed edge,
and the construction does not use the stored orientation or impose any connectivity assumption.
-/
noncomputable def pathEdgeSet {α β : Type*}
    {G : FiniteDirectedMultigraph α β} (p : EdgePath G) : Finset β := by
  classical
  exact p.1.2.toFinset
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgeDisjoint -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G and two EdgePaths p and q over G, EdgeDisjoint p q means that
their finite global edge-label supports are disjoint: EdgeDisjoint p q holds exactly when Disjoint
(pathEdgeSet p) (pathEdgeSet q). Equivalently, no global edge label occurs in both paths'
pathEdgeSet Finsets. This compares edge identities in G's global edge type, so distinct parallel
edges are not identified merely because they have the same endpoints, while traversing the same loop
label in both paths is a collision. The relation is independent of the stored orientation and of
endpoint-only or SimpleGraph edge relations, and it adds no reachability or connectivity assumption.
-/
def EdgeDisjoint {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (p q : EdgePath G) : Prop :=
  Disjoint (pathEdgeSet p) (pathEdgeSet q)
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathVertexSet -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G and an EdgePath p over G, pathVertexSet p is the finite set (a
Finset of G's vertices) consisting exactly of the vertices in p's stored vertex sequence. It
includes every intermediate vertex and explicitly includes the first and last vertices of the
sequence, so both path endpoints belong to the set even when they coincide; in that case the common
endpoint is present once as a Finset element. In particular, the zero-edge case still includes its
endpoint because the EdgePath vertex sequence contains the endpoint required by the carrier, and a
closed path includes its common start/end vertex. The construction follows the orientation-agnostic
vertex sequence of EdgePath and introduces no connectivity assumption or SimpleGraph path
representation.
-/
noncomputable def pathVertexSet {α β : Type*}
    {G : FiniteDirectedMultigraph α β} (p : EdgePath G) : Finset α := by
  classical
  let hne : p.1.1 ≠ [] := by
    intro h
    have hlen := p.2.1
    simp [h] at hlen
  exact insert (p.1.1.head hne)
    (insert (p.1.1.getLast hne) p.1.1.toFinset)
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Lemmas.pathUnion_even_incidence -/
section
-- lean-constellation: managed-imports-begin











-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph and let p and q be EdgePaths over G whose first vertices are
equal and whose last vertices are equal; the common first and last vertices may coincide. Assume
EdgeDisjoint p q. Write the stored data of p as consecutive vertex slots v₀, …, vₙ and edge slots
e₀, …, eₙ₋₁, and similarly for q. For each edge slot eᵢ of p, take the two-element endpoint multiset
containing vᵢ and vᵢ₊₁; this is the endpoint pair certified by the symmetric underlying Graph.IsLink
eᵢ vᵢ vᵢ₊₁. Define Occ(p,q) to be the multiset sum of all such two-element endpoint multisets from
every edge-slot position of p and every edge-slot position of q. Thus repeated edge labels
contribute once for each stored occurrence, and a loop contributes two copies of its coincident
endpoint. Then, for every vertex v in pathVertexSet p ∪ pathVertexSet q, the exact natural-number
conclusion is Even (Multiset.countP (fun w => w = v) (Occ(p,q))). Vertices outside this finite
support have count zero, so the same even-incidence conclusion holds for every vertex of G. The
parity object is this occurrence multiset, not the deduplicated support Finset pathEdgeSet p ∪
pathEdgeSet q; no simplicity or nonempty-path assumption is added, and the global-label EdgeDisjoint
hypothesis remains the accepted pathEdgeSet-based relation.
-/
lemma pathUnion_even_incidence {α β : Type*}
    {G : FiniteDirectedMultigraph α β}
    (p q : EdgePath G)
    (hfirst : p.1.1.head? = q.1.1.head?)
    (hlast : p.1.1.getLast? = q.1.1.getLast?)
    (hdisjoint : EdgeDisjoint p q) :
    letI : DecidableEq α := Classical.decEq α
    let occurrences : Multiset α :=
      Multiset.ofList
        ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]) ++
          (q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]))
    ∀ v ∈ pathVertexSet p ∪ pathVertexSet q,
      Even (Multiset.countP (fun w => w = v) occurrences) := by
  classical
  dsimp only
  intro v hv
  have _hdisjoint : EdgeDisjoint p q := hdisjoint
  have even_add_congr {m n k : ℕ} (h : Even m ↔ Even n) :
      Even (m + k) ↔ Even (n + k) := by
    constructor
    · intro hm
      exact (Nat.even_add).mpr (h.symm.trans ((Nat.even_add).mp hm))
    · intro hn
      exact (Nat.even_add).mpr (h.trans ((Nat.even_add).mp hn))
  have path_parity :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (Even (Multiset.countP (fun w => w = v)
            (Multiset.ofList
              ((es.zip (vs.zip vs.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) ↔
          Even ((if vs.head? = some v then 1 else 0) +
            (if vs.getLast? = some v then 1 else 0))) := by
    intro vs es hlen
    induction es generalizing vs with
    | nil =>
        cases vs with
        | nil =>
            simp at hlen
        | cons a rest =>
            cases rest with
            | nil =>
                simp
            | cons b rest =>
                simp at hlen
    | cons e es ih =>
        cases vs with
        | nil =>
            simp at hlen
        | cons a rest =>
            cases rest with
            | nil =>
                simp at hlen
            | cons b rest =>
                have hlen' : rest.length = es.length := by
                  simpa using hlen
                have htail : (b :: rest).length = es.length + 1 := by
                  simpa using hlen'
                have ih' := ih (b :: rest) htail
                by_cases hb : b = v
                · simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons,
                    List.cons_append, List.nil_append, List.head?_cons,
                    Option.some.injEq, List.getLast?_cons_cons] at ih' ⊢
                  rw [← Multiset.cons_coe, Multiset.countP_cons,
                    ← Multiset.cons_coe, Multiset.countP_cons]
                  have h1 := even_add_congr
                    (k := if b = v then 1 else 0) ih'
                  have h2 := even_add_congr
                    (k := if a = v then 1 else 0) h1
                  exact h2.trans (by
                    simp [hb, Nat.add_comm, Nat.even_add])
                · simp only [List.tail_cons, List.zip_cons_cons, List.flatMap_cons,
                    List.cons_append, List.nil_append, List.head?_cons,
                    Option.some.injEq, List.getLast?_cons_cons] at ih' ⊢
                  rw [← Multiset.cons_coe, Multiset.countP_cons,
                    ← Multiset.cons_coe, Multiset.countP_cons]
                  have h1 := even_add_congr
                    (k := if b = v then 1 else 0) ih'
                  have h2 := even_add_congr
                    (k := if a = v then 1 else 0) h1
                  exact h2.trans (by
                    simp [hb, Nat.add_comm, Nat.even_add])
  have hp := path_parity p.1.1 p.1.2 p.2.1
  have hq := path_parity q.1.1 q.1.2 q.2.1
  have hend :
      (if p.1.1.head? = some v then 1 else 0) +
          (if p.1.1.getLast? = some v then 1 else 0) =
        (if q.1.1.head? = some v then 1 else 0) +
          (if q.1.1.getLast? = some v then 1 else 0) := by
    rw [hfirst, hlast]
  have hpar :
      Even (Multiset.countP (fun w => w = v)
        (Multiset.ofList
          ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2])))) ↔
        Even (Multiset.countP (fun w => w = v)
          (Multiset.ofList
            ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2])))) := by
    calc
      _ ↔ Even ((if p.1.1.head? = some v then 1 else 0) +
          (if p.1.1.getLast? = some v then 1 else 0)) := hp
      _ ↔ Even ((if q.1.1.head? = some v then 1 else 0) +
          (if q.1.1.getLast? = some v then 1 else 0)) := by rw [hend]
      _ ↔ _ := hq.symm
  rw [← Multiset.coe_add, Multiset.countP_add]
  exact (Nat.even_add).2 hpar
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Lemmas.pathUnion_even_set_incidence -/
section
-- lean-constellation: managed-imports-begin

















-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

private lemma pathUnion_even_set_incidence_forall_head {γ : Type*}
    {p : γ → Prop} {a : γ} {l : List γ} (h : (a :: l).Forall p) : p a :=
  ((List.forall_cons p a l).mp h).1

private lemma pathUnion_even_set_incidence_forall_tail {γ : Type*}
    {p : γ → Prop} {a : γ} {l : List γ} (h : (a :: l).Forall p) : l.Forall p :=
  ((List.forall_cons p a l).mp h).2

/--
# lean-constellation target

Let G be a finite directed multigraph, and let P and P′ be canonical `EdgePath`s over G with the
same first (head/start) vertex and the same last (end) vertex; the common endpoints may coincide.
Assume `EdgeDisjoint P P′`, and assume that the global edge-label list components `P.1.2` and
`P′.1.2` are each `List.Nodup`. Define the finite global-label support

`H := pathEdgeSet P ∪ pathEdgeSet P′`.

For every queried vertex v of G, let Sᵥ(H) be the finite set of labels e in H whose directed source
(initial vertex) in G is v, and let Tᵥ(H) be the finite set of labels e in H whose directed target
(terminal vertex) in G is v. Equivalently, these are the source and target `Finset.filter`
collections of H, regarded as finite sets for `Set.ncard`. Then the exact parity conclusion is

`Even (Set.ncard Sᵥ(H) + Set.ncard Tᵥ(H))`.

The source and target collections are separate incidence-slot sets: a loop label with both ends at v
belongs once to each collection and contributes two to the sum, while distinct parallel labels
remain distinct global elements. The paths and H retain the canonical orientation-agnostic
`Graph.IsLink` multigraph semantics; no simplicity, nonempty-path, connectivity, flow, contraction,
or SimpleGraph assumption is added.
-/
lemma pathUnion_even_set_incidence {α β : Type*}
    {G : FiniteDirectedMultigraph α β}
    (p q : EdgePath G)
    (hfirst : p.1.1.head? = q.1.1.head?)
    (hlast : p.1.1.getLast? = q.1.1.getLast?)
    (hdisjoint : EdgeDisjoint p q)
    (hp_nodup : List.Nodup p.1.2)
    (hq_nodup : List.Nodup q.1.2) :
    letI : DecidableEq α := Classical.decEq α
    letI : DecidableEq β := Classical.decEq β
    let H : Finset β := pathEdgeSet p ∪ pathEdgeSet q
    ∀ v : α,
      Even
        (Set.ncard (↑(H.filter (fun e => G.source e = v)) : Set β) +
          Set.ncard (↑(H.filter (fun e => G.target e = v)) : Set β)) := by
  classical
  dsimp only
  have hcount :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (es.zip (vs.zip vs.tail)).Forall
          (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) →
        List.Nodup es →
        ∀ v : α,
          (List.filter (fun e => decide (G.source e = v)) es).length +
              (List.filter (fun e => decide (G.target e = v)) es).length =
            Multiset.countP (fun w => w = v)
              (Multiset.ofList
                ((es.zip (vs.zip vs.tail)).flatMap
                  (fun step => [step.2.1, step.2.2]))) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hsteps hnodup v
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp
            | cons b rest => simp at hlen
    | cons e es ih =>
        intro hlen hsteps hnodup v
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp at hlen
            | cons b rest =>
                have hlen' : (b :: rest).length = es.length + 1 := by
                  simpa using congrArg Nat.succ hlen
                have hhead : G.toGraph.IsLink e a b := by
                  simpa using
                    pathUnion_even_set_incidence_forall_head hsteps
                have htail0 :=
                  pathUnion_even_set_incidence_forall_tail hsteps
                change (es.zip ((b :: rest).zip (b :: rest).tail)).Forall
                  (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) at htail0
                have htail := htail0
                have hnodup' : List.Nodup es := hnodup.tail
                have hcount' := ih (b :: rest) hlen' htail hnodup' v
                have hst : G.toGraph.IsLink e (G.source e) (G.target e) :=
                  G.isLink_source_target e hhead.edge_mem
                rcases hhead.eq_and_eq_or_eq_and_eq hst with
                  ⟨hsa, htb⟩ | ⟨hta, hsb⟩
                · subst a
                  subst b
                  by_cases hs : G.source e = v
                  all_goals by_cases htarget : G.target e = v
                  all_goals simp [List.tail_cons, List.zip_cons_cons,
                    List.flatMap_cons, List.cons_append, List.nil_append,
                    hs, htarget] at *
                  all_goals omega
                · subst a
                  subst b
                  by_cases hs : G.source e = v
                  all_goals by_cases htarget : G.target e = v
                  all_goals simp [List.tail_cons, List.zip_cons_cons,
                    List.flatMap_cons, List.cons_append, List.nil_append,
                    hs, htarget, Nat.add_comm] at *
                  all_goals omega
  have hocc_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        ∀ x ∈ (es.zip (vs.zip vs.tail)).flatMap
            (fun step => [step.2.1, step.2.2]),
          x ∈ vs := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen x hx
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp at hx
            | cons b rest => simp at hlen
    | cons e es ih =>
        intro hlen x hx
        cases vs with
        | nil => simp at hlen
        | cons a rest =>
            cases rest with
            | nil => simp at hlen
            | cons b rest =>
                have hlen' : (b :: rest).length = es.length + 1 := by
                  simpa using congrArg Nat.succ hlen
                have hx' : x = a ∨ x = b ∨
                    x ∈ (es.zip ((b :: rest).zip (b :: rest).tail)).flatMap
                      (fun step => [step.2.1, step.2.2]) := by
                  simpa [List.tail_cons, List.zip_cons_cons, List.flatMap_cons,
                    List.cons_append, List.nil_append] using hx
                rcases hx' with rfl | rfl | hx'
                · simp
                · simp
                · exact List.mem_cons_of_mem a (ih (b :: rest) hlen' x hx')
  have hset_ncard (s : Finset β) : Set.ncard (↑s : Set β) = s.card := by
    simp [Set.ncard_eq_toFinset_card]
  have hbridge :
      ∀ (r : EdgePath G) (hr : List.Nodup r.1.2) (w : α),
        Set.ncard (↑((pathEdgeSet r).filter (fun e => G.source e = w)) : Set β) +
            Set.ncard (↑((pathEdgeSet r).filter (fun e => G.target e = w)) : Set β) =
          Multiset.countP (fun z => z = w)
            (Multiset.ofList
              ((r.1.2.zip (r.1.1.zip r.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2]))) := by
    intro r hr w
    have hc := hcount r.1.1 r.1.2 r.2.1 r.2.2.2.2 hr w
    have hsfilter :
        (pathEdgeSet r).filter (fun e => G.source e = w) =
          (r.1.2.filter (fun e => decide (G.source e = w))).toFinset := by
      unfold pathEdgeSet
      ext e
      simp
    have htfilter :
        (pathEdgeSet r).filter (fun e => G.target e = w) =
          (r.1.2.filter (fun e => decide (G.target e = w))).toFinset := by
      unfold pathEdgeSet
      ext e
      simp
    rw [hset_ncard, hset_ncard, hsfilter, htfilter,
      List.toFinset_card_of_nodup (hr.filter _),
      List.toFinset_card_of_nodup (hr.filter _)]
    exact hc
  intro v
  have hs_union :
      (pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.source e = v) =
        (pathEdgeSet p).filter (fun e => G.source e = v) ∪
          (pathEdgeSet q).filter (fun e => G.source e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hep | heq, hv⟩
      · exact Or.inl ⟨hep, hv⟩
      · exact Or.inr ⟨heq, hv⟩
    · rintro (⟨hep, hv⟩ | ⟨heq, hv⟩)
      · exact ⟨Or.inl hep, hv⟩
      · exact ⟨Or.inr heq, hv⟩
  have ht_union :
      (pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.target e = v) =
        (pathEdgeSet p).filter (fun e => G.target e = v) ∪
          (pathEdgeSet q).filter (fun e => G.target e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hep | heq, hv⟩
      · exact Or.inl ⟨hep, hv⟩
      · exact Or.inr ⟨heq, hv⟩
    · rintro (⟨hep, hv⟩ | ⟨heq, hv⟩)
      · exact ⟨Or.inl hep, hv⟩
      · exact ⟨Or.inr heq, hv⟩
  have hab : Disjoint (pathEdgeSet p) (pathEdgeSet q) := hdisjoint
  have hs_disjoint :
      Disjoint ((pathEdgeSet p).filter (fun e => G.source e = v))
        ((pathEdgeSet q).filter (fun e => G.source e = v)) := by
    rw [Finset.disjoint_left] at hab ⊢
    intro e hep heq
    exact hab (Finset.mem_filter.mp hep).1 (Finset.mem_filter.mp heq).1
  have ht_disjoint :
      Disjoint ((pathEdgeSet p).filter (fun e => G.target e = v))
        ((pathEdgeSet q).filter (fun e => G.target e = v)) := by
    rw [Finset.disjoint_left] at hab ⊢
    intro e hep heq
    exact hab (Finset.mem_filter.mp hep).1 (Finset.mem_filter.mp heq).1
  have hs_card :
      ((pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.source e = v)).card =
        ((pathEdgeSet p).filter (fun e => G.source e = v)).card +
          ((pathEdgeSet q).filter (fun e => G.source e = v)).card := by
    rw [hs_union]
    exact (Finset.card_union_eq_card_add_card).2 hs_disjoint
  have ht_card :
      ((pathEdgeSet p ∪ pathEdgeSet q).filter (fun e => G.target e = v)).card =
        ((pathEdgeSet p).filter (fun e => G.target e = v)).card +
          ((pathEdgeSet q).filter (fun e => G.target e = v)).card := by
    rw [ht_union]
    exact (Finset.card_union_eq_card_add_card).2 ht_disjoint
  have hp_card :
      ((pathEdgeSet p).filter (fun e => G.source e = v)).card +
          ((pathEdgeSet p).filter (fun e => G.target e = v)).card =
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) := by
    rw [← hset_ncard, ← hset_ncard]
    exact hbridge p hp_nodup v
  have hq_card :
      ((pathEdgeSet q).filter (fun e => G.source e = v)).card +
          ((pathEdgeSet q).filter (fun e => G.target e = v)).card =
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) := by
    rw [← hset_ncard, ← hset_ncard]
    exact hbridge q hq_nodup v
  have hidentity :
      Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
        (fun e => G.source e = v)) : Set β) +
          Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
            (fun e => G.target e = v)) : Set β) =
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            (((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])) ++
              ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) := by
    calc
      Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
          (fun e => G.source e = v)) : Set β) +
            Set.ncard (↑((pathEdgeSet p ∪ pathEdgeSet q).filter
              (fun e => G.target e = v)) : Set β) =
          ((pathEdgeSet p ∪ pathEdgeSet q).filter
              (fun e => G.source e = v)).card +
            ((pathEdgeSet p ∪ pathEdgeSet q).filter
              (fun e => G.target e = v)).card := by
            rw [hset_ncard, hset_ncard]
      _ = ((pathEdgeSet p).filter (fun e => G.source e = v)).card +
            ((pathEdgeSet q).filter (fun e => G.source e = v)).card +
            (((pathEdgeSet p).filter (fun e => G.target e = v)).card +
              ((pathEdgeSet q).filter (fun e => G.target e = v)).card) := by
            rw [hs_card, ht_card]
      _ = (((pathEdgeSet p).filter (fun e => G.source e = v)).card +
            ((pathEdgeSet p).filter (fun e => G.target e = v)).card) +
            (((pathEdgeSet q).filter (fun e => G.source e = v)).card +
              ((pathEdgeSet q).filter (fun e => G.target e = v)).card) := by
            omega
      _ = Multiset.countP (fun z => z = v)
            (Multiset.ofList
              ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2]))) +
            Multiset.countP (fun z => z = v)
              (Multiset.ofList
                ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                  (fun step => [step.2.1, step.2.2]))) := by
            rw [hp_card, hq_card]
      _ = Multiset.countP (fun z => z = v)
          (Multiset.ofList
            (((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])) ++
              ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) := by
            rw [← Multiset.coe_add, Multiset.countP_add]
  have hpar := pathUnion_even_incidence p q hfirst hlast hdisjoint
  dsimp only at hpar
  by_cases hv : v ∈ pathVertexSet p ∪ pathVertexSet q
  · rw [hidentity]
    exact hpar v hv
  · have hvp : v ∉ pathVertexSet p := by
      intro hvp
      exact hv (Finset.mem_union.mpr (Or.inl hvp))
    have hvq : v ∉ pathVertexSet q := by
      intro hvq
      exact hv (Finset.mem_union.mpr (Or.inr hvq))
    have hvp_list : v ∉ p.1.1 := by
      intro hvlist
      apply hvp
      simp only [pathVertexSet]
      simp [List.mem_toFinset, hvlist]
    have hvq_list : v ∉ q.1.1 := by
      intro hvlist
      apply hvq
      simp only [pathVertexSet]
      simp [List.mem_toFinset, hvlist]
    have hp_zero :
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) = 0 := by
      apply (Multiset.countP_eq_zero).2
      intro x hx hxeq
      apply hvp_list
      have hxlist : x ∈
          ((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2])) := by
        simpa using hx
      have hxmem := hocc_mem p.1.1 p.1.2 p.2.1 x hxlist
      simpa [hxeq] using hxmem
    have hq_zero :
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
              (fun step => [step.2.1, step.2.2]))) = 0 := by
      apply (Multiset.countP_eq_zero).2
      intro x hx hxeq
      apply hvq_list
      have hxlist : x ∈
          ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2])) := by
        simpa using hx
      have hxmem := hocc_mem q.1.1 q.1.2 q.2.1 x hxlist
      simpa [hxeq] using hxmem
    have hzero :
        Multiset.countP (fun z => z = v)
          (Multiset.ofList
            (((p.1.2.zip (p.1.1.zip p.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])) ++
              ((q.1.2.zip (q.1.1.zip q.1.1.tail)).flatMap
                (fun step => [step.2.1, step.2.2])))) = 0 := by
      rw [← Multiset.coe_add, Multiset.countP_add, hp_zero, hq_zero]
    rw [hidentity, hzero]
    exact Even.zero
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut -/
section
-- lean-constellation: managed-imports-begin












-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let H be a finite directed multigraph, let x and x′ be vertices of H, and allow x = x′. Assume there
is an explicit reachability witness R : EdgePath H whose first vertex is x and whose last vertex is
x′; its consecutive edge-labelled steps use the symmetric underlying Graph.IsLink incidence of H.
Assume the explicit edge-quantified no-one-edge-cut condition ∀ e, ¬ IsOneEdgeCut H e, meaning that
for every global edge label e there is no nonempty disjoint bipartition A, B of the vertex set of H
with cutEdges H A B = {e}; an empty cut is not thereby treated as a singleton cut. Then there exist
EdgePaths P and P′ over exactly H such that P starts at x and ends at x′, P′ starts at x and ends at
x′, and EdgeDisjoint P P′ holds for their global edge-label supports. The construction preserves H's
global edge labels, loops, parallel edges, and orientation-agnostic steps, and introduces no
simplicity, connectivity predicate, SimpleGraph, Menger, flow, or contraction assumption. This
theorem is the bridge-free reachable-pair core and does not include any deleteVertex or
IsTwoEdgeConnected wrapper.
-/
theorem exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut
    {α β : Type*} (H : FiniteDirectedMultigraph α β) (x x' : α)
    (hx : x ∈ H.toGraph.vertexSet)
    (hx' : x' ∈ H.toGraph.vertexSet)
    (R : EdgePath H)
    (hR_start : R.1.1.head? = some x)
    (hR_end : R.1.1.getLast? = some x')
    (hno_cut : ∀ e : β, ¬ IsOneEdgeCut H e) :
    ∃ P P' : EdgePath H,
      P.1.1.head? = some x ∧
        P.1.1.getLast? = some x' ∧
          P'.1.1.head? = some x ∧
              P'.1.1.getLast? = some x' ∧
              EdgeDisjoint P P' := by
  classical
  have concat_zip : ∀ (vs : List α) (es : List β) (ws : List α) (fs : List β),
      vs.length = es.length + 1 → ws.head? = vs.getLast? →
      (es ++ fs).zip ((vs ++ ws.tail).zip (vs ++ ws.tail).tail) =
        es.zip (vs.zip vs.tail) ++ fs.zip (ws.zip ws.tail) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro ws fs hlen hhead
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil =>
                cases ws with
                | nil => simp at hhead
                | cons w ws =>
                    simp at hhead
                    subst w
                    simp
            | cons v' vs => simp at hlen
    | cons e es ih =>
        intro ws fs hlen hhead
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil => simp at hlen
            | cons v' vs =>
                have hlen' : (v' :: vs).length = es.length + 1 := by
                  simp at hlen ⊢
                  omega
                have h := ih (vs := v' :: vs) ws fs hlen' hhead
                simpa [List.tail_cons] using congrArg (fun z => (e, (v, v')) :: z) h
  have forall_append :
      ∀ (p : (β × (α × α)) → Prop) (l₁ l₂ : List (β × (α × α))),
      List.Forall p (l₁ ++ l₂) ↔ List.Forall p l₁ ∧ List.Forall p l₂ := by
    intro p l₁
    induction l₁ with
    | nil => intro l₂; simp
    | cons a l ih =>
        intro l₂
        simp only [List.cons_append, List.forall_cons, ih, and_assoc]
  have concat_exists : ∀ (p q : EdgePath H),
      p.1.1.getLast? = q.1.1.head? →
      ∃ r : EdgePath H,
        r.1.1 = p.1.1 ++ q.1.1.tail ∧
          r.1.2 = p.1.2 ++ q.1.2 ∧
            r.1.2.zip (r.1.1.zip r.1.1.tail) =
              p.1.2.zip (p.1.1.zip p.1.1.tail) ++
                q.1.2.zip (q.1.1.zip q.1.1.tail) ∧
              r.1.1.head? = p.1.1.head? ∧
                r.1.1.getLast? = q.1.1.getLast? := by
    intro p q hjoin
    rcases p with ⟨⟨vs, es⟩, hp⟩
    rcases q with ⟨⟨ws, fs⟩, hq⟩
    change vs.getLast? = ws.head? at hjoin
    have hplen : vs.length = es.length + 1 := hp.1
    have hzip := concat_zip vs es ws fs hplen hjoin.symm
    have hpath :
        (vs ++ ws.tail).length = (es ++ fs).length + 1 ∧
          (∀ v ∈ vs ++ ws.tail, v ∈ H.toGraph.vertexSet) ∧
            (∀ e ∈ es ++ fs, e ∈ H.toGraph.edgeSet) ∧
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                ((es ++ fs).zip ((vs ++ ws.tail).zip (vs ++ ws.tail).tail)) := by
      constructor
      · have hlen := hp.1
        have hlen' := hq.1
        simp at hlen hlen' ⊢
        omega
      constructor
      · intro v hv
        simp only [List.mem_append] at hv
        cases hv with
        | inl hv => exact hp.2.1 v hv
        | inr hv => exact hq.2.1 v (List.mem_of_mem_tail hv)
      constructor
      · intro e he
        simp only [List.mem_append] at he
        cases he with
        | inl he => exact hp.2.2.1 e he
        | inr he => exact hq.2.2.1 e he
      · rw [hzip]
        simpa using And.intro hp.2.2.2 hq.2.2.2
    have hhead : (vs ++ ws.tail).head? = vs.head? := by
      cases vs with
      | nil => contradiction
      | cons v vs => simp
    have hlast : (vs ++ ws.tail).getLast? = ws.getLast? := by
      cases ws with
      | nil => simp at hq
      | cons w ws =>
          cases ws with
          | nil =>
              simp only [List.tail_cons, List.append_nil,
                List.getLast?_singleton] at hjoin ⊢
              exact hjoin
          | cons w' ws =>
              cases vs with
              | nil => contradiction
              | cons v vs =>
                  change ((v :: vs) ++ (w' :: ws)).getLast? =
                    (w' :: ws).getLast?
                  rw [List.getLast?_append]
                  simp [List.getLast?_cons]
    refine ⟨⟨(vs ++ ws.tail, es ++ fs), hpath⟩, rfl, rfl, hzip, hhead, hlast⟩
  have prepend_exists : ∀ (a b : α) (e : β), H.toGraph.IsLink e a b →
      ∀ (q : EdgePath H), q.1.1.head? = some b →
      ∃ r : EdgePath H, r.1.1 = a :: q.1.1 ∧ r.1.2 = e :: q.1.2 := by
    intro a b e hl q hqhead
    rcases q with ⟨⟨vs, es⟩, hq⟩
    change vs.head? = some b at hqhead
    cases vs with
    | nil => simp at hqhead
    | cons w vs =>
        have hw : w = b := by simpa using hqhead
        subst b
        refine ⟨⟨(a :: w :: vs, e :: es), ?_⟩, rfl, rfl⟩
        constructor
        · have hlen := hq.1
          simp at hlen ⊢
          omega
        constructor
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact hl.left_mem
          · exact hq.2.1 _ (by simp)
          · exact hq.2.1 z (by simp [hz])
        constructor
        · intro e' he'
          simp only [List.mem_cons] at he'
          rcases he' with rfl | he'
          · exact hl.edge_mem
          · exact hq.2.2.1 e' he'
        · have hcons : List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                ((e, (a, w)) :: es.zip ((w :: vs).zip vs)) :=
              (List.forall_cons _ _ _).mpr ⟨hl, hq.2.2.2⟩
          simpa using hcons
  have split_raw :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ v ∈ vs, v ∈ H.toGraph.vertexSet) →
        (∀ e ∈ es, e ∈ H.toGraph.edgeSet) →
        List.Forall
          (fun step : β × (α × α) =>
            H.toGraph.IsLink step.1 step.2.1 step.2.2)
          (es.zip (vs.zip vs.tail)) →
        ∀ f, f ∈ es →
        ∃ (a b : α) (p q : EdgePath H),
          p.1.1.head? = vs.head? ∧
            p.1.1.getLast? = some a ∧
              q.1.1.head? = some b ∧
                q.1.1.getLast? = vs.getLast? ∧
                  H.toGraph.IsLink f a b ∧
                    f ∉ p.1.2 ∧
                      vs = p.1.1 ++ b :: q.1.1.tail ∧
                        es = p.1.2 ++ f :: q.1.2 := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hv he hs f hf
        simp at hf
    | cons e es ih =>
        intro hlen hv he hs f hf
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil => simp at hlen
            | cons w vs =>
                have hlen' : (w :: vs).length = es.length + 1 := by
                  simp at hlen ⊢
                  omega
                have hv' : ∀ z ∈ w :: vs, z ∈ H.toGraph.vertexSet := by
                  intro z hz
                  exact hv z (by simp [hz])
                have he' : ∀ z ∈ es, z ∈ H.toGraph.edgeSet := by
                  intro z hz
                  exact he z (by simp [hz])
                have hcons : H.toGraph.IsLink e v w ∧ List.Forall
                      (fun step : β × (α × α) =>
                        H.toGraph.IsLink step.1 step.2.1 step.2.2)
                      (es.zip ((w :: vs).zip vs)) := by
                  have h0 : List.Forall
                      (fun step : β × (α × α) =>
                        H.toGraph.IsLink step.1 step.2.1 step.2.2)
                      ((e, (v, w)) :: es.zip ((w :: vs).zip vs)) := by
                    simpa using hs
                  exact (List.forall_cons _ _ _).mp h0
                have htail : List.Forall
                      (fun step : β × (α × α) =>
                        H.toGraph.IsLink step.1 step.2.1 step.2.2)
                      (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                  simpa using hcons.2
                let ptail : EdgePath H :=
                  ⟨(w :: vs, es), hlen', hv', he', htail⟩
                by_cases hfe : f = e
                · subst f
                  have hpzero :
                      ([v] : List α).length = ([ ] : List β).length + 1 ∧
                        (∀ z ∈ ([v] : List α), z ∈ H.toGraph.vertexSet) ∧
                        (∀ e ∈ ([] : List β), e ∈ H.toGraph.edgeSet) ∧
                        List.Forall
                          (fun step : β × (α × α) =>
                            H.toGraph.IsLink step.1 step.2.1 step.2.2)
                          (([] : List β).zip
                            (([v] : List α).zip ([v] : List α).tail)) := by
                    constructor
                    · simp
                    constructor
                    · intro z hz
                      have hz' : z = v := by simpa using hz
                      subst z
                      exact hv _ (by simp)
                    constructor
                    · intro e he
                      contradiction
                    · simp
                  let pzero : EdgePath H := ⟨([v], []), hpzero⟩
                  refine ⟨v, w, pzero, ptail, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · simp [pzero]
                  · simp [pzero]
                  · simp [ptail]
                  · simp [ptail, List.getLast?_cons]
                  · exact hcons.1
                  · simp [pzero]
                  · simp [pzero, ptail]
                  · simp [pzero, ptail]
                · have hf_tail : f ∈ es := by
                    have hfm : f = e ∨ f ∈ es := by simpa using hf
                    exact hfm.resolve_left hfe
                  rcases ih (vs := w :: vs) hlen' hv' he' htail f hf_tail with
                    ⟨a, b, p, q, hpstart, hpend, hqstart, hqend, hlink, hpnot,
                      hvseq, heseq⟩
                  have hpstart' : p.1.1.head? = some w := by
                    simpa using hpstart
                  rcases prepend_exists v w e hcons.1 p hpstart' with
                    ⟨pnew, hpnewv, hpnewe⟩
                  have hpnewend : pnew.1.1.getLast? = some a := by
                    obtain ⟨ys, hys⟩ := (List.getLast?_eq_some_iff).mp hpend
                    rw [hpnewv, hys]
                    simp [List.getLast?_cons]
                  have hqnewend : q.1.1.getLast? = (v :: w :: vs).getLast? := by
                    simpa [List.getLast?_cons] using hqend
                  have hpnewnot : f ∉ pnew.1.2 := by
                    intro hfmem
                    rw [hpnewe] at hfmem
                    have hfm : f = e ∨ f ∈ p.1.2 := by simpa using hfmem
                    exact hpnot (hfm.resolve_left hfe)
                  refine ⟨a, b, pnew, q, ?_, hpnewend, hqstart, hqnewend, hlink,
                    hpnewnot, ?_, ?_⟩
                  · rw [hpnewv]
                    rfl
                  · rw [hpnewv]
                    simpa using congrArg (fun z => v :: z) hvseq
                  · rw [hpnewe]
                    simpa using congrArg (fun z => e :: z) heseq
  have duplicate_decomp : ∀ (l : List β), ¬l.Nodup →
      ∃ (f : β) (pre mid suf : List β),
        l = pre ++ f :: mid ++ f :: suf ∧ f ∉ pre := by
    intro l
    induction l with
    | nil =>
        intro h
        simp at h
    | cons f l ih =>
        intro h
        by_cases hf : f ∈ l
        · obtain ⟨pre, suf, hls⟩ := (List.mem_iff_append.mp hf)
          refine ⟨f, [], pre, suf, ?_, ?_⟩
          · simp [hls]
          · simp
        · have hl : ¬l.Nodup := by
            intro hn
            apply h
            exact (List.nodup_cons.mpr ⟨hf, hn⟩)
          rcases ih hl with ⟨g, pre, mid, suf, heq, hpre⟩
          refine ⟨g, f :: pre, mid, suf, ?_, ?_⟩
          · simp [heq, List.cons_append]
          · intro hg
            simp only [List.mem_cons] at hg
            rcases hg with hgf | hg
            · apply hf
              subst g
              rw [heq]
              simp
            · exact hpre hg
  have suffix_has : ∀ (pre suf : List β) (f : β), f ∉ pre →
      (∃ l mid r, pre ++ [f] ++ suf = l ++ f :: mid ++ f :: r) → f ∈ suf := by
    intro pre suf f hpre hdup
    rcases hdup with ⟨l, mid, r, heq⟩
    by_contra hnot
    have hc_pre : List.count f pre = 0 := List.count_eq_zero_of_not_mem hpre
    have hc_suf : List.count f suf = 0 := List.count_eq_zero_of_not_mem hnot
    have hc_lhs : List.count f (pre ++ [f] ++ suf) = 1 := by
      simp [List.count_append, hc_pre, hc_suf]
    have hc_rhs : List.count f (l ++ f :: mid ++ f :: r) ≥ 2 := by
      simp [List.count_append]
      omega
    rw [heq] at hc_lhs
    omega
  have one_edge_exists : ∀ (a b : α) (e : β), H.toGraph.IsLink e a b →
      ∃ p : EdgePath H,
        p.1.1 = [a, b] ∧ p.1.2 = [e] ∧
          p.1.1.head? = some a ∧ p.1.1.getLast? = some b ∧
            p.1.2.zip (p.1.1.zip p.1.1.tail) = [(e, (a, b))] := by
    intro a b e hlink
    refine ⟨⟨([a, b], [e]), ?_⟩, ?_⟩
    · constructor
      · simp
      constructor
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hlink.left_mem
        · exact hlink.right_mem
      constructor
      · intro e' he'
        simp only [List.mem_singleton] at he'
        rcases he' with rfl
        exact hlink.edge_mem
      · simpa using hlink
    · constructor
      · rfl
      constructor
      · rfl
      · constructor
        · rfl
        constructor
        · rfl
        · change [e].zip (([a, b] : List α).zip ([a, b]).tail) =
            [(e, (a, b))]
          simp
  have step_decomp : ∀ (p q : EdgePath H) (e : β) (a b : α),
      p.1.1.getLast? = some a → q.1.1.head? = some b →
      (p.1.2 ++ e :: q.1.2).zip
          ((p.1.1 ++ b :: q.1.1.tail).zip
            (p.1.1 ++ b :: q.1.1.tail).tail) =
        p.1.2.zip (p.1.1.zip p.1.1.tail) ++
          [(e, (a, b))] ++ q.1.2.zip (q.1.1.zip q.1.1.tail) := by
    intro p q e a b hp hq
    have h1 :
        (p.1.2 ++ [e]).zip
            ((p.1.1 ++ [b]).zip (p.1.1 ++ [b]).tail) =
          p.1.2.zip (p.1.1.zip p.1.1.tail) ++ [(e, (a, b))] := by
      have h := concat_zip p.1.1 p.1.2 [a, b] [e] p.2.1 hp.symm
      simpa using h
    have h2 :
        ((p.1.2 ++ [e]) ++ q.1.2).zip
            (((p.1.1 ++ [b]) ++ q.1.1.tail).zip
              ((p.1.1 ++ [b]) ++ q.1.1.tail).tail) =
          (p.1.2 ++ [e]).zip
              ((p.1.1 ++ [b]).zip (p.1.1 ++ [b]).tail) ++
            q.1.2.zip (q.1.1.zip q.1.1.tail) := by
      have hlen : (p.1.1 ++ [b]).length =
          (p.1.2 ++ [e]).length + 1 := by
        simp [p.2.1]
      have hjoin : q.1.1.head? = (p.1.1 ++ [b]).getLast? := by
        simp [hq]
      exact concat_zip (p.1.1 ++ [b]) (p.1.2 ++ [e])
        q.1.1 q.1.2 hlen hjoin
    rw [h1] at h2
    simpa [List.append_assoc] using h2
  have shorten :
      ∀ (K : β → α → α → Prop) (p : EdgePath H),
        List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (p.1.2.zip (p.1.1.zip p.1.1.tail)) →
        ¬p.1.2.Nodup →
        ∃ q : EdgePath H,
          q.1.1.head? = p.1.1.head? ∧
            q.1.1.getLast? = p.1.1.getLast? ∧
              q.1.2.length < p.1.2.length ∧
                List.Forall
                  (fun step : β × (α × α) =>
                    K step.1 step.2.1 step.2.2)
                  (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
    intro K p hK hnodup
    rcases p with ⟨⟨vs, es⟩, hp⟩
    rcases duplicate_decomp es hnodup with
      ⟨f, pre, mid, suf, hdup, hpre⟩
    have hf : f ∈ es := by
      rw [hdup]
      simp
    rcases split_raw vs es hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 f hf with
      ⟨a, b, p₁, p₂, hp₁_start, hp₁_end, hp₂_start, hp₂_end, hlink₁,
        hp₁_not, hvs₁, hes₁⟩
    have hf₂ : f ∈ p₂.1.2 := by
      apply suffix_has p₁.1.2 p₂.1.2 f hp₁_not
      refine ⟨pre, mid, suf, ?_⟩
      calc
        p₁.1.2 ++ [f] ++ p₂.1.2 = p₁.1.2 ++ f :: p₂.1.2 := by simp
        _ = es := hes₁.symm
        _ = pre ++ f :: mid ++ f :: suf := hdup
    rcases split_raw p₂.1.1 p₂.1.2 p₂.2.1 p₂.2.2.1 p₂.2.2.2.1
        p₂.2.2.2.2 f hf₂ with
      ⟨c, d, p₃, p₄, hp₃_start, hp₃_end, hp₄_start, hp₄_end, hlink₂,
        hp₃_not, hvs₂, hes₂⟩
    have hsteps₁ :
        es.zip (vs.zip vs.tail) =
          p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail) ++
            [(f, (a, b))] ++
              p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) := by
      rw [hvs₁, hes₁]
      exact step_decomp p₁ p₂ f a b hp₁_end hp₂_start
    have hsteps₂ :
        p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) =
          p₃.1.2.zip (p₃.1.1.zip p₃.1.1.tail) ++
            [(f, (c, d))] ++
              p₄.1.2.zip (p₄.1.1.zip p₄.1.1.tail) := by
      rw [hvs₂, hes₂]
      exact step_decomp p₃ p₄ f c d hp₃_end hp₄_start
    have hK₁ := hK
    rw [hsteps₁] at hK₁
    have hK₁' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      (p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail))
      ([(f, (a, b))] ++
        p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail))).mp (by
          simpa [List.append_assoc] using hK₁)
    have hp₁K := hK₁'.1
    have hK₁'' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      _ _).mp hK₁'.2
    have hfK := hK₁''.1
    have hp₂K := hK₁''.2
    have hK₂ := hp₂K
    rw [hsteps₂] at hK₂
    have hK₂' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      (p₃.1.2.zip (p₃.1.1.zip p₃.1.1.tail))
      ([(f, (c, d))] ++
        p₄.1.2.zip (p₄.1.1.zip p₄.1.1.tail))).mp (by
          simpa [List.append_assoc] using hK₂)
    have hp₃K := hK₂'.1
    have hK₂'' := (forall_append
      (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
      _ _).mp hK₂'.2
    have hp₄K := hK₂''.2
    have hor := Graph.IsLink.eq_and_eq_or_eq_and_eq hlink₁ hlink₂
    rcases hor with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · subst c
      subst d
      rcases one_edge_exists a b f hlink₁ with
        ⟨p₀, hp₀v, hp₀e, hp₀start, hp₀end, hp₀steps⟩
      have hjoin₁ : p₀.1.1.getLast? = p₄.1.1.head? := by
        simpa [hp₀end] using hp₄_start.symm
      rcases concat_exists p₀ p₄ hjoin₁ with
        ⟨t, htv, hte, hts, htstart, htend⟩
      have ht_head : t.1.1.head? = some a := by
        rw [htstart, hp₀start]
      have hjoin₂ : p₁.1.1.getLast? = t.1.1.head? := by
        rw [ht_head]
        exact hp₁_end
      rcases concat_exists p₁ t hjoin₂ with
        ⟨q, hqv, hqe, hqs, hqstart, hqend⟩
      have htK : List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (t.1.2.zip (t.1.1.zip t.1.1.tail)) := by
        have hp₀K : List.Forall
            (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
            (p₀.1.2.zip (p₀.1.1.zip p₀.1.1.tail)) := by
          rw [hp₀steps]
          exact hfK
        rw [hts]
        exact (forall_append
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          _ _).mpr ⟨hp₀K, hp₄K⟩
      have hqK : List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
        rw [hqs]
        exact (forall_append
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          _ _).mpr ⟨hp₁K, htK⟩
      have hqend' : q.1.1.getLast? = vs.getLast? := by
        calc
          q.1.1.getLast? = t.1.1.getLast? := hqend
          _ = p₄.1.1.getLast? := htend
          _ = p₂.1.1.getLast? := hp₄_end
          _ = vs.getLast? := hp₂_end
      have hqstart' : q.1.1.head? = vs.head? := by
        calc
          q.1.1.head? = p₁.1.1.head? := hqstart
          _ = vs.head? := hp₁_start
      have hqshort : q.1.2.length < es.length := by
        rw [hqe, hte, hp₀e, hes₁, hes₂]
        simp
      exact ⟨q, hqstart', hqend', hqshort, hqK⟩
    · subst d
      subst c
      rcases concat_exists p₁ p₄ (hp₁_end.trans hp₄_start.symm) with
        ⟨q, hqv, hqe, hqs, hqstart, hqend⟩
      have hqK : List.Forall
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
        rw [hqs]
        exact (forall_append
          (fun step : β × (α × α) => K step.1 step.2.1 step.2.2)
          _ _).mpr ⟨hp₁K, hp₄K⟩
      have hqend' : q.1.1.getLast? = vs.getLast? := by
        calc
          q.1.1.getLast? = p₄.1.1.getLast? := hqend
          _ = p₂.1.1.getLast? := hp₄_end
          _ = vs.getLast? := hp₂_end
      have hqstart' : q.1.1.head? = vs.head? := by
        calc
          q.1.1.head? = p₁.1.1.head? := hqstart
          _ = vs.head? := hp₁_start
      have hqshort : q.1.2.length < es.length := by
        rw [hqe, hes₁, hes₂]
        simp
        omega
      exact ⟨q, hqstart', hqend', hqshort, hqK⟩
  have tail_after_first : ∀ (a b : α) (vs : List α) (e : β) (es : List β),
      (a :: b :: vs).length = (e :: es).length + 1 →
      (∀ v ∈ a :: b :: vs, v ∈ H.toGraph.vertexSet) →
      (∀ e' ∈ e :: es, e' ∈ H.toGraph.edgeSet) →
      List.Forall
          (fun step : β × (α × α) =>
            H.toGraph.IsLink step.1 step.2.1 step.2.2)
          ((e :: es).zip ((a :: b :: vs).zip (a :: b :: vs).tail)) →
      ∃ q : EdgePath H, q.1.1 = b :: vs ∧ q.1.2 = es := by
    intro a b vs e es hlen hvm hem hsteps
    have hlen' : (b :: vs).length = es.length + 1 := by
      simpa using hlen
    have hvm' : ∀ v ∈ b :: vs, v ∈ H.toGraph.vertexSet := by
      intro v hv
      apply hvm v
      simp only [List.mem_cons]
      exact Or.inr (List.mem_cons.mp hv)
    have hem' : ∀ e' ∈ es, e' ∈ H.toGraph.edgeSet := by
      intro e' he'
      apply hem e'
      exact List.mem_cons_of_mem e he'
    have hsteps'' :
        H.toGraph.IsLink e a b ∧
          List.Forall
            (fun step : β × (α × α) =>
              H.toGraph.IsLink step.1 step.2.1 step.2.2)
            (es.zip ((b :: vs).zip (b :: vs).tail)) := by
      simpa only [List.tail_cons, List.zip_cons_cons, List.forall_cons] using hsteps
    have hsteps' := hsteps''.2
    refine ⟨⟨(b :: vs, es), ?_⟩, rfl, rfl⟩
    exact ⟨hlen', hvm', hem', hsteps'⟩
  have split_at_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ v ∈ vs, v ∈ H.toGraph.vertexSet) →
        (∀ e ∈ es, e ∈ H.toGraph.edgeSet) →
        List.Forall
          (fun step : β × (α × α) =>
            H.toGraph.IsLink step.1 step.2.1 step.2.2)
          (es.zip (vs.zip vs.tail)) →
        ∀ (e : β) (a b : α),
          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
          ∃ (p q : EdgePath H),
            p.1.1.head? = vs.head? ∧
              p.1.1.getLast? = some a ∧
                q.1.1.head? = some b ∧
                  q.1.1.getLast? = vs.getLast? ∧
                    H.toGraph.IsLink e a b ∧
                      vs = p.1.1 ++ b :: q.1.1.tail ∧
                        es = p.1.2 ++ e :: q.1.2 := by
    intro vs es hlen hvm hem hsteps e a b hmem
    induction es generalizing vs with
    | nil =>
        simp at hmem
    | cons e₀ es ih =>
        cases vs with
        | nil =>
            simp at hlen
        | cons v vs =>
            cases vs with
            | nil =>
                simp at hlen
            | cons w vs =>
                have hlen' : (w :: vs).length = es.length + 1 := by
                  simpa using hlen
                have hvm' : ∀ z ∈ w :: vs, z ∈ H.toGraph.vertexSet := by
                  intro z hz
                  exact hvm z (List.mem_cons_of_mem v hz)
                have hem' : ∀ f ∈ es, f ∈ H.toGraph.edgeSet := by
                  intro f hf
                  exact hem f (List.mem_cons_of_mem e₀ hf)
                have hsteps'' :
                    H.toGraph.IsLink e₀ v w ∧
                      List.Forall
                        (fun step : β × (α × α) =>
                          H.toGraph.IsLink step.1 step.2.1 step.2.2)
                        (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.forall_cons] using hsteps
                have hmem' :
                    (e, (a, b)) = (e₀, (v, w)) ∨
                      (e, (a, b)) ∈ es.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using hmem
                rcases hmem' with hhead | htail
                · cases hhead
                  rcases tail_after_first a b vs e es hlen hvm hem hsteps with
                    ⟨q, hqv, hqe⟩
                  let p : EdgePath H :=
                    ⟨([a], []), by
                      constructor
                      · simp
                      constructor
                      · intro z hz
                        simp only [List.mem_singleton] at hz
                        subst z
                        exact hvm a (by simp)
                      constructor
                      · intro f hf
                        simp at hf
                      · simp⟩
                  have hp_start : p.1.1.head? = some a := by
                    rfl
                  have hp_end : p.1.1.getLast? = some a := by
                    rfl
                  have hlink := hsteps''.1
                  refine ⟨p, q, ?_, ?_, ?_, ?_, hlink, ?_, ?_⟩
                  · rfl
                  · exact hp_end
                  · simp [hqv]
                  · rw [hqv]
                    simp
                  · simp [p, hqv]
                  · change e :: es = [] ++ e :: q.1.2
                    simp [hqe]
                · rcases ih (vs := w :: vs) hlen' hvm' hem' hsteps''.2 htail with
                    ⟨p₀, q, hp₀_start, hp₀_end, hq_start, hq_end,
                      hlink, hvs₀, hes₀⟩
                  have hheadlink := hsteps''.1
                  rcases prepend_exists v w e₀ hheadlink p₀ hp₀_start with
                    ⟨p, hpv, hpe⟩
                  have hp₀_nonempty : p₀.1.1 ≠ [] := by
                    intro hnil
                    have hlen₀ := p₀.2.1
                    rw [hnil] at hlen₀
                    simp at hlen₀
                  have hp_end : p.1.1.getLast? = some a := by
                    calc
                      p.1.1.getLast? = (v :: p₀.1.1).getLast? := by rw [hpv]
                      _ = p₀.1.1.getLast? := by
                        cases htail' : p₀.1.1 with
                        | nil => exact False.elim (hp₀_nonempty htail')
                        | cons z zs => simp
                      _ = some a := hp₀_end
                  refine ⟨p, q, ?_, ?_, hq_start, hq_end, hlink, ?_, ?_⟩
                  · simp [hpv]
                  · exact hp_end
                  · calc
                      v :: w :: vs = v :: (w :: vs) := rfl
                      _ = v :: (p₀.1.1 ++ b :: q.1.1.tail) :=
                        congrArg (fun z : List α => v :: z) hvs₀
                      _ = p.1.1 ++ b :: q.1.1.tail := by simp [hpv]
                  · calc
                      e₀ :: es = e₀ :: (p₀.1.2 ++ e :: q.1.2) :=
                        congrArg (fun z : List β => e₀ :: z) hes₀
                      _ = p.1.2 ++ e :: q.1.2 := by simp [hpe]
  have zip_fst_mem :
      ∀ (vs : List α) (es : List β) (e : β) (ab : α × α),
        (e, ab) ∈ es.zip (vs.zip vs.tail) → e ∈ es := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro e ab h
        simp at h
    | cons f fs ih =>
        intro e ab h
        cases vs with
        | nil => simp at h
        | cons v vs =>
            cases vs with
            | nil => simp at h
            | cons w vs =>
                have h' :
                    (e, ab) = (f, (v, w)) ∨
                      (e, ab) ∈
                        fs.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using h
                rcases h' with hhead | htail
                · have hef : e = f := congrArg Prod.fst hhead
                  rw [hef]
                  simp
                · exact List.mem_cons_of_mem f (ih (vs := w :: vs) e ab htail)
  have step_unique_of_nodup :
      ∀ (vs : List α) (es : List β), es.Nodup →
        ∀ (e : β) (a b c d : α),
          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
            (e, (c, d)) ∈ es.zip (vs.zip vs.tail) →
              a = c ∧ b = d := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hnodup e a b c d h₁ h₂
        simp at h₁
    | cons f fs ih =>
        intro hnodup e a b c d h₁ h₂
        cases vs with
        | nil => simp at h₁
        | cons v vs =>
            cases vs with
            | nil => simp at h₁
            | cons w vs =>
                have hnodup_fs : fs.Nodup :=
                  (List.nodup_cons.mp hnodup).2
                have h₁' :
                    (e, (a, b)) = (f, (v, w)) ∨
                      (e, (a, b)) ∈
                        fs.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using h₁
                have h₂' :
                    (e, (c, d)) = (f, (v, w)) ∨
                      (e, (c, d)) ∈
                        fs.zip ((w :: vs).zip (w :: vs).tail) := by
                  simpa only [List.tail_cons, List.zip_cons_cons,
                    List.mem_cons] using h₂
                rcases h₁' with h₁head | h₁tail <;>
                  rcases h₂' with h₂head | h₂tail
                · cases h₁head
                  cases h₂head
                  exact ⟨rfl, rfl⟩
                · have hef : e = f := congrArg Prod.fst h₁head
                  have hefs : e ∈ fs := by
                    exact zip_fst_mem (w :: vs) fs e (c, d) h₂tail
                  have hfe : f ∈ fs := by rw [← hef]; exact hefs
                  apply False.elim
                  exact (List.nodup_cons.mp hnodup).1 hfe
                · have hef : e = f := congrArg Prod.fst h₂head
                  have hefs : e ∈ fs := by
                    exact zip_fst_mem (w :: vs) fs e (a, b) h₁tail
                  have hfe : f ∈ fs := by rw [← hef]; exact hefs
                  apply False.elim
                  exact (List.nodup_cons.mp hnodup).1 hfe
                · exact ih (vs := w :: vs) hnodup_fs e a b c d h₁tail h₂tail
  have forall_mem_of_mem :
      ∀ (p : (β × (α × α)) → Prop)
        (l : List (β × (α × α))),
        List.Forall p l → ∀ z ∈ l, p z := by
    intro p l
    induction l with
    | nil =>
        intro h z hz
        simp at hz
    | cons a l ih =>
        intro h z hz
        have h' := (List.forall_cons _ _ _).mp h
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact h'.1
        · exact ih h'.2 z hz
  have edge_step_exists :
      ∀ (p : EdgePath H) (e : β), e ∈ p.1.2 →
        ∃ a b : α,
          (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) := by
    intro p e he
    rcases split_raw p.1.1 p.1.2 p.2.1 p.2.2.1
        p.2.2.2.1 p.2.2.2.2 e he with
      ⟨a, b, p₁, p₂, hp₁_start, hp₁_end, hp₂_start, hp₂_end,
        hlink, hp₁_not, hvs, hes⟩
    refine ⟨a, b, ?_⟩
    rw [hvs, hes]
    rw [step_decomp p₁ p₂ e a b hp₁_end hp₂_start]
    simp
  have edge_support_subset_of_step_subset :
      ∀ (p q : EdgePath H),
        List.Forall
            (fun step : β × (α × α) =>
              step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
            (q.1.2.zip (q.1.1.zip q.1.1.tail)) →
          ∀ e, e ∈ q.1.2 → e ∈ p.1.2 := by
    intro p q hsub e he
    rcases edge_step_exists q e he with ⟨a, b, hstep⟩
    have hstep' := forall_mem_of_mem
      (fun step : β × (α × α) =>
        step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
      _ hsub (e, (a, b)) hstep
    exact zip_fst_mem p.1.1 p.1.2 e (a, b) hstep'
  have forall_mem_list :
      ∀ (l : List (β × (α × α))),
        List.Forall (fun z => z ∈ l) l := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
        have ih' : List.Forall (fun w => w ∈ z :: l) l := by
          exact List.Forall.imp (by
            intro w hw
            exact List.mem_cons_of_mem z hw) ih
        exact (List.forall_cons _ _ _).mpr ⟨by simp, ih'⟩
  have dedup_path :
      ∀ (p : EdgePath H),
        ∃ q : EdgePath H,
          q.1.1.head? = p.1.1.head? ∧
            q.1.1.getLast? = p.1.1.getLast? ∧
              q.1.2.Nodup ∧
                List.Forall
                  (fun step : β × (α × α) =>
                    step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
                  (q.1.2.zip (q.1.1.zip q.1.1.tail)) := by
    intro p
    let SubAt : Nat → Prop := fun k =>
      ∃ q : EdgePath H,
        q.1.1.head? = p.1.1.head? ∧
          q.1.1.getLast? = p.1.1.getLast? ∧
            List.Forall
              (fun step : β × (α × α) =>
                step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
              (q.1.2.zip (q.1.1.zip q.1.1.tail)) ∧
              q.1.2.length = k
    have hSubAt : ∃ k, SubAt k := by
      refine ⟨p.1.2.length, p, rfl, rfl, ?_, rfl⟩
      exact forall_mem_list _
    let k := Nat.find hSubAt
    have hqAt := Nat.find_spec hSubAt
    rcases hqAt with ⟨q, hq_start, hq_end, hq_sub, hq_len⟩
    have hq_min : ∀ m, SubAt m → k ≤ m := by
      intro m hm
      exact Nat.find_min' hSubAt hm
    by_cases hnodup : q.1.2.Nodup
    · exact ⟨q, hq_start, hq_end, hnodup, hq_sub⟩
    · rcases shorten
          (fun (e : β) (a b : α) =>
            (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail))
          q hq_sub hnodup with
        ⟨r, hr_start, hr_end, hr_len, hr_sub⟩
      have hrAt : SubAt r.1.2.length := by
        refine ⟨r, ?_, ?_, hr_sub, rfl⟩
        · exact hr_start.trans hq_start
        · exact hr_end.trans hq_end
      have hmin := hq_min r.1.2.length hrAt
      have hlt : r.1.2.length < Nat.find hSubAt := by
        calc
          r.1.2.length < q.1.2.length := hr_len
          _ = Nat.find hSubAt := hq_len
      exact False.elim ((Nat.not_lt_of_ge hmin) (by simpa [k] using hlt))
  have left_not_right_of_nodup_append :
      ∀ (l₁ l₂ : List β), (l₁ ++ l₂).Nodup →
        ∀ e, e ∈ l₁ → e ∉ l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hnodup e he
        simp at he
    | cons a l ih =>
        intro l₂ hnodup e he
        have hnodup' : (a :: (l ++ l₂)).Nodup := by
          simpa [List.cons_append] using hnodup
        have ha : a ∉ l ++ l₂ := (List.nodup_cons.mp hnodup').1
        have htail : (l ++ l₂).Nodup := (List.nodup_cons.mp hnodup').2
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · intro hmem
          apply ha
          exact List.mem_append.mpr (Or.inr hmem)
        · exact ih l₂ htail e he
  have right_not_left_of_nodup_append :
      ∀ (l₁ l₂ : List β), (l₁ ++ l₂).Nodup →
        ∀ e, e ∈ l₂ → e ∉ l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ hnodup e he
        simp
    | cons a l ih =>
        intro l₂ hnodup e he
        have hnodup' : (a :: (l ++ l₂)).Nodup := by
          simpa [List.cons_append] using hnodup
        have ha : a ∉ l ++ l₂ := (List.nodup_cons.mp hnodup').1
        have htail : (l ++ l₂).Nodup := (List.nodup_cons.mp hnodup').2
        intro hleft
        simp only [List.mem_cons] at hleft
        rcases hleft with rfl | hleft
        · apply ha
          exact List.mem_append.mpr (Or.inr he)
        · exact ih l₂ htail e he hleft
  let PathAt : Nat → Prop := fun n =>
    ∃ p : EdgePath H,
      p.1.1.head? = some x ∧ p.1.1.getLast? = some x' ∧
        p.1.2.length = n
  have hPathAt : ∃ n, PathAt n := by
    refine ⟨R.1.2.length, R, hR_start, hR_end, rfl⟩
  let n := Nat.find hPathAt
  have hPAt := Nat.find_spec hPathAt
  rcases hPAt with ⟨P, hP_start, hP_end, hP_len⟩
  have hP_min : ∀ m, PathAt m → n ≤ m := by
    intro m hm
    exact Nat.find_min' hPathAt hm
  have hP_nodup : P.1.2.Nodup := by
    by_contra hnot
    have htrue_all : ∀ l : List (β × (α × α)),
        List.Forall (fun _ : β × (α × α) => True) l := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          exact (List.forall_cons _ _ _).mpr ⟨True.intro, ih⟩
    have htrue := htrue_all (P.1.2.zip (P.1.1.zip P.1.1.tail))
    rcases shorten (fun _ _ _ => True) P htrue hnot with
      ⟨Q, hQ_start, hQ_end, hQ_len, hQ_true⟩
    have hQAt : PathAt Q.1.2.length := by
      refine ⟨Q, ?_, ?_, rfl⟩
      · exact hQ_start.trans hP_start
      · exact hQ_end.trans hP_end
    have hmin := hP_min Q.1.2.length hQAt
    have hQ_short : Q.1.2.length < P.1.2.length := by
      exact hQ_len
    have hPn : P.1.2.length = n := by
      exact hP_len
    have hQlt : Q.1.2.length < n := by
      rw [← hPn]
      exact hQ_short
    exact (Nat.not_lt_of_ge hmin) hQlt
  let BackStep : β → α → α → Prop := fun e a b =>
    ∃ p q : EdgePath H,
      p.1.1.getLast? = some b ∧
        q.1.1.head? = some a ∧
          H.toGraph.IsLink e b a ∧
            P.1.1 = p.1.1 ++ a :: q.1.1.tail ∧
              P.1.2 = p.1.2 ++ e :: q.1.2
  let ResidualStep : β → α → α → Prop := fun e a b =>
    e ∉ P.1.2 ∨ BackStep e a b
  let ResidualPath : EdgePath H → Prop := fun q =>
    List.Forall
      (fun step : β × (α × α) =>
        ResidualStep step.1 step.2.1 step.2.2)
      (q.1.2.zip (q.1.1.zip q.1.1.tail))
  let Reach : α → Prop := fun z =>
    ∃ q : EdgePath H,
      q.1.1.head? = some x ∧
        q.1.1.getLast? = some z ∧ ResidualPath q
  let Z : EdgePath H :=
    ⟨([x], []), by
      constructor
      · simp
      constructor
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst v
        exact hx
      constructor
      · intro e he
        simp at he
      · simp⟩
  have hZ : Reach x := by
    refine ⟨Z, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simp [Z, ResidualPath]
  have reach_step : ∀ {a b : α} {e : β},
      Reach a → H.toGraph.IsLink e a b →
        ResidualStep e a b → Reach b := by
    intro a b e ha hlink hres
    rcases ha with ⟨q, hq_start, hq_end, hq_res⟩
    rcases one_edge_exists a b e hlink with
      ⟨r, hrv, hre, hr_start, hr_end, hr_steps⟩
    have hr_res : ResidualPath r := by
      change List.Forall
        (fun step : β × (α × α) =>
          ResidualStep step.1 step.2.1 step.2.2)
        (r.1.2.zip (r.1.1.zip r.1.1.tail))
      rw [hr_steps]
      exact (List.forall_cons _ _ _).mpr ⟨hres, by simp⟩
    rcases concat_exists q r (hq_end.trans hr_start.symm) with
      ⟨s, hsv, hse, hss, hs_start, hs_end⟩
    refine ⟨s, hs_start.trans hq_start, hs_end.trans hr_end, ?_⟩
    change List.Forall
      (fun step : β × (α × α) =>
        ResidualStep step.1 step.2.1 step.2.2)
      (s.1.2.zip (s.1.1.zip s.1.1.tail))
    rw [hss]
    exact (forall_append
      (fun step : β × (α × α) =>
        ResidualStep step.1 step.2.1 step.2.2)
      _ _).mpr ⟨hq_res, hr_res⟩
  have reverse_exists_len :
      ∀ (n : Nat) (q : EdgePath H),
        q.1.2.length = n →
          ∃ r : EdgePath H,
            r.1.1 = q.1.1.reverse ∧
              r.1.2 = q.1.2.reverse ∧
                r.1.1.head? = q.1.1.getLast? ∧
                  r.1.1.getLast? = q.1.1.head? := by
    intro n
    induction n with
    | zero =>
        intro q hq
        rcases q with ⟨⟨vs, es⟩, hp⟩
        cases es with
        | nil =>
            cases vs with
            | nil => simp at hp
            | cons a vs =>
                cases vs with
                | nil =>
                    refine ⟨⟨([a], []), hp⟩, ?_, ?_, ?_, ?_⟩
                    · simp
                    · simp
                    · rfl
                    · rfl
                | cons b vs =>
                    simp at hp
        | cons e es =>
            simp at hq
    | succ n ih =>
        intro q hq
        rcases q with ⟨⟨vs, es⟩, hp⟩
        cases es with
        | nil =>
            simp at hq
        | cons e es =>
            cases vs with
            | nil =>
                simp at hp
            | cons a vs =>
                cases vs with
                | nil =>
                    simp at hp
                | cons b vs =>
                    have heslen : es.length = n := by
                      simpa using hq
                    have hsteps :
                        H.toGraph.IsLink e a b ∧
                          List.Forall
                            (fun step : β × (α × α) =>
                              H.toGraph.IsLink step.1 step.2.1 step.2.2)
                            (es.zip ((b :: vs).zip (b :: vs).tail)) := by
                      simpa only [List.tail_cons, List.zip_cons_cons,
                        List.forall_cons] using hp.2.2.2
                    rcases tail_after_first a b vs e es hp.1 hp.2.1
                        hp.2.2.1 hp.2.2.2 with ⟨qt, hqtv, hqte⟩
                    have hqtlen : qt.1.2.length = n := by
                      rw [hqte]
                      exact heslen
                    rcases ih qt hqtlen with
                      ⟨r, hrv, hre, hr_start, hr_end⟩
                    rcases one_edge_exists b a e hsteps.1.symm with
                      ⟨s, hsv, hse, hs_start, hs_end, hs_steps⟩
                    have hqt_start : qt.1.1.head? = some b := by
                      rw [hqtv]
                      rfl
                    rcases concat_exists r s
                        ((hr_end.trans hqt_start).trans hs_start.symm) with
                      ⟨t, htv, hte, hts, ht_start, ht_end⟩
                    have hqt_end : qt.1.1.getLast? =
                        (a :: b :: vs).getLast? := by
                      rw [hqtv]
                      rfl
                    refine ⟨t, ?_, ?_, ?_, ?_⟩
                    · rw [htv, hrv, hqtv, hsv]
                      simp
                    · rw [hte, hre, hqte, hse]
                      simp
                    · exact ht_start.trans (hr_start.trans hqt_end)
                    · have hq_start : (a :: b :: vs).head? = some a := by
                        rfl
                      exact ht_end.trans hs_end |>.trans hq_start.symm
  by_cases hreach : Reach x'
  · let ResidualAt : Nat → Prop := fun k =>
      ∃ q : EdgePath H,
        q.1.1.head? = some x ∧
          q.1.1.getLast? = some x' ∧
            ResidualPath q ∧ q.1.2.length = k
    have hResidualAt : ∃ k, ResidualAt k := by
      rcases hreach with ⟨q, hq_start, hq_end, hq_res⟩
      exact ⟨q.1.2.length, q, hq_start, hq_end, hq_res, rfl⟩
    let m := Nat.find hResidualAt
    have hUAt := Nat.find_spec hResidualAt
    rcases hUAt with ⟨U, hU_start, hU_end, hU_res, hU_len⟩
    have hU_min : ∀ k, ResidualAt k → m ≤ k := by
      intro k hk
      exact Nat.find_min' hResidualAt hk
    have hU_res' :
        List.Forall
          (fun step : β × (α × α) =>
            ResidualStep step.1 step.2.1 step.2.2)
          (U.1.2.zip (U.1.1.zip U.1.1.tail)) := by
      change List.Forall
        (fun step : β × (α × α) =>
          ResidualStep step.1 step.2.1 step.2.2)
        (U.1.2.zip (U.1.1.zip U.1.1.tail)) at hU_res
      exact hU_res
    have hU_nodup : U.1.2.Nodup := by
      by_contra hnot
      rcases shorten ResidualStep U hU_res' hnot with
        ⟨V, hV_start, hV_end, hV_len, hV_res⟩
      have hVAt : ResidualAt V.1.2.length := by
        refine ⟨V, hV_start.trans hU_start, hV_end.trans hU_end, ?_, rfl⟩
        exact hV_res
      have hmin := hU_min V.1.2.length hVAt
      have hlt : V.1.2.length < Nat.find hResidualAt := by
        calc
          V.1.2.length < U.1.2.length := hV_len
          _ = Nat.find hResidualAt := hU_len
      exact False.elim ((Nat.not_lt_of_ge hmin) (by simpa [m] using hlt))
    let ListDisjoint : List β → List β → Prop := fun l₁ l₂ =>
      (∀ f, f ∈ l₁ → f ∉ l₂) ∧ (∀ f, f ∈ l₂ → f ∉ l₁)
    let POriented : EdgePath H → Prop := fun t =>
      ∀ (f : β) (a b : α),
        (f, (a, b)) ∈ t.1.2.zip (t.1.1.zip t.1.1.tail) →
          f ∈ P.1.2 →
            (f, (a, b)) ∈ P.1.2.zip (P.1.1.zip P.1.1.tail)
    let QSCGood : EdgePath H → EdgePath H → List (EdgePath H) → Prop :=
      fun q s C =>
        q.1.2.Nodup ∧ s.1.2.Nodup ∧
          (∀ c ∈ C,
            c.1.2.Nodup ∧ c.1.1.head? = c.1.1.getLast? ∧
              POriented c) ∧
            ListDisjoint q.1.2 s.1.2 ∧
              (∀ c ∈ C,
                ListDisjoint q.1.2 c.1.2 ∧
                  ListDisjoint s.1.2 c.1.2) ∧
                    List.Pairwise
                      (fun c d => ListDisjoint c.1.2 d.1.2) C ∧
                      POriented q ∧ POriented s
    let Covers : List β → EdgePath H → EdgePath H → List (EdgePath H) → Prop :=
      fun used q s C => ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2))
    have nodup_left_of_append : ∀ (l₁ l₂ : List β),
        (l₁ ++ l₂).Nodup → l₁.Nodup := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ h; simp
      | cons a l ih =>
          intro l₂ h
          have h' : (a :: (l ++ l₂)).Nodup := by
            simpa [List.cons_append] using h
          exact List.nodup_cons.mpr ⟨
            (by
              intro ha
              exact (List.nodup_cons.mp h').1
                (List.mem_append.mpr (Or.inl ha))),
            ih l₂ (List.nodup_cons.mp h').2⟩
    have nodup_right_of_append : ∀ (l₁ l₂ : List β),
        (l₁ ++ l₂).Nodup → l₂.Nodup := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ h; simpa using h
      | cons a l ih =>
          intro l₂ h
          have h' : (a :: (l ++ l₂)).Nodup := by
            simpa [List.cons_append] using h
          exact ih l₂ (List.nodup_cons.mp h').2
    have nodup_append_of_disjoint : ∀ (l₁ l₂ : List β),
        l₁.Nodup → l₂.Nodup →
          (∀ f, f ∈ l₁ → f ∉ l₂) → (l₁ ++ l₂).Nodup := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ h₁ h₂ hdisj
          simpa using h₂
      | cons a l ih =>
          intro l₂ h₁ h₂ hdisj
          have ha : a ∉ l := (List.nodup_cons.mp h₁).1
          have hl : l.Nodup := (List.nodup_cons.mp h₁).2
          have ha₂ : a ∉ l₂ := hdisj a (by simp)
          have hl₂ : ∀ f, f ∈ l → f ∉ l₂ := by
            intro f hf
            exact hdisj f (by simp [hf])
          have htail := ih l₂ hl h₂ hl₂
          exact List.nodup_cons.mpr ⟨by
            intro hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · exact ha hmem
            · exact ha₂ hmem, by
            simpa [List.cons_append] using htail⟩
    have listdisjoint_symm : ∀ (l₁ l₂ : List β),
        ListDisjoint l₁ l₂ → ListDisjoint l₂ l₁ := by
      intro l₁ l₂ h
      exact ⟨h.2, h.1⟩
    have listdisjoint_of_subset_left : ∀ (l₁ l₂ l₁' : List β),
        (∀ f, f ∈ l₁' → f ∈ l₁) → ListDisjoint l₁ l₂ →
          ListDisjoint l₁' l₂ := by
      intro l₁ l₂ l₁' hsub hdisj
      constructor
      · intro f hf₁ hf₂
        exact hdisj.1 f (hsub f hf₁) hf₂
      · intro f hf₂ hf₁
        exact hdisj.2 f hf₂ (hsub f hf₁)
    have listdisjoint_of_subset_right : ∀ (l₁ l₂ l₂' : List β),
        (∀ f, f ∈ l₂' → f ∈ l₂) → ListDisjoint l₁ l₂ →
          ListDisjoint l₁ l₂' := by
      intro l₁ l₂ l₂' hsub hdisj
      constructor
      · intro f hf₁ hf₂
        exact hdisj.1 f hf₁ (hsub f hf₂)
      · intro f hf₂ hf₁
        exact hdisj.2 f (hsub f hf₂) hf₁
    have listdisjoint_append : ∀ (l₁ l₂ l₃ : List β),
        ListDisjoint l₁ l₃ → ListDisjoint l₂ l₃ →
          ListDisjoint (l₁ ++ l₂) l₃ := by
      intro l₁ l₂ l₃ h₁ h₂
      constructor
      · intro f hf₁₂ hf₃
        rcases List.mem_append.mp hf₁₂ with hf₁ | hf₂
        · exact h₁.1 f hf₁ hf₃
        · exact h₂.1 f hf₂ hf₃
      · intro f hf₃ hf₁₂
        rcases List.mem_append.mp hf₁₂ with hf₁ | hf₂
        · exact h₁.2 f hf₃ hf₁
        · exact h₂.2 f hf₃ hf₂
    have listdisjoint_append_right : ∀ (l₁ l₂ l₃ : List β),
        ListDisjoint l₃ l₁ → ListDisjoint l₃ l₂ →
          ListDisjoint l₃ (l₁ ++ l₂) := by
      intro l₁ l₂ l₃ h₁ h₂
      exact listdisjoint_symm (l₁ ++ l₂) l₃ <|
        listdisjoint_append l₁ l₂ l₃
          (listdisjoint_symm l₃ l₁ h₁)
          (listdisjoint_symm l₃ l₂ h₂)
    have pairwise_drop : ∀ (l₁ l₂ : List (EdgePath H))
        (c : EdgePath H),
        List.Pairwise
            (fun a b => ListDisjoint a.1.2 b.1.2)
            (l₁ ++ c :: l₂) →
          List.Pairwise
            (fun a b => ListDisjoint a.1.2 b.1.2)
            (l₁ ++ l₂) := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ c hpair
          simpa using (List.pairwise_cons.mp hpair).2
      | cons d l ih =>
          intro l₂ c hpair
          have hpair' := List.pairwise_cons.mp hpair
          have htail := ih l₂ c hpair'.2
          apply List.pairwise_cons.mpr
          refine ⟨?_, htail⟩
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hpair'.1 a (List.mem_append.mpr (Or.inl ha))
          · exact hpair'.1 a (List.mem_append.mpr (Or.inr (by
              simp [ha])))
    have qsc_base_good : QSCGood P Z [] := by
      dsimp [QSCGood, ListDisjoint]
      refine ⟨hP_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Z]
      · simp
      · constructor
        · intro f hfP hfZ
          simp [Z] at hfZ
        · intro f hfZ hfP
          simp [Z] at hfZ
      · simp
      · simp
      · intro f a b hstep hf
        exact hstep
      · intro f a b hstep hf
        simp [Z] at hstep
    have qsc_base_covers : Covers [] P Z [] := by
      intro f
      simp [Z]
    /-
    let Opposes : EdgePath H → EdgePath H → Prop := fun p q =>
      ∀ (e : β) (a b c d : α),
        (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) →
          (e, (c, d)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) →
            c = b ∧ d = a
    have hOpposes_PU : Opposes P U := by
      intro e a b c d hpstep hustep
      have heP : e ∈ P.1.2 := zip_fst_mem P.1.1 P.1.2 e (a, b) hpstep
      have hres := forall_mem_of_mem
        (fun step : β × (α × α) =>
          ResidualStep step.1 step.2.1 step.2.2)
        _ hU_res' (e, (c, d)) hustep
      change e ∉ P.1.2 ∨ BackStep e c d at hres
      rcases hres with hfree | hback
      · exact False.elim (hfree heP)
      · rcases hback with ⟨r, s, hr_end, hs_start, hlink, hvs, hes⟩
        have hstep_rev :
            (e, (d, c)) ∈
              P.1.2.zip (P.1.1.zip P.1.1.tail) := by
          rw [hvs, hes]
          rw [step_decomp r s e d c hr_end hs_start]
          simp
        have huniq := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
          e a b d c hpstep hstep_rev
        exact ⟨huniq.2.symm, huniq.1.symm⟩
    have nodup_right_of_nodup_append :
        ∀ (l₁ l₂ : List β), (l₁ ++ l₂).Nodup → l₂.Nodup := by
      intro l₁
      induction l₁ with
      | nil =>
          intro l₂ hnodup
          simpa using hnodup
      | cons a l ih =>
          intro l₂ hnodup
          have hnodup' : (a :: (l ++ l₂)).Nodup := by
            simpa [List.cons_append] using hnodup
          apply ih l₂
          exact (List.nodup_cons.mp hnodup').2
    have switch_raw :
        ∀ (p q : EdgePath H) (e : β) (a b : α),
          p.1.2.Nodup → q.1.2.Nodup → Opposes p q →
            (e, (a, b)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) →
              (e, (b, a)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) →
                ∃ r s : EdgePath H,
                  r.1.1.head? = p.1.1.head? ∧
                    r.1.1.getLast? = q.1.1.getLast? ∧
                      s.1.1.head? = q.1.1.head? ∧
                        s.1.1.getLast? = p.1.1.getLast? ∧
                          Opposes r s ∧
                            e ∉ r.1.2 ∧ e ∉ s.1.2 ∧
                              (∀ f : β, f ∈ r.1.2 →
                                f ∈ p.1.2 ∨ f ∈ q.1.2) ∧
                                (∀ f : β, f ∈ s.1.2 →
                                  f ∈ p.1.2 ∨ f ∈ q.1.2) ∧
                                    (∀ f : β, f ∈ r.1.2 → f ∈ s.1.2 →
                                      f ∈ p.1.2 ∧ f ∈ q.1.2) := by
      intro p q e a b hp_nodup hq_nodup hOpp hpstep hqstep
      rcases split_at_mem p.1.1 p.1.2 p.2.1 p.2.2.1
          p.2.2.2.1 p.2.2.2.2 e a b hpstep with
        ⟨p₁, p₂, hp₁_start, hp₁_end, hp₂_start, hp₂_end,
          hp_link, hp_vs, hp_es⟩
      rcases split_at_mem q.1.1 q.1.2 q.2.1 q.2.2.1
          q.2.2.2.1 q.2.2.2.2 e b a hqstep with
        ⟨q₁, q₂, hq₁_start, hq₁_end, hq₂_start, hq₂_end,
          hq_link, hq_vs, hq_es⟩
      rcases concat_exists p₁ q₂ (hp₁_end.trans hq₂_start.symm) with
        ⟨r, hr_vs, hr_es, hr_steps, hr_start, hr_end⟩
      rcases concat_exists q₁ p₂ (hq₁_end.trans hp₂_start.symm) with
        ⟨s, hs_vs, hs_es, hs_steps, hs_start, hs_end⟩
      have hp_split_nodup : (p₁.1.2 ++ e :: p₂.1.2).Nodup := by
        rw [← hp_es]
        exact hp_nodup
      have hq_split_nodup : (q₁.1.2 ++ e :: q₂.1.2).Nodup := by
        rw [← hq_es]
        exact hq_nodup
      have he_not_p₁ : e ∉ p₁.1.2 := by
        intro he
        have hnot := left_not_right_of_nodup_append p₁.1.2
          (e :: p₂.1.2) hp_split_nodup e he
        exact hnot (by simp)
      have he_not_q₁ : e ∉ q₁.1.2 := by
        intro he
        have hnot := left_not_right_of_nodup_append q₁.1.2
          (e :: q₂.1.2) hq_split_nodup e he
        exact hnot (by simp)
      have hp_tail_nodup : (e :: p₂.1.2).Nodup :=
        nodup_right_of_nodup_append p₁.1.2 (e :: p₂.1.2)
          hp_split_nodup
      have hq_tail_nodup : (e :: q₂.1.2).Nodup :=
        nodup_right_of_nodup_append q₁.1.2 (e :: q₂.1.2)
          hq_split_nodup
      have he_not_p₂ : e ∉ p₂.1.2 :=
        (List.nodup_cons.mp hp_tail_nodup).1
      have he_not_q₂ : e ∉ q₂.1.2 :=
        (List.nodup_cons.mp hq_tail_nodup).1
      have hp₁_in_p : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail) →
            (f, (u, v)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) := by
        intro f u v hstep
        rw [hp_vs, hp_es]
        rw [step_decomp p₁ p₂ e a b hp₁_end hp₂_start]
        simp [hstep]
      have hp₂_in_p : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) →
            (f, (u, v)) ∈ p.1.2.zip (p.1.1.zip p.1.1.tail) := by
        intro f u v hstep
        rw [hp_vs, hp_es]
        rw [step_decomp p₁ p₂ e a b hp₁_end hp₂_start]
        simp [hstep]
      have hq₁_in_q : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ q₁.1.2.zip (q₁.1.1.zip q₁.1.1.tail) →
            (f, (u, v)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f u v hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b a hq₁_end hq₂_start]
        simp [hstep]
      have hq₂_in_q : ∀ (f : β) (u v : α),
          (f, (u, v)) ∈ q₂.1.2.zip (q₂.1.1.zip q₂.1.1.tail) →
            (f, (u, v)) ∈ q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f u v hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b a hq₁_end hq₂_start]
        simp [hstep]
      have hOpp_rs : Opposes r s := by
        intro f u v w z hrstep hsstep
        have hrstep' :
            (f, (u, v)) ∈ p₁.1.2.zip (p₁.1.1.zip p₁.1.1.tail) ∨
              (f, (u, v)) ∈ q₂.1.2.zip (q₂.1.1.zip q₂.1.1.tail) := by
          rw [hr_steps] at hrstep
          exact List.mem_append.mp hrstep
        have hsstep' :
            (f, (w, z)) ∈ q₁.1.2.zip (q₁.1.1.zip q₁.1.1.tail) ∨
              (f, (w, z)) ∈ p₂.1.2.zip (p₂.1.1.zip p₂.1.1.tail) := by
          rw [hs_steps] at hsstep
          exact List.mem_append.mp hsstep
        rcases hrstep' with hr_p | hr_q
        · rcases hsstep' with hs_q | hs_p
          · exact hOpp f u v w z
              (hp₁_in_p f u v hr_p) (hq₁_in_q f w z hs_q)
          · have hf₁ : f ∈ p₁.1.2 :=
              zip_fst_mem p₁.1.1 p₁.1.2 f (u, v) hr_p
            have hf₂ : f ∈ p₂.1.2 :=
              zip_fst_mem p₂.1.1 p₂.1.2 f (w, z) hs_p
            have hnot := left_not_right_of_nodup_append p₁.1.2
              (e :: p₂.1.2) hp_split_nodup f hf₁
            exact False.elim (hnot (by simp [hf₂]))
        · rcases hsstep' with hs_q | hs_p
          · have hf₂ : f ∈ q₂.1.2 :=
              zip_fst_mem q₂.1.1 q₂.1.2 f (u, v) hr_q
            have hf₁ : f ∈ q₁.1.2 :=
              zip_fst_mem q₁.1.1 q₁.1.2 f (w, z) hs_q
            have hnot := right_not_left_of_nodup_append q₁.1.2
              (e :: q₂.1.2) hq_split_nodup f (by simp [hf₂])
            exact False.elim (hnot hf₁)
          · have h := hOpp f w z u v
              (hp₂_in_p f w z hs_p) (hq₂_in_q f u v hr_q)
            exact ⟨h.2.symm, h.1.symm⟩
      have he_not_r : e ∉ r.1.2 := by
        intro he
        rw [hr_es] at he
        rcases List.mem_append.mp he with he | he
        · exact he_not_p₁ he
        · exact he_not_q₂ he
      have he_not_s : e ∉ s.1.2 := by
        intro he
        rw [hs_es] at he
        rcases List.mem_append.mp he with he | he
        · exact he_not_q₁ he
        · exact he_not_p₂ he
      have hr_old : ∀ f : β, f ∈ r.1.2 →
          f ∈ p.1.2 ∨ f ∈ q.1.2 := by
        intro f hf
        rw [hr_es] at hf
        rcases List.mem_append.mp hf with hf | hf
        · exact Or.inl (by rw [hp_es]; simp [hf])
        · exact Or.inr (by rw [hq_es]; simp [hf])
      have hs_old : ∀ f : β, f ∈ s.1.2 →
          f ∈ p.1.2 ∨ f ∈ q.1.2 := by
        intro f hf
        rw [hs_es] at hf
        rcases List.mem_append.mp hf with hf | hf
        · exact Or.inr (by rw [hq_es]; simp [hf])
        · exact Or.inl (by rw [hp_es]; simp [hf])
      have hcommon : ∀ f : β, f ∈ r.1.2 → f ∈ s.1.2 →
          f ∈ p.1.2 ∧ f ∈ q.1.2 := by
        intro f hrf hsf
        rw [hr_es] at hrf
        rw [hs_es] at hsf
        rcases List.mem_append.mp hrf with hrf | hrf
        · rcases List.mem_append.mp hsf with hsf | hsf
          · exact ⟨by rw [hp_es]; simp [hrf], by rw [hq_es]; simp [hsf]⟩
          · have hf₁ : f ∈ p₁.1.2 := hrf
            have hf₂ : f ∈ p₂.1.2 := hsf
            have hnot := left_not_right_of_nodup_append p₁.1.2
              (e :: p₂.1.2) hp_split_nodup f hf₁
            exact False.elim (hnot (by simp [hf₂]))
        · rcases List.mem_append.mp hsf with hsf | hsf
          · have hf₂ : f ∈ q₂.1.2 := hrf
            have hf₁ : f ∈ q₁.1.2 := hsf
            have hnot := right_not_left_of_nodup_append q₁.1.2
              (e :: q₂.1.2) hq_split_nodup f (by simp [hf₂])
            exact False.elim (hnot hf₁)
          · exact ⟨by rw [hp_es]; simp [hsf], by rw [hq_es]; simp [hrf]⟩
      exact ⟨r, s, hr_start.trans hp₁_start, hr_end.trans hq₂_end,
        hs_start.trans hq₁_start, hs_end.trans hp₂_end, hOpp_rs,
        he_not_r, he_not_s, hr_old, hs_old, hcommon⟩
    let Good : EdgePath H → EdgePath H → Prop := fun p q =>
      p.1.1.head? = some x ∧
        p.1.1.getLast? = some x' ∧
          q.1.1.head? = some x ∧
            q.1.1.getLast? = some x' ∧
              p.1.2.Nodup ∧ q.1.2.Nodup ∧ Opposes p q
    have augment :
        ∀ (k : Nat) (p q : EdgePath H),
          (pathEdgeSet p ∩ pathEdgeSet q).card = k →
            Good p q →
              ∃ r s : EdgePath H,
                Good r s ∧
                  pathEdgeSet r ∩ pathEdgeSet s = ∅ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro p q hk hgood
          by_cases hI : pathEdgeSet p ∩ pathEdgeSet q = ∅
          · exact ⟨p, q, hgood, hI⟩
          · have hI_nonempty :
                (pathEdgeSet p ∩ pathEdgeSet q).Nonempty :=
              Finset.nonempty_iff_ne_empty.mpr hI
            rcases hI_nonempty with ⟨e, he⟩
            have heP_fin : e ∈ pathEdgeSet p :=
              (Finset.mem_inter.mp he).1
            have heQ_fin : e ∈ pathEdgeSet q :=
              (Finset.mem_inter.mp he).2
            have heP : e ∈ p.1.2 := by
              change e ∈ p.1.2.toFinset at heP_fin
              exact List.mem_toFinset.mp heP_fin
            have heQ : e ∈ q.1.2 := by
              change e ∈ q.1.2.toFinset at heQ_fin
              exact List.mem_toFinset.mp heQ_fin
            rcases hgood with
              ⟨hp_start, hp_end, hq_start, hq_end,
                hp_nodup, hq_nodup, hOpp⟩
            rcases edge_step_exists p e heP with ⟨a, b, hpstep⟩
            rcases edge_step_exists q e heQ with ⟨c, d, hqstep⟩
            have hrev := hOpp e a b c d hpstep hqstep
            have hc : c = b := hrev.1
            have hd : d = a := hrev.2
            subst c
            subst d
            rcases switch_raw p q e a b hp_nodup hq_nodup hOpp
                hpstep hqstep with
              ⟨r, s, hr_start, hr_end, hs_start, hs_end, hrsOpp,
                her, hes, hr_old, hs_old, hcommon⟩
            rcases dedup_path r with
              ⟨r', hrd_start, hrd_end, hr_nodup, hrd_sub⟩
            rcases dedup_path s with
              ⟨s', hsd_start, hsd_end, hs_nodup, hsd_sub⟩
            have hrsOpp' : Opposes r' s' := by
              intro f u v w z hrstep hsstep
              have hrstep' := forall_mem_of_mem
                (fun step : β × (α × α) =>
                  step ∈ r.1.2.zip (r.1.1.zip r.1.1.tail))
                _ hrd_sub (f, (u, v)) hrstep
              have hsstep' := forall_mem_of_mem
                (fun step : β × (α × α) =>
                  step ∈ s.1.2.zip (s.1.1.zip s.1.1.tail))
                _ hsd_sub (f, (w, z)) hsstep
              exact hrsOpp f u v w z hrstep' hsstep'
            have hGood' : Good r' s' := by
              exact ⟨(hrd_start.trans hr_start).trans hp_start,
                (hrd_end.trans hr_end).trans hq_end,
                (hsd_start.trans hs_start).trans hq_start,
                (hsd_end.trans hs_end).trans hp_end,
                hr_nodup, hs_nodup, hrsOpp'⟩
            have hr_support : ∀ f : β, f ∈ r'.1.2 → f ∈ r.1.2 :=
              edge_support_subset_of_step_subset r r' hrd_sub
            have hs_support : ∀ f : β, f ∈ s'.1.2 → f ∈ s.1.2 :=
              edge_support_subset_of_step_subset s s' hsd_sub
            have hI_subset :
                pathEdgeSet r' ∩ pathEdgeSet s' ⊆
                  pathEdgeSet p ∩ pathEdgeSet q := by
              intro f hf
              have hrf_fin : f ∈ pathEdgeSet r' :=
                (Finset.mem_inter.mp hf).1
              have hsf_fin : f ∈ pathEdgeSet s' :=
                (Finset.mem_inter.mp hf).2
              have hrf : f ∈ r'.1.2 := by
                change f ∈ r'.1.2.toFinset at hrf_fin
                exact List.mem_toFinset.mp hrf_fin
              have hsf : f ∈ s'.1.2 := by
                change f ∈ s'.1.2.toFinset at hsf_fin
                exact List.mem_toFinset.mp hsf_fin
              have hold := hcommon f (hr_support f hrf) (hs_support f hsf)
              apply Finset.mem_inter.mpr
              constructor
              · change f ∈ p.1.2.toFinset
                exact List.mem_toFinset.mpr hold.1
              · change f ∈ q.1.2.toFinset
                exact List.mem_toFinset.mpr hold.2
            have he_not_r' : e ∉ r'.1.2 := by
              intro he'
              exact her (hr_support e he')
            have he_not_Inew :
                e ∉ pathEdgeSet r' ∩ pathEdgeSet s' := by
              intro he'
              have he'_fin : e ∈ pathEdgeSet r' :=
                (Finset.mem_inter.mp he').1
              change e ∈ r'.1.2.toFinset at he'_fin
              exact he_not_r' (List.mem_toFinset.mp he'_fin)
            have hI_ne :
                pathEdgeSet r' ∩ pathEdgeSet s' ≠
                  pathEdgeSet p ∩ pathEdgeSet q := by
              intro heq
              apply he_not_Inew
              rw [heq]
              exact he
            have hI_ssub :
                pathEdgeSet r' ∩ pathEdgeSet s' ⊂
                  pathEdgeSet p ∩ pathEdgeSet q :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hI_subset, hI_ne⟩
            have hcard := Finset.card_lt_card hI_ssub
            have hcard_lt :
                (pathEdgeSet r' ∩ pathEdgeSet s').card < k := by
              calc
                (pathEdgeSet r' ∩ pathEdgeSet s').card <
                    (pathEdgeSet p ∩ pathEdgeSet q).card := hcard
                _ = k := hk
            exact ih _ hcard_lt r' s' rfl hGood'
    have hGood_PU : Good P U := by
      exact ⟨hP_start, hP_end, hU_start, hU_end,
        hP_nodup, hU_nodup, hOpposes_PU⟩
    have haug := augment (pathEdgeSet P ∩ pathEdgeSet U).card P U rfl hGood_PU
    rcases haug with ⟨P', U', hGood', hdisj⟩
    rcases hGood' with
      ⟨hP'_start, hP'_end, hU'_start, hU'_end,
        hP'_nodup, hU'_nodup, hP'U'_opp⟩
    -/
    have qsc_u_step :
        ∀ (used : List β) (z : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β) (b : α),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ P.1.2 → H.toGraph.IsLink e z b → e ∉ used →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z q s C e b hused hq_start hq_end hs_start hs_end
        hgood hcov hfree hlink heused
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      have he_not_q : e ∉ q.1.2 := by
        intro heq
        have hactive := (hcov e).mp (Or.inl heq)
        rcases hactive with ⟨heP, _⟩ | ⟨heU, _⟩
        · exact hfree heP
        · exact heused heU
      have he_not_s : e ∉ s.1.2 := by
        intro hes
        have hactive := (hcov e).mp (Or.inr (Or.inl hes))
        rcases hactive with ⟨heP, _⟩ | ⟨heU, _⟩
        · exact hfree heP
        · exact heused heU
      have he_not_C : ∀ c ∈ C, e ∉ c.1.2 := by
        intro c hc hec
        have hactive := (hcov e).mp (Or.inr (Or.inr ⟨c, hc, hec⟩))
        rcases hactive with ⟨heP, _⟩ | ⟨heU, _⟩
        · exact hfree heP
        · exact heused heU
      rcases one_edge_exists z b e hlink with
        ⟨r, hrv, hre, hr_start, hr_end, hr_steps⟩
      rcases concat_exists s r (hs_end.trans hr_start.symm) with
        ⟨s', hs'v, hs'e, hs'steps, hs'_start, hs'_end⟩
      have hs_single : ListDisjoint s.1.2 [e] := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf hfe
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_s hf
        · intro f hfe hf
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_s hf
      have hq_single : ListDisjoint q.1.2 [e] := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf hfe
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_q hf
        · intro f hfe hf
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_q hf
      have hnew_nodup : (s.1.2 ++ [e]).Nodup :=
        nodup_append_of_disjoint s.1.2 [e] hs_nodup (by simp) hs_single.1
      have hq_single_symm : ListDisjoint [e] q.1.2 :=
        listdisjoint_symm _ _ hq_single
      have hsingle_C : ∀ c ∈ C, ListDisjoint [e] c.1.2 := by
        intro c hc
        dsimp [ListDisjoint]
        constructor
        · intro f hfe hfC
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_C c hc hfC
        · intro f hfC hfe
          have hfe' : f = e := by simpa using hfe
          subst f
          exact he_not_C c hc hfC
      have hqs_new : ListDisjoint q.1.2 (s.1.2 ++ [e]) := by
        exact listdisjoint_append_right s.1.2 [e] q.1.2
          hqs hq_single
      have hC_cross_new :
          ∀ c ∈ C,
            ListDisjoint q.1.2 c.1.2 ∧
              ListDisjoint (s.1.2 ++ [e]) c.1.2 := by
        intro c hc
        have hold := hC_cross c hc
        refine ⟨hold.1, ?_⟩
        exact listdisjoint_append s.1.2 [e] c.1.2
          hold.2 (hsingle_C c hc)
      have hgood_new : QSCGood q s' C := by
        dsimp [QSCGood]
        refine ⟨hq_nodup, ?_, hC_good, ?_, ?_, hC_pair,
          hq_oriented, ?_⟩
        · rw [hs'e]
          simpa [hre] using hnew_nodup
        · rw [hs'e, hre]
          exact hqs_new
        · intro c hc
          rw [hs'e, hre]
          exact hC_cross_new c hc
        · intro f u v hstep hf
          rw [hs'steps] at hstep
          rcases List.mem_append.mp hstep with hstep | hstep
          · exact hs_oriented f u v hstep hf
          · have hmem : (f, (u, v)) ∈ [(e, (z, b))] := by
              simpa [hr_steps] using hstep
            have heq := List.mem_singleton.mp hmem
            have hfe : f = e := congrArg Prod.fst heq
            subst f
            exact False.elim (hfree hf)
      have hcov_new : Covers (used ++ [e]) q s' C := by
        intro f
        rw [hs'e, hre]
        by_cases hfe : f = e
        · subst f
          simp [hfree, heused]
        · simpa [hfe] using hcov f
      exact ⟨q, s', C, hq_start, hq_end, hs'_start.trans hs_start,
        hs'_end.trans hr_end, hgood_new, hcov_new⟩
    have qsc_r_q_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ used → e ∈ P.1.2 →
                    (e, (b, z)) ∈
                      P.1.2.zip (P.1.1.zip P.1.1.tail) →
                      e ∈ q.1.2 →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov heused heP hPstep heq
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      rcases edge_step_exists q e heq with ⟨u, v, hqstep⟩
      have hqstepP := hq_oriented e u v hqstep heP
      have huv := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
        e b z u v hPstep hqstepP
      have hu : u = b := huv.1.symm
      have hv : v = z := huv.2.symm
      subst u
      subst v
      rcases split_at_mem q.1.1 q.1.2 q.2.1 q.2.2.1
          q.2.2.2.1 q.2.2.2.2 e b z hqstep with
        ⟨q₁, q₂, hq₁_start, hq₁_end, hq₂_start, hq₂_end,
          hq_link, hq_vs, hq_es⟩
      have hq_split_nodup : (q₁.1.2 ++ e :: q₂.1.2).Nodup := by
        rw [← hq_es]
        exact hq_nodup
      have hq₁_nodup : q₁.1.2.Nodup :=
        nodup_left_of_append q₁.1.2 (e :: q₂.1.2) hq_split_nodup
      have hq_tail_nodup : (e :: q₂.1.2).Nodup :=
        nodup_right_of_append q₁.1.2 (e :: q₂.1.2) hq_split_nodup
      have hq₂_nodup : q₂.1.2.Nodup :=
        (List.nodup_cons.mp hq_tail_nodup).2
      have hq₁_q₂ : ListDisjoint q₁.1.2 q₂.1.2 := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf₁ hf₂
          have hnot := left_not_right_of_nodup_append q₁.1.2
            (e :: q₂.1.2) hq_split_nodup f hf₁
          exact hnot (by simp [hf₂])
        · intro f hf₂ hf₁
          have hnot := right_not_left_of_nodup_append q₁.1.2
            (e :: q₂.1.2) hq_split_nodup f (by simp [hf₂])
          exact hnot hf₁
      have hq₁_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              q₁.1.2.zip (q₁.1.1.zip q₁.1.1.tail) →
            (f, (a', b')) ∈
              q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f a' b' hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b z hq₁_end hq₂_start]
        simp [hstep]
      have hq₂_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              q₂.1.2.zip (q₂.1.1.zip q₂.1.1.tail) →
            (f, (a', b')) ∈
              q.1.2.zip (q.1.1.zip q.1.1.tail) := by
        intro f a' b' hstep
        rw [hq_vs, hq_es]
        rw [step_decomp q₁ q₂ e b z hq₁_end hq₂_start]
        simp [hstep]
      have hq₁_support : ∀ f : β, f ∈ q₁.1.2 → f ∈ q.1.2 := by
        intro f hf
        rcases edge_step_exists q₁ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem q.1.1 q.1.2 f (a', b')
          (hq₁_step f a' b' hstep)
      have hq₂_support : ∀ f : β, f ∈ q₂.1.2 → f ∈ q.1.2 := by
        intro f hf
        rcases edge_step_exists q₂ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem q.1.1 q.1.2 f (a', b')
          (hq₂_step f a' b' hstep)
      rcases concat_exists s q₂ (hs_end.trans hq₂_start.symm) with
        ⟨t, ht_vs, ht_es, ht_steps, ht_start, ht_end⟩
      have hs_q₂ : ListDisjoint s.1.2 q₂.1.2 :=
        listdisjoint_of_subset_right s.1.2 q.1.2 q₂.1.2
          hq₂_support (listdisjoint_symm q.1.2 s.1.2 hqs)
      have ht_nodup : t.1.2.Nodup := by
        rw [ht_es]
        exact nodup_append_of_disjoint s.1.2 q₂.1.2
          hs_nodup hq₂_nodup hs_q₂.1
      have ht_q₁ : ListDisjoint (s.1.2 ++ q₂.1.2) q₁.1.2 :=
        listdisjoint_append s.1.2 q₂.1.2 q₁.1.2
          (listdisjoint_of_subset_right s.1.2 q.1.2 q₁.1.2
            hq₁_support (listdisjoint_symm q.1.2 s.1.2 hqs))
          (listdisjoint_symm q₁.1.2 q₂.1.2 hq₁_q₂)
      have hC_cross_new :
          ∀ c ∈ C,
            ListDisjoint t.1.2 c.1.2 ∧
              ListDisjoint q₁.1.2 c.1.2 := by
        intro c hc
        have hold := hC_cross c hc
        have hq₂c := listdisjoint_of_subset_left q.1.2 c.1.2 q₂.1.2
          hq₂_support hold.1
        have hq₁c := listdisjoint_of_subset_left q.1.2 c.1.2 q₁.1.2
          hq₁_support hold.1
        refine ⟨?_, hq₁c⟩
        rw [ht_es]
        exact listdisjoint_append s.1.2 q₂.1.2 c.1.2
          hold.2 hq₂c
      have ht_oriented : POriented t := by
        intro f a' b' hstep hf
        rw [ht_steps] at hstep
        rcases List.mem_append.mp hstep with hstep | hstep
        · exact hs_oriented f a' b' hstep hf
        · exact hq_oriented f a' b' (hq₂_step f a' b' hstep) hf
      have hq₁_oriented : POriented q₁ := by
        intro f a' b' hstep hf
        exact hq_oriented f a' b' (hq₁_step f a' b' hstep) hf
      have hgood_new : QSCGood t q₁ C := by
        dsimp [QSCGood]
        refine ⟨?_, hq₁_nodup, hC_good, ?_, hC_cross_new,
          hC_pair, ht_oriented, hq₁_oriented⟩
        · exact ht_nodup
        · rw [ht_es]
          exact ht_q₁
      have hcov_new : Covers (used ++ [e]) t q₁ C := by
        intro f
        by_cases hfe : f = e
        · subst f
          have he_not_s : e ∉ s.1.2 := hqs.1 e heq
          have he_not_q₁ : e ∉ q₁.1.2 := by
            have hnot := (List.nodup_append.mp hq_split_nodup).2.2
            intro heq₁
            exact (hnot e heq₁ e (by simp)) rfl
          have he_not_q₂ : e ∉ q₂.1.2 :=
            (List.nodup_cons.mp hq_tail_nodup).1
          have he_not_C : ∀ c ∈ C, e ∉ c.1.2 := by
            intro c hc
            exact (hC_cross c hc).1.1 e heq
          constructor
          · intro hleft
            exfalso
            rcases hleft with hleft | hleft
            · rw [ht_es] at hleft
              rcases List.mem_append.mp hleft with hleft | hleft
              · exact he_not_s hleft
              · exact he_not_q₂ hleft
            · rcases hleft with hleft | ⟨c, hc, hleft⟩
              · exact he_not_q₁ hleft
              · exact he_not_C c hc hleft
          · intro hright
            rcases hright with ⟨_, hnot⟩ | ⟨hin, hnot⟩
            · exact False.elim (hnot (by simp))
            · exact False.elim (hnot heP)
        · have hleft :
              (f ∈ s.1.2 ++ q₂.1.2 ∨ f ∈ q₁.1.2 ∨
                ∃ c ∈ C, f ∈ c.1.2) ↔
                (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨
                  ∃ c ∈ C, f ∈ c.1.2) := by
            rw [hq_es]
            simp [hfe, or_assoc, or_left_comm]
          rw [ht_es]
          exact hleft.trans ((hcov f).trans (by
            simp [hfe]))
      exact ⟨t, q₁, C, ht_start.trans hs_start,
        ht_end.trans (hq₂_end.trans hq_end),
        hq₁_start.trans hq_start, hq₁_end, hgood_new, hcov_new⟩
    have qsc_r_s_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ used → e ∈ P.1.2 →
                    (e, (b, z)) ∈
                      P.1.2.zip (P.1.1.zip P.1.1.tail) →
                      e ∈ s.1.2 →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov heused heP hPstep hes
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      rcases edge_step_exists s e hes with ⟨u, v, hsstep⟩
      have hsstepP := hs_oriented e u v hsstep heP
      have huv := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
        e b z u v hPstep hsstepP
      have hu : u = b := huv.1.symm
      have hv : v = z := huv.2.symm
      subst u
      subst v
      rcases split_at_mem s.1.1 s.1.2 s.2.1 s.2.2.1
          s.2.2.2.1 s.2.2.2.2 e b z hsstep with
        ⟨s₁, s₂, hs₁_start, hs₁_end, hs₂_start, hs₂_end,
          hs_link, hs_vs, hs_es⟩
      have hs_split_nodup : (s₁.1.2 ++ e :: s₂.1.2).Nodup := by
        rw [← hs_es]
        exact hs_nodup
      have hs₁_nodup : s₁.1.2.Nodup :=
        nodup_left_of_append s₁.1.2 (e :: s₂.1.2) hs_split_nodup
      have hs_tail_nodup : (e :: s₂.1.2).Nodup :=
        nodup_right_of_append s₁.1.2 (e :: s₂.1.2) hs_split_nodup
      have hs₂_nodup : s₂.1.2.Nodup :=
        (List.nodup_cons.mp hs_tail_nodup).2
      have hs₁_s₂ : ListDisjoint s₁.1.2 s₂.1.2 := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf₁ hf₂
          have hnot := left_not_right_of_nodup_append s₁.1.2
            (e :: s₂.1.2) hs_split_nodup f hf₁
          exact hnot (by simp [hf₂])
        · intro f hf₂ hf₁
          have hnot := right_not_left_of_nodup_append s₁.1.2
            (e :: s₂.1.2) hs_split_nodup f (by simp [hf₂])
          exact hnot hf₁
      have hs₁_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              s₁.1.2.zip (s₁.1.1.zip s₁.1.1.tail) →
            (f, (a', b')) ∈
              s.1.2.zip (s.1.1.zip s.1.1.tail) := by
        intro f a' b' hstep
        rw [hs_vs, hs_es]
        rw [step_decomp s₁ s₂ e b z hs₁_end hs₂_start]
        simp [hstep]
      have hs₂_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              s₂.1.2.zip (s₂.1.1.zip s₂.1.1.tail) →
            (f, (a', b')) ∈
              s.1.2.zip (s.1.1.zip s.1.1.tail) := by
        intro f a' b' hstep
        rw [hs_vs, hs_es]
        rw [step_decomp s₁ s₂ e b z hs₁_end hs₂_start]
        simp [hstep]
      have hs₁_support : ∀ f : β, f ∈ s₁.1.2 → f ∈ s.1.2 := by
        intro f hf
        rcases edge_step_exists s₁ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem s.1.1 s.1.2 f (a', b')
          (hs₁_step f a' b' hstep)
      have hs₂_support : ∀ f : β, f ∈ s₂.1.2 → f ∈ s.1.2 := by
        intro f hf
        rcases edge_step_exists s₂ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem s.1.1 s.1.2 f (a', b')
          (hs₂_step f a' b' hstep)
      have hq_s₁ : ListDisjoint q.1.2 s₁.1.2 :=
        listdisjoint_of_subset_right q.1.2 s.1.2 s₁.1.2
          hs₁_support hqs
      have hC_good_new :
          ∀ c ∈ s₂ :: C,
            c.1.2.Nodup ∧ c.1.1.head? = c.1.1.getLast? ∧
              POriented c := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · refine ⟨hs₂_nodup, ?_, ?_⟩
          · exact hs₂_start.trans (hs₂_end.trans hs_end).symm
          · intro f a' b' hstep hf
            exact hs_oriented f a' b' (hs₂_step f a' b' hstep) hf
        · exact hC_good c hc
      have hC_cross_new :
          ∀ c ∈ s₂ :: C,
            ListDisjoint q.1.2 c.1.2 ∧
              ListDisjoint s₁.1.2 c.1.2 := by
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with hcs₂ | hc
        · subst c
          exact ⟨listdisjoint_symm s₂.1.2 q.1.2
            (listdisjoint_of_subset_left s.1.2 q.1.2 s₂.1.2
              hs₂_support (listdisjoint_symm q.1.2 s.1.2 hqs)),
            hs₁_s₂⟩
        · have hold := hC_cross c hc
          exact ⟨hold.1,
            listdisjoint_of_subset_left s.1.2 c.1.2 s₁.1.2
              hs₁_support hold.2⟩
      have hC_pair_new :
          List.Pairwise
            (fun c d => ListDisjoint c.1.2 d.1.2) (s₂ :: C) := by
        apply List.pairwise_cons.mpr
        refine ⟨?_, hC_pair⟩
        intro c hc
        exact listdisjoint_of_subset_left s.1.2 c.1.2 s₂.1.2
          hs₂_support (hC_cross c hc).2
      have hs₁_oriented : POriented s₁ := by
        intro f a' b' hstep hf
        exact hs_oriented f a' b' (hs₁_step f a' b' hstep) hf
      have hgood_new : QSCGood q s₁ (s₂ :: C) := by
        dsimp [QSCGood]
        refine ⟨hq_nodup, hs₁_nodup, hC_good_new, hq_s₁,
          hC_cross_new, hC_pair_new, hq_oriented, hs₁_oriented⟩
      have hcov_new : Covers (used ++ [e]) q s₁ (s₂ :: C) := by
        intro f
        by_cases hfe : f = e
        · subst f
          have he_not_q : e ∉ q.1.2 := hqs.2 e hes
          have he_not_s₁ : e ∉ s₁.1.2 := by
            have hnot := (List.nodup_append.mp hs_split_nodup).2.2
            intro hes₁
            exact (hnot e hes₁ e (by simp)) rfl
          have he_not_s₂ : e ∉ s₂.1.2 :=
            (List.nodup_cons.mp hs_tail_nodup).1
          have he_not_C : ∀ c ∈ C, e ∉ c.1.2 := by
            intro c hc
            exact (hC_cross c hc).2.1 e hes
          have he_not_C_new : ∀ c ∈ s₂ :: C, e ∉ c.1.2 := by
            intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with hc | hc
            · subst c
              exact he_not_s₂
            · exact he_not_C c hc
          constructor
          · intro hleft
            exfalso
            rcases hleft with hleft | hleft
            · exact he_not_q hleft
            · rcases hleft with hleft | ⟨c, hc, hleft⟩
              · exact he_not_s₁ hleft
              · exact he_not_C_new c hc hleft
          · intro hright
            rcases hright with ⟨_, hnot⟩ | ⟨hin, hnot⟩
            · exact False.elim (hnot (by simp))
            · exact False.elim (hnot heP)
        · have hleft :
              (f ∈ q.1.2 ∨ f ∈ s₁.1.2 ∨
                ∃ c ∈ s₂ :: C, f ∈ c.1.2) ↔
                (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨
                  ∃ c ∈ C, f ∈ c.1.2) := by
            rw [hs_es]
            simp [hfe, or_assoc]
          exact hleft.trans ((hcov f).trans (by
            simp [hfe]))
      exact ⟨q, s₁, s₂ :: C, hq_start, hq_end,
        hs₁_start.trans hs_start, hs₁_end, hgood_new, hcov_new⟩
    have qsc_r_c_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  e ∉ used → e ∈ P.1.2 →
                    (e, (b, z)) ∈
                      P.1.2.zip (P.1.1.zip P.1.1.tail) →
                      (∃ c ∈ C, e ∈ c.1.2) →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov heused heP hPstep hcex
      dsimp [QSCGood] at hgood
      change ∀ f : β,
        (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨ ∃ c ∈ C, f ∈ c.1.2) ↔
          ((f ∈ P.1.2 ∧ f ∉ used) ∨ (f ∈ used ∧ f ∉ P.1.2)) at hcov
      rcases hgood with ⟨hq_nodup, hs_nodup, hC_good, hqs,
        hC_cross, hC_pair, hq_oriented, hs_oriented⟩
      rcases hcex with ⟨c, hcC, hce⟩
      rcases List.mem_iff_append.mp hcC with ⟨C₁, C₂, hCeq⟩
      have hc_good := hC_good c hcC
      rcases edge_step_exists c e hce with ⟨u, v, hcstep⟩
      have hcstepP := hc_good.2.2 e u v hcstep heP
      have huv := step_unique_of_nodup P.1.1 P.1.2 hP_nodup
        e b z u v hPstep hcstepP
      have hu : u = b := huv.1.symm
      have hv : v = z := huv.2.symm
      subst u
      subst v
      rcases split_at_mem c.1.1 c.1.2 c.2.1 c.2.2.1
          c.2.2.2.1 c.2.2.2.2 e b z hcstep with
        ⟨c₁, c₂, hc₁_start, hc₁_end, hc₂_start, hc₂_end,
          hc_link, hc_vs, hc_es⟩
      have hc_split_nodup : (c₁.1.2 ++ e :: c₂.1.2).Nodup := by
        rw [← hc_es]
        exact hc_good.1
      have hc₁_nodup : c₁.1.2.Nodup :=
        nodup_left_of_append c₁.1.2 (e :: c₂.1.2) hc_split_nodup
      have hc_tail_nodup : (e :: c₂.1.2).Nodup :=
        nodup_right_of_append c₁.1.2 (e :: c₂.1.2) hc_split_nodup
      have hc₂_nodup : c₂.1.2.Nodup :=
        (List.nodup_cons.mp hc_tail_nodup).2
      have hc₁_c₂ : ListDisjoint c₁.1.2 c₂.1.2 := by
        dsimp [ListDisjoint]
        constructor
        · intro f hf₁ hf₂
          have hnot := left_not_right_of_nodup_append c₁.1.2
            (e :: c₂.1.2) hc_split_nodup f hf₁
          exact hnot (by simp [hf₂])
        · intro f hf₂ hf₁
          have hnot := right_not_left_of_nodup_append c₁.1.2
            (e :: c₂.1.2) hc_split_nodup f (by simp [hf₂])
          exact hnot hf₁
      have hc₁_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              c₁.1.2.zip (c₁.1.1.zip c₁.1.1.tail) →
            (f, (a', b')) ∈
              c.1.2.zip (c.1.1.zip c.1.1.tail) := by
        intro f a' b' hstep
        rw [hc_vs, hc_es]
        rw [step_decomp c₁ c₂ e b z hc₁_end hc₂_start]
        simp [hstep]
      have hc₂_step : ∀ (f : β) (a' b' : α),
          (f, (a', b')) ∈
              c₂.1.2.zip (c₂.1.1.zip c₂.1.1.tail) →
            (f, (a', b')) ∈
              c.1.2.zip (c.1.1.zip c.1.1.tail) := by
        intro f a' b' hstep
        rw [hc_vs, hc_es]
        rw [step_decomp c₁ c₂ e b z hc₁_end hc₂_start]
        simp [hstep]
      have hc₁_support : ∀ f : β, f ∈ c₁.1.2 → f ∈ c.1.2 := by
        intro f hf
        rcases edge_step_exists c₁ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem c.1.1 c.1.2 f (a', b')
          (hc₁_step f a' b' hstep)
      have hc₂_support : ∀ f : β, f ∈ c₂.1.2 → f ∈ c.1.2 := by
        intro f hf
        rcases edge_step_exists c₂ f hf with ⟨a', b', hstep⟩
        exact zip_fst_mem c.1.1 c.1.2 f (a', b')
          (hc₂_step f a' b' hstep)
      have hc₂_join_c₁ : c₂.1.1.getLast? = c₁.1.1.head? := by
        exact hc₂_end.trans (hc_good.2.1.symm.trans hc₁_start.symm)
      rcases concat_exists c₂ c₁ hc₂_join_c₁ with
        ⟨d, hd_vs, hd_es, hd_steps, hd_start, hd_end⟩
      have hd_nodup : d.1.2.Nodup := by
        rw [hd_es]
        exact nodup_append_of_disjoint c₂.1.2 c₁.1.2
          hc₂_nodup hc₁_nodup (listdisjoint_symm _ _ hc₁_c₂).1
      have hd_support : ∀ f : β, f ∈ d.1.2 → f ∈ c.1.2 := by
        intro f hf
        rw [hd_es] at hf
        rcases List.mem_append.mp hf with hf | hf
        · rcases edge_step_exists c₂ f hf with ⟨a', b', hstep⟩
          exact zip_fst_mem c.1.1 c.1.2 f (a', b')
            (hc₂_step f a' b' hstep)
        · rcases edge_step_exists c₁ f hf with ⟨a', b', hstep⟩
          exact zip_fst_mem c.1.1 c.1.2 f (a', b')
            (hc₁_step f a' b' hstep)
      have hd_oriented : POriented d := by
        intro f a' b' hstep hf
        rw [hd_steps] at hstep
        rcases List.mem_append.mp hstep with hstep | hstep
        · exact hc_good.2.2 f a' b'
            (hc₂_step f a' b' hstep) hf
        · exact hc_good.2.2 f a' b'
            (hc₁_step f a' b' hstep) hf
      have hc_closed : c.1.1.head? = c.1.1.getLast? := hc_good.2.1
      have hd_start' : d.1.1.head? = some z :=
        hd_start.trans hc₂_start
      have hd_end' : d.1.1.getLast? = some b :=
        hd_end.trans hc₁_end
      rcases concat_exists s d (hs_end.trans hd_start'.symm) with
        ⟨t, ht_vs, ht_es, ht_steps, ht_start, ht_end⟩
      have hs_d : ListDisjoint s.1.2 d.1.2 :=
        listdisjoint_symm d.1.2 s.1.2
          (listdisjoint_of_subset_left c.1.2 s.1.2 d.1.2
            hd_support
            (listdisjoint_symm s.1.2 c.1.2 (hC_cross c hcC).2))
      have ht_nodup : t.1.2.Nodup := by
        rw [ht_es]
        exact nodup_append_of_disjoint s.1.2 d.1.2
          hs_nodup hd_nodup hs_d.1
      have hq_d : ListDisjoint q.1.2 d.1.2 :=
        listdisjoint_symm d.1.2 q.1.2
          (listdisjoint_of_subset_left c.1.2 q.1.2 d.1.2
            hd_support
            (listdisjoint_symm q.1.2 c.1.2 (hC_cross c hcC).1))
      have hq_t : ListDisjoint q.1.2 (s.1.2 ++ d.1.2) :=
        listdisjoint_append_right s.1.2 d.1.2 q.1.2 hqs hq_d
      have hq_t' : ListDisjoint q.1.2 t.1.2 := by
        rw [ht_es]
        exact hq_t
      have hpair_decomp :
          List.Pairwise
            (fun c d => ListDisjoint c.1.2 d.1.2)
            (C₁ ++ c :: C₂) := by
        rw [← hCeq]
        exact hC_pair
      have hpair_parts := List.pairwise_append.mp hpair_decomp
      have hpair_left_c : ∀ a ∈ C₁, ListDisjoint a.1.2 c.1.2 := by
        intro a ha
        exact hpair_parts.2.2 a ha c (by simp)
      have hpair_c_right : ∀ a ∈ C₂, ListDisjoint c.1.2 a.1.2 := by
        intro a ha
        have htail := (List.pairwise_cons.mp hpair_parts.2.1).1
        exact htail a ha
      have hpair_c_removed :
          ∀ a ∈ C₁ ++ C₂,
            ListDisjoint c.1.2 a.1.2 ∧
              ListDisjoint a.1.2 c.1.2 := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have h := hpair_left_c a ha
          exact ⟨listdisjoint_symm _ _ h, h⟩
        · have h := hpair_c_right a ha
          exact ⟨h, listdisjoint_symm _ _ h⟩
      have hC_good_removed :
          ∀ a ∈ C₁ ++ C₂,
            a.1.2.Nodup ∧ a.1.1.head? = a.1.1.getLast? ∧
              POriented a := by
        intro a ha
        have haC : a ∈ C := by
          rcases List.mem_append.mp ha with ha | ha
          · rw [hCeq]
            simp [ha]
          · rw [hCeq]
            simp [ha]
        exact hC_good a haC
      have hC_cross_removed :
          ∀ a ∈ C₁ ++ C₂,
            ListDisjoint q.1.2 a.1.2 ∧
              ListDisjoint t.1.2 a.1.2 := by
        intro a ha
        have haC : a ∈ C := by
          rcases List.mem_append.mp ha with ha | ha
          · rw [hCeq]
            simp [ha]
          · rw [hCeq]
            simp [ha]
        have hold := hC_cross a haC
        have hda := listdisjoint_of_subset_left c.1.2 a.1.2 d.1.2
          hd_support (hpair_c_removed a ha).1
        refine ⟨hold.1, ?_⟩
        rw [ht_es]
        exact listdisjoint_append s.1.2 d.1.2 a.1.2 hold.2 hda
      have hC_pair_removed :
          List.Pairwise
            (fun c d => ListDisjoint c.1.2 d.1.2)
            (C₁ ++ C₂) := by
        exact pairwise_drop C₁ C₂ c hpair_decomp
      have ht_oriented : POriented t := by
        intro f a' b' hstep hf
        rw [ht_steps] at hstep
        rcases List.mem_append.mp hstep with hstep | hstep
        · exact hs_oriented f a' b' hstep hf
        · exact hd_oriented f a' b' hstep hf
      have hgood_new : QSCGood q t (C₁ ++ C₂) := by
        dsimp [QSCGood]
        refine ⟨hq_nodup, ht_nodup, hC_good_removed, hq_t',
          hC_cross_removed, hC_pair_removed, hq_oriented, ht_oriented⟩
      have he_not_q : e ∉ q.1.2 := (hC_cross c hcC).1.2 e hce
      have he_not_s : e ∉ s.1.2 := (hC_cross c hcC).2.2 e hce
      have he_not_d : e ∉ d.1.2 := by
        have he_not_c₁ : e ∉ c₁.1.2 := by
          have hnot := (List.nodup_append.mp hc_split_nodup).2.2
          intro hec₁
          exact (hnot e hec₁ e (by simp)) rfl
        have he_not_c₂ : e ∉ c₂.1.2 :=
          (List.nodup_cons.mp hc_tail_nodup).1
        intro hed
        rw [hd_es] at hed
        rcases List.mem_append.mp hed with hed | hed
        · exact he_not_c₂ hed
        · exact he_not_c₁ hed
      have he_not_removed : ∀ a ∈ C₁ ++ C₂, e ∉ a.1.2 := by
        intro a ha
        exact (hpair_c_removed a ha).1.1 e hce
      have hcov_new : Covers (used ++ [e]) q t (C₁ ++ C₂) := by
        intro f
        by_cases hfe : f = e
        · subst f
          constructor
          · intro hleft
            exfalso
            rcases hleft with hleft | hleft
            · exact he_not_q hleft
            · rcases hleft with hleft | ⟨a, ha, hleft⟩
              · rw [ht_es] at hleft
                rcases List.mem_append.mp hleft with hleft | hleft
                · exact he_not_s hleft
                · exact he_not_d hleft
              · exact he_not_removed a ha hleft
          · intro hright
            rcases hright with ⟨_, hnot⟩ | ⟨hin, hnot⟩
            · exact False.elim (hnot (by simp))
            · exact False.elim (hnot heP)
        · have hleft :
              (f ∈ q.1.2 ∨ f ∈ s.1.2 ++ d.1.2 ∨
                ∃ a ∈ C₁ ++ C₂, f ∈ a.1.2) ↔
                (f ∈ q.1.2 ∨ f ∈ s.1.2 ∨
                  ∃ a ∈ C, f ∈ a.1.2) := by
            simp [hd_es, hCeq, hc_es, hfe, or_assoc, or_left_comm, or_comm]
          rw [ht_es]
          exact hleft.trans ((hcov f).trans (by
            simp [hfe]))
      exact ⟨q, t, C₁ ++ C₂, hq_start, hq_end,
        ht_start.trans hs_start, ht_end.trans hd_end', hgood_new, hcov_new⟩
    have qsc_r_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  BackStep e z b → e ∉ used →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov hback heused
      rcases hback with ⟨p, r, hp_end, hr_start, hlink, hP_vs, hP_es⟩
      have hPstep :
          (e, (b, z)) ∈
            P.1.2.zip (P.1.1.zip P.1.1.tail) := by
        rw [hP_vs, hP_es]
        rw [step_decomp p r e b z hp_end hr_start]
        simp
      have heP : e ∈ P.1.2 := by
        rw [hP_es]
        simp
      have hmem := (hcov e).mpr (Or.inl ⟨heP, heused⟩)
      rcases hmem with heq | hes | ⟨c, hc, hce⟩
      · exact qsc_r_q_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov heused heP hPstep heq
      · exact qsc_r_s_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov heused heP hPstep hes
      · exact qsc_r_c_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov heused heP hPstep ⟨c, hc, hce⟩
    have qsc_step :
        ∀ (used : List β) (z b : α) (q s : EdgePath H)
          (C : List (EdgePath H)) (e : β),
          used.Nodup →
            q.1.1.head? = some x → q.1.1.getLast? = some x' →
              s.1.1.head? = some x → s.1.1.getLast? = some z →
                QSCGood q s C → Covers used q s C →
                  H.toGraph.IsLink e z b → ResidualStep e z b →
                    e ∉ used →
                    ∃ q' s' C',
                      q'.1.1.head? = some x ∧
                        q'.1.1.getLast? = some x' ∧
                          s'.1.1.head? = some x ∧
                            s'.1.1.getLast? = some b ∧
                              QSCGood q' s' C' ∧
                                Covers (used ++ [e]) q' s' C' := by
      intro used z b q s C e hused hq_start hq_end hs_start hs_end
        hgood hcov hlink hres heused
      change e ∉ P.1.2 ∨ BackStep e z b at hres
      rcases hres with hfree | hback
      · exact qsc_u_step used z q s C e b hused hq_start hq_end
          hs_start hs_end hgood hcov hfree hlink heused
      · exact qsc_r_step used z b q s C e hused hq_start hq_end
          hs_start hs_end hgood hcov hback heused
    have qsc_walk :
        ∀ (vs : List α) (es used : List β) (z : α)
          (q s : EdgePath H) (C : List (EdgePath H)),
          vs.length = es.length + 1 →
            vs.head? = some z →
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                (es.zip (vs.zip vs.tail)) →
                List.Forall
                  (fun step : β × (α × α) =>
                    ResidualStep step.1 step.2.1 step.2.2)
                  (es.zip (vs.zip vs.tail)) →
                  (used ++ es).Nodup →
                  q.1.1.head? = some x → q.1.1.getLast? = some x' →
                    s.1.1.head? = some x → s.1.1.getLast? = some z →
                      QSCGood q s C → Covers used q s C →
                        ∃ q' s' C',
                          q'.1.1.head? = some x ∧
                            q'.1.1.getLast? = some x' ∧
                              s'.1.1.head? = some x ∧
                                s'.1.1.getLast? = vs.getLast? ∧
                                  QSCGood q' s' C' ∧
                                    Covers (used ++ es) q' s' C' := by
      intro vs es
      induction es generalizing vs with
      | nil =>
          intro used z q s C hlen hhead hsteps hres hused
            hq_start hq_end hs_start hs_end hgood hcov
          cases vs with
          | nil => simp at hlen
          | cons v vs =>
              cases vs with
              | nil =>
                  have hvz : v = z := by simpa using hhead
                  refine ⟨q, s, C, hq_start, hq_end, hs_start, ?_,
                    hgood, ?_⟩
                  · simpa [hvz] using hs_end
                  · simpa using hcov
              | cons w vs => simp at hlen
      | cons e es ih =>
          intro used z q s C hlen hhead hsteps hres hused
            hq_start hq_end hs_start hs_end hgood hcov
          cases vs with
          | nil => simp at hlen
          | cons v vs =>
              cases vs with
              | nil => simp at hlen
              | cons w vs =>
                  have hlen' : (w :: vs).length = es.length + 1 := by
                    simpa using hlen
                  have hsteps' :
                      H.toGraph.IsLink e v w ∧
                        List.Forall
                          (fun step : β × (α × α) =>
                            H.toGraph.IsLink step.1 step.2.1 step.2.2)
                          (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.forall_cons] using hsteps
                  have hres' :
                      ResidualStep e v w ∧
                        List.Forall
                          (fun step : β × (α × α) =>
                            ResidualStep step.1 step.2.1 step.2.2)
                          (es.zip ((w :: vs).zip (w :: vs).tail)) := by
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.forall_cons] using hres
                  have hvz : v = z := by simpa using hhead
                  subst z
                  have heused : e ∉ used := by
                    exact right_not_left_of_nodup_append used (e :: es)
                      hused e (by simp)
                  have hused_tail : ((used ++ [e]) ++ es).Nodup := by
                    simpa [List.append_assoc] using hused
                  rcases qsc_step used v w q s C e
                      (nodup_left_of_append used (e :: es) hused)
                      hq_start hq_end hs_start hs_end hgood hcov
                      hsteps'.1 hres'.1 heused with
                    ⟨q₁, s₁, C₁, hq₁_start, hq₁_end, hs₁_start,
                      hs₁_end, hgood₁, hcov₁⟩
                  rcases ih (vs := w :: vs) (used := used ++ [e])
                      (z := w) q₁ s₁ C₁ hlen' rfl hsteps'.2 hres'.2
                      hused_tail hq₁_start hq₁_end hs₁_start hs₁_end
                      hgood₁ hcov₁ with
                    ⟨q₂, s₂, C₂, hq₂_start, hq₂_end, hs₂_start,
                      hs₂_end, hgood₂, hcov₂⟩
                  refine ⟨q₂, s₂, C₂, hq₂_start, hq₂_end,
                    hs₂_start, ?_, hgood₂, ?_⟩
                  · exact hs₂_end
                  · simpa [List.append_assoc] using hcov₂
    have hwalk := qsc_walk U.1.1 U.1.2 [] x P Z []
      U.2.1 hU_start U.2.2.2.2 hU_res'
      (by simpa using hU_nodup) hP_start hP_end rfl rfl
      qsc_base_good qsc_base_covers
    rcases hwalk with ⟨Q, S, C, hQ_start, hQ_end, hS_start,
      hS_end, hQSC, hQSC_covers⟩
    rcases hQSC with ⟨hQ_nodup, hS_nodup, hC_good, hQS,
      hC_cross, hC_pair, hQ_oriented, hS_oriented⟩
    refine ⟨Q, S, hQ_start, hQ_end, hS_start,
      hS_end.trans hU_end, ?_⟩
    change Disjoint (pathEdgeSet Q) (pathEdgeSet S)
    apply Finset.disjoint_left.mpr
    intro f hfQ hfS
    change f ∈ Q.1.2.toFinset at hfQ
    change f ∈ S.1.2.toFinset at hfS
    exact hQS.1 f (List.mem_toFinset.mp hfQ)
      (List.mem_toFinset.mp hfS)
  · let A : Set α := {z | z ∈ H.toGraph.vertexSet ∧ Reach z}
    let B : Set α := H.toGraph.vertexSet \ A
    have hxA : x ∈ A := by
      exact ⟨hx, hZ⟩
    have hx'B : x' ∈ B := by
      refine ⟨hx', ?_⟩
      intro hx'A
      exact hreach hx'A.2
    have hAB_disjoint : ∀ {z : α}, z ∈ A → z ∈ B → False := by
      intro z hzA hzB
      exact hzB.2 hzA
    have hpartP : ∀ z ∈ P.1.1, z ∈ A ∨ z ∈ B := by
      intro z hz
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · exact Or.inr ⟨P.2.2.1 z hz, hzA⟩
    have no_P_back_occ :
        ∀ (e : β) (a b : α) (p q : EdgePath H),
          p.1.1.getLast? = some a →
            q.1.1.head? = some b →
              H.toGraph.IsLink e a b →
                P.1.1 = p.1.1 ++ b :: q.1.1.tail →
                  P.1.2 = p.1.2 ++ e :: q.1.2 →
                    a ∈ B → b ∈ A → False := by
      intro e a b p q hp hq hlink hvs hes ha hb
      change a ∈ H.toGraph.vertexSet ∧ a ∉ A at ha
      change b ∈ H.toGraph.vertexSet ∧ Reach b at hb
      have hback : BackStep e b a := by
        exact ⟨p, q, hp, hq, hlink, hvs, hes⟩
      have hresback : ResidualStep e b a := Or.inr hback
      have hareach : Reach a := reach_step hb.2 hlink.symm hresback
      exact ha.2 ⟨ha.1, hareach⟩
    have hstep_noBA :
        ∀ (e : β) (a b : α),
          (e, (a, b)) ∈
              P.1.2.zip (P.1.1.zip P.1.1.tail) →
            ¬(a ∈ B ∧ b ∈ A) := by
      intro e a b hmem hab
      rcases split_at_mem P.1.1 P.1.2 P.2.1 P.2.2.1
          P.2.2.2.1 P.2.2.2.2 e a b hmem with
        ⟨p, q, hp_start, hp_end, hq_start, hq_end, hlink, hvs, hes⟩
      exact no_P_back_occ e a b p q hp_end hq_start hlink hvs hes
        hab.1 hab.2
    have all_B :
        ∀ (v : α) (vs : List α) (es : List β),
          (v :: vs).length = es.length + 1 →
            (v ∈ B) →
              (∀ z ∈ v :: vs, z ∈ A ∨ z ∈ B) →
                (∀ e a b,
                  (e, (a, b)) ∈ es.zip ((v :: vs).zip (v :: vs).tail) →
                    ¬(a ∈ B ∧ b ∈ A)) →
                  ∀ z ∈ v :: vs, z ∈ B := by
      intro v vs es hlen hv hpart hno
      induction es generalizing v vs with
      | nil =>
          cases vs with
          | nil =>
              intro z hz
              have hz' : z = v := by simpa using hz
              subst z
              exact hv
          | cons w vs =>
              simp at hlen
      | cons e es ih =>
          cases vs with
          | nil =>
              simp at hlen
          | cons w vs =>
              have hlen' : (w :: vs).length = es.length + 1 := by
                simpa using hlen
              have hpart' : ∀ z ∈ w :: vs, z ∈ A ∨ z ∈ B := by
                intro z hz
                exact hpart z (List.mem_cons_of_mem v hz)
              have hno' :
                  ∀ e' a' b',
                    (e', (a', b')) ∈
                        es.zip ((w :: vs).zip (w :: vs).tail) →
                      ¬(a' ∈ B ∧ b' ∈ A) := by
                intro e' a' b' hm
                apply hno e' a' b'
                simpa only [List.tail_cons, List.zip_cons_cons,
                  List.mem_cons] using (Or.inr hm)
              have hw : (w ∈ B) := by
                rcases hpart w (by simp) with hwA | hwB
                · exfalso
                  have hheadmem :
                      (e, (v, w)) ∈
                        (e :: es).zip ((v :: w :: vs).zip
                          (v :: w :: vs).tail) := by
                    simp
                  exact (hno e v w hheadmem) ⟨hv, hwA⟩
                · exact hwB
              have hall := ih (v := w) (vs := vs) hlen' hw hpart' hno'
              intro z hz
              rcases List.mem_cons.mp hz with hz | hz
              · rw [hz]
                exact hv
              · exact hall z hz
    have zip_mem_vertices :
        ∀ (vs : List α) (es : List β) (e : β) (a b : α),
          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
            a ∈ vs ∧ b ∈ vs := by
      intro vs es
      induction es generalizing vs with
      | nil =>
          simp
      | cons f fs ih =>
          cases vs with
          | nil =>
              simp
          | cons v vs =>
              cases vs with
              | nil =>
                  simp
              | cons w vs =>
                  intro e a b hm
                  have hm' :
                      (e, (a, b)) = (f, (v, w)) ∨
                        (e, (a, b)) ∈ fs.zip ((w :: vs).zip (w :: vs).tail) := by
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.mem_cons] using hm
                  rcases hm' with hhead | htail
                  · have he : e = f := congrArg Prod.fst hhead
                    have hab : (a, b) = (v, w) := congrArg Prod.snd hhead
                    have ha : a = v := congrArg Prod.fst hab
                    have hb : b = w := congrArg Prod.snd hab
                    subst e
                    subst a
                    subst b
                    exact ⟨by simp, by simp⟩
                  · rcases ih (vs := w :: vs) e a b htail with ⟨ha, hb⟩
                    exact ⟨List.mem_cons_of_mem v ha,
                      List.mem_cons_of_mem v hb⟩
    have crossing_label :
        ∀ (s t : α) (vs : List α) (es : List β),
          vs.length = es.length + 1 →
            vs.head? = some s →
              vs.getLast? = some t →
                (s ∈ A) → (t ∈ B) →
                  (∀ z ∈ vs, z ∈ A ∨ z ∈ B) →
                    (∀ e a b,
                      (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
                        ¬(a ∈ B ∧ b ∈ A)) →
                      ∃ f, f ∈ es ∧
                        ∀ e a b,
                          (e, (a, b)) ∈ es.zip (vs.zip vs.tail) →
                            a ∈ A → b ∈ B → e = f := by
      intro s t vs es hlen hstart hend hAs hBt hpart hno
      induction es generalizing s t vs with
      | nil =>
          cases vs with
          | nil => simp at hstart
          | cons v vs =>
              cases vs with
              | nil =>
                  have hvs : v = s := by simpa using hstart
                  have hvt : v = t := by simpa using hend
                  have hAv : (v ∈ A) := by rw [hvs]; exact hAs
                  have hBv : (v ∈ B) := by rw [hvt]; exact hBt
                  exact False.elim (hAB_disjoint hAv hBv)
              | cons w vs =>
                  simp at hlen
      | cons e es ih =>
          cases vs with
          | nil =>
              simp at hlen
          | cons v vs =>
              cases vs with
              | nil =>
                  simp at hlen
              | cons w vs =>
                  have hvs : v = s := by simpa using hstart
                  have hlast : (w :: vs).getLast? = some t := by
                    simpa using hend
                  have hlen' : (w :: vs).length = es.length + 1 := by
                    simpa using hlen
                  have hpart' : ∀ z ∈ w :: vs, z ∈ A ∨ z ∈ B := by
                    intro z hz
                    exact hpart z (List.mem_cons_of_mem v hz)
                  have hno' :
                      ∀ e' a' b',
                        (e', (a', b')) ∈
                            es.zip ((w :: vs).zip (w :: vs).tail) →
                          ¬(a' ∈ B ∧ b' ∈ A) := by
                    intro e' a' b' hm
                    apply hno e' a' b'
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.mem_cons] using (Or.inr hm)
                  rcases hpart w (by simp) with hwA | hwB
                  · rcases ih (s := w) (t := t) (vs := w :: vs)
                        hlen' rfl hlast hwA hBt hpart' hno' with
                      ⟨f, hf, hcross⟩
                    refine ⟨f, List.mem_cons_of_mem e hf, ?_⟩
                    intro e' a b hm ha hb
                    have hm' :
                        (e', (a, b)) = (e, (v, w)) ∨
                          (e', (a, b)) ∈
                            es.zip ((w :: vs).zip (w :: vs).tail) := by
                      simpa only [List.tail_cons, List.zip_cons_cons,
                        List.mem_cons] using hm
                    rcases hm' with hhead | htail
                    · have hab : (a, b) = (v, w) := congrArg Prod.snd hhead
                      have hbw : b = w := congrArg Prod.snd hab
                      have hbW : (w ∈ B) := by rw [← hbw]; exact hb
                      exact False.elim (hAB_disjoint hwA hbW)
                    · exact hcross e' a b htail ha hb
                  · refine ⟨e, by simp, ?_⟩
                    intro e' a b hm ha hb
                    have hm' :
                        (e', (a, b)) = (e, (v, w)) ∨
                          (e', (a, b)) ∈
                            es.zip ((w :: vs).zip (w :: vs).tail) := by
                      simpa only [List.tail_cons, List.zip_cons_cons,
                        List.mem_cons] using hm
                    rcases hm' with hhead | htail
                    · exact congrArg Prod.fst hhead
                    · rcases zip_mem_vertices (w :: vs) es e' a b htail with
                        ⟨ha_mem, hb_mem⟩
                      have hall := all_B w vs es hlen' hwB hpart' hno'
                      have haB : (a ∈ B) := hall a ha_mem
                      exact False.elim (hAB_disjoint ha haB)
    have crossing_witness :
        ∀ (s t : α) (vs : List α) (es : List β),
          vs.length = es.length + 1 →
            vs.head? = some s →
              vs.getLast? = some t →
                (s ∈ A) → (t ∈ B) →
                  (∀ z ∈ vs, z ∈ A ∨ z ∈ B) →
                    ∃ e a b,
                      (e, (a, b)) ∈ es.zip (vs.zip vs.tail) ∧
                        a ∈ A ∧ b ∈ B := by
      intro s t vs es hlen hstart hend hAs hBt hpart
      induction es generalizing s t vs with
      | nil =>
          cases vs with
          | nil => simp at hstart
          | cons v vs =>
              cases vs with
              | nil =>
                  have hvs : v = s := by simpa using hstart
                  have hvt : v = t := by simpa using hend
                  have hAv : (v ∈ A) := by rw [hvs]; exact hAs
                  have hBv : (v ∈ B) := by rw [hvt]; exact hBt
                  exact False.elim (hAB_disjoint hAv hBv)
              | cons w vs =>
                  simp at hlen
      | cons e es ih =>
          cases vs with
          | nil =>
              simp at hlen
          | cons v vs =>
              cases vs with
              | nil =>
                  simp at hlen
              | cons w vs =>
                  have hvs : v = s := by simpa using hstart
                  have hlast : (w :: vs).getLast? = some t := by
                    simpa using hend
                  have hlen' : (w :: vs).length = es.length + 1 := by
                    simpa using hlen
                  have hpart' : ∀ z ∈ w :: vs, z ∈ A ∨ z ∈ B := by
                    intro z hz
                    exact hpart z (List.mem_cons_of_mem v hz)
                  rcases hpart w (by simp) with hwA | hwB
                  · rcases ih (s := w) (t := t) (vs := w :: vs)
                        hlen' rfl hlast hwA hBt hpart' with
                      ⟨f, a, b, hmem, ha, hb⟩
                    refine ⟨f, a, b, ?_, ha, hb⟩
                    simpa only [List.tail_cons, List.zip_cons_cons,
                      List.mem_cons] using (Or.inr hmem)
                  · have hvA : (v ∈ A) := by rw [hvs]; exact hAs
                    refine ⟨e, v, w, ?_, hvA, hwB⟩
                    simp
    have hcross_data := crossing_label x x' P.1.1 P.1.2 P.2.1
      hP_start hP_end hxA hx'B hpartP hstep_noBA
    rcases hcross_data with ⟨f, hf, hf_cross⟩
    have hcross_witness := crossing_witness x x' P.1.1 P.1.2 P.2.1
      hP_start hP_end hxA hx'B hpartP
    rcases hcross_witness with ⟨f₀, a₀, b₀, hmem₀, ha₀, hb₀⟩
    have hf₀_eq : f₀ = f := hf_cross f₀ a₀ b₀ hmem₀ ha₀ hb₀
    have hlink₀ : H.toGraph.IsLink f₀ a₀ b₀ :=
      forall_mem_of_mem
        (fun step : β × (α × α) =>
          H.toGraph.IsLink step.1 step.2.1 step.2.2)
        _ P.2.2.2.2 (f₀, (a₀, b₀)) hmem₀
    have hf_cut : f ∈ cutEdges H A B := by
      rw [← hf₀_eq]
      exact ⟨a₀, b₀, hlink₀, ha₀, hb₀⟩
    have hcut_subset : cutEdges H A B ⊆ ({f} : Set β) := by
      intro e he
      change ∃ a b, H.toGraph.IsLink e a b ∧ a ∈ A ∧ b ∈ B at he
      rcases he with ⟨a, b, hlink, ha, hb⟩
      by_cases heP : e ∈ P.1.2
      · rcases split_raw P.1.1 P.1.2 P.2.1 P.2.2.1
            P.2.2.2.1 P.2.2.2.2 e heP with
          ⟨c, d, p, q, hp_start, hp_end, hq_start, hq_end,
            hlink', hp_not, hvs, hes⟩
        have hor := Graph.IsLink.eq_and_eq_or_eq_and_eq hlink hlink'
        rcases hor with ⟨hac, hbd⟩ | ⟨had, hbc⟩
        · have hmem' : (e, (c, d)) ∈
              P.1.2.zip (P.1.1.zip P.1.1.tail) := by
            rw [hvs, hes]
            have hsteps := step_decomp p q e c d hp_end hq_start
            rw [hsteps]
            simp
          have heq : e = f := by
            apply hf_cross e c d hmem'
            · rw [← hac]
              exact ha
            · rw [← hbd]
              exact hb
          simp [heq]
        · have hfalse := no_P_back_occ e c d p q hp_end hq_start hlink'
            hvs hes (by rw [← hbc]; exact hb) (by rw [← had]; exact ha)
          exact False.elim hfalse
      · have hres : ResidualStep e a b := Or.inl heP
        have hreach_b : Reach b := reach_step
          (by exact ha.2) hlink hres
        exact False.elim (hb.2 ⟨hb.1, hreach_b⟩)
    have hcut_eq : cutEdges H A B = ({f} : Set β) := by
      apply Set.Subset.antisymm hcut_subset
      intro e he
      have hef : e = f := by
        simpa only [Set.mem_singleton_iff] using he
      rw [hef]
      exact hf_cut
    have hA_nonempty : A.Nonempty := ⟨x, hxA⟩
    have hB_nonempty : B.Nonempty := ⟨x', hx'B⟩
    have hAB_disjoint' : Disjoint A B := by
      refine Set.disjoint_left.2 ?_
      intro z hzA hzB
      exact hAB_disjoint hzA hzB
    have hAB_union : A ∪ B = H.toGraph.vertexSet := by
      apply Set.Subset.antisymm
      · intro z hz
        rcases hz with hzA | hzB
        · exact hzA.1
        · exact hzB.1
      · intro z hzV
        by_cases hzA : z ∈ A
        · exact Or.inl hzA
        · exact Or.inr ⟨hzV, hzA⟩
    exact False.elim (hno_cut f ⟨A, B, hA_nonempty, hB_nonempty,
      hAB_disjoint', hAB_union, hcut_eq⟩)
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_edge_disjoint_paths_of_no_oneEdgeCut -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph, let u be a vertex of G, and set H := deleteVertex G u
exactly. Assume IsTwoEdgeConnected G. Let eₓ and eₓ′ be distinct global edge labels in incidentEdges
G u, and let x and x′ be vertices of H such that the underlying symmetric Graph.IsLink relation
links eₓ to u and x and links eₓ′ to u and x′; x and x′ are allowed to coincide. Assume explicitly
that x and x′ are reachable in H by a witness R : EdgePath H whose first vertex is x and whose last
vertex is x′. Also assume ¬ IsOneEdgeCut H, meaning that there do not exist nonempty disjoint vertex
sets A and B partitioning the vertex set of H and an edge e with cutEdges H A B = {e}; in
particular, a zero-edge cut is not treated as a singleton cut. Then there exist EdgePaths P and P′
over exactly H such that P starts at x and ends at x′, P′ starts at x and ends at x′, and
EdgeDisjoint P P′ holds for their global edge-label supports. The paths retain the committed
orientation-agnostic multigraph semantics, including loops and parallel edge labels, and the
conclusion remains valid when x = x′; no additional connectivity predicate, simplicity, flow,
contraction, or SimpleGraph assumption is part of the statement.
-/
theorem exists_two_edge_disjoint_paths_of_no_oneEdgeCut
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G) :
    let H := deleteVertex G u
    ∀ (e₁ e₂ : β) (x x' : α),
      e₁ ≠ e₂ →
        e₁ ∈ incidentEdges G u →
          e₂ ∈ incidentEdges G u →
            x ∈ H.toGraph.vertexSet →
              x' ∈ H.toGraph.vertexSet →
                G.toGraph.IsLink e₁ u x →
                  G.toGraph.IsLink e₂ u x' →
                    ∀ (R : EdgePath H),
                      R.1.1.head? = some x →
                        R.1.1.getLast? = some x' →
                          (∀ e : β, ¬ IsOneEdgeCut H e) →
                            ∃ P P' : EdgePath H,
                              P.1.1.head? = some x ∧
                                P.1.1.getLast? = some x' ∧
                                  P'.1.1.head? = some x ∧
                                    P'.1.1.getLast? = some x' ∧
                                      EdgeDisjoint P P' := by
  dsimp
  intro e₁ e₂ x x' he12 he₁ he₂ hx hx' hlink₁ hlink₂ R hR_start hR_end hno_cut
  exact
    (fun (_ : IsTwoEdgeConnected G) =>
      exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut
        (H := deleteVertex G u) (x := x) (x' := x') hx hx' R hR_start hR_end
        hno_cut) hG
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_edgePath_nodup_subset -/
section
-- lean-constellation: managed-imports-begin










-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

private def edgePath_singleton
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    {v : α} (hv : v ∈ G.toGraph.vertexSet) : EdgePath G := by
  refine ⟨([v], []), ?_⟩
  refine ⟨by simp, ?_, by simp, by simp⟩
  intro w hw
  have hwv : w = v := by simpa using hw
  subst w
  exact hv

private lemma list_forall_head
    {γ : Type*} {p : γ → Prop} {a : γ} {l : List γ}
    (h : List.Forall p (a :: l)) : p a := by
  exact ((List.forall_cons p a l).mp h).1

private lemma list_forall_tail
    {γ : Type*} {p : γ → Prop} {a : γ} {l : List γ}
    (h : List.Forall p (a :: l)) : List.Forall p l := by
  exact ((List.forall_cons p a l).mp h).2

private lemma list_forall_cons
    {γ : Type*} {p : γ → Prop} {a : γ} {l : List γ}
    (ha : p a) (hl : List.Forall p l) : List.Forall p (a :: l) := by
  exact (List.forall_cons p a l).mpr ⟨ha, hl⟩

private lemma edgePath_tail_of_data
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    {v w : α} {vs : List α} {e : β} {es : List β}
    (hlen : (v :: w :: vs).length = (e :: es).length + 1)
    (hvmem : ∀ x ∈ v :: w :: vs, x ∈ G.toGraph.vertexSet)
    (hemem : ∀ d ∈ e :: es, d ∈ G.toGraph.edgeSet)
    (hsteps :
      ((e :: es).zip ((v :: w :: vs).zip (v :: w :: vs).tail)).Forall
        (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2)) :
    (w :: vs).length = es.length + 1 ∧
      (∀ x ∈ w :: vs, x ∈ G.toGraph.vertexSet) ∧
        (∀ d ∈ es, d ∈ G.toGraph.edgeSet) ∧
          (es.zip ((w :: vs).zip (w :: vs).tail)).Forall
            (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
  · intro x hx
    apply hvmem x
    change x ∈ w :: vs at hx
    exact List.mem_cons_of_mem v hx
  · intro d hd
    apply hemem d
    exact List.mem_cons_of_mem e hd
  · exact list_forall_tail
      (p := fun step : β × (α × α) =>
        G.toGraph.IsLink step.1 step.2.1 step.2.2)
      (a := (e, (v, w))) hsteps

private lemma edgePath_prepend
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (q : EdgePath G) {v w : α} {e : β}
    (hhead : q.1.1.head? = some w)
    (hlink : G.toGraph.IsLink e v w) :
    ∃ r : EdgePath G,
      r.1.1.head? = some v ∧
        r.1.1.getLast? = q.1.1.getLast? ∧
          r.1.2 = e :: q.1.2 := by
  cases hq : q.1.1 with
  | nil =>
      simp [hq] at hhead
  | cons x xs =>
      have hx : x = w := by
        rw [hq] at hhead
        simpa using hhead
      subst x
      have hlen := q.2.1
      have hvmem := q.2.2.1
      have hemem := q.2.2.2.1
      have hsteps := q.2.2.2.2
      rw [hq] at hlen hvmem hsteps
      refine ⟨⟨(v :: w :: xs, e :: q.1.2), ?_⟩, by simp, ?_, rfl⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact hlink.left_mem
          · apply hvmem z
            simpa only [List.mem_cons] using hz
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd
          · exact hlink.edge_mem
          · exact hemem d hd
        · change List.Forall _
            ((e, (v, w)) ::
              (q.1.2.zip ((w :: xs).zip (w :: xs).tail)))
          exact list_forall_cons hlink hsteps
      · change (v :: w :: xs).getLast? = (w :: xs).getLast?
        simp only [List.getLast?_cons_cons]

private lemma edgePath_split_edge_aux
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (e : β) :
    ∀ (vs : List α) (es : List β),
      vs.length = es.length + 1 →
        (∀ x ∈ vs, x ∈ G.toGraph.vertexSet) →
          (∀ d ∈ es, d ∈ G.toGraph.edgeSet) →
            (es.zip (vs.zip vs.tail)).Forall
                (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) →
              e ∈ es →
                ∃ (a b : α) (r : EdgePath G) (pre : List β),
                  G.toGraph.IsLink e a b ∧
                    r.1.1.head? = some b ∧
                      r.1.1.getLast? = vs.getLast? ∧
                        es = pre ++ [e] ++ r.1.2 := by
  intro vs es
  induction es generalizing vs with
  | nil =>
      intro hlen hvmem hemem hsteps he
      simp at he
  | cons d ds ih =>
      intro hlen hvmem hemem hsteps he
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              simp at hlen
          | cons w ws =>
              have hlen' : (w :: ws).length = ds.length + 1 := by
                simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
              have hvmem' :
                  ∀ x ∈ w :: ws, x ∈ G.toGraph.vertexSet := by
                intro x hx
                apply hvmem x
                exact List.mem_cons_of_mem v hx
              have hemem' :
                  ∀ d' ∈ ds, d' ∈ G.toGraph.edgeSet := by
                intro d' hd'
                apply hemem d'
                exact List.mem_cons_of_mem d hd'
              have hsteps' :
                  (ds.zip ((w :: ws).zip (w :: ws).tail)).Forall
                    (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) := by
                exact list_forall_tail
                  (p := fun step : β × (α × α) =>
                    G.toGraph.IsLink step.1 step.2.1 step.2.2)
                  (a := (d, (v, w))) hsteps
              simp only [List.mem_cons] at he
              rcases he with hde | heds
              · subst d
                have hlink : G.toGraph.IsLink e v w := by
                  exact list_forall_head
                    (p := fun step : β × (α × α) =>
                      G.toGraph.IsLink step.1 step.2.1 step.2.2)
                    (a := (e, (v, w))) hsteps
                refine
                  ⟨v, w, ⟨(w :: ws, ds),
                    edgePath_tail_of_data hlen hvmem hemem hsteps⟩, [],
                    hlink, ?_, ?_, ?_⟩
                · simp
                · simp only [List.getLast?_cons_cons]
                · simp
              · obtain ⟨a, b, r, pre, hab, hhead, hlast, hdecomp⟩ :=
                  ih (vs := w :: ws) hlen' hvmem' hemem' hsteps' heds
                refine ⟨a, b, r, d :: pre, hab, hhead, ?_, ?_⟩
                · simpa only [List.getLast?_cons_cons] using hlast
                · simp [hdecomp, List.append_assoc]

private lemma edgePath_split_edge
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (p : EdgePath G) (e : β) (he : e ∈ p.1.2) :
    ∃ (a b : α) (r : EdgePath G) (pre : List β),
      G.toGraph.IsLink e a b ∧
        r.1.1.head? = some b ∧
          r.1.1.getLast? = p.1.1.getLast? ∧
            p.1.2 = pre ++ [e] ++ r.1.2 := by
  exact edgePath_split_edge_aux e p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1
    p.2.2.2.2 he

private lemma list_sublist_append_right
    {γ : Type*} (pre suffix : List γ) :
    suffix.Sublist (pre ++ suffix) := by
  induction pre with
  | nil =>
      exact List.Sublist.refl suffix
  | cons a pre ih =>
      exact List.Sublist.cons a ih

private lemma edgePath_nodup_aux
    {α β : Type*} {G : FiniteDirectedMultigraph α β} :
    ∀ (vs : List α) (es : List β),
      vs.length = es.length + 1 →
        (∀ x ∈ vs, x ∈ G.toGraph.vertexSet) →
          (∀ d ∈ es, d ∈ G.toGraph.edgeSet) →
            (es.zip (vs.zip vs.tail)).Forall
                (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) →
              ∃ q : EdgePath G,
                q.1.1.head? = vs.head? ∧
                q.1.1.getLast? = vs.getLast? ∧
                  List.Nodup q.1.2 ∧
                      (∀ d ∈ q.1.2, d ∈ es) ∧
                        q.1.2.Sublist es := by
  intro vs es
  induction es generalizing vs with
  | nil =>
      intro hlen hvmem hemem hsteps
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              refine
                ⟨edgePath_singleton (hvmem v (by simp)),
                  by simp [edgePath_singleton],
                  by simp [edgePath_singleton],
                  by simp [edgePath_singleton], ?_, ?_⟩
              · intro d hd
                simp [edgePath_singleton] at hd
              · exact List.Sublist.slnil
          | cons w ws =>
              simp at hlen
  | cons d ds ih =>
      intro hlen hvmem hemem hsteps
      cases vs with
      | nil =>
          simp at hlen
      | cons v vs =>
          cases vs with
          | nil =>
              simp at hlen
          | cons w ws =>
              have hlen' : (w :: ws).length = ds.length + 1 := by
                simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hlen
              have hvmem' :
                  ∀ x ∈ w :: ws, x ∈ G.toGraph.vertexSet := by
                intro x hx
                apply hvmem x
                exact List.mem_cons_of_mem v hx
              have hemem' :
                  ∀ d' ∈ ds, d' ∈ G.toGraph.edgeSet := by
                intro d' hd'
                apply hemem d'
                exact List.mem_cons_of_mem d hd'
              have hsteps' :
                  (ds.zip ((w :: ws).zip (w :: ws).tail)).Forall
                    (fun step => G.toGraph.IsLink step.1 step.2.1 step.2.2) := by
                exact list_forall_tail
                  (p := fun step : β × (α × α) =>
                    G.toGraph.IsLink step.1 step.2.1 step.2.2)
                  (a := (d, (v, w))) hsteps
              have hlink : G.toGraph.IsLink d v w := by
                exact list_forall_head
                  (p := fun step : β × (α × α) =>
                    G.toGraph.IsLink step.1 step.2.1 step.2.2)
                  (a := (d, (v, w))) hsteps
              obtain ⟨t, ht_head, ht_last, ht_nodup, ht_mem, ht_sub⟩ :=
                ih (vs := w :: ws) hlen' hvmem' hemem' hsteps'
              by_cases hd_absent : d ∉ t.1.2
              · obtain ⟨q, hq_head, hq_last, hq_edges⟩ :=
                  edgePath_prepend t ht_head hlink
                refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
                · simpa using hq_head
                · simpa only [List.getLast?_cons_cons] using hq_last.trans ht_last
                · rw [hq_edges]
                  exact List.Nodup.cons hd_absent ht_nodup
                · intro d' hd'
                  rw [hq_edges] at hd'
                  simp only [List.mem_cons] at hd'
                  rcases hd' with rfl | hd'
                  · simp
                  · exact List.mem_cons_of_mem d (ht_mem d' hd')
                · rw [hq_edges]
                  exact List.Sublist.cons_cons d ht_sub
              · have hd_mem : d ∈ t.1.2 := by
                  by_contra h
                  exact hd_absent h
                obtain ⟨a, b, r, pre, hab, hr_head, hr_last, hdecomp⟩ :=
                  edgePath_split_edge t d hd_mem
                have hwhole :
                    List.Nodup (pre ++ [d] ++ r.1.2) := by
                  simpa [hdecomp] using ht_nodup
                have her : List.Nodup (d :: r.1.2) := by
                  apply List.Nodup.of_append_right
                  simpa [List.append_assoc] using hwhole
                have hr_nodup : List.Nodup r.1.2 :=
                  List.Nodup.of_cons her
                have hedge_mem_r :
                    ∀ d' ∈ r.1.2, d' ∈ ds := by
                  intro d' hd'
                  exact ht_mem d' (by
                    rw [hdecomp]
                    simp only [List.mem_append, List.mem_cons]
                    exact Or.inr hd')
                have hr_sub_t : r.1.2.Sublist t.1.2 := by
                  rw [hdecomp]
                  exact list_sublist_append_right (pre ++ [d]) r.1.2
                have hr_sub_ds : r.1.2.Sublist ds :=
                  hr_sub_t.trans ht_sub
                rcases hlink.eq_and_eq_or_eq_and_eq hab with
                  ⟨hva, hwb⟩ | ⟨hvb, hwa⟩
                · have hr_head' : r.1.1.head? = some w := by
                    simpa [hwb] using hr_head
                  obtain ⟨q, hq_head, hq_last, hq_edges⟩ :=
                    edgePath_prepend r hr_head' hlink
                  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
                  · simpa using hq_head
                  · simpa only [List.getLast?_cons_cons] using
                      hq_last.trans (hr_last.trans ht_last)
                  · rw [hq_edges]
                    exact her
                  · intro d' hd'
                    rw [hq_edges] at hd'
                    simp only [List.mem_cons] at hd'
                    rcases hd' with rfl | hd'
                    · simp
                    · exact List.mem_cons_of_mem d (hedge_mem_r d' hd')
                  · rw [hq_edges]
                    exact List.Sublist.cons_cons d hr_sub_ds
                · have hr_head' : r.1.1.head? = some v := by
                    simpa [hvb] using hr_head
                  refine ⟨r, ?_, ?_, hr_nodup, ?_, ?_⟩
                  · exact hr_head'
                  · exact hr_last.trans ht_last
                  · intro d' hd'
                    exact List.mem_cons_of_mem d (hedge_mem_r d' hd')
                  · exact List.Sublist.cons d hr_sub_ds

private lemma edgePath_shorter_of_duplicate
    {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (p : EdgePath G) {e : β} {i j : Fin p.1.2.length}
    (hij : i < j) (hei : e = p.1.2.get i) (hej : e = p.1.2.get j) :
    ∃ q : EdgePath G,
      q.1.1.head? = p.1.1.head? ∧
        q.1.1.getLast? = p.1.1.getLast? ∧
          List.Nodup q.1.2 ∧
            (∀ d ∈ q.1.2, d ∈ p.1.2) ∧
                q.1.2.Sublist p.1.2 ∧
                q.1.2.length < p.1.2.length := by
  have hdup : p.1.2.Duplicate e :=
    (List.duplicate_iff_exists_distinct_get).2 ⟨i, j, hij, hei, hej⟩
  obtain ⟨q, hhead, hlast, hnodup, hmem, hsub⟩ :=
    edgePath_nodup_aux p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hle : q.1.2.length ≤ p.1.2.length := hsub.length_le
  have hne : ¬q.1.2.length = p.1.2.length := by
    intro heq
    have hlists : q.1.2 = p.1.2 := hsub.eq_of_length heq
    apply hdup.not_nodup
    rw [← hlists]
    exact hnodup
  refine ⟨q, hhead, hlast, hnodup, hmem, hsub, ?_⟩
  exact Nat.lt_of_le_of_ne hle hne

/--
# lean-constellation target

For every finite directed multigraph G and every canonical `EdgePath` P in G, there exists a
canonical `EdgePath` Q in G such that:

1. Q has the same initial (head/start) vertex and the same terminal (last/end) vertex as P,
including when the two endpoints coincide.
2. The list of global edge labels traversed by Q is `List.Nodup`.
3. The canonical finite global-label support of Q is contained in that of P: `pathEdgeSet Q ⊆
pathEdgeSet P`.

The conclusion remains in the canonical orientation-agnostic `Graph.IsLink` path carrier, so global
edge-label identity is preserved, including for loops and parallel edge labels; no simplicity,
connectivity, or other additional hypotheses are assumed.
-/
theorem exists_edgePath_nodup_subset
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (P : EdgePath G) :
    ∃ Q : EdgePath G,
      Q.1.1.head? = P.1.1.head? ∧
        Q.1.1.getLast? = P.1.1.getLast? ∧
            List.Nodup Q.1.2 ∧
            pathEdgeSet Q ⊆ pathEdgeSet P := by
  classical
  let admissible : EdgePath G → Prop := fun S =>
    S.1.1.head? = P.1.1.head? ∧
      S.1.1.getLast? = P.1.1.getLast? ∧
        pathEdgeSet S ⊆ pathEdgeSet P
  have hP_admissible : admissible P := by
    dsimp [admissible]
    exact ⟨rfl, rfl, by intro d hd; exact hd⟩
  have hlengths :
      ∃ n : ℕ, ∃ S : EdgePath G, admissible S ∧ S.1.2.length = n := by
    exact ⟨P.1.2.length, P, hP_admissible, rfl⟩
  let n : ℕ := Nat.find hlengths
  have hmin_exists :
      ∃ Q : EdgePath G, admissible Q ∧ Q.1.2.length = n := by
    simpa [n] using (Nat.find_spec hlengths)
  obtain ⟨Q, hQ_admissible, hQ_length⟩ := hmin_exists
  have hmin : ∀ S : EdgePath G, admissible S → n ≤ S.1.2.length := by
    intro S hS
    simpa [n] using (Nat.find_min' hlengths ⟨S, hS, rfl⟩)
  by_cases hnodup : List.Nodup Q.1.2
  · exact ⟨Q, hQ_admissible.1, hQ_admissible.2.1, hnodup,
      hQ_admissible.2.2⟩
  · obtain ⟨e, hdup⟩ :=
      (List.exists_duplicate_iff_not_nodup).2 hnodup
    obtain ⟨i, j, hij, hei, hej⟩ :=
      (List.duplicate_iff_exists_distinct_get).1 hdup
    obtain ⟨R, hR_head, hR_last, hR_nodup, hR_mem, hR_sub, hR_short⟩ :=
      edgePath_shorter_of_duplicate Q hij hei hej
    have hR_support : pathEdgeSet R ⊆ pathEdgeSet P := by
      intro d hd
      have hdR : d ∈ R.1.2 := by
        simpa [pathEdgeSet] using hd
      have hdQ : d ∈ Q.1.2 := hR_mem d hdR
      have hdQ_support : d ∈ pathEdgeSet Q := by
        simpa [pathEdgeSet] using hdQ
      exact hQ_admissible.2.2 hdQ_support
    have hR_admissible : admissible R := by
      exact ⟨hR_head.trans hQ_admissible.1,
        hR_last.trans hQ_admissible.2.1, hR_support⟩
    have hR_min : n ≤ R.1.2.length := hmin R hR_admissible
    have hR_lt_n : R.1.2.length < n := by
      rw [hQ_length] at hR_short
      exact hR_short
    exact False.elim ((Nat.not_le_of_lt hR_lt_n) hR_min)
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_edge_disjoint_paths_of_no_oneEdgeCut_with_nodup -/
section
-- lean-constellation: managed-imports-begin








-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph, let u be a vertex of G, and set H := deleteVertex G u
exactly. Assume IsTwoEdgeConnected G. Let eₓ and eₓ′ be distinct global edge labels in incidentEdges
G u, and let x and x′ be vertices of H such that the underlying symmetric Graph.IsLink relation
links eₓ to u and x and links eₓ′ to u and x′; x and x′ are allowed to coincide. Assume explicitly
that x and x′ are reachable in H by a witness R : EdgePath H whose first vertex is x and whose last
vertex is x′. Also assume ¬ IsOneEdgeCut H, meaning that there do not exist nonempty disjoint vertex
sets A and B partitioning the vertex set of H and an edge e with cutEdges H A B = {e}; in
particular, a zero-edge cut is not treated as a singleton cut. Then there exist EdgePaths P and P′
over exactly H such that P starts at x and ends at x′, P′ starts at x and ends at x′, and
EdgeDisjoint P P′ holds for their global edge-label supports. Moreover, the global edge-label list
components `P.1.2` and `P′.1.2` are each `List.Nodup`. The paths retain the committed
orientation-agnostic multigraph semantics, including loops and parallel edge labels, and the
conclusion remains valid when x = x′; no additional connectivity predicate, simplicity, flow,
contraction, or SimpleGraph assumption is part of the statement.
-/
theorem exists_two_edge_disjoint_paths_of_no_oneEdgeCut_with_nodup
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G) :
    let H := deleteVertex G u
    ∀ (e₁ e₂ : β) (x x' : α),
      e₁ ≠ e₂ →
        e₁ ∈ incidentEdges G u →
          e₂ ∈ incidentEdges G u →
            x ∈ H.toGraph.vertexSet →
              x' ∈ H.toGraph.vertexSet →
                G.toGraph.IsLink e₁ u x →
                  G.toGraph.IsLink e₂ u x' →
                    ∀ (R : EdgePath H),
                      R.1.1.head? = some x →
                        R.1.1.getLast? = some x' →
                          (∀ e : β, ¬ IsOneEdgeCut H e) →
                            ∃ P P' : EdgePath H,
                              P.1.1.head? = some x ∧
                                P.1.1.getLast? = some x' ∧
                                  P'.1.1.head? = some x ∧
                                    P'.1.1.getLast? = some x' ∧
                                      EdgeDisjoint P P' ∧
                                          List.Nodup P.1.2 ∧
                                          List.Nodup P'.1.2 := by
  dsimp
  intro e₁ e₂ x x' he12 he₁ he₂ hx hx' hlink₁ hlink₂ R hR_start hR_end hno_cut
  obtain ⟨P, P', hP_start, hP_end, hP'_start, hP'_end, hdisj⟩ :=
    exists_two_edge_disjoint_paths_of_no_oneEdgeCut G u hG e₁ e₂ x x'
      he12 he₁ he₂ hx hx' hlink₁ hlink₂ R hR_start hR_end hno_cut
  obtain ⟨Q, hQ_start_P, hQ_end_P, hQ_nodup, hQ_subset⟩ :=
    exists_edgePath_nodup_subset (deleteVertex G u) P
  obtain ⟨Q', hQ'_start_P', hQ'_end_P', hQ'_nodup, hQ'_subset⟩ :=
    exists_edgePath_nodup_subset (deleteVertex G u) P'
  have hQ_start : Q.1.1.head? = some x :=
    hQ_start_P.trans hP_start
  have hQ_end : Q.1.1.getLast? = some x' :=
    hQ_end_P.trans hP_end
  have hQ'_start : Q'.1.1.head? = some x :=
    hQ'_start_P'.trans hP'_start
  have hQ'_end : Q'.1.1.getLast? = some x' :=
    hQ'_end_P'.trans hP'_end
  have hQ_disjoint : EdgeDisjoint Q Q' := by
    unfold EdgeDisjoint at hdisj ⊢
    rw [Finset.disjoint_left] at hdisj ⊢
    intro d hdQ hdQ'
    exact hdisj (hQ_subset hdQ) (hQ'_subset hdQ')
  exact ⟨Q, Q', hQ_start, hQ_end, hQ'_start, hQ'_end, hQ_disjoint,
    hQ_nodup, hQ'_nodup⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_root_edges_with_reachable_endpoints -/
section
-- lean-constellation: managed-imports-begin









-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a finite directed multigraph and let `u` be a vertex of `G`. Assume `IsTwoEdgeConnected
G`, `u ∈ G.toGraph.vertexSet`, and `1 < (G.toGraph.vertexSet).ncard`. Set `H := deleteVertex G u`
and assume explicitly the no-one-edge-cut condition `∀ d, ¬ IsOneEdgeCut H d`.

Equivalently, no edge label `d` is the unique edge in the cut between two nonempty disjoint parts of
a bipartition of the vertex set of `H`, with that cut expressed by the committed `cutEdges`
relation; a zero-edge cut is not treated as a singleton cut.

Then there exist distinct global edge labels `e₁` and `e₂` and vertices `x` and `x′` in
`H.toGraph.vertexSet` such that `e₁` and `e₂` belong to `incidentEdges G u`. In the underlying graph
of `G`, the symmetric `Graph.IsLink` relation records incidence of `e₁` between `u` and `x`, and of
`e₂` between `u` and `x′`; the endpoints may coincide, so `x = x′` is allowed. Moreover, there is an
edge-labelled path `R : EdgePath H` whose first vertex is `x` and whose last vertex is `x′`.

The conclusion uses the canonical orientation-agnostic `EdgePath` representation over the deleted
finite directed multigraph, retaining global edge labels and thereby preserving loops and parallel
edges.
-/
theorem exists_two_root_edges_with_reachable_endpoints
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hcard : 1 < (G.toGraph.vertexSet).ncard)
    (hno_cut : ∀ d, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    let H := deleteVertex G u
    ∃ (e₁ e₂ : β) (x x' : α) (R : EdgePath H),
      e₁ ≠ e₂ ∧
        e₁ ∈ incidentEdges G u ∧
          e₂ ∈ incidentEdges G u ∧
            G.toGraph.IsLink e₁ u x ∧
              G.toGraph.IsLink e₂ u x' ∧
                x ∈ H.toGraph.vertexSet ∧
                  x' ∈ H.toGraph.vertexSet ∧
                      R.1.1.head? = some x ∧
                      R.1.1.getLast? = some x' := by
  classical
  let H : FiniteDirectedMultigraph α β := deleteVertex G u
  change ∃ (e₁ e₂ : β) (x x' : α) (R : EdgePath H),
    e₁ ≠ e₂ ∧
      e₁ ∈ incidentEdges G u ∧
        e₂ ∈ incidentEdges G u ∧
          G.toGraph.IsLink e₁ u x ∧
            G.toGraph.IsLink e₂ u x' ∧
              x ∈ H.toGraph.vertexSet ∧
                x' ∈ H.toGraph.vertexSet ∧
                  R.1.1.head? = some x ∧
                    R.1.1.getLast? = some x'
  have concat_zip : ∀ (vs : List α) (es : List β) (ws : List α)
      (fs : List β),
      vs.length = es.length + 1 → ws.head? = vs.getLast? →
      (es ++ fs).zip ((vs ++ ws.tail).zip (vs ++ ws.tail).tail) =
        es.zip (vs.zip vs.tail) ++ fs.zip (ws.zip ws.tail) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro ws fs hlen hhead
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil =>
                cases ws with
                | nil => simp at hhead
                | cons w ws =>
                    simp at hhead
                    subst w
                    simp
            | cons v' vs => simp at hlen
    | cons e es ih =>
        intro ws fs hlen hhead
        cases vs with
        | nil => simp at hlen
        | cons v vs =>
            cases vs with
            | nil => simp at hlen
            | cons v' vs =>
                have hlen' : (v' :: vs).length = es.length + 1 := by
                  simp at hlen ⊢
                  omega
                have h := ih (vs := v' :: vs) ws fs hlen' hhead
                simpa [List.tail_cons] using congrArg
                  (fun z => (e, (v, v')) :: z) h
  have concat_exists : ∀ (p q : EdgePath H),
      p.1.1.getLast? = q.1.1.head? →
      ∃ r : EdgePath H,
        r.1.1 = p.1.1 ++ q.1.1.tail ∧
          r.1.2 = p.1.2 ++ q.1.2 ∧
            r.1.2.zip (r.1.1.zip r.1.1.tail) =
              p.1.2.zip (p.1.1.zip p.1.1.tail) ++
                q.1.2.zip (q.1.1.zip q.1.1.tail) ∧
              r.1.1.head? = p.1.1.head? ∧
                r.1.1.getLast? = q.1.1.getLast? := by
    intro p q hjoin
    rcases p with ⟨⟨vs, es⟩, hp⟩
    rcases q with ⟨⟨ws, fs⟩, hq⟩
    change vs.getLast? = ws.head? at hjoin
    have hplen : vs.length = es.length + 1 := hp.1
    have hzip := concat_zip vs es ws fs hplen hjoin.symm
    have hpath :
        (vs ++ ws.tail).length = (es ++ fs).length + 1 ∧
          (∀ v ∈ vs ++ ws.tail, v ∈ H.toGraph.vertexSet) ∧
            (∀ e ∈ es ++ fs, e ∈ H.toGraph.edgeSet) ∧
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                ((es ++ fs).zip
                  ((vs ++ ws.tail).zip (vs ++ ws.tail).tail)) := by
      constructor
      · have hlen := hp.1
        have hlen' := hq.1
        simp at hlen hlen' ⊢
        omega
      constructor
      · intro v hv
        simp only [List.mem_append] at hv
        cases hv with
        | inl hv => exact hp.2.1 v hv
        | inr hv => exact hq.2.1 v (List.mem_of_mem_tail hv)
      constructor
      · intro e he
        simp only [List.mem_append] at he
        cases he with
        | inl he => exact hp.2.2.1 e he
        | inr he => exact hq.2.2.1 e he
      · rw [hzip]
        simpa using And.intro hp.2.2.2 hq.2.2.2
    have hhead : (vs ++ ws.tail).head? = vs.head? := by
      cases vs with
      | nil => contradiction
      | cons v vs => simp
    have hlast : (vs ++ ws.tail).getLast? = ws.getLast? := by
      cases ws with
      | nil => simp at hq
      | cons w ws =>
          cases ws with
          | nil =>
              simp only [List.tail_cons, List.append_nil,
                List.getLast?_singleton] at hjoin ⊢
              exact hjoin
          | cons w' ws =>
              cases vs with
              | nil => contradiction
              | cons v vs =>
                  change ((v :: vs) ++ (w' :: ws)).getLast? =
                    (w' :: ws).getLast?
                  rw [List.getLast?_append]
                  simp [List.getLast?_cons]
    refine ⟨⟨(vs ++ ws.tail, es ++ fs), hpath⟩, rfl, rfl, hzip,
      hhead, hlast⟩
  have one_path : ∀ (a b : α) (e : β), H.toGraph.IsLink e a b →
      ∃ p : EdgePath H,
        p.1.1.head? = some a ∧ p.1.1.getLast? = some b := by
    intro a b e hlink
    refine ⟨⟨([a, b], [e]), ?_⟩, rfl, rfl⟩
    constructor
    · simp
    constructor
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hlink.left_mem
      · exact hlink.right_mem
    constructor
    · intro e' he'
      have heq : e' = e := by simpa using he'
      subst e'
      exact hlink.edge_mem
    · simpa
  have concat_endpoints : ∀ (p q : EdgePath H),
      p.1.1.getLast? = q.1.1.head? →
      ∃ r : EdgePath H,
        r.1.1.head? = p.1.1.head? ∧
          r.1.1.getLast? = q.1.1.getLast? := by
    intro p q hjoin
    rcases concat_exists p q hjoin with ⟨r, _, _, _, hs, he⟩
    exact ⟨r, hs, he⟩
  have hH_vertex : H.toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    change (G.toGraph.deleteVerts {u}).vertexSet =
      G.toGraph.vertexSet \ {u}
    exact Graph.vertexSet_deleteVerts G.toGraph {u}
  have hnonroot : ∃ v ∈ G.toGraph.vertexSet, v ≠ u := by
    rcases (Set.one_lt_ncard G.vertexSet_finite).1 hcard with
      ⟨a, ha, b, hb, hab⟩
    by_cases hau : a = u
    · refine ⟨b, hb, ?_⟩
      intro hbu
      apply hab
      rw [hau, hbu]
    · exact ⟨a, ha, hau⟩
  rcases hnonroot with ⟨v, hv, hvu⟩
  have hvH : v ∈ H.toGraph.vertexSet := by
    rw [hH_vertex]
    exact ⟨hv, by simp [hvu]⟩
  have huH : u ∉ H.toGraph.vertexSet := by
    rw [hH_vertex]
    simp
  have hH_sub : H.toGraph.vertexSet ⊆ G.toGraph.vertexSet := by
    rw [hH_vertex]
    exact Set.sdiff_subset
  let Reach : α → Prop := fun y =>
    ∃ p q : EdgePath H,
      p.1.1.head? = some v ∧
        p.1.1.getLast? = some y ∧
          q.1.1.head? = some y ∧
            q.1.1.getLast? = some v
  have reach_step : ∀ {a b : α} {e : β},
      Reach a → H.toGraph.IsLink e a b → Reach b := by
    intro a b e ha hlink
    rcases ha with ⟨p, q, hp_start, hp_end, hq_start, hq_end⟩
    rcases one_path a b e hlink with ⟨r, hr_start, hr_end⟩
    rcases concat_endpoints p r (hp_end.trans hr_start.symm) with
      ⟨p', hp'_start, hp'_end⟩
    rcases one_path b a e hlink.symm with ⟨s, hs_start, hs_end⟩
    rcases concat_endpoints s q (hs_end.trans hq_start.symm) with
      ⟨q', hq'_start, hq'_end⟩
    exact ⟨p', q', hp'_start.trans hp_start, hp'_end.trans hr_end,
      hq'_start.trans hs_start, hq'_end.trans hq_end⟩
  have hz : Reach v := by
    have hzero :
        ([v] : List α).length = ([] : List β).length + 1 ∧
          (∀ z ∈ ([v] : List α), z ∈ H.toGraph.vertexSet) ∧
            (∀ e ∈ ([] : List β), e ∈ H.toGraph.edgeSet) ∧
              List.Forall
                (fun step : β × (α × α) =>
                  H.toGraph.IsLink step.1 step.2.1 step.2.2)
                (([] : List β).zip
                  (([v] : List α).zip ([v] : List α).tail)) := by
      constructor
      · simp
      constructor
      · intro z hz'
        have hz'' : z = v := by simpa using hz'
        rw [hz'']
        exact hvH
      constructor
      · intro e he
        simp at he
      · simp
    exact ⟨⟨([v], []), hzero⟩, ⟨([v], []), hzero⟩,
      rfl, rfl, rfl, rfl⟩
  let C : Set α := {y | y ∈ H.toGraph.vertexSet ∧ Reach y}
  let D : Set α := G.toGraph.vertexSet \ C
  have hvC : v ∈ C := ⟨hvH, hz⟩
  have hC_sub : C ⊆ G.toGraph.vertexSet := by
    intro y hy
    exact hH_sub hy.1
  have huD : u ∈ D := by
    refine ⟨hu, ?_⟩
    intro huC
    exact huH huC.1
  have hCD_disjoint : Disjoint C D := by
    refine Set.disjoint_left.2 ?_
    intro y hyC hyD
    exact hyD.2 hyC
  have hCD_union : C ∪ D = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro y hy
      rcases hy with hyC | hyD
      · exact hC_sub hyC
      · exact hyD.1
    · intro y hy
      by_cases hyC : y ∈ C
      · exact Or.inl hyC
      · exact Or.inr ⟨hy, hyC⟩
  have hcut_card : 2 ≤ (cutEdges G C D).ncard := by
    exact hG C D ⟨v, hvC⟩ ⟨u, huD⟩ hCD_disjoint hCD_union
  have hcut_finite : (cutEdges G C D).Finite := by
    apply Set.Finite.subset G.edgeSet_finite
    intro e he
    change ∃ a b, G.toGraph.IsLink e a b ∧ a ∈ C ∧ b ∈ D at he
    rcases he with ⟨a, b, hlink, ha, hb⟩
    exact hlink.edge_mem
  have hcut_one_lt : 1 < (cutEdges G C D).ncard :=
    lt_of_lt_of_le (by decide) hcut_card
  rcases (Set.one_lt_ncard hcut_finite).1 hcut_one_lt with
    ⟨e₁, he₁, e₂, he₂, he_ne⟩
  change ∃ a b, G.toGraph.IsLink e₁ a b ∧ a ∈ C ∧ b ∈ D at he₁
  change ∃ a b, G.toGraph.IsLink e₂ a b ∧ a ∈ C ∧ b ∈ D at he₂
  rcases he₁ with ⟨x, y, hxy, hxC, hyD⟩
  rcases he₂ with ⟨x', y', hxy', hx'C, hy'D⟩
  have hy_eq : y = u := by
    by_contra hy_ne
    have hyH : y ∈ H.toGraph.vertexSet := by
      rw [hH_vertex]
      exact ⟨hyD.1, by simp [hy_ne]⟩
    have hxyH : H.toGraph.IsLink e₁ x y := by
      change (G.toGraph.deleteVerts {u}).IsLink e₁ x y
      rw [Graph.deleteVerts_isLink]
      have hx_ne : x ≠ u := by
        intro hxu
        apply huH
        simpa [hxu] using hxC.1
      exact ⟨hxy, by simp [hx_ne], by simp [hy_ne]⟩
    have hyC : y ∈ C := ⟨hyH, reach_step hxC.2 hxyH⟩
    exact hyD.2 hyC
  have hy'_eq : y' = u := by
    by_contra hy_ne
    have hyH : y' ∈ H.toGraph.vertexSet := by
      rw [hH_vertex]
      exact ⟨hy'D.1, by simp [hy_ne]⟩
    have hxyH : H.toGraph.IsLink e₂ x' y' := by
      change (G.toGraph.deleteVerts {u}).IsLink e₂ x' y'
      rw [Graph.deleteVerts_isLink]
      have hx_ne : x' ≠ u := by
        intro hxu
        apply huH
        simpa [hxu] using hx'C.1
      exact ⟨hxy', by simp [hx_ne], by simp [hy_ne]⟩
    have hyC : y' ∈ C := ⟨hyH, reach_step hx'C.2 hxyH⟩
    exact hy'D.2 hyC
  have hroot : G.toGraph.IsLink e₁ u x := by
    rw [hy_eq] at hxy
    exact hxy.symm
  have hroot' : G.toGraph.IsLink e₂ u x' := by
    rw [hy'_eq] at hxy'
    exact hxy'.symm
  have he₁_inc : e₁ ∈ incidentEdges G u := by
    change e₁ ∈ G.toGraph.incidenceSet u
    rw [Graph.mem_incidenceSet]
    rw [hy_eq] at hxy
    exact hxy.inc_right
  have he₂_inc : e₂ ∈ incidentEdges G u := by
    change e₂ ∈ G.toGraph.incidenceSet u
    rw [Graph.mem_incidenceSet]
    rw [hy'_eq] at hxy'
    exact hxy'.inc_right
  rcases hxC with ⟨hxH, hxReach⟩
  rcases hx'C with ⟨hx'H, hx'Reach⟩
  rcases hxReach with ⟨p, q, hp_start, hp_end, hq_start, hq_end⟩
  rcases hx'Reach with ⟨p', q', hp'_start, hp'_end, hq'_start,
    hq'_end⟩
  rcases concat_endpoints q p' (hq_end.trans hp'_start.symm) with
    ⟨R₀, hR₀_start, hR₀_end⟩
  have hnoH : ∀ d, ¬ IsOneEdgeCut H d := by
    simpa [H] using hno_cut
  rcases exists_two_edge_disjoint_paths_of_reachable_no_oneEdgeCut
      H x x' hxH hx'H R₀
      (hR₀_start.trans hq_start)
      (hR₀_end.trans hp'_end) hnoH with
    ⟨R, R', hR_start, hR_end, hR'_start, hR'_end, hdisj⟩
  exact ⟨e₁, e₂, x, x', R, he_ne, he₁_inc, he₂_inc, hroot, hroot',
    hxH, hx'H, hR_start, hR_end⟩
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_root_edges_with_path_of_no_oneEdgeCut -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a finite directed multigraph and let `u` be a vertex of `G`. Assume `IsTwoEdgeConnected
G`, `u ∈ G.toGraph.vertexSet`, and `1 < (G.toGraph.vertexSet).ncard`. Set `H := deleteVertex G u`
and assume explicitly the no-one-edge-cut condition `∀ d, ¬ IsOneEdgeCut H d`.

Equivalently, no edge label `d` is the unique edge in the cut between two nonempty disjoint parts of
a bipartition of the vertex set of `H`, with that cut expressed by the committed `cutEdges`
relation; a zero-edge cut is not treated as a singleton cut.

Then there exist distinct global edge labels `e₁` and `e₂` and vertices `x` and `x′` in
`H.toGraph.vertexSet` such that `e₁` and `e₂` belong to `incidentEdges G u`. In the underlying graph
of `G`, the symmetric `Graph.IsLink` relation records incidence of `e₁` between `u` and `x`, and of
`e₂` between `u` and `x′`; the endpoints may coincide, so `x = x′` is allowed. Moreover, there is an
edge-labelled path `R : EdgePath H` whose first vertex is `x` and whose last vertex is `x′`.

The conclusion uses the canonical orientation-agnostic `EdgePath` representation over the deleted
finite directed multigraph, retaining global edge labels and thereby preserving loops and parallel
edges.
-/
theorem exists_two_root_edges_with_path_of_no_oneEdgeCut
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hcard : 1 < (G.toGraph.vertexSet).ncard)
    (hno_cut : ∀ d, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    let H := deleteVertex G u
    ∃ (e₁ e₂ : β) (x x' : α) (R : EdgePath H),
      e₁ ≠ e₂ ∧
        e₁ ∈ incidentEdges G u ∧
          e₂ ∈ incidentEdges G u ∧
            G.toGraph.IsLink e₁ u x ∧
              G.toGraph.IsLink e₂ u x' ∧
                x ∈ H.toGraph.vertexSet ∧
                  x' ∈ H.toGraph.vertexSet ∧
                      R.1.1.head? = some x ∧
                      R.1.1.getLast? = some x' := by
  exact exists_two_root_edges_with_reachable_endpoints G u hG hu hcard hno_cut
end

/- Module SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel.EdgeDisjointPaths
-/
end

/- Module SeymourSixFlow.Main.GraphModel.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GraphModel
-/
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GroupFlows.AbelianGroupFlows
-/
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsAFlow -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let A be an additive commutative
group (AddCommGroup A), and let f : β → A be a function on the global edge type of G.

Then IsAFlow G f holds if and only if Kirchhoff conservation holds at every vertex: for every v : α,
Finset.sum of f over Set.Finite.toFinset (finite_outStar G v) equals Finset.sum of f over
Set.Finite.toFinset (finite_inStar G v). The two index sets are the provider out-star outStar G v
(the source δ⁺(v)) and in-star inStar G v (the source δ⁻(v)), converted from finite sets to Finsets
by Set.Finite.toFinset using the finiteness witnesses finite_outStar G v and finite_inStar G v. No
extra connectivity hypothesis is imposed.

Zero values of f are allowed. This predicate does not include the nowhere-zero condition, does not
mention k-flow, and does not introduce a new incidence representation.
-/
noncomputable def IsAFlow {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) : Prop :=
  ∀ v : α,
    Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f =
      Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsKFlow -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let k be a natural number, and
let f : β → ℤ be a function on the global edge type of G, where ℤ is an additive commutative group
via Int.instAddCommGroup.

Then IsKFlow G k f holds if and only if f is a ℤ-flow, meaning IsAFlow G f, and the values of f on
the edge set of G lie in {0, ±1, …, ±(k-1)}. Equivalently, for every e ∈ G.toGraph.edgeSet one has
|f e| ≤ k-1 (using abs), which by abs_le is the same as -(k-1) ≤ f e ≤ k-1. Zero values of f are
allowed.

Kirchhoff conservation is consumed from committed IsAFlow at A = ℤ and is not restated by a separate
incidence sum. This predicate does not require the nowhere-zero condition, does not use a strict
bound 0 < |f e| < k, and does not encode Tutte's |A|=k conversion.
-/
noncomputable def IsKFlow {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (k : ℕ) (f : β → ℤ) : Prop :=
  IsAFlow G f ∧ ∀ e ∈ G.toGraph.edgeSet, |f e| ≤ (k : ℤ) - 1
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsNowhereZero -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let A be an additive commutative
group (AddCommGroup A), and let f : β → A be a function on the global edge type of G.

Then IsNowhereZero G f holds if and only if 0 does not lie in the image of f on the edge set of G: 0
∉ Set.image f G.toGraph.edgeSet, where G.toGraph.edgeSet is the source edge set E. Equivalently, for
every e ∈ G.toGraph.edgeSet one has f e ≠ 0.

This predicate does not require Kirchhoff conservation.
-/
def IsNowhereZero {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) : Prop :=
  (0 : A) ∉ Set.image f G.toGraph.edgeSet
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseEdge -/
section
-- lean-constellation: managed-imports-begin


-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let e : β be an edge label;
DecidableEq β may be required for the pointwise comparison of edge labels.

Then reverseEdge G e is the FiniteDirectedMultigraph α β whose underlying Graph is copied from G:
(reverseEdge G e).toGraph = G.toGraph, so vertexSet and edgeSet are identical to those of G, and
vertexSet_finite and edgeSet_finite are copied from G. The source and target maps agree with those
of G except at the chosen edge: the source of e in reverseEdge G e is G.target e and the target of e
is G.source e, while for every e' ≠ e the source and target equal those of G. The field
isLink_source_target of reverseEdge G e holds by undirected Graph.IsLink symmetry
(Graph.IsLink.symm): G.toGraph.IsLink e (G.source e) (G.target e) implies G.toGraph.IsLink e
(G.target e) (G.source e). No new incidence representation is introduced.

This construction is only the reversed digraph. It does not negate flow values and does not include
preservation of A-flow, nowhere-zero, or k-flow.
-/
def reverseEdge {α β : Type*} [DecidableEq β]
    (G : FiniteDirectedMultigraph α β) (e : β) :
    FiniteDirectedMultigraph α β where
  toGraph := G.toGraph
  source := fun e' ↦ if e' = e then G.target e else G.source e'
  target := fun e' ↦ if e' = e then G.source e else G.target e'
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite
  isLink_source_target := by
    intro e' he'
    split_ifs with h
    · subst h
      exact Graph.IsLink.symm (G.isLink_source_target e' he')
    · exact G.isLink_source_target e' he'
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.support -/
section
-- lean-constellation: managed-imports-begin


-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let β and A be types, with A equipped with a zero, and let f : β → A be a function on the global
edge type.

Then support f is Function.support f, the set of points of β at which f is nonzero: { e : β | f e ≠
0 }. This matches the paper's operator supp.

The definition is a thin wrapper of Function.support. It does not intersect with a graph edge set
and does not require conservation of values at vertices.
-/
def support {β A : Type*} [Zero A] (f : β → A) : Set β :=
  Function.support f
end

/- Module SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GroupFlows.AbelianGroupFlows
-/
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GroupFlows.FlowExtension
-/
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Defs.flow_divergence -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a type A with an AddCommGroup structure, a finite directed multigraph G :
FiniteDirectedMultigraph α β, a global edge-label function f : β → A, and a vertex v : α, define
flow_divergence G f v to be the additive difference between the outgoing and incoming finite
edge-label sums:

Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f − Finset.sum (Set.Finite.toFinset
(finite_inStar G v)) f.

Thus the definition uses the existing global β carrier, outStar and inStar, and their committed
finiteness witnesses; it introduces no quotient, path, alternate graph, alternate edge type, or
flow-extension consumer.
-/
noncomputable def flow_divergence {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (v : α) : A :=
  Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f -
    Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.isAFlow_iff_flow_divergence_eq_zero -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For any types α, β, and A, an AddCommGroup A, a finite directed multigraph G :
FiniteDirectedMultigraph α β, and a global edge-label function f : β → A, IsAFlow G f holds if and
only if, for every vertex v : α, flow_divergence G f v = 0. This is the exact vanishing-divergence
bridge for the committed finite outgoing-star and incoming-star sums; it is a private helper and
asserts no quotient, extension construction, path, connectivity, nonzero, cardinality, or new public
interface.
-/
theorem isAFlow_iff_flow_divergence_eq_zero {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) :
    IsAFlow G f ↔ ∀ v : α, flow_divergence G f v = 0 := by
  constructor
  · intro h v
    change
      Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f -
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f = 0
    exact sub_eq_zero.mpr (h v)
  · intro h v
    exact sub_eq_zero.mp (h v)
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.exists_balanced_flow_extension -/
section
-- lean-constellation: managed-imports-begin













-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For any types α, β, and A, an AddCommGroup A, a finite directed multigraph G :
FiniteDirectedMultigraph α β, an arbitrary set S : Set β of global edge labels, and a function f : β
→ A, if IsAFlow (contractEdgeSet G S) f holds, then there exists a function g : β → A such that g
agrees with f on every original edge label outside S (that is, for every e ∈ G.toGraph.edgeSet \ S,
g e = f e) and, for every vertex v : α, flow_divergence G g v = 0. This private theorem is the
balanced-coordinate extension for the arbitrary contraction; it introduces no alternate graph or
edge carrier, quotient API, path, connectivity, induction, nonzero, or cardinality conclusion.
-/
theorem exists_balanced_flow_extension {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (S : Set β) (f : β → A)
    (hf : IsAFlow (contractEdgeSet G S) f) :
    ∃ g : β → A,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        (∀ v : α, flow_divergence G g v = 0) := by
  classical
  have sum_update (s : Finset β) (e : β) (a : A) :
      Finset.sum s (Function.update (0 : β → A) e a) =
        if e ∈ s then a else 0 := by
    by_cases he : e ∈ s
    · have hsum :
          Finset.sum (s.erase e) (Function.update (0 : β → A) e a) +
              Function.update (0 : β → A) e a e =
            Finset.sum s (Function.update (0 : β → A) e a) :=
        Finset.sum_erase_add s (Function.update (0 : β → A) e a) he
      have hzero :
          Finset.sum (s.erase e) (Function.update (0 : β → A) e a) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
        simp [hxe]
      rw [← hsum, hzero]
      simp [he]
    · simp only [if_neg he]
      apply Finset.sum_eq_zero
      intro x hx
      have hxe : x ≠ e := by
        intro hxe
        apply he
        simpa [hxe] using hx
      simp [hxe]
  have div_update (e : β) (a : A) (he : e ∈ G.toGraph.edgeSet) (x : α) :
      flow_divergence G (Function.update (0 : β → A) e a) x =
        (if G.source e = x then a else 0) -
          (if G.target e = x then a else 0) := by
    rw [flow_divergence, sum_update, sum_update]
    simp only [Set.Finite.mem_toFinset]
    rw [mem_outStar, mem_inStar]
    simp [he]
  let V : Finset α := G.vertexSet_finite.toFinset
  let E : Finset β := G.edgeSet_finite.toFinset
  let f0 : β → A := fun e => if e ∈ S then 0 else f e
  let d : α → A := fun v => flow_divergence G f0 v
  have sum_source_filter (F : Finset α) :
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.source e = v)) f0) =
        Finset.sum E (fun e => if G.source e ∈ F then f0 e else 0) := by
    calc
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.source e = v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum E (fun e => if G.source e = v then f0 e else 0)) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_filter]
      _ = Finset.sum E (fun e =>
          Finset.sum F (fun v => if G.source e = v then f0 e else 0)) := by
        rw [Finset.sum_comm]
      _ = Finset.sum E (fun e => if G.source e ∈ F then f0 e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hsource : G.source e ∈ F
        · simp [hsource]
        · simp [hsource]
  have sum_target_filter (F : Finset α) :
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.target e = v)) f0) =
        Finset.sum E (fun e => if G.target e ∈ F then f0 e else 0) := by
    calc
      Finset.sum F (fun v =>
          Finset.sum (E.filter (fun e => G.target e = v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum E (fun e => if G.target e = v then f0 e else 0)) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_filter]
      _ = Finset.sum E (fun e =>
          Finset.sum F (fun v => if G.target e = v then f0 e else 0)) := by
        rw [Finset.sum_comm]
      _ = Finset.sum E (fun e => if G.target e ∈ F then f0 e else 0) := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases htarget : G.target e ∈ F
        · simp [htarget]
        · simp [htarget]
  have out_star_filter (v : α) :
      Set.Finite.toFinset (finite_outStar G v) =
        E.filter (fun e => G.source e = v) := by
    ext e
    simp [E, mem_outStar]
  have in_star_filter (v : α) :
      Set.Finite.toFinset (finite_inStar G v) =
        E.filter (fun e => G.target e = v) := by
    ext e
    simp [E, mem_inStar]
  have contracted_out_sum (x : α) :
      Finset.sum
          (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G S) (identifyEndsMap G S x))) f =
        Finset.sum E (fun e =>
          if identifyEndsMap G S (G.source e) = identifyEndsMap G S x then
            f0 e else 0) := by
    have hfin :
        Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G S) (identifyEndsMap G S x)) =
          E.filter (fun e =>
            e ∉ S ∧ identifyEndsMap G S (G.source e) = identifyEndsMap G S x) := by
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      rw [mem_outStar]
      simp only [E, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨heC, heq⟩
        have heGS := (contractEdgeSet_edge_mem_iff G S e).mp heC
        exact ⟨heGS.1, heGS.2, heq⟩
      · rintro ⟨heG, heS, heq⟩
        have hlink :=
          contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
        exact ⟨hlink.edge_mem, heq⟩
    rw [hfin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases heS : e ∈ S
    · simp [f0, heS]
    · simp [f0, heS]
  have contracted_in_sum (x : α) :
      Finset.sum
          (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G S) (identifyEndsMap G S x))) f =
        Finset.sum E (fun e =>
          if identifyEndsMap G S (G.target e) = identifyEndsMap G S x then
            f0 e else 0) := by
    have hfin :
        Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G S) (identifyEndsMap G S x)) =
          E.filter (fun e =>
            e ∉ S ∧ identifyEndsMap G S (G.target e) = identifyEndsMap G S x) := by
      ext e
      simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
      rw [mem_inStar]
      simp only [E, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨heC, heq⟩
        have heGS := (contractEdgeSet_edge_mem_iff G S e).mp heC
        exact ⟨heGS.1, heGS.2, heq⟩
      · rintro ⟨heG, heS, heq⟩
        have hlink :=
          contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
        exact ⟨hlink.edge_mem, heq⟩
    rw [hfin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases heS : e ∈ S
    · simp [f0, heS]
    · simp [f0, heS]
  have fiber_balance (x : α) :
      Finset.sum
          (V.filter (fun v =>
            identifyEndsMap G S v = identifyEndsMap G S x)) d = 0 := by
    let F : Finset α :=
      V.filter (fun v =>
        identifyEndsMap G S v = identifyEndsMap G S x)
    change Finset.sum F d = 0
    have hfdiv :
        flow_divergence (contractEdgeSet G S) f
            (identifyEndsMap G S x) = 0 :=
      (isAFlow_iff_flow_divergence_eq_zero
        (contractEdgeSet G S) f).mp hf
        (identifyEndsMap G S x)
    have hsource_mem (e : β) (he : e ∈ E) :
        G.source e ∈ V := by
      have heG : e ∈ G.toGraph.edgeSet := by
        simpa [E] using he
      have hlink := G.isLink_source_target e heG
      have hv : G.source e ∈ G.toGraph.vertexSet := hlink.left_mem
      simpa [V] using hv
    have htarget_mem (e : β) (he : e ∈ E) :
        G.target e ∈ V := by
      have heG : e ∈ G.toGraph.edgeSet := by
        simpa [E] using he
      have hlink := G.isLink_source_target e heG
      have hv : G.target e ∈ G.toGraph.vertexSet := hlink.right_mem
      simpa [V] using hv
    have hsource_fiber (e : β) (he : e ∈ E) :
        G.source e ∈ F ↔
          identifyEndsMap G S (G.source e) = identifyEndsMap G S x := by
      have hv := hsource_mem e he
      simp only [F, Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hv, h⟩
    have htarget_fiber (e : β) (he : e ∈ E) :
        G.target e ∈ F ↔
          identifyEndsMap G S (G.target e) = identifyEndsMap G S x := by
      have hv := htarget_mem e he
      simp only [F, Finset.mem_filter]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨hv, h⟩
    have hsource_eq :
        Finset.sum E (fun e =>
          if G.source e ∈ F then f0 e else 0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.source e) = identifyEndsMap G S x
            then f0 e else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hsource : G.source e ∈ F
      · have hmap := (hsource_fiber e he).mp hsource
        simp [hsource, hmap]
      · have hmap :
            identifyEndsMap G S (G.source e) ≠ identifyEndsMap G S x := by
          intro hmap
          exact hsource ((hsource_fiber e he).mpr hmap)
        simp [hsource, hmap]
    have htarget_eq :
        Finset.sum E (fun e =>
          if G.target e ∈ F then f0 e else 0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.target e) = identifyEndsMap G S x
            then f0 e else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases htarget : G.target e ∈ F
      · have hmap := (htarget_fiber e he).mp htarget
        simp [htarget, hmap]
      · have hmap :
            identifyEndsMap G S (G.target e) ≠ identifyEndsMap G S x := by
          intro hmap
          exact htarget ((htarget_fiber e he).mpr hmap)
        simp [htarget, hmap]
    have hout :
        Finset.sum F (fun v =>
          Finset.sum
            (Set.Finite.toFinset (finite_outStar G v)) f0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.source e) = identifyEndsMap G S x
            then f0 e else 0) := by
      rw [show Finset.sum F (fun v =>
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum (E.filter (fun e => G.source e = v)) f0) by
          apply Finset.sum_congr rfl
          intro v hv
          rw [out_star_filter v]]
      rw [sum_source_filter F, hsource_eq]
    have hin :
        Finset.sum F (fun v =>
          Finset.sum
            (Set.Finite.toFinset (finite_inStar G v)) f0) =
          Finset.sum E (fun e =>
            if identifyEndsMap G S (G.target e) = identifyEndsMap G S x
            then f0 e else 0) := by
      rw [show Finset.sum F (fun v =>
        Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f0) =
          Finset.sum F (fun v =>
            Finset.sum (E.filter (fun e => G.target e = v)) f0) by
          apply Finset.sum_congr rfl
          intro v hv
          rw [in_star_filter v]]
      rw [sum_target_filter F, htarget_eq]
    change Finset.sum F (fun v =>
      Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f0 -
        Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f0) = 0
    rw [Finset.sum_sub_distrib, hout, hin]
    rw [← contracted_out_sum x, ← contracted_in_sum x]
    simpa [flow_divergence] using hfdiv
  have div_add (p q : β → A) (v : α) :
      flow_divergence G (fun e => p e + q e) v =
        flow_divergence G p v + flow_divergence G q v := by
    simp only [flow_divergence, Finset.sum_add_distrib]
    exact (sub_add_sub_comm _ _ _ _).symm
  let edge_rel : Finset β → α → α → Prop := fun U u v =>
    ∃ e ∈ U, G.toGraph.IsLink e u v
  have edge_rel_insert_iff (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) (x y : α) :
      edge_rel (insert e U) x y ↔
        edge_rel U x y ∨
          (x = G.source e ∧ y = G.target e) ∨
          (x = G.target e ∧ y = G.source e) := by
    constructor
    · rintro ⟨e', he', hlink⟩
      simp only [Finset.mem_insert] at he'
      rcases he' with he'e | he'
      · subst e'
        rcases (G.isLink_source_target e heE).isLink_iff.mp hlink with
            ⟨hse, hte⟩ | ⟨hse, hte⟩
        · exact Or.inr (Or.inl ⟨hse.symm, hte.symm⟩)
        · exact Or.inr (Or.inr ⟨hte.symm, hse.symm⟩)
      · exact Or.inl ⟨e', he', hlink⟩
    · intro h
      rcases h with h | h | h
      · rcases h with ⟨e', he', hlink⟩
        exact ⟨e', Finset.mem_insert_of_mem he', hlink⟩
      · change ∃ e' ∈ insert e U, G.toGraph.IsLink e' x y
        refine ⟨e, Finset.mem_insert_self e U, ?_⟩
        exact (G.isLink_source_target e heE).isLink_iff.mpr
          (Or.inl ⟨h.1.symm, h.2.symm⟩)
      · change ∃ e' ∈ insert e U, G.toGraph.IsLink e' x y
        refine ⟨e, Finset.mem_insert_self e U, ?_⟩
        exact (G.isLink_source_target e heE).isLink_iff.mpr
          (Or.inr ⟨h.2.symm, h.1.symm⟩)
  have qrel_mono (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) {x y : α}
      (h : Relation.EqvGen (edge_rel U) x y) :
      Relation.EqvGen (edge_rel (insert e U)) x y := by
    induction h with
    | refl x =>
        exact Relation.EqvGen.refl x
    | rel x y hxy =>
        exact Relation.EqvGen.rel x y
          ((edge_rel_insert_iff U e heE x y).mpr (Or.inl hxy))
    | symm x y h ih =>
        exact Relation.EqvGen.symm x y ih
    | trans x y z h₁ h₂ ih₁ ih₂ =>
        exact Relation.EqvGen.trans x y z ih₁ ih₂
  have qrel_insert_iff (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) (x y : α) :
      Relation.EqvGen (edge_rel (insert e U)) x y ↔
        Relation.EqvGen (edge_rel U) x y ∨
          (Relation.EqvGen (edge_rel U) x (G.source e) ∧
            Relation.EqvGen (edge_rel U) (G.target e) y) ∨
          (Relation.EqvGen (edge_rel U) x (G.target e) ∧
            Relation.EqvGen (edge_rel U) (G.source e) y) := by
    let qU : α → α → Prop := Relation.EqvGen (edge_rel U)
    have hqU : Equivalence qU :=
      Relation.EqvGen.is_equivalence (r := edge_rel U)
    constructor
    · intro h
      induction h with
      | refl x =>
          exact Or.inl (Relation.EqvGen.refl x)
      | rel x y hxy =>
          rcases (edge_rel_insert_iff U e heE x y).mp hxy with
            hxy | hxy | hxy
          · exact Or.inl (Relation.EqvGen.rel x y hxy)
          · rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr (Or.inl ⟨hqU.refl _, hqU.refl _⟩)
          · rcases hxy with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr ⟨hqU.refl _, hqU.refl _⟩)
      | symm x y h ih =>
          rcases ih with h | h | h
          · exact Or.inl (hqU.symm h)
          · exact Or.inr (Or.inr ⟨hqU.symm h.2,
              hqU.symm h.1⟩)
          · exact Or.inr (Or.inl ⟨hqU.symm h.2,
              hqU.symm h.1⟩)
      | trans x y z h₁ h₂ ih₁ ih₂ =>
          rcases ih₁ with h₁ | h₁ | h₁
          · rcases ih₂ with h₂ | h₂ | h₂
            · exact Or.inl (hqU.trans h₁ h₂)
            · exact Or.inr (Or.inl ⟨hqU.trans h₁ h₂.1, h₂.2⟩)
            · exact Or.inr (Or.inr ⟨hqU.trans h₁ h₂.1, h₂.2⟩)
          · rcases ih₂ with h₂ | h₂ | h₂
            · exact Or.inr (Or.inl ⟨h₁.1, hqU.trans h₁.2 h₂⟩)
            · exact Or.inr (Or.inl ⟨h₁.1, h₂.2⟩)
            · exact Or.inl (hqU.trans h₁.1 h₂.2)
          · rcases ih₂ with h₂ | h₂ | h₂
            · exact Or.inr (Or.inr ⟨h₁.1, hqU.trans h₁.2 h₂⟩)
            · exact Or.inl (hqU.trans h₁.1 h₂.2)
            · exact Or.inr (Or.inr ⟨h₁.1, h₂.2⟩)
    · intro h
      rcases h with h | h | h
      · exact qrel_mono U e heE h
      · exact Relation.EqvGen.trans x (G.source e) y
          (qrel_mono U e heE h.1)
          (Relation.EqvGen.trans (G.source e) (G.target e) y
            (Relation.EqvGen.rel _ _
              ((edge_rel_insert_iff U e heE (G.source e) (G.target e)).mpr
                (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            (qrel_mono U e heE h.2))
      · exact Relation.EqvGen.trans x (G.target e) y
          (qrel_mono U e heE h.1)
          (Relation.EqvGen.trans (G.target e) (G.source e) y
            (Relation.EqvGen.rel _ _
              ((edge_rel_insert_iff U e heE (G.target e) (G.source e)).mpr
                (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            (qrel_mono U e heE h.2))
  let T : Finset β := E.filter (fun e => e ∈ S)
  let cls : Finset β → α → Finset α := fun U v =>
    V.filter (fun w => Relation.EqvGen (edge_rel U) w v)
  have T_mem_edge (e : β) (he : e ∈ T) :
      e ∈ G.toGraph.edgeSet := by
    have heE : e ∈ E := (Finset.mem_filter.mp (by simpa [T] using he)).1
    simpa [E] using heE
  have T_mem_S (e : β) (he : e ∈ T) : e ∈ S := by
    exact (Finset.mem_filter.mp (by simpa [T] using he)).2
  have qrel_T_iff (x y : α) :
      Relation.EqvGen (edge_rel T) x y ↔
        identifyEndsRel G S x y := by
    change Relation.EqvGen (edge_rel T) x y ↔
      Relation.EqvGen (fun u v => ∃ e ∈ S, G.toGraph.IsLink e u v) x y
    constructor
    · intro h
      induction h with
      | refl x =>
          exact Relation.EqvGen.refl x
      | rel x y hxy =>
          rcases hxy with ⟨e, heT, hlink⟩
          exact Relation.EqvGen.rel x y
            ⟨e, T_mem_S e heT, hlink⟩
      | symm x y h ih =>
          exact Relation.EqvGen.symm x y ih
      | trans x y z h₁ h₂ ih₁ ih₂ =>
          exact Relation.EqvGen.trans x y z ih₁ ih₂
    · intro h
      induction h with
      | refl x =>
          exact Relation.EqvGen.refl x
      | rel x y hxy =>
          rcases hxy with ⟨e, heS, hlink⟩
          have heE : e ∈ G.toGraph.edgeSet := hlink.edge_mem
          have heT : e ∈ T := by
            apply Finset.mem_filter.mpr
            exact ⟨by simpa [E] using heE, heS⟩
          exact Relation.EqvGen.rel x y ⟨e, heT, hlink⟩
      | symm x y h ih =>
          exact Relation.EqvGen.symm x y ih
      | trans x y z h₁ h₂ ih₁ ih₂ =>
          exact Relation.EqvGen.trans x y z ih₁ ih₂
  have edge_map_eq_of_T (e : β) (heT : e ∈ T) :
      identifyEndsMap G S (G.source e) =
        identifyEndsMap G S (G.target e) := by
    exact identifyEndsMap_source_eq_target_of_mem G S e
      ⟨T_mem_edge e heT, T_mem_S e heT⟩
  have qrel_T_map_iff (x y : α) :
      Relation.EqvGen (edge_rel T) x y ↔
        identifyEndsMap G S x = identifyEndsMap G S y := by
    constructor
    · intro h
      induction h with
      | refl x => rfl
      | rel x y hxy =>
          rcases hxy with ⟨e, heT, hlink⟩
          rcases (G.isLink_source_target e (T_mem_edge e heT)).isLink_iff.mp
              hlink with
            ⟨hse, hte⟩ | ⟨hse, hte⟩
          · simpa [hse, hte] using edge_map_eq_of_T e heT
          · simpa [hse, hte] using (edge_map_eq_of_T e heT).symm
      | symm x y h ih => exact ih.symm
      | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
    · intro h
      change Quotient.mk _ x = Quotient.mk _ y at h
      apply (qrel_T_iff x y).mpr
      exact @Quotient.exact α
        ⟨identifyEndsRel G S, by
          simpa [identifyEndsRel] using
            (Relation.EqvGen.is_equivalence
              (r := fun u v => ∃ e ∈ S, G.toGraph.IsLink e u v))⟩
        x y h
  have cls_T_eq (v : α) :
      cls T v =
        V.filter (fun w =>
          identifyEndsMap G S w = identifyEndsMap G S v) := by
    ext w
    simp only [cls, Finset.mem_filter, qrel_T_map_iff]
  have good_T :
      ∀ v : α, Finset.sum (cls T v) d = 0 := by
    intro v
    rw [cls_T_eq v]
    exact fiber_balance v
  have cls_eq_of_qrel (U : Finset β) {v w : α}
      (h : Relation.EqvGen (edge_rel U) v w) :
      cls U v = cls U w := by
    ext z
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hzv⟩
      exact ⟨hz, Relation.EqvGen.trans _ _ _ hzv h⟩
    · rintro ⟨hz, hzw⟩
      exact ⟨hz, Relation.EqvGen.trans _ _ _ hzw
        (Relation.EqvGen.symm _ _ h)⟩
  have cls_insert_same (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) {v : α}
      (hst : Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      cls (insert e U) v = cls U v := by
    ext w
    simp only [cls, Finset.mem_filter]
    rw [qrel_insert_iff U e heE w v]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact ⟨hw, hq⟩
      · exact ⟨hw, Relation.EqvGen.trans _ _ _ hq.1
          (Relation.EqvGen.trans _ _ _ hst hq.2)⟩
      · exact ⟨hw, Relation.EqvGen.trans _ _ _ hq.1
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hst) hq.2)⟩
    · rintro ⟨hw, hq⟩
      exact ⟨hw, Or.inl hq⟩
  have cls_insert_source (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet)
      (hst : ¬ Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      cls (insert e U) (G.source e) =
        cls U (G.source e) ∪ cls U (G.target e) := by
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_union]
    rw [qrel_insert_iff U e heE w (G.source e)]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact Or.inl ⟨hw, hq⟩
      · exact Or.inl ⟨hw, hq.1⟩
      · exact Or.inr ⟨hw, hq.1⟩
    · intro h
      rcases h with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact
          ⟨h.1, Or.inr (Or.inr ⟨h.2, Relation.EqvGen.refl _⟩)⟩
  have cls_insert_target (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet)
      (hst : ¬ Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      cls (insert e U) (G.target e) =
        cls U (G.source e) ∪ cls U (G.target e) := by
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_union]
    rw [qrel_insert_iff U e heE w (G.target e)]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact Or.inr ⟨hw, hq⟩
      · exact Or.inl ⟨hw, hq.1⟩
      · exact Or.inr ⟨hw, hq.1⟩
    · intro h
      rcases h with h | h
      · exact
          ⟨h.1, Or.inr (Or.inl ⟨h.2, Relation.EqvGen.refl _⟩)⟩
      · exact ⟨h.1, Or.inl h.2⟩
  have cls_insert_other (U : Finset β) (e : β)
      (heE : e ∈ G.toGraph.edgeSet) {v : α}
      (hvs : ¬ Relation.EqvGen (edge_rel U) v (G.source e))
      (hvt : ¬ Relation.EqvGen (edge_rel U) v (G.target e)) :
      cls (insert e U) v = cls U v := by
    ext w
    simp only [cls, Finset.mem_filter]
    rw [qrel_insert_iff U e heE w v]
    constructor
    · rintro ⟨hw, hq | hq | hq⟩
      · exact ⟨hw, hq⟩
      · exact False.elim (hvt (Relation.EqvGen.symm _ _ hq.2))
      · exact False.elim (hvs (Relation.EqvGen.symm _ _ hq.2))
    · rintro ⟨hw, hq⟩
      exact ⟨hw, Or.inl hq⟩
  have cls_disjoint (U : Finset β) (e : β)
      (hst : ¬ Relation.EqvGen (edge_rel U) (G.source e) (G.target e)) :
      Disjoint (cls U (G.source e)) (cls U (G.target e)) := by
    refine Finset.disjoint_left.2 ?_
    intro w hws hwt
    simp only [cls, Finset.mem_filter] at hws hwt
    exact hst (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ hws.2) hwt.2)
  have qrel_empty (x y : α)
      (h : Relation.EqvGen (edge_rel (∅ : Finset β)) x y) : x = y := by
    induction h with
    | refl x => rfl
    | rel x y hxy =>
        have hfalse : False := by
          simp [edge_rel] at hxy
        exact hfalse.elim
    | symm x y h ih => exact ih.symm
    | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
  have source_mem_V (e : β) (heE : e ∈ G.toGraph.edgeSet) :
      G.source e ∈ V := by
    have hv := (G.isLink_source_target e heE).left_mem
    simpa [V] using hv
  have target_mem_V (e : β) (heE : e ∈ G.toGraph.edgeSet) :
      G.target e ∈ V := by
    have hv := (G.isLink_source_target e heE).right_mem
    simpa [V] using hv
  have sum_if_eq (C : Finset α) (x : α) (a : A) :
      Finset.sum C (fun y => if y = x then a else 0) =
        if x ∈ C then a else 0 := by
    by_cases hx : x ∈ C
    · rw [Finset.sum_eq_single x]
      · simp [hx]
      · intro y hy hyx
        simp [hyx]
      · intro hx'
        exact (hx' hx).elim
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro y hy
      have hyx : y ≠ x := by
        intro hxy
        apply hx
        simpa [hxy] using hy
      simp [hyx]
  have balance_induction :
      ∀ (U : Finset β),
        (∀ e ∈ U, e ∈ E) →
        ∀ r : α → A,
          (∀ v : α, Finset.sum (cls U v) r = 0) →
          (∀ v : α, v ∉ V → r v = 0) →
          ∃ h : β → A,
            (∀ e, e ∉ U → h e = 0) ∧
              (∀ v : α, flow_divergence G h v = -r v) := by
    let P : Finset β → Prop := fun U =>
      (∀ e ∈ U, e ∈ E) →
        ∀ r : α → A,
          (∀ v : α, Finset.sum (cls U v) r = 0) →
          (∀ v : α, v ∉ V → r v = 0) →
          ∃ h : β → A,
            (∀ e, e ∉ U → h e = 0) ∧
              (∀ v : α, flow_divergence G h v = -r v)
    have hP : ∀ U : Finset β, P U := by
      intro U
      refine Finset.eraseInduction (p := P) ?_ U
      intro U ih
      dsimp [P]
      by_cases hempty : U = ∅
      · subst U
        intro hUE r hgood hsupport
        let h : β → A := 0
        refine ⟨h, ?_, ?_⟩
        · intro e he
          simp [h]
        · intro v
          have hr : r v = 0 := by
            by_cases hv : v ∈ V
            · have hcls : cls (∅ : Finset β) v = {v} := by
                ext w
                simp only [cls, Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hw, hq⟩
                  exact qrel_empty w v hq
                · intro hw
                  subst w
                  exact ⟨hv, Relation.EqvGen.refl v⟩
              have hz := hgood v
              rw [hcls] at hz
              calc
                r v = Finset.sum ({v} : Finset α) r := by
                  rw [show ({v} : Finset α) = insert v (∅ : Finset α) by simp]
                  rw [Finset.sum_insert (by simp)]
                  simp
                _ = 0 := hz
            · exact hsupport v hv
          simp [h, flow_divergence, hr]
      · intro hUE r hgood hsupport
        obtain ⟨e, heU⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have heE : e ∈ G.toGraph.edgeSet := by
          simpa [E] using hUE e heU
        have hUE0 : ∀ e' ∈ U.erase e, e' ∈ E := by
          intro e' he'
          exact hUE e' (Finset.mem_of_mem_erase he')
        have hst_or :
            Relation.EqvGen (edge_rel (U.erase e)) (G.source e) (G.target e) ∨
              ¬ Relation.EqvGen (edge_rel (U.erase e))
                (G.source e) (G.target e) := by
          exact Classical.em _
        let b : A := Finset.sum (cls (U.erase e) (G.source e)) r
        let a : A :=
          if Relation.EqvGen (edge_rel (U.erase e)) (G.source e) (G.target e)
          then 0 else -b
        let r' : α → A := fun v =>
          r v + (if v = G.source e then a else 0) -
            (if v = G.target e then a else 0)
        have hgood' :
            ∀ v : α, Finset.sum (cls (U.erase e) v) r' = 0 := by
          intro v
          rcases hst_or with hst | hst
          · have hclass : cls U v = cls (U.erase e) v := by
              calc
                cls U v = cls (insert e (U.erase e)) v := by
                  rw [Finset.insert_erase heU]
                _ = cls (U.erase e) v :=
                  cls_insert_same (U.erase e) e heE hst
            rw [← hclass]
            simpa [r', a, hst] using hgood v
          · by_cases hvs :
                Relation.EqvGen (edge_rel (U.erase e)) v (G.source e)
            · have hclass_v :
                  cls (U.erase e) v = cls (U.erase e) (G.source e) :=
                cls_eq_of_qrel (U.erase e) hvs
              have hclass_s :
                  cls U (G.source e) =
                    cls (U.erase e) (G.source e) ∪
                      cls (U.erase e) (G.target e) := by
                calc
                  cls U (G.source e) =
                      cls (insert e (U.erase e)) (G.source e) := by
                    rw [Finset.insert_erase heU]
                  _ = _ := cls_insert_source (U.erase e) e heE hst
              have hdis := cls_disjoint (U.erase e) e hst
              have hsum_union :
                  Finset.sum (cls (U.erase e) (G.source e)) r +
                      Finset.sum (cls (U.erase e) (G.target e)) r = 0 := by
                rw [← Finset.sum_union hdis, ← hclass_s]
                exact hgood (G.source e)
              have htarget_sum :
                  Finset.sum (cls (U.erase e) (G.target e)) r = -b := by
                exact eq_neg_of_add_eq_zero_right (by simpa [b] using hsum_union)
              have hsource_mem :
                  G.source e ∈ cls (U.erase e) (G.source e) := by
                simp only [cls, Finset.mem_filter]
                exact ⟨source_mem_V e heE, Relation.EqvGen.refl _⟩
              have htarget_not :
                  G.target e ∉ cls (U.erase e) (G.source e) := by
                intro ht
                simp only [cls, Finset.mem_filter] at ht
                exact hst (Relation.EqvGen.symm _ _ ht.2)
              have hsum_source :
                  Finset.sum (cls (U.erase e) (G.source e)) r' = 0 := by
                calc
                  Finset.sum (cls (U.erase e) (G.source e)) r' =
                      Finset.sum (cls (U.erase e) (G.source e)) r +
                        Finset.sum (cls (U.erase e) (G.source e))
                          (fun w => if w = G.source e then a else 0) -
                        Finset.sum (cls (U.erase e) (G.source e))
                          (fun w => if w = G.target e then a else 0) := by
                    simp only [r']
                    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                  _ = 0 := by
                    rw [sum_if_eq, sum_if_eq]
                    simp [b, a, hst, hsource_mem, htarget_not]
              rw [hclass_v]
              exact hsum_source
            · by_cases hvt :
                  Relation.EqvGen (edge_rel (U.erase e)) v (G.target e)
              · have hclass_v :
                    cls (U.erase e) v = cls (U.erase e) (G.target e) :=
                  cls_eq_of_qrel (U.erase e) hvt
                have hclass_t :
                    cls U (G.target e) =
                      cls (U.erase e) (G.source e) ∪
                        cls (U.erase e) (G.target e) := by
                  calc
                    cls U (G.target e) =
                        cls (insert e (U.erase e)) (G.target e) := by
                      rw [Finset.insert_erase heU]
                    _ = _ := cls_insert_target (U.erase e) e heE hst
                have hdis := cls_disjoint (U.erase e) e hst
                have hsum_union :
                    Finset.sum (cls (U.erase e) (G.source e)) r +
                        Finset.sum (cls (U.erase e) (G.target e)) r = 0 := by
                  rw [← Finset.sum_union hdis, ← hclass_t]
                  exact hgood (G.target e)
                have htarget_sum :
                    Finset.sum (cls (U.erase e) (G.target e)) r = -b := by
                  exact eq_neg_of_add_eq_zero_right
                    (by simpa [b] using hsum_union)
                have hsource_not :
                    G.source e ∉ cls (U.erase e) (G.target e) := by
                  intro hs
                  simp only [cls, Finset.mem_filter] at hs
                  exact hst hs.2
                have htarget_mem :
                    G.target e ∈ cls (U.erase e) (G.target e) := by
                  simp only [cls, Finset.mem_filter]
                  exact ⟨target_mem_V e heE, Relation.EqvGen.refl _⟩
                have hsum_target :
                    Finset.sum (cls (U.erase e) (G.target e)) r' = 0 := by
                  calc
                    Finset.sum (cls (U.erase e) (G.target e)) r' =
                        Finset.sum (cls (U.erase e) (G.target e)) r +
                          Finset.sum (cls (U.erase e) (G.target e))
                            (fun w => if w = G.source e then a else 0) -
                          Finset.sum (cls (U.erase e) (G.target e))
                            (fun w => if w = G.target e then a else 0) := by
                      simp only [r']
                      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
                    _ = 0 := by
                      rw [sum_if_eq, sum_if_eq]
                      simp [b, a, hst, hsource_not, htarget_mem,
                        htarget_sum]
                rw [hclass_v]
                exact hsum_target
              · have hclass_other :
                    cls U v = cls (U.erase e) v := by
                  calc
                    cls U v = cls (insert e (U.erase e)) v := by
                      rw [Finset.insert_erase heU]
                    _ = cls (U.erase e) v :=
                      cls_insert_other (U.erase e) e heE hvs hvt
                have hsum_same :
                    Finset.sum (cls (U.erase e) v) r' =
                      Finset.sum (cls (U.erase e) v) r := by
                  apply Finset.sum_congr rfl
                  intro w hw
                  simp only [cls, Finset.mem_filter] at hw
                  have hws : w ≠ G.source e := by
                    intro hws
                    apply hvs
                    subst w
                    exact Relation.EqvGen.symm _ _ hw.2
                  have hwt : w ≠ G.target e := by
                    intro hwt
                    apply hvt
                    subst w
                    exact Relation.EqvGen.symm _ _ hw.2
                  simp [r', hws, hwt]
                rw [hsum_same, ← hclass_other]
                exact hgood v
        have hsupport' : ∀ v : α, v ∉ V → r' v = 0 := by
          intro v hv
          have hvs : v ≠ G.source e := by
            intro hvs
            apply hv
            simpa [hvs] using source_mem_V e heE
          have hvt : v ≠ G.target e := by
            intro hvt
            apply hv
            simpa [hvt] using target_mem_V e heE
          simp [r', hvs, hvt, hsupport v hv]
        have ih' := ih e heU
        dsimp [P] at ih'
        rcases ih' hUE0 r' hgood' hsupport' with
          ⟨hrest, hrest_support, hrest_div⟩
        let h : β → A := fun x =>
          hrest x + Function.update (0 : β → A) e a x
        have hsupport_final : ∀ e', e' ∉ U → h e' = 0 := by
          intro e' he'
          have hne : e' ≠ e := by
            intro heq
            apply he'
            simpa [heq] using heU
          have hnoterase : e' ∉ U.erase e := by
            intro heerase
            exact he' (Finset.mem_of_mem_erase heerase)
          simp [h, hne, hrest_support e' hnoterase]
        have hdiv_final : ∀ v : α, flow_divergence G h v = -r v := by
          intro v
          have hdivh :
              flow_divergence G h v =
                flow_divergence G hrest v +
                  (if G.source e = v then a else 0) -
                    (if G.target e = v then a else 0) := by
            dsimp [h]
            rw [div_add hrest (Function.update (0 : β → A) e a) v]
            rw [div_update e a heE v]
            simp only [sub_eq_add_neg]
            ac_rfl
          rw [hdivh, hrest_div v]
          rcases hst_or with hst | hst
          · simp [r', a, hst]
          · by_cases hvs : v = G.source e <;>
              by_cases hvt : v = G.target e <;>
              simp [r', a, hst, hvs, hvt, eq_comm, sub_eq_add_neg,
                add_assoc, add_comm, add_left_comm]
        exact ⟨h, hsupport_final, hdiv_final⟩
    intro U
    exact hP U
  have d_zero_of_not_mem (v : α) (hv : v ∉ V) : d v = 0 := by
    have hvV : v ∉ G.toGraph.vertexSet := by
      intro hvv
      apply hv
      simpa [V] using hvv
    have hout_empty : outStar G v = ∅ := by
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet ∧ G.source e = v := by
          simpa [outStar] using he
        have hv' : v ∈ G.toGraph.vertexSet := by
          simpa [he'.2] using (G.isLink_source_target e he'.1).left_mem
        exact (hvV hv').elim
      · simp
    have hin_empty : inStar G v = ∅ := by
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet ∧ G.target e = v := by
          simpa [inStar] using he
        have hv' : v ∈ G.toGraph.vertexSet := by
          simpa [he'.2] using (G.isLink_source_target e he'.1).right_mem
        exact (hvV hv').elim
      · simp
    have hout_fin :
        Set.Finite.toFinset (finite_outStar G v) = ∅ := by
      ext e
      simp [hout_empty]
    have hin_fin :
        Set.Finite.toFinset (finite_inStar G v) = ∅ := by
      ext e
      simp [hin_empty]
    simp [d, flow_divergence, hout_fin, hin_fin]
  have hT_edge : ∀ e ∈ T, e ∈ E := by
    intro e he
    exact (Finset.mem_filter.mp (by simpa [T] using he)).1
  obtain ⟨h, hh_support, hh_div⟩ :=
    balance_induction T hT_edge d good_T
      (fun v hv => d_zero_of_not_mem v hv)
  let g : β → A := fun e => f0 e + h e
  have hg_agree :
      ∀ e ∈ G.toGraph.edgeSet \ S, g e = f e := by
    intro e he
    have heS : e ∉ S := he.2
    have heT : e ∉ T := by
      intro heT
      exact heS (T_mem_S e heT)
    simp [g, f0, heS, hh_support e heT]
  have hg_div : ∀ v : α, flow_divergence G g v = 0 := by
    intro v
    change flow_divergence G (fun e => f0 e + h e) v = 0
    rw [div_add f0 h v, hh_div v]
    simp [d]
  exact ⟨g, hg_agree, hg_div⟩
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.exists_flow_extension -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α, β, and A be types, let G : FiniteDirectedMultigraph α β, let S : Set β be an arbitrary set of
global edge labels, and let A carry an AddCommGroup structure. For every function f : β → A
satisfying IsAFlow (contractEdgeSet G S) f, there exists a function g : β → A such that g agrees
with f on every retained edge label of the contraction (equivalently, for every e ∈
G.toGraph.edgeSet \ S, g e = f e) and IsAFlow G g holds. The set S is arbitrary; no parallel-set,
nowhere-zero, path, connectivity, or induction hypothesis or conclusion is part of this interface.
-/
theorem exists_flow_extension {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (S : Set β) (f : β → A)
    (hf : IsAFlow (contractEdgeSet G S) f) :
    ∃ g : β → A,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧ IsAFlow G g := by
  rcases exists_balanced_flow_extension G S f hf with
    ⟨g, hg_agree, hg_div⟩
  refine ⟨g, hg_agree, ?_⟩
  exact (isAFlow_iff_flow_divergence_eq_zero G g).mpr hg_div
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Theorems.exists_nonzero_flow_extension_on_parallel_set -/
section
-- lean-constellation: managed-imports-begin















-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α, β, and A be types, let G : FiniteDirectedMultigraph α β, and let S : Set β satisfy
IsParallelSet G S, so S is a set of at least two parallel edges. Let A be a finite additive
commutative group with 3 ≤ Fintype.card A. For every function f : β → A such that IsAFlow
(contractEdgeSet G S) f and IsNowhereZero (contractEdgeSet G S) f, there exists a function g : β → A
such that g agrees with f on every retained edge label (equivalently, for every e ∈
G.toGraph.edgeSet \ S, g e = f e), IsAFlow G g holds, S ⊆ support g, and IsNowhereZero G g holds.
The nonzero condition introduced on the contracted-away labels is precisely S ⊆ support g; the
global nowhere-zero conclusion is asserted only under the explicit nowhere-zero premise on the
contracted flow. No path, connectivity, induction, alternate graph, or alternate edge carrier is
part of this interface.
-/
theorem exists_nonzero_flow_extension_on_parallel_set
    {α β A : Type*} [Fintype A] [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hS : IsParallelSet G S) (hcard : 3 ≤ Fintype.card A) (f : β → A)
    (hf : IsAFlow (contractEdgeSet G S) f)
    (hfnz : IsNowhereZero (contractEdgeSet G S) f) :
    ∃ g : β → A,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧ S ⊆ support g ∧ IsNowhereZero G g := by
  classical
  rcases exists_flow_extension G S f hf with ⟨g₀, hg₀_agree, hg₀_flow⟩
  have hSfinite : S.Finite := G.edgeSet_finite.subset hS.1
  obtain ⟨e₁, he₁S, e₂, he₂S, he₁₂⟩ :=
    (Set.one_lt_ncard hSfinite).mp hS.2.1
  rcases hS.2.2 with ⟨u, v, huv, hparallel⟩
  have edge_orientation (e : β) (heS : e ∈ S) :
      (G.source e = u ∧ G.target e = v) ∨
        (G.source e = v ∧ G.target e = u) := by
    exact Graph.IsLink.eq_and_eq_or_eq_and_eq
      (G.isLink_source_target e (hS.1 heS)) (hparallel e heS)
  have hcard' : 3 ≤ Cardinal.mk A := by
    rw [Cardinal.mk_fintype A]
    exact_mod_cast hcard
  obtain ⟨a, ha0, _⟩ :=
    Cardinal.exists_ne_ne_of_three_le hcard' (0 : A) (0 : A)
  let T : Finset β := hSfinite.toFinset
  have he₁T : e₁ ∈ T := by
    simp [T, he₁S]
  have he₂T : e₂ ∈ T := by
    simp [T, he₂S]
  let signed : β → A → A := fun e q =>
    if G.source e = u ∧ G.target e = v then q else -q
  have signed_self (e : β) (heS : e ∈ S) (q : A) :
      signed e (signed e q) = q := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor]
    · simp [signed, hor, huv]
  have signed_ne_zero (e : β) (heS : e ∈ S) (q : A) (hq : q ≠ 0) :
      signed e q ≠ 0 := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor, hq]
    · simp [signed, hor, huv, hq]
  have signed_sub (e : β) (x y : A) :
      signed e (x - y) = signed e x - signed e y := by
    by_cases hor : G.source e = u ∧ G.target e = v
    · simp [signed, hor]
    · simp [signed, hor, sub_eq_add_neg, add_comm]
  let gbase : β → A := fun e =>
    if e ∈ S then signed e a else g₀ e
  have signed_gbase (e : β) (heS : e ∈ S) :
      signed e (gbase e) = a := by
    simp [gbase, heS, signed_self e heS a]
  let C : A := Finset.sum T (fun e => signed e (g₀ e))
  let B : A :=
    Finset.sum ((T.erase e₁).erase e₂) (fun e => signed e (gbase e))
  let c : A := C - B
  obtain ⟨z, hz0, hzc⟩ :=
    Cardinal.exists_ne_ne_of_three_le hcard' (0 : A) c
  have hcz0 : c - z ≠ 0 := by
    intro h
    apply hzc
    exact (sub_eq_zero.mp h).symm
  let g : β → A :=
    Function.update (Function.update gbase e₁ (signed e₁ z)) e₂
      (signed e₂ (c - z))
  have he₂_erase : e₂ ∈ T.erase e₁ := by
    exact Finset.mem_erase.mpr ⟨he₁₂.symm, he₂T⟩
  have hg_e₁ : g e₁ = signed e₁ z := by
    simp [g, he₁₂]
  have hg_e₂ : g e₂ = signed e₂ (c - z) := by
    simp [g]
  have hsum_g :
      Finset.sum T (fun e => signed e (g e)) = C := by
    have hrest :
        Finset.sum ((T.erase e₁).erase e₂)
            (fun e => signed e (g e)) = B := by
      apply Finset.sum_congr rfl
      intro e he
      have he₂' : e ≠ e₂ := (Finset.mem_erase.mp he).1
      have he₁' : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1
      simp [g, he₂', he₁']
    calc
      Finset.sum T (fun e => signed e (g e)) =
          (Finset.sum ((T.erase e₁).erase e₂)
              (fun e => signed e (g e)) + signed e₂ (g e₂)) +
            signed e₁ (g e₁) := by
        rw [← Finset.sum_erase_add T (fun e => signed e (g e)) he₁T]
        rw [← Finset.sum_erase_add (T.erase e₁)
          (fun e => signed e (g e)) he₂_erase]
      _ = B + (c - z) + z := by
        rw [hrest, hg_e₂, hg_e₁,
          signed_self e₂ he₂S (c - z), signed_self e₁ he₁S z]
      _ = C := by simp [c, sub_eq_add_neg, add_comm, add_left_comm]
  let delta : β → A := fun e => g e - g₀ e
  have hdelta_zero (e : β) (heS : e ∉ S) : delta e = 0 := by
    have he₁ : e ≠ e₁ := by
      intro h
      subst e
      exact heS he₁S
    have he₂ : e ≠ e₂ := by
      intro h
      subst e
      exact heS he₂S
    simp [delta, g, gbase, heS, he₁, he₂]
  have hsum_delta :
      Finset.sum T (fun e => signed e (delta e)) = 0 := by
    calc
      Finset.sum T (fun e => signed e (delta e)) =
          Finset.sum T (fun e => signed e (g e) - signed e (g₀ e)) := by
        apply Finset.sum_congr rfl
        intro e he
        change signed e (g e - g₀ e) = _
        exact signed_sub e (g e) (g₀ e)
      _ = Finset.sum T (fun e => signed e (g e)) -
          Finset.sum T (fun e => signed e (g₀ e)) := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by simp [hsum_g, C]
  let E : Finset β := G.edgeSet_finite.toFinset
  have hT_E : T ⊆ E := by
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    simpa [E] using hS.1 heS
  have out_star_filter (x : α) :
      Set.Finite.toFinset (finite_outStar G x) =
        E.filter (fun e => G.source e = x) := by
    ext e
    simp [E, mem_outStar]
  have in_star_filter (x : α) :
      Set.Finite.toFinset (finite_inStar G x) =
        E.filter (fun e => G.target e = x) := by
    ext e
    simp [E, mem_inStar]
  have out_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta =
        Finset.sum T (fun e => if G.source e = x then delta e else 0) := by
    rw [out_star_filter, Finset.sum_filter]
    symm
    apply Finset.sum_subset hT_E
    intro e heE heT
    have heS : e ∉ S := by
      intro he
      apply heT
      simpa [T] using he
    simp [hdelta_zero e heS]
  have in_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta =
        Finset.sum T (fun e => if G.target e = x then delta e else 0) := by
    rw [in_star_filter, Finset.sum_filter]
    symm
    apply Finset.sum_subset hT_E
    intro e heE heT
    have heS : e ∉ S := by
      intro he
      apply heT
      simpa [T] using he
    simp [hdelta_zero e heS]
  have out_in_u :
      Finset.sum T (fun e => if G.source e = u then delta e else 0) -
          Finset.sum T (fun e => if G.target e = u then delta e else 0) =
        Finset.sum T (fun e => signed e (delta e)) := by
    calc
      _ = Finset.sum T (fun e =>
          (if G.source e = u then delta e else 0) -
            (if G.target e = u then delta e else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = Finset.sum T (fun e => signed e (delta e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have heS : e ∈ S := by simpa [T] using he
        have hvu : v ≠ u := Ne.symm huv
        rcases edge_orientation e heS with hor | hor
        · simp [signed, hor, hvu]
        · simp [signed, hor, hvu]
  have out_in_v :
      Finset.sum T (fun e => if G.source e = v then delta e else 0) -
          Finset.sum T (fun e => if G.target e = v then delta e else 0) =
        -Finset.sum T (fun e => signed e (delta e)) := by
    calc
      _ = Finset.sum T (fun e =>
          (if G.source e = v then delta e else 0) -
            (if G.target e = v then delta e else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = Finset.sum T (fun e => -signed e (delta e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have heS : e ∈ S := by simpa [T] using he
        rcases edge_orientation e heS with hor | hor
        · simp [signed, hor, huv]
        · simp [signed, hor, huv]
      _ = -Finset.sum T (fun e => signed e (delta e)) := by
        simp
  have out_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.source e = x then delta e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    have hux : u ≠ x := Ne.symm hxu
    have hvx : v ≠ x := Ne.symm hxv
    rcases edge_orientation e heS with hor | hor
    · simp [hor, hux]
    · simp [hor, hvx]
  have in_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.target e = x then delta e else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    have hux : u ≠ x := Ne.symm hxu
    have hvx : v ≠ x := Ne.symm hxv
    rcases edge_orientation e heS with hor | hor
    · simp [hor, hvx]
    · simp [hor, hux]
  have hdelta_div (x : α) : flow_divergence G delta x = 0 := by
    rw [flow_divergence, out_sum x, in_sum x]
    by_cases hxu : x = u
    · subst x
      rw [out_in_u, hsum_delta]
    · by_cases hxv : x = v
      · subst x
        rw [out_in_v, hsum_delta]
        simp
      · rw [out_zero x hxu hxv, in_zero x hxu hxv]
        simp
  have div_add (p q : β → A) (x : α) :
      flow_divergence G (fun e => p e + q e) x =
        flow_divergence G p x + flow_divergence G q x := by
    simp only [flow_divergence, Finset.sum_add_distrib]
    exact (sub_add_sub_comm _ _ _ _).symm
  have hdiv_g_eq (x : α) :
      flow_divergence G g x =
        flow_divergence G g₀ x + flow_divergence G delta x := by
    have hfun : (fun e => g₀ e + delta e) = g := by
      funext e
      simp [delta, sub_eq_add_neg, add_comm]
    rw [← hfun, div_add]
  have hg₀_div : ∀ x, flow_divergence G g₀ x = 0 :=
    (isAFlow_iff_flow_divergence_eq_zero G g₀).mp hg₀_flow
  have hg_div : ∀ x, flow_divergence G g x = 0 := by
    intro x
    rw [hdiv_g_eq x, hg₀_div x, hdelta_div x]
    simp
  have hg_flow : IsAFlow G g :=
    (isAFlow_iff_flow_divergence_eq_zero G g).mpr hg_div
  have hg_agree (e : β) (he : e ∈ G.toGraph.edgeSet \ S) : g e = f e := by
    have heS : e ∉ S := he.2
    have he₁ : e ≠ e₁ := by
      intro h
      subst e
      exact heS he₁S
    have he₂ : e ≠ e₂ := by
      intro h
      subst e
      exact heS he₂S
    simp [g, gbase, heS, he₁, he₂, hg₀_agree e he]
  have hg_nonzero_S (e : β) (heS : e ∈ S) : g e ≠ 0 := by
    by_cases he₁ : e = e₁
    · subst e
      rw [hg_e₁]
      exact signed_ne_zero e₁ he₁S z hz0
    · by_cases he₂ : e = e₂
      · subst e
        rw [hg_e₂]
        exact signed_ne_zero e₂ he₂S (c - z) hcz0
      · have hge : g e = signed e a := by
          simp [g, gbase, heS, he₁, he₂]
        rw [hge]
        exact signed_ne_zero e heS a ha0
  have hg_support : S ⊆ support g := by
    intro e heS
    change g e ≠ 0
    exact hg_nonzero_S e heS
  change (0 : A) ∉ Set.image f (contractEdgeSet G S).toGraph.edgeSet at hfnz
  have hg_nz : IsNowhereZero G g := by
    change (0 : A) ∉ Set.image g G.toGraph.edgeSet
    intro hzero
    rcases hzero with ⟨e, heG, hge⟩
    by_cases heS : e ∈ S
    · exact hg_nonzero_S e heS hge
    · have heC : e ∈ (contractEdgeSet G S).toGraph.edgeSet := by
        exact (contractEdgeSet_edge_mem_iff G S e).mpr ⟨heG, heS⟩
      have hfne : f e ≠ 0 := by
        intro hfe
        apply hfnz
        exact ⟨e, heC, hfe⟩
      apply hfne
      rw [← hg_agree e ⟨heG, heS⟩]
      exact hge
  exact ⟨g, hg_agree, hg_flow, hg_support, hg_nz⟩
end

/- Module SeymourSixFlow.Main.GroupFlows.FlowExtension.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GroupFlows.FlowExtension
-/
end

/- Module SeymourSixFlow.Main.GroupFlows.Interfaces -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.GroupFlows
-/
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude -/
section
/-
This file is generated by Lean Constellation.
Do not edit manually.
Node: Main.VertexRootedFlows.VertexRootedZ2Z3Flow
-/
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_endpoint_reachability -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β and every vertex u : α, if
IsTwoEdgeConnected G, u ∈ G.toGraph.vertexSet, 1 < G.toGraph.vertexSet.ncard, and every edge label d
: β satisfies ¬ IsOneEdgeCut (deleteVertex G u) d, then, with H = deleteVertex G u, there exist
distinct edge labels e₁,e₂ : β, vertices x,x′ : α, and an EdgePath R in H such that e₁ ∈
incidentEdges G u, e₂ ∈ incidentEdges G u, G.toGraph.IsLink e₁ u x, G.toGraph.IsLink e₂ u x′, and
x,x′ ∈ H.toGraph.vertexSet. The vertex list of R has head x and last vertex x′, so R is a path in H
from x to x′. No distinctness condition is imposed on x and x′, so x = x′ is allowed. The
no-one-edge-cut premise is the universal condition over all edge labels shown above, and all links
use the canonical orientation-agnostic GraphModel representation. No returned pair of disjoint
paths, contraction, flow, SimpleGraph, integer-flow, or additional connectivity assumption is
included.
-/
lemma bridgeFree_endpoint_reachability {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hsize : 1 < G.toGraph.vertexSet.ncard)
    (hno_cut : ∀ d : β, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    ∃ (e1 e2 : β) (x x' : α) (R : EdgePath (deleteVertex G u)),
      e1 ≠ e2 ∧
        e1 ∈ incidentEdges G u ∧
        e2 ∈ incidentEdges G u ∧
        G.toGraph.IsLink e1 u x ∧
        G.toGraph.IsLink e2 u x' ∧
        x ∈ (deleteVertex G u).toGraph.vertexSet ∧
        x' ∈ (deleteVertex G u).toGraph.vertexSet ∧
        R.1.1.head? = some x ∧
        R.1.1.getLast? = some x' := by
  simpa only using
    (exists_two_root_edges_with_path_of_no_oneEdgeCut G u hG hu hsize hno_cut)
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_path_selection -/
section
-- lean-constellation: managed-imports-begin




-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β and every vertex u : α, if
IsTwoEdgeConnected G, u ∈ G.toGraph.vertexSet, 1 < G.toGraph.vertexSet.ncard, and every edge label d
: β satisfies ¬ IsOneEdgeCut (deleteVertex G u) d, then there exist distinct edge labels e₁,e₂ : β,
vertices x,x′ : α, and EdgePaths R, P, P′ in H = deleteVertex G u such that e₁ ∈ incidentEdges G u,
e₂ ∈ incidentEdges G u, G.toGraph.IsLink e₁ u x, G.toGraph.IsLink e₂ u x′, and x,x′ ∈
H.toGraph.vertexSet. The path R has vertex-list endpoints x and x′, and P and P′ each have
vertex-list endpoints x and x′; moreover EdgeDisjoint P P′, List.Nodup P.1.2, and List.Nodup P'.1.2.
No distinctness condition is imposed on x and x′, so x = x′ is allowed. The link and path conditions
use the canonical orientation-agnostic GraphModel representation, and no contraction, flow,
SimpleGraph, integer-flow, or additional connectivity hypothesis is assumed.
-/
lemma bridgeFree_path_selection {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hsize : 1 < G.toGraph.vertexSet.ncard)
    (hno_cut : ∀ d : β, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    ∃ (e1 e2 : β) (x x' : α)
        (R P P' : EdgePath (deleteVertex G u)),
      e1 ≠ e2 ∧
        e1 ∈ incidentEdges G u ∧
        e2 ∈ incidentEdges G u ∧
        G.toGraph.IsLink e1 u x ∧
        G.toGraph.IsLink e2 u x' ∧
        x ∈ (deleteVertex G u).toGraph.vertexSet ∧
        x' ∈ (deleteVertex G u).toGraph.vertexSet ∧
        R.1.1.head? = some x ∧
        R.1.1.getLast? = some x' ∧
        P.1.1.head? = some x ∧
        P.1.1.getLast? = some x' ∧
        P'.1.1.head? = some x ∧
        P'.1.1.getLast? = some x' ∧
        EdgeDisjoint P P' ∧
        List.Nodup P.1.2 ∧
        List.Nodup P'.1.2 := by
  obtain ⟨e1, e2, x, x', R, he12, he1, he2, hlink1, hlink2,
      hx, hx', hRhead, hRlast⟩ :=
    bridgeFree_endpoint_reachability G u hG hu hsize hno_cut
  obtain ⟨P, P', hPhead, hPlast, hP'head, hP'last, hdisj, hPnodup,
      hP'nodup⟩ :=
    exists_two_edge_disjoint_paths_of_no_oneEdgeCut_with_nodup G u hG
      e1 e2 x x' he12 he1 he2 hx hx' hlink1 hlink2 R hRhead hRlast hno_cut
  exact ⟨e1, e2, x, x', R, P, P', he12, he1, he2, hlink1, hlink2,
    hx, hx', hRhead, hRlast, hPhead, hPlast, hP'head, hP'last, hdisj,
    hPnodup, hP'nodup⟩
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_isTwoEdgeConnected -/
section
-- lean-constellation: managed-imports-begin








-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, and for every edge-label
set S ⊆ β, if IsTwoEdgeConnected(G), then the canonical contraction contractEdgeSet(G, S) is also
two-edge-connected:
IsTwoEdgeConnected(contractEdgeSet(G, S)).

The edge-label set S is arbitrary; no endpoint-closure, parallel-set, root, or additional
connectivity hypothesis is assumed.
-/
lemma contract_isTwoEdgeConnected {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hG : IsTwoEdgeConnected G) :
    IsTwoEdgeConnected (contractEdgeSet G S) := by
  intro W1 W2 hW1 hW2 hdisj hcover
  let q := identifyEndsMap G S
  let V1 : Set α := G.toGraph.vertexSet ∩ q ⁻¹' W1
  let V2 : Set α := G.toGraph.vertexSet ∩ q ⁻¹' W2
  have hvertex :
      (contractEdgeSet G S).toGraph.vertexSet = q '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges (Graph.map q G.toGraph) S).vertexSet =
      q '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  have hV1 : V1.Nonempty := by
    rcases hW1 with ⟨w, hw⟩
    have hwQ : w ∈ (contractEdgeSet G S).toGraph.vertexSet := by
      rw [← hcover]
      exact Set.mem_union_left W2 hw
    rw [hvertex] at hwQ
    rcases (Set.mem_image q G.toGraph.vertexSet w).1 hwQ with ⟨v, hv, hqv⟩
    refine ⟨v, ?_⟩
    refine ⟨hv, ?_⟩
    change q v ∈ W1
    rw [hqv]
    exact hw
  have hV2 : V2.Nonempty := by
    rcases hW2 with ⟨w, hw⟩
    have hwQ : w ∈ (contractEdgeSet G S).toGraph.vertexSet := by
      rw [← hcover]
      exact Set.mem_union_right W1 hw
    rw [hvertex] at hwQ
    rcases (Set.mem_image q G.toGraph.vertexSet w).1 hwQ with ⟨v, hv, hqv⟩
    refine ⟨v, ?_⟩
    refine ⟨hv, ?_⟩
    change q v ∈ W2
    rw [hqv]
    exact hw
  have hVdisj : Disjoint V1 V2 := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.1 hdisj hv1.2 hv2.2
  have hVcover : V1 ∪ V2 = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro v hv
      rcases hv with hv | hv
      · exact hv.1
      · exact hv.1
    · intro v hv
      have hqv : q v ∈ (contractEdgeSet G S).toGraph.vertexSet := by
        rw [hvertex]
        exact (Set.mem_image q G.toGraph.vertexSet (q v)).2 ⟨v, hv, rfl⟩
      have hside : q v ∈ W1 ∪ W2 := by
        rw [hcover]
        exact hqv
      rcases hside with hside | hside
      · exact Or.inl ⟨hv, hside⟩
      · exact Or.inr ⟨hv, hside⟩
  have hsource : 2 ≤ (cutEdges G V1 V2).ncard :=
    hG V1 V2 hV1 hV2 hVdisj hVcover
  have hcut : cutEdges G V1 V2 ⊆
      cutEdges (contractEdgeSet G S) W1 W2 := by
    intro e he
    change ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ V1 ∧ y ∈ V2 at he
    rcases he with ⟨x, y, hxy, hx, hy⟩
    have hedge : e ∈ G.toGraph.edgeSet := hxy.edge_mem
    have heS : e ∉ S := by
      intro heS
      have heq := identifyEndsMap_source_eq_target_of_mem G S e ⟨hedge, heS⟩
      have hqxy : q x = q y := by
        rcases hxy.eq_and_eq_or_eq_and_eq (G.isLink_source_target e hedge) with h | h
        · simpa [q, h.1, h.2] using heq
        · simpa [q, h.1, h.2] using heq.symm
      have hqy : q x ∈ W2 := by
        simpa [hqxy] using hy.2
      exact Set.disjoint_left.1 hdisj hx.2 hqy
    have hretained : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      (contractEdgeSet_edge_mem_iff G S e).2 ⟨hedge, heS⟩
    have hlink := contractEdgeSet_isLink_of_mem G S e
      ((contractEdgeSet_edge_mem_iff G S e).1 hretained)
    change ∃ a b, (contractEdgeSet G S).toGraph.IsLink e a b ∧
      a ∈ W1 ∧ b ∈ W2
    refine ⟨q x, q y, ?_, hx.2, hy.2⟩
    rcases hxy.eq_and_eq_or_eq_and_eq (G.isLink_source_target e hedge) with h | h
    · simpa [q, h.1, h.2] using hlink
    · simpa [q, h.1, h.2] using hlink.symm
  have hQfinite : (cutEdges (contractEdgeSet G S) W1 W2).Finite := by
    apply (contractEdgeSet G S).edgeSet_finite.subset
    intro e he
    change ∃ x y, (contractEdgeSet G S).toGraph.IsLink e x y ∧
      x ∈ W1 ∧ y ∈ W2 at he
    exact he.choose_spec.choose_spec.1.edge_mem
  exact le_trans hsource (Set.ncard_le_ncard hcut hQfinite)
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertex_mem -/
section
-- lean-constellation: managed-imports-begin





-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every edge set S ⊆ β, and
every vertex u : α, if u ∈ G.toGraph.vertexSet, then identifyEndsMap G S u ∈ (contractEdgeSet G
S).toGraph.vertexSet. Here contractEdgeSet G S is the canonical contraction by S and identifyEndsMap
G S is its canonical endpoint-identification map; no connectivity, endpoint-closure, parallel-set,
root, non-loop, or flow hypothesis is assumed.
-/
lemma contract_vertex_mem {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (u : α)
    (hu : u ∈ G.toGraph.vertexSet) :
    identifyEndsMap G S u ∈ (contractEdgeSet G S).toGraph.vertexSet := by
  have hvertex :
      (contractEdgeSet G S).toGraph.vertexSet =
        identifyEndsMap G S '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges
      (Graph.map (identifyEndsMap G S) G.toGraph) S).vertexSet =
        identifyEndsMap G S '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  rw [hvertex]
  exact (Set.mem_image (identifyEndsMap G S) G.toGraph.vertexSet
    (identifyEndsMap G S u)).2 ⟨u, hu, rfl⟩
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_path_union_data -/
section
-- lean-constellation: managed-imports-begin















-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph (G) with vertex type (alpha) and global edge-label
type (eta), and every root vertex (u : alpha), assume (operatorname{IsTwoEdgeConnected}(G)) and (u
in G.toGraph.vertexSet). Suppose the bridge-free path-selection data consist of distinct global edge
labels (e_1,e_2 : eta), vertices (x,x' : alpha), and EdgePaths (R,P,P') in (G-u =
operatorname{deleteVertex}(G,u)) such that (e_1,e_2 in operatorname{incidentEdges}(G,u)),
(G.toGraph.operatorname{IsLink}(e_1,u,x)), (G.toGraph.operatorname{IsLink}(e_2,u,x')), and (x,x' in
(G-u).toGraph.vertexSet). The vertex-list endpoints of each of (R,P,P') are (x) and (x'), and
(operatorname{EdgeDisjoint}(P,P')). The selected paths additionally satisfy List.Nodup P.1.2 and
List.Nodup P'.1.2. No distinctness condition is imposed on (x) and (x'), so (x=x') is allowed.

Define the finite global edge-label set
[
H = operatorname{pathEdgeSet}(P) cup operatorname{pathEdgeSet}(P')
]
and the finite visited-vertex set
[
U = operatorname{pathVertexSet}(P) cup operatorname{pathVertexSet}(P'),
]
and write (G_1 = operatorname{contractEdgeSet}(G,H)), (w = operatorname{identifyEndsMap}(G,H)(x)),
and (u_1 = operatorname{identifyEndsMap}(G,H)(u)).

Then:

- (U) is nonempty, (U subseteq (G-u).toGraph.vertexSet subseteq G.toGraph.vertexSet), and (u
otin U).
- (H subseteq G.toGraph.edgeSet), and every (e in H) has both (G.source(e)) and (G.target(e)) in
(U). Equivalently, the endpoint region is closed under (H): (G.source(e) in U) if and only if
(G.target(e) in U). Moreover (H) has no edge incident with (u), i.e. (H cap
operatorname{incidentEdges}(G,u)=
arnothing).
- For every (v in U), consider the canonical endpoint-occurrence multiset used by
(operatorname{pathUnion_even_incidence}): it contains, with path-occurrence multiplicity, both
endpoint occurrences of every edge occurrence traversed by (P) and by (P'). The number of
occurrences equal to (v), namely (operatorname{Multiset.countP}(lambda z, z=v,       ext{that
endpoint-occurrence multiset})), is even. Thus repeated edge labels within a path are retained with
their occurrence multiplicity, a loop contributes two endpoint occurrences, and this parity
assertion is not a claim about the cardinality of the deduplicated global-label set (H).
- For every (v in U), the exact set-incidence proposition needed by the extension step is:
  [
  Even (Set.ncard (↑(H.filter (fun e => G.source e = v)) : Set β) +
    Set.ncard (↑(H.filter (fun e => G.target e = v)) : Set β))
  ]
  Thus the source-filter and target-filter cardinalities of the finite global edge-label set H have
even sum, with a loop contributing through both filters.
- The (w)-fiber of the canonical quotient map is exactly (U): every (v in U) satisfies
(operatorname{identifyEndsMap}(G,H)(v)=w), and conversely every vertex mapped to (w) belongs to (U).
In particular (u_1
e w), and (u_1 in G_1.toGraph.vertexSet).
- (G_1) is two-edge-connected and its finite vertex-set measure is non-increasing:
  [
  G_1.toGraph.vertexSet.ncard leq G.toGraph.vertexSet.ncard.
  ]

All edge and vertex sets above use the canonical finite directed multigraph, EdgePath, pathEdgeSet,
and pathVertexSet representations; no alternative simple-graph representation is introduced. The
endpoint-occurrence multiset is only the canonical multiplicity-aware incidence object supplied by
pathUnion_even_incidence, not a new graph or path representation. No nonempty or non-loop hypothesis
on (H) is assumed.
-/
lemma bridgeFree_path_union_data {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (e1 e2 : β) (x x' : α)
    (R P P' : EdgePath (deleteVertex G u))
    (he12 : e1 ≠ e2)
    (he1 : e1 ∈ incidentEdges G u)
    (he2 : e2 ∈ incidentEdges G u)
    (hlink1 : G.toGraph.IsLink e1 u x)
    (hlink2 : G.toGraph.IsLink e2 u x')
    (hx : x ∈ (deleteVertex G u).toGraph.vertexSet)
    (hx' : x' ∈ (deleteVertex G u).toGraph.vertexSet)
    (hRhead : R.1.1.head? = some x)
    (hRlast : R.1.1.getLast? = some x')
    (hPhead : P.1.1.head? = some x)
    (hPlast : P.1.1.getLast? = some x')
    (hP'head : P'.1.1.head? = some x)
    (hP'last : P'.1.1.getLast? = some x')
    (hdisj : EdgeDisjoint P P')
    (hP_nodup : List.Nodup P.1.2)
    (hP'_nodup : List.Nodup P'.1.2) :
    letI : DecidableEq α := Classical.decEq α
    let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
    let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
    let G1 := contractEdgeSet G H
    let u1 := identifyEndsMap G H u
    let occurrences : Multiset α :=
      Multiset.ofList
        ((P.1.2.zip (P.1.1.zip P.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]) ++
          (P'.1.2.zip (P'.1.1.zip P'.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]))
    ∃ w : G1.toGraph.vertexSet,
      w.1 = identifyEndsMap G H x ∧
        H.Finite ∧
        U.Finite ∧
        x ∈ U ∧
        x' ∈ U ∧
        U ⊆ (deleteVertex G u).toGraph.vertexSet ∧
        (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet ∧
        u ∉ U ∧
        (∀ e ∈ H, e ∈ G.toGraph.edgeSet) ∧
        (∀ e ∈ H,
          G.source e ∈ U ∧ G.target e ∈ U) ∧
        (∀ e ∈ H,
          G.source e ∈ U ↔ G.target e ∈ U) ∧
        H ∩ incidentEdges G u = ∅ ∧
        (∀ v ∈ U,
          Even (Multiset.countP (fun z => z = v) occurrences)) ∧
        (∀ v,
          Even
            ((H ∩ {e : β | G.source e = v}).ncard +
              (H ∩ {e : β | G.target e = v}).ncard)) ∧
        (∀ v,
          identifyEndsMap G H v = w.1 ↔ v ∈ U) ∧
        u1 ≠ w.1 ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        IsTwoEdgeConnected G1 ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard := by
  classical
  dsimp only
  have _he12 := he12
  have _he1 := he1
  have _he2 := he2
  have _hlink1 := hlink1
  have _hlink2 := hlink2
  have _hx' := hx'
  have _hRhead := hRhead
  have _hRlast := hRlast
  have path_vertex_mem :
      ∀ (p : EdgePath (deleteVertex G u)) {v : α},
        v ∈ (pathVertexSet p : Set α) →
          v ∈ (deleteVertex G u).toGraph.vertexSet := by
    intro p v hv
    have hne : p.1.1 ≠ [] := by
      intro h
      have hlen := p.2.1
      simp [h] at hlen
    have hv' :
        v = p.1.1.head hne ∨ v = p.1.1.getLast hne ∨ v ∈ p.1.1 := by
      simpa only [pathVertexSet, Finset.mem_coe, Finset.mem_insert,
        List.mem_toFinset] using hv
    rcases hv' with rfl | rfl | hv'
    · exact p.2.2.1 _ (List.head_mem hne)
    · exact p.2.2.1 _ (List.getLast_mem hne)
    · exact p.2.2.1 _ hv'
  have path_vertex_of_list :
      ∀ (p : EdgePath (deleteVertex G u)) {v : α},
        v ∈ p.1.1 → v ∈ (pathVertexSet p : Set α) := by
    intro p v hv
    simpa [pathVertexSet] using hv
  have path_vertex_list_mem :
      ∀ (p : EdgePath (deleteVertex G u)) {v : α},
        v ∈ (pathVertexSet p : Set α) → v ∈ p.1.1 := by
    intro p v hv
    have hne : p.1.1 ≠ [] := by
      intro h
      have hlen := p.2.1
      simp [h] at hlen
    have hv' :
        v = p.1.1.head hne ∨ v = p.1.1.getLast hne ∨ v ∈ p.1.1 := by
      simpa only [pathVertexSet, Finset.mem_coe, Finset.mem_insert,
        List.mem_toFinset] using hv
    rcases hv' with rfl | rfl | hv'
    · exact List.head_mem hne
    · exact List.getLast_mem hne
    · exact hv'
  have list_head_mem :
      ∀ (l : List α) {v : α}, l.head? = some v → v ∈ l := by
    intro l
    cases l with
    | nil =>
        intro v hv
        simp at hv
    | cons a l =>
        intro v hv
        simp at hv
        simp [hv]
  have list_last_mem :
      ∀ (l : List α) {v : α}, l.getLast? = some v → v ∈ l := by
    intro l
    induction l with
    | nil =>
        intro v hv
        simp at hv
    | cons a l ih =>
        intro v hv
        cases l with
        | nil =>
            simp at hv
            simp [hv]
        | cons b l =>
            have hv' : (b :: l).getLast? = some v := by
              simpa using hv
            have hmem := ih hv'
            simp [hmem]
  let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
  let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
  let q := identifyEndsMap G H
  let G1 := contractEdgeSet G H
  let u1 := q u
  let occurrences : Multiset α :=
    Multiset.ofList
      ((P.1.2.zip (P.1.1.zip P.1.1.tail)).flatMap
          (fun step => [step.2.1, step.2.2]) ++
        (P'.1.2.zip (P'.1.1.zip P'.1.1.tail)).flatMap
          (fun step => [step.2.1, step.2.2]))
  have path_edge_mem :
      ∀ (p : EdgePath (deleteVertex G u)) {e : β},
        e ∈ (pathEdgeSet p : Set β) →
          e ∈ (deleteVertex G u).toGraph.edgeSet := by
    intro p e he
    apply p.2.2.2.1 e
    simpa [pathEdgeSet] using he
  have list_link_of_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ step ∈ es.zip (vs.zip vs.tail),
          (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2) →
        ∀ e ∈ es, ∃ a b, a ∈ vs ∧ b ∈ vs ∧
          (deleteVertex G u).toGraph.IsLink e a b := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hfor e he
        simp at he
    | cons e es ih =>
        intro hlen hfor e' he'
        cases vs with
        | nil =>
            simp at hlen
        | cons a vs =>
            cases vs with
            | nil =>
                simp at hlen
            | cons b vs =>
                have hlen' : (b :: vs).length = es.length + 1 := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hfirst :
                    (deleteVertex G u).toGraph.IsLink e a b := by
                  apply hfor (e, (a, b))
                  simp
                have htail :
                    ∀ step ∈ es.zip ((b :: vs).zip (b :: vs).tail),
                      (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
                  intro step hstep
                  apply hfor step
                  have hmem :
                      step = (e, (a, b)) ∨
                        step ∈ es.zip ((b :: vs).zip (b :: vs).tail) :=
                    Or.inr hstep
                  simpa using hmem
                simp only [List.mem_cons] at he'
                rcases he' with rfl | he'
                · exact ⟨a, b, by simp, by simp, hfirst⟩
                · rcases ih (b :: vs) hlen' htail e' he' with
                    ⟨a', b', ha', hb', hlink'⟩
                  exact ⟨a', b', by simp [ha'], by simp [hb'], hlink'⟩
  have path_edge_endpoints :
      ∀ (p : EdgePath (deleteVertex G u)) {e : β},
        e ∈ (pathEdgeSet p : Set β) →
          G.source e ∈ (pathVertexSet p : Set α) ∧
            G.target e ∈ (pathVertexSet p : Set α) := by
    intro p e he
    have helist : e ∈ p.1.2 := by
      simpa [pathEdgeSet] using he
    have hfor :
        ∀ step ∈ p.1.2.zip (p.1.1.zip p.1.1.tail),
          (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
      intro step hstep
      exact (List.forall_iff_forall_mem.mp p.2.2.2.2) step hstep
    rcases list_link_of_mem p.1.1 p.1.2 p.2.1 hfor e helist with
      ⟨a, b, ha, hb, hab⟩
    have habG : G.toGraph.IsLink e a b := by
      have hab' := hab
      rw [deleteVertex, Graph.deleteVerts_isLink] at hab'
      exact hab'.1
    have hedge : e ∈ G.toGraph.edgeSet := habG.edge_mem
    have hst := G.isLink_source_target e hedge
    rcases habG.eq_and_eq_or_eq_and_eq hst with h | h
    · exact ⟨h.1 ▸ path_vertex_of_list p ha,
        h.2 ▸ path_vertex_of_list p hb⟩
    · exact ⟨h.2 ▸ path_vertex_of_list p hb,
        h.1 ▸ path_vertex_of_list p ha⟩
  have head_value_eq :
      ∀ (l : List α) {v : α} (hne : l ≠ []),
        l.head? = some v → l.head hne = v := by
    intro l v hne hv
    cases l with
    | nil =>
        exact False.elim (hne rfl)
    | cons a as =>
        simpa using hv
  have q_eq_of_link :
      ∀ {e : β} {a b : α}, e ∈ H →
        (deleteVertex G u).toGraph.IsLink e a b → q a = q b := by
    intro e a b he hab
    have hab' := hab
    rw [deleteVertex, Graph.deleteVerts_isLink] at hab'
    have hedge : e ∈ G.toGraph.edgeSet := hab'.1.edge_mem
    have hst := G.isLink_source_target e hedge
    have hqst := identifyEndsMap_source_eq_target_of_mem G H e ⟨hedge, he⟩
    rcases hab'.1.eq_and_eq_or_eq_and_eq hst with h | h
    · simpa [q, h.1, h.2] using hqst
    · simpa [q, h.1, h.2] using hqst.symm
  have list_q_mem :
      ∀ (vs : List α) (es : List β),
        vs.length = es.length + 1 →
        (∀ step ∈ es.zip (vs.zip vs.tail),
          (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2) →
        (∀ e ∈ es, e ∈ H) →
        ∀ (hne : vs ≠ []), ∀ v ∈ vs,
          q v = q (vs.head hne) := by
    intro vs es
    induction es generalizing vs with
    | nil =>
        intro hlen hfor hes hne v hv
        cases vs with
        | nil =>
            exact False.elim (hne rfl)
        | cons a vs =>
            cases vs with
            | nil =>
                have hv' : v = a := by
                  simpa using hv
                subst v
                rfl
            | cons b vs =>
                simp at hlen
    | cons e es ih =>
        intro hlen hfor hes hne v hv
        cases vs with
        | nil =>
            simp at hlen
        | cons a vs =>
            cases vs with
            | nil =>
                simp at hlen
            | cons b vs =>
                have hlen' : (b :: vs).length = es.length + 1 := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hfirst :
                    (deleteVertex G u).toGraph.IsLink e a b := by
                  apply hfor (e, (a, b))
                  simp
                have hqfirst : q a = q b :=
                  q_eq_of_link (hes e (by simp)) hfirst
                have htail :
                    ∀ step ∈ es.zip ((b :: vs).zip (b :: vs).tail),
                      (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
                  intro step hstep
                  apply hfor step
                  have hmem :
                      step = (e, (a, b)) ∨
                        step ∈ es.zip ((b :: vs).zip (b :: vs).tail) :=
                    Or.inr hstep
                  simpa using hmem
                have hEstail : ∀ e' ∈ es, e' ∈ H := by
                  intro e' he'
                  apply hes e'
                  simp [he']
                simp only [List.mem_cons] at hv
                rcases hv with rfl | hv
                · rfl
                · have hqv := ih (b :: vs) hlen' htail hEstail
                    (by simp) v (by simpa using hv)
                  have hqv' : q v = q b := by
                    simpa using hqv
                  simpa using hqv'.trans hqfirst.symm
  have hPhead_mem : x ∈ (pathVertexSet P : Set α) := by
    exact path_vertex_of_list P (list_head_mem P.1.1 hPhead)
  have hPlast_mem : x' ∈ (pathVertexSet P : Set α) := by
    exact path_vertex_of_list P (list_last_mem P.1.1 hPlast)
  have hP'head_mem : x ∈ (pathVertexSet P' : Set α) := by
    exact path_vertex_of_list P' (list_head_mem P'.1.1 hP'head)
  have hP'last_mem : x' ∈ (pathVertexSet P' : Set α) := by
    exact path_vertex_of_list P' (list_last_mem P'.1.1 hP'last)
  have hxU : x ∈ U := by
    change x ∈ (pathVertexSet P : Set α) ∪ (pathVertexSet P' : Set α)
    exact Or.inl hPhead_mem
  have hx'U : x' ∈ U := by
    change x' ∈ (pathVertexSet P : Set α) ∪ (pathVertexSet P' : Set α)
    exact Or.inl hPlast_mem
  have hdel_vertex_subset :
      (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet := by
    intro v hv
    have hv' : v ∈ G.toGraph.vertexSet \ ({u} : Set α) := by
      simpa [deleteVertex] using hv
    exact hv'.1
  have hu_not_del : u ∉ (deleteVertex G u).toGraph.vertexSet := by
    intro hu'
    rw [deleteVertex, Graph.vertexSet_deleteVerts] at hu'
    exact hu'.2 rfl
  have hUdel : U ⊆ (deleteVertex G u).toGraph.vertexSet := by
    intro v hv
    change v ∈ (pathVertexSet P : Set α) ∪ (pathVertexSet P' : Set α) at hv
    rcases hv with hv | hv
    · exact path_vertex_mem P hv
    · exact path_vertex_mem P' hv
  have hUsubG : U ⊆ G.toGraph.vertexSet := hUdel.trans hdel_vertex_subset
  have hu_not_U : u ∉ U := by
    intro hu'
    exact hu_not_del (hUdel hu')
  have hdel_edge_subset :
      (deleteVertex G u).toGraph.edgeSet ⊆ G.toGraph.edgeSet := by
    intro e he
    have he' : e ∈ (G.toGraph.deleteVerts ({u} : Set α)).edgeSet := by
      simpa [deleteVertex] using he
    rw [Graph.edgeSet_deleteVerts] at he'
    rcases he' with ⟨a, b, hab, ha, hb⟩
    exact hab.edge_mem
  have hHedge : H ⊆ G.toGraph.edgeSet := by
    intro e he
    have he' : e ∈ (pathEdgeSet P : Set β) ∨
        e ∈ (pathEdgeSet P' : Set β) := by
      simpa [H] using he
    rcases he' with he' | he'
    · exact hdel_edge_subset (path_edge_mem P he')
    · exact hdel_edge_subset (path_edge_mem P' he')
  have hHend :
      ∀ e ∈ H, G.source e ∈ U ∧ G.target e ∈ U := by
    intro e he
    have he' : e ∈ (pathEdgeSet P : Set β) ∨
        e ∈ (pathEdgeSet P' : Set β) := by
      simpa [H] using he
    rcases he' with he' | he'
    · have hend := path_edge_endpoints P he'
      exact ⟨by
          change G.source e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inl hend.1,
        by
          change G.target e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inl hend.2⟩
    · have hend := path_edge_endpoints P' he'
      exact ⟨by
          change G.source e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inr hend.1,
        by
          change G.target e ∈ (pathVertexSet P : Set α) ∪
            (pathVertexSet P' : Set α)
          exact Or.inr hend.2⟩
  have hclosed : ∀ e ∈ H,
      G.source e ∈ U ↔ G.target e ∈ U := by
    intro e he
    exact ⟨fun _ => (hHend e he).2, fun _ => (hHend e he).1⟩
  have hHroot : H ∩ incidentEdges G u = ∅ := by
    ext e
    constructor
    · intro he
      exfalso
      have heH : e ∈ H := he.1
      have heInc : G.toGraph.Inc e u := by
        simpa [incidentEdges] using he.2
      rcases heInc with ⟨v, hlink⟩
      have hst := G.isLink_source_target e (hHedge heH)
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · have huU : u ∈ U := by
          rw [h.1]
          exact (hHend e heH).1
        exact hu_not_U huU
      · have huU : u ∈ U := by
          rw [h.1]
          exact (hHend e heH).2
        exact hu_not_U huU
    · intro he
      simp at he
  have hfirst : P.1.1.head? = P'.1.1.head? := by
    calc
      P.1.1.head? = some x := hPhead
      _ = P'.1.1.head? := hP'head.symm
  have hlast : P.1.1.getLast? = P'.1.1.getLast? := by
    calc
      P.1.1.getLast? = some x' := hPlast
      _ = P'.1.1.getLast? := hP'last.symm
  have hparity :
      ∀ v ∈ U, Even (Multiset.countP (fun z => z = v) occurrences) := by
    intro v hv
    have hp := pathUnion_even_incidence P P' hfirst hlast hdisj
    dsimp only at hp
    apply hp v
    simpa [U] using hv
  have hset_even :
      ∀ v,
        Even
          ((H ∩ {e : β | G.source e = v}).ncard +
            (H ∩ {e : β | G.target e = v}).ncard) := by
    intro v
    have hprovider :=
      pathUnion_even_set_incidence P P' hfirst hlast hdisj hP_nodup hP'_nodup
    dsimp only at hprovider
    have hsource :
        (↑((pathEdgeSet P ∪ pathEdgeSet P').filter
          (fun e => (deleteVertex G u).source e = v)) : Set β) =
          H ∩ {e : β | G.source e = v} := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_union]
      rfl
    have htarget :
        (↑((pathEdgeSet P ∪ pathEdgeSet P').filter
          (fun e => (deleteVertex G u).target e = v)) : Set β) =
          H ∩ {e : β | G.target e = v} := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_union]
      rfl
    simpa only [hsource, htarget] using hprovider v
  have hEsP : ∀ e ∈ P.1.2, e ∈ H := by
    intro e he
    change e ∈ (pathEdgeSet P : Set β) ∪ (pathEdgeSet P' : Set β)
    exact Or.inl (by simpa [pathEdgeSet] using he)
  have hEsP' : ∀ e ∈ P'.1.2, e ∈ H := by
    intro e he
    change e ∈ (pathEdgeSet P : Set β) ∪ (pathEdgeSet P' : Set β)
    exact Or.inr (by simpa [pathEdgeSet] using he)
  have hforP :
      ∀ step ∈ P.1.2.zip (P.1.1.zip P.1.1.tail),
        (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
    intro step hstep
    exact (List.forall_iff_forall_mem.mp P.2.2.2.2) step hstep
  have hforP' :
      ∀ step ∈ P'.1.2.zip (P'.1.1.zip P'.1.1.tail),
        (deleteVertex G u).toGraph.IsLink step.1 step.2.1 step.2.2 := by
    intro step hstep
    exact (List.forall_iff_forall_mem.mp P'.2.2.2.2) step hstep
  have hneP : P.1.1 ≠ [] := by
    intro h
    have hlen := P.2.1
    simp [h] at hlen
  have hneP' : P'.1.1 ≠ [] := by
    intro h
    have hlen := P'.2.1
    simp [h] at hlen
  have hqP : ∀ v ∈ P.1.1, q v = q x := by
    intro v hv
    have hqv := list_q_mem P.1.1 P.1.2 P.2.1 hforP hEsP hneP v hv
    have hhead := head_value_eq P.1.1 hneP hPhead
    calc
      q v = q (P.1.1.head hneP) := hqv
      _ = q x := by rw [hhead]
  have hqP' : ∀ v ∈ P'.1.1, q v = q x := by
    intro v hv
    have hqv := list_q_mem P'.1.1 P'.1.2 P'.2.1 hforP' hEsP' hneP' v hv
    have hhead := head_value_eq P'.1.1 hneP' hP'head
    calc
      q v = q (P'.1.1.head hneP') := hqv
      _ = q x := by rw [hhead]
  have hw : ∀ v ∈ U, q v = q x := by
    intro v hv
    change v ∈ (pathVertexSet P : Set α) ∪
      (pathVertexSet P' : Set α) at hv
    rcases hv with hv | hv
    · exact hqP v (path_vertex_list_mem P hv)
    · exact hqP' v (path_vertex_list_mem P' hv)
  have hHfinite : H.Finite := G.edgeSet_finite.subset hHedge
  have hUfinite : U.Finite :=
    (deleteVertex G u).vertexSet_finite.subset hUdel
  have hxG : x ∈ G.toGraph.vertexSet := hdel_vertex_subset hx
  have hxG1 : q x ∈ G1.toGraph.vertexSet := by
    simpa [q, G1] using contract_vertex_mem G H x hxG
  let w : G1.toGraph.vertexSet := ⟨q x, hxG1⟩
  have hfiber : ∀ v, q v = w.1 ↔ v ∈ U := by
    have hf := identifyEndsMap_fiber_eq_of_closed G H U (q x)
      ⟨x, hxU⟩ hclosed hw
    simpa [w] using hf
  have hu1neq : u1 ≠ w.1 := by
    intro h
    have huU : u ∈ U := by
      apply (hfiber u).mp
      simpa [u1] using h
    exact hu_not_U huU
  have hu1mem : u1 ∈ G1.toGraph.vertexSet := by
    simpa [u1, q, G1] using contract_vertex_mem G H u hu
  have hG1 : IsTwoEdgeConnected G1 := by
    simpa [G1] using contract_isTwoEdgeConnected G H hG
  have hvertex :
      G1.toGraph.vertexSet = q '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges (Graph.map q G.toGraph) H).vertexSet =
      q '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  have hmeasure :
      G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard := by
    rw [hvertex]
    exact Set.ncard_image_le G.vertexSet_finite
  refine ⟨w, ?_, hHfinite, hUfinite, hxU, hx'U, hUdel,
    hdel_vertex_subset, hu_not_U, hHedge, hHend, hclosed, hHroot,
    hparity, hset_even, hfiber, hu1neq, hu1mem, hG1, hmeasure⟩
  rfl
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertexSet_ncard_lt -/
section
-- lean-constellation: managed-imports-begin











-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, and every edge-label set
S ⊆ β, suppose there exist an edge e ∈ S and distinct vertices x, y : α such that e ∈
G.toGraph.edgeSet and G.toGraph.IsLink(e, x, y). Then contracting S strictly decreases the
cardinality of the vertex set:
(contractEdgeSet(G, S)).toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard.

The non-loop-edge witness e ∈ S, together with its distinct linked endpoints x and y, is an explicit
hypothesis. No endpoint-closure, parallel-set, root, connectivity, SimpleGraph, or integer-flow
hypothesis is assumed.
-/
lemma contract_vertexSet_ncard_lt {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (h_witness :
      ∃ e ∈ S, ∃ x y : α,
        x ≠ y ∧ e ∈ G.toGraph.edgeSet ∧ G.toGraph.IsLink e x y) :
    (contractEdgeSet G S).toGraph.vertexSet.ncard <
      G.toGraph.vertexSet.ncard := by
  classical
  rcases h_witness with ⟨e, heS, x, y, hxy, heG, hlink⟩
  let q := identifyEndsMap G S
  have hxV : x ∈ G.toGraph.vertexSet := hlink.left_mem
  have hyV : y ∈ G.toGraph.vertexSet := hlink.right_mem
  have hqxy : q x = q y := by
    have heq := identifyEndsMap_source_eq_target_of_mem G S e ⟨heG, heS⟩
    rcases hlink.eq_and_eq_or_eq_and_eq (G.isLink_source_target e heG) with h | h
    · simpa [q, h.1, h.2] using heq
    · simpa [q, h.1, h.2] using heq.symm
  have hvertex :
      (contractEdgeSet G S).toGraph.vertexSet = q '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges (Graph.map q G.toGraph) S).vertexSet =
      q '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  let Vminus : Set α := G.toGraph.vertexSet \ {y}
  have hVminusfinite : Vminus.Finite := by
    dsimp [Vminus]
    exact G.vertexSet_finite.sdiff
  have hxminus : x ∈ Vminus := by
    refine ⟨hxV, ?_⟩
    simpa only [Set.mem_singleton_iff] using hxy
  have himage : q '' G.toGraph.vertexSet = q '' Vminus := by
    apply Set.Subset.antisymm
    · intro z hz
      rcases (Set.mem_image q G.toGraph.vertexSet z).1 hz with ⟨v, hv, rfl⟩
      by_cases hvy : v = y
      · subst v
        exact (Set.mem_image q Vminus (q y)).2 ⟨x, hxminus, hqxy⟩
      · apply (Set.mem_image q Vminus (q v)).2
        refine ⟨v, ?_, rfl⟩
        refine ⟨hv, ?_⟩
        simpa only [Set.mem_singleton_iff] using hvy
    · intro z hz
      rcases (Set.mem_image q Vminus z).1 hz with ⟨v, hv, rfl⟩
      exact (Set.mem_image q G.toGraph.vertexSet (q v)).2 ⟨v, hv.1, rfl⟩
  have hdiff_toFinset :
      hVminusfinite.toFinset = G.vertexSet_finite.toFinset.erase y := by
    have hsingleton : ({y} : Set α).Finite := by simp
    have h := Set.Finite.toFinset_sdiff G.vertexSet_finite hsingleton hVminusfinite
    simpa [Vminus, Finset.erase_eq] using h
  have hyfin : y ∈ G.vertexSet_finite.toFinset :=
    G.vertexSet_finite.mem_toFinset.mpr hyV
  have hstrict : Vminus.ncard < G.toGraph.vertexSet.ncard := by
    calc
      Vminus.ncard = hVminusfinite.toFinset.card :=
        Set.ncard_eq_toFinset_card Vminus hVminusfinite
      _ = (G.vertexSet_finite.toFinset.erase y).card := by rw [← hdiff_toFinset]
      _ < G.vertexSet_finite.toFinset.card := Finset.card_erase_lt_of_mem hyfin
      _ = G.toGraph.vertexSet.ncard :=
        (Set.ncard_eq_toFinset_card G.toGraph.vertexSet G.vertexSet_finite).symm
  calc
    (contractEdgeSet G S).toGraph.vertexSet.ncard =
        (q '' G.toGraph.vertexSet).ncard := by rw [hvertex]
    _ = (q '' Vminus).ncard := by rw [himage]
    _ ≤ Vminus.ncard := Set.ncard_image_le hVminusfinite
    _ < G.toGraph.vertexSet.ncard := hstrict
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_parallel_contraction_data -/
section
-- lean-constellation: managed-imports-begin







-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph (G) with vertex type (alpha) and global edge-label
type (eta), take a root vertex (u : alpha) and the canonical bridge-free path-union package
supplied by the proved (operatorname{bridgeFree_path_union_data}) helper. Thus
(operatorname{IsTwoEdgeConnected}(G)), (u in G.toGraph.vertexSet), and the selected data include
distinct global labels (e_1,e_2 : eta), vertices (x,x' : alpha), and EdgePaths (R,P,P') in
(G-u=operatorname{deleteVertex}(G,u)), with (e_1,e_2 in operatorname{incidentEdges}(G,u)),
(G.toGraph.operatorname{IsLink}(e_1,u,x)), (G.toGraph.operatorname{IsLink}(e_2,u,x')), (x,x' in
(G-u).toGraph.vertexSet), matching vertex-list endpoints (x,x') for (R,P,P'), and
(operatorname{EdgeDisjoint}(P,P')). The possibility (x=x') is retained.

Let
[
H=operatorname{pathEdgeSet}(P)cupoperatorname{pathEdgeSet}(P'),qquad
U=operatorname{pathVertexSet}(P)cupoperatorname{pathVertexSet}(P'),
]
[
G_1=operatorname{contractEdgeSet}(G,H),qquad
w=operatorname{identifyEndsMap}(G,H)(x),qquad
u_1=operatorname{identifyEndsMap}(G,H)(u),
]
with the proved package conclusions that (U) is nonempty, (u
otin U), (Hsubseteq G.toGraph.edgeSet) has both endpoints in (U) and no edge incident with (u), the
(w)-fiber of (operatorname{identifyEndsMap}(G,H)) is exactly (U), (u_1
e w), (u_1in G_1.toGraph.vertexSet), (operatorname{IsTwoEdgeConnected}(G_1)), and
(G_1.toGraph.vertexSet.ncardleq G.toGraph.vertexSet.ncard).

Define the source's root-to-(U) edge set, using orientation-agnostic links and the original global
labels, by
[
S={ein G.toGraph.edgeSet: exists vin U, G.toGraph.operatorname{IsLink}(e,u,v)},
]
and define
[
G_2=operatorname{contractEdgeSet}(G_1,S),qquad
u_2=operatorname{identifyEndsMap}(G_1,S)(u_1).
]

Then:

- (S) consists only of surviving labels: (Ssubseteq G.toGraph.edgeSetsetminus H), hence (Ssubseteq
G_1.toGraph.edgeSet). The two selected labels satisfy (e_1in S), (e_2in S), and (e_1
e e_2).
- The original-root image and the (H)-fiber vertex are distinct vertices of (G_1), and every (ein S)
has the orientation-agnostic link (G_1.toGraph.operatorname{IsLink}(e,u_1,w)). Consequently (S) is a
loopless parallel set in (G_1): (operatorname{IsParallelSet}(G_1,S)), with all parallel edge labels
retained separately.
- The second quotient has the exact retained-edge description (ein G_2.toGraph.edgeSet) if and only
if (ein G_1.toGraph.edgeSet) and (e
otin S). The final root is the common image of the two pre-contraction vertices:
  [
  operatorname{identifyEndsMap}(G_1,S)(u_1)
  =operatorname{identifyEndsMap}(G_1,S)(w)
  =u_2,
  ]
  the (u_2)-fiber is exactly ({u_1,w}), and (u_2in G_2.toGraph.vertexSet).
- (G_2) is two-edge-connected. The two selected labels provide a surviving non-loop witness between
the distinct vertices (u_1,w), so
  [
  G_2.toGraph.vertexSet.ncard
  <G_1.toGraph.vertexSet.ncard
  leq G.toGraph.vertexSet.ncard,
  ]
  and hence (G_2.toGraph.vertexSet.ncard<G.toGraph.vertexSet.ncard).
- For every retained label (ein G.toGraph.edgeSetsetminus H), the canonical star correspondences at
the two pre-contraction vertices are
  [
  einoperatorname{inStar}(G_1,u_1)iff einoperatorname{inStar}(G,u),
  qquad
  einoperatorname{outStar}(G_1,u_1)iff einoperatorname{outStar}(G,u),
  ]
  [
  einoperatorname{inStar}(G_1,w)iff G.target(e)in U,
  qquad
  einoperatorname{outStar}(G_1,w)iff G.source(e)in U.
  ]
  Equivalently, on retained labels,
  [
  einoperatorname{incidentEdges}(G_1,u_1)
  iff einoperatorname{incidentEdges}(G,u),
  ]
  and
  [
  einoperatorname{incidentEdges}(G_1,w)
  iff G.source(e)in U lor G.target(e)in U.
  ]
- For every retained label (ein G_1.toGraph.edgeSetsetminus S), the final-root star and incidence
correspondences are
  [
  einoperatorname{inStar}(G_2,u_2)
  iff einoperatorname{inStar}(G_1,u_1) lor einoperatorname{inStar}(G_1,w),
  ]
  [
  einoperatorname{outStar}(G_2,u_2)
  iff einoperatorname{outStar}(G_1,u_1) lor einoperatorname{outStar}(G_1,w),
  ]
  and
  [
  einoperatorname{incidentEdges}(G_2,u_2)
  iff einoperatorname{incidentEdges}(G_1,u_1) lor einoperatorname{incidentEdges}(G_1,w).
  ]

All sets use the canonical finite directed multigraph and global edge-label representation; loops
and parallel labels in (G), (H), and the retained edge sets are not simplified or replaced. No
nonempty or non-loop hypothesis is imposed on (H); only the derived set (S) is nonempty and loopless
because it contains the two distinct selected root labels and links them between (u_1) and (w).
-/
lemma bridgeFree_parallel_contraction_data {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (e1 e2 : β) (x x' : α)
    (R P P' : EdgePath (deleteVertex G u))
    (he12 : e1 ≠ e2)
    (he1 : e1 ∈ incidentEdges G u)
    (he2 : e2 ∈ incidentEdges G u)
    (hlink1 : G.toGraph.IsLink e1 u x)
    (hlink2 : G.toGraph.IsLink e2 u x')
    (hx : x ∈ (deleteVertex G u).toGraph.vertexSet)
    (hx' : x' ∈ (deleteVertex G u).toGraph.vertexSet)
    (hRhead : R.1.1.head? = some x)
    (hRlast : R.1.1.getLast? = some x')
    (hPhead : P.1.1.head? = some x)
    (hPlast : P.1.1.getLast? = some x')
    (hP'head : P'.1.1.head? = some x)
    (hP'last : P'.1.1.getLast? = some x')
    (hdisj : EdgeDisjoint P P') :
    letI : DecidableEq α := Classical.decEq α
    let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
    let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
    let G1 := contractEdgeSet G H
    let u1 := identifyEndsMap G H u
    let occurrences : Multiset α :=
      Multiset.ofList
        ((P.1.2.zip (P.1.1.zip P.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]) ++
          (P'.1.2.zip (P'.1.1.zip P'.1.1.tail)).flatMap
            (fun step => [step.2.1, step.2.2]))
    (∃ w : G1.toGraph.vertexSet,
      w.1 = identifyEndsMap G H x ∧
        H.Finite ∧
        U.Finite ∧
        x ∈ U ∧
        x' ∈ U ∧
        U ⊆ (deleteVertex G u).toGraph.vertexSet ∧
        (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet ∧
        u ∉ U ∧
        (∀ e ∈ H, e ∈ G.toGraph.edgeSet) ∧
        (∀ e ∈ H,
          G.source e ∈ U ∧ G.target e ∈ U) ∧
        (∀ e ∈ H,
          G.source e ∈ U ↔ G.target e ∈ U) ∧
        H ∩ incidentEdges G u = ∅ ∧
        (∀ v ∈ U,
          Even (Multiset.countP (fun z => z = v) occurrences)) ∧
        (∀ v,
          identifyEndsMap G H v = w.1 ↔ v ∈ U) ∧
        u1 ≠ w.1 ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        IsTwoEdgeConnected G1 ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard) →
    let S : Set β :=
      {e : β | e ∈ G.toGraph.edgeSet ∧
        ∃ v ∈ U, G.toGraph.IsLink e u v}
    let G2 := contractEdgeSet G1 S
    let u2 := identifyEndsMap G1 S u1
    ∃ w : G1.toGraph.vertexSet,
      w.1 = identifyEndsMap G H x ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        u1 ≠ w.1 ∧
        S.Nonempty ∧
        S ⊆ G.toGraph.edgeSet \ H ∧
        S ⊆ G1.toGraph.edgeSet ∧
        (e1 ≠ e2 ∧ e1 ∈ S ∧ e2 ∈ S) ∧
        (∀ e ∈ S, G1.toGraph.IsLink e u1 w.1) ∧
        IsParallelSet G1 S ∧
        (∀ e,
          e ∈ G2.toGraph.edgeSet ↔
            e ∈ G1.toGraph.edgeSet ∧ e ∉ S) ∧
        identifyEndsMap G1 S u1 = u2 ∧
        identifyEndsMap G1 S w.1 = u2 ∧
        (∀ z,
          identifyEndsMap G1 S z = u2 ↔ z = u1 ∨ z = w.1) ∧
        u2 ∈ G2.toGraph.vertexSet ∧
        IsTwoEdgeConnected G2 ∧
        G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard ∧
        G2.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard ∧
        (∀ e ∈ G.toGraph.edgeSet \ H,
          (e ∈ inStar G1 u1 ↔ e ∈ inStar G u) ∧
            (e ∈ outStar G1 u1 ↔ e ∈ outStar G u) ∧
            (e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u) ∧
            (e ∈ inStar G1 w.1 ↔ G.target e ∈ U) ∧
            (e ∈ outStar G1 w.1 ↔ G.source e ∈ U) ∧
            (e ∈ incidentEdges G1 w.1 ↔
              G.source e ∈ U ∨ G.target e ∈ U)) ∧
        (∀ e ∈ G1.toGraph.edgeSet \ S,
          (e ∈ inStar G2 u2 ↔
            e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1) ∧
            (e ∈ outStar G2 u2 ↔
              e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1) ∧
            (e ∈ incidentEdges G2 u2 ↔
              e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1)) := by
  classical
  dsimp only
  have _hG := hG
  have _hu := hu
  have _he1 := he1
  have _he2 := he2
  have _hx := hx
  have _hx' := hx'
  have _hRhead := hRhead
  have _hRlast := hRlast
  have _hPhead := hPhead
  have _hPlast := hPlast
  have _hP'head := hP'head
  have _hP'last := hP'last
  have _hdisj := hdisj
  intro hdata
  rcases hdata with ⟨w, hwx, hHfinite, hUfinite, hxU, hx'U, hUdel,
    hdelG, huU, hHedge, hHend, hclosed, hHroot, hparity, hfiber,
    hu1neq, hu1mem, hG1, hmeasure⟩
  let H : Set β := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
  let U : Set α := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
  let q := identifyEndsMap G H
  let G1 := contractEdgeSet G H
  let u1 := q u
  have hwx' : w.1 = q x := by
    simpa [q, H] using hwx
  have hHfinite' : H.Finite := by
    exact hHfinite
  have hUfinite' : U.Finite := by
    exact hUfinite
  have hxU' : x ∈ U := by
    simpa [U] using hxU
  have hx'U' : x' ∈ U := by
    simpa [U] using hx'U
  have hUdel' : U ⊆ (deleteVertex G u).toGraph.vertexSet := by
    simpa [U] using hUdel
  have hdelG' : (deleteVertex G u).toGraph.vertexSet ⊆ G.toGraph.vertexSet :=
    hdelG
  have huU' : u ∉ U := by
    simpa [U] using huU
  have hHedge' : ∀ e ∈ H, e ∈ G.toGraph.edgeSet := by
    simpa [H] using hHedge
  have hHend' : ∀ e ∈ H,
      G.source e ∈ U ∧ G.target e ∈ U := by
    simpa [H, U] using hHend
  have hclosed' : ∀ e ∈ H,
      G.source e ∈ U ↔ G.target e ∈ U := by
    simpa [H, U] using hclosed
  have hHroot' : H ∩ incidentEdges G u = ∅ := by
    simpa [H] using hHroot
  have hfiber' : ∀ v, q v = w.1 ↔ v ∈ U := by
    simpa [q, H, U] using hfiber
  have hu1neq' : u1 ≠ w.1 := by
    simpa [u1, q] using hu1neq
  have hu1mem' : u1 ∈ G1.toGraph.vertexSet := by
    simpa [u1, q, G1] using hu1mem
  have hG1' : IsTwoEdgeConnected G1 := by
    simpa [G1, H] using hG1
  have hmeasure' : G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard := by
    simpa [G1, H] using hmeasure
  let S : Set β :=
    {e : β | e ∈ G.toGraph.edgeSet ∧ ∃ v ∈ U, G.toGraph.IsLink e u v}
  let G2 := contractEdgeSet G1 S
  let u2 := identifyEndsMap G1 S u1
  have hSsub : S ⊆ G.toGraph.edgeSet \ H := by
    intro e he
    rcases he with ⟨heG, v, hvU, hlink⟩
    refine ⟨heG, ?_⟩
    intro heH
    have hinc : e ∈ incidentEdges G u := by
      apply (mem_incidentEdges G u e).1.mpr
      exact ⟨v, hlink⟩
    have hempty : e ∈ (∅ : Set β) := by
      rw [← hHroot']
      exact ⟨heH, hinc⟩
    simp at hempty
  have hSsubG1 : S ⊆ G1.toGraph.edgeSet := by
    intro e he
    exact (contractEdgeSet_edge_mem_iff G H e).2 (hSsub he)
  have he1G : e1 ∈ G.toGraph.edgeSet := hlink1.edge_mem
  have he2G : e2 ∈ G.toGraph.edgeSet := hlink2.edge_mem
  have hS1 : e1 ∈ S := by
    exact ⟨he1G, x, hxU', hlink1⟩
  have hS2 : e2 ∈ S := by
    exact ⟨he2G, x', hx'U', hlink2⟩
  have hSnonempty : S.Nonempty := ⟨e1, hS1⟩
  have hSlink : ∀ e ∈ S, G1.toGraph.IsLink e u1 w.1 := by
    intro e he
    rcases he with ⟨heG, v, hvU, hlink⟩
    have heH : e ∉ H := (hSsub ⟨heG, v, hvU, hlink⟩).2
    have hlink' :
        (contractEdgeSet G H).toGraph.IsLink e
          (identifyEndsMap G H (G.source e))
          (identifyEndsMap G H (G.target e)) :=
      contractEdgeSet_isLink_of_mem G H e ⟨heG, heH⟩
    have hvq : identifyEndsMap G H v = w.1 := by
      exact (hfiber' v).2 hvU
    have hst := G.isLink_source_target e heG
    rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
    · rw [← h.1, ← h.2, hvq] at hlink'
      change (contractEdgeSet G H).toGraph.IsLink e
        (identifyEndsMap G H u) w.1
      exact hlink'
    · rw [← h.1, ← h.2, hvq] at hlink'
      change (contractEdgeSet G H).toGraph.IsLink e
        (identifyEndsMap G H u) w.1
      exact hlink'.symm
  have hSfinite : S.Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact (hSsub he).1
  have hSparallel : IsParallelSet G1 S := by
    unfold IsParallelSet
    refine ⟨hSsubG1, ?_, u1, w.1, hu1neq', hSlink⟩
    apply (Set.one_lt_ncard hSfinite).2
    exact ⟨e1, hS1, e2, hS2, he12⟩
  have incident_iff_stars_G :
      ∀ (e : β) (v : α), e ∈ G.toGraph.edgeSet →
        (e ∈ incidentEdges G v ↔
          e ∈ inStar G v ∨ e ∈ outStar G v) := by
    intro e v he
    constructor
    · intro hi
      have hinc := (mem_incidentEdges G v e).1.mp hi
      rcases hinc with ⟨z, hlink⟩
      have hst := G.isLink_source_target e he
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · exact Or.inr ((mem_outStar G v e).2 ⟨he, h.1.symm⟩)
      · exact Or.inl ((mem_inStar G v e).2 ⟨he, h.1.symm⟩)
    · intro hi
      rcases hi with hi | hi
      · have hi' := (mem_inStar G v e).1 hi
        apply (mem_incidentEdges G v e).1.mpr
        exact ⟨G.source e, by
          simpa [hi'.2] using (G.isLink_source_target e he).symm⟩
      · have hi' := (mem_outStar G v e).1 hi
        apply (mem_incidentEdges G v e).1.mpr
        exact ⟨G.target e, by
          simpa [hi'.2] using G.isLink_source_target e he⟩
  have incident_iff_stars_G1 :
      ∀ (e : β) (v : _), e ∈ G1.toGraph.edgeSet →
        (e ∈ incidentEdges G1 v ↔
          e ∈ inStar G1 v ∨ e ∈ outStar G1 v) := by
    intro e v he
    constructor
    · intro hi
      have hinc := (mem_incidentEdges G1 v e).1.mp hi
      rcases hinc with ⟨z, hlink⟩
      have hst := G1.isLink_source_target e he
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · exact Or.inr ((mem_outStar G1 v e).2 ⟨he, h.1.symm⟩)
      · exact Or.inl ((mem_inStar G1 v e).2 ⟨he, h.1.symm⟩)
    · intro hi
      rcases hi with hi | hi
      · have hi' := (mem_inStar G1 v e).1 hi
        apply (mem_incidentEdges G1 v e).1.mpr
        exact ⟨G1.source e, by
          simpa [hi'.2] using (G1.isLink_source_target e he).symm⟩
      · have hi' := (mem_outStar G1 v e).1 hi
        apply (mem_incidentEdges G1 v e).1.mpr
        exact ⟨G1.target e, by
          simpa [hi'.2] using G1.isLink_source_target e he⟩
  have incident_iff_stars_G2 :
      ∀ (e : β) (v : _), e ∈ G2.toGraph.edgeSet →
        (e ∈ incidentEdges G2 v ↔
          e ∈ inStar G2 v ∨ e ∈ outStar G2 v) := by
    intro e v he
    constructor
    · intro hi
      have hinc := (mem_incidentEdges G2 v e).1.mp hi
      rcases hinc with ⟨z, hlink⟩
      have hst := G2.isLink_source_target e he
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · exact Or.inr ((mem_outStar G2 v e).2 ⟨he, h.1.symm⟩)
      · exact Or.inl ((mem_inStar G2 v e).2 ⟨he, h.1.symm⟩)
    · intro hi
      rcases hi with hi | hi
      · have hi' := (mem_inStar G2 v e).1 hi
        apply (mem_incidentEdges G2 v e).1.mpr
        exact ⟨G2.source e, by
          simpa [hi'.2] using (G2.isLink_source_target e he).symm⟩
      · have hi' := (mem_outStar G2 v e).1 hi
        apply (mem_incidentEdges G2 v e).1.mpr
        exact ⟨G2.target e, by
          simpa [hi'.2] using G2.isLink_source_target e he⟩
  have hG2edge : ∀ e,
      e ∈ G2.toGraph.edgeSet ↔ e ∈ G1.toGraph.edgeSet ∧ e ∉ S := by
    intro e
    simpa [G2] using contractEdgeSet_edge_mem_iff G1 S e
  have hqS :
      identifyEndsMap G1 S u1 = identifyEndsMap G1 S w.1 := by
    have hqsource := identifyEndsMap_source_eq_target_of_mem G1 S e1
      ⟨hSsubG1 hS1, hS1⟩
    have hst := G1.isLink_source_target e1 (hSsubG1 hS1)
    rcases (hSlink e1 hS1).eq_and_eq_or_eq_and_eq hst with h | h
    · simpa [h.1, h.2] using hqsource
    · simpa [h.1, h.2] using hqsource.symm
  have hpairclosed :
      ∀ e ∈ S,
        G1.source e ∈ ({u1, w.1} : Set _) ↔
          G1.target e ∈ ({u1, w.1} : Set _) := by
    intro e he
    have hst := G1.isLink_source_target e (hSsubG1 he)
    rcases (hSlink e he).eq_and_eq_or_eq_and_eq hst with h | h
    · rw [← h.1, ← h.2]
      simp
    · rw [← h.1, ← h.2]
      simp
  have hfiber2 : ∀ z,
      identifyEndsMap G1 S z = u2 ↔ z = u1 ∨ z = w.1 := by
    have hpair_nonempty : ({u1, w.1} : Set _).Nonempty :=
      ⟨u1, by simp⟩
    have hpair_map : ∀ z ∈ ({u1, w.1} : Set _),
        identifyEndsMap G1 S z = u2 := by
      intro z hz
      rcases (Set.mem_insert_iff.mp hz) with rfl | hz
      · rfl
      · have hz' : z = w.1 := by simpa using hz
        subst z
        simpa [u2] using hqS.symm
    have hf := identifyEndsMap_fiber_eq_of_closed G1 S
      ({u1, w.1} : Set _) u2 hpair_nonempty hpairclosed hpair_map
    intro z
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hf z
  have hu2mem : u2 ∈ G2.toGraph.vertexSet := by
    simpa [u2, G2] using contract_vertex_mem G1 S u1 hu1mem'
  have hG2 : IsTwoEdgeConnected G2 := by
    simpa [G2] using contract_isTwoEdgeConnected G1 S hG1'
  have hG2lt : G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard := by
    apply contract_vertexSet_ncard_lt G1 S
    refine ⟨e1, hS1, u1, w.1, hu1neq', hSsubG1 hS1, hSlink e1 hS1⟩
  have hG2measure : G2.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard :=
    hG2lt.trans_le hmeasure'
  have hHunitclosed :
      ∀ e ∈ H,
        G.source e ∈ ({u} : Set α) ↔ G.target e ∈ ({u} : Set α) := by
    intro e he
    constructor
    · intro hsource
      have hsource' : G.source e = u := by simpa using hsource
      have hu' : u ∈ U := by simpa [hsource'] using (hHend' e he).1
      exact (huU' hu').elim
    · intro htarget
      have htarget' : G.target e = u := by simpa using htarget
      have hu' : u ∈ U := by simpa [htarget'] using (hHend' e he).2
      exact (huU' hu').elim
  have hq_unit : ∀ v ∈ ({u} : Set α),
      identifyEndsMap G H v = u1 := by
    intro v hv
    have hv' : v = u := by simpa using hv
    subst v
    rfl
  have hq_U : ∀ v ∈ U, identifyEndsMap G H v = w.1 := by
    intro v hv
    exact (hfiber' v).2 hv
  have hin_u_eq :
      inStar G1 u1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ ({u} : Set α)} := by
    have h := contractEdgeSet_inStar_eq_of_fiber G H ({u} : Set α) u1
      ⟨u, by simp⟩ hHunitclosed hq_unit
    simpa [G1] using h
  have hout_u_eq :
      outStar G1 u1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ ({u} : Set α)} := by
    have h := contractEdgeSet_outStar_eq_of_fiber G H ({u} : Set α) u1
      ⟨u, by simp⟩ hHunitclosed hq_unit
    simpa [G1] using h
  have hin_w_eq :
      inStar G1 w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ U} := by
    have h := contractEdgeSet_inStar_eq_of_fiber G H U w.1
      ⟨x, hxU'⟩ hclosed' hq_U
    simpa [G1] using h
  have hout_w_eq :
      outStar G1 w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ U} := by
    have h := contractEdgeSet_outStar_eq_of_fiber G H U w.1
      ⟨x, hxU'⟩ hclosed' hq_U
    simpa [G1] using h
  have hin_2_eq :
      inStar G2 u2 =
        {e : β | e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          G1.target e ∈ ({u1, w.1} : Set _)} := by
    have h := contractEdgeSet_inStar_eq_of_fiber G1 S
      ({u1, w.1} : Set _) u2 ⟨u1, by simp⟩ hpairclosed
      (by
        intro z hz
        rcases (Set.mem_insert_iff.mp hz) with rfl | hz
        · rfl
        · have hz' : z = w.1 := by simpa using hz
          subst z
          simpa [u2] using hqS.symm)
    simpa [G2] using h
  have hout_2_eq :
      outStar G2 u2 =
        {e : β | e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          G1.source e ∈ ({u1, w.1} : Set _)} := by
    have h := contractEdgeSet_outStar_eq_of_fiber G1 S
      ({u1, w.1} : Set _) u2 ⟨u1, by simp⟩ hpairclosed
      (by
        intro z hz
        rcases (Set.mem_insert_iff.mp hz) with rfl | hz
        · rfl
        · have hz' : z = w.1 := by simpa using hz
          subst z
          simpa [u2] using hqS.symm)
    simpa [G2] using h
  have hin_u_mem (e : β) :
      e ∈ inStar G1 u1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = u := by
    rw [hin_u_eq]
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hout_u_mem (e : β) :
      e ∈ outStar G1 u1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = u := by
    rw [hout_u_eq]
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hin_w_mem (e : β) :
      e ∈ inStar G1 w.1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ U := by
    rw [hin_w_eq]
    rfl
  have hout_w_mem (e : β) :
      e ∈ outStar G1 w.1 ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ U := by
    rw [hout_w_eq]
    rfl
  have hin_2_mem (e : β) :
      e ∈ inStar G2 u2 ↔
        e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          (G1.target e = u1 ∨ G1.target e = w.1) := by
    rw [hin_2_eq]
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hout_2_mem (e : β) :
      e ∈ outStar G2 u2 ↔
        e ∈ G1.toGraph.edgeSet ∧ e ∉ S ∧
          (G1.source e = u1 ∨ G1.source e = w.1) := by
    rw [hout_2_eq]
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hstar1 : ∀ e ∈ G.toGraph.edgeSet \ H,
      (e ∈ inStar G1 u1 ↔ e ∈ inStar G u) ∧
        (e ∈ outStar G1 u1 ↔ e ∈ outStar G u) ∧
        (e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u) ∧
        (e ∈ inStar G1 w.1 ↔ G.target e ∈ U) ∧
        (e ∈ outStar G1 w.1 ↔ G.source e ∈ U) ∧
        (e ∈ incidentEdges G1 w.1 ↔
          G.source e ∈ U ∨ G.target e ∈ U) := by
    intro e he
    have heG1 : e ∈ G1.toGraph.edgeSet :=
      (contractEdgeSet_edge_mem_iff G H e).2 he
    have hinu : e ∈ inStar G1 u1 ↔ G.target e = u := by
      simpa [he.1, he.2] using hin_u_mem e
    have houtu : e ∈ outStar G1 u1 ↔ G.source e = u := by
      simpa [he.1, he.2] using hout_u_mem e
    have hinG : e ∈ inStar G u ↔ G.target e = u := by
      rw [mem_inStar]
      simp [he.1]
    have houtG : e ∈ outStar G u ↔ G.source e = u := by
      rw [mem_outStar]
      simp [he.1]
    have hinw : e ∈ inStar G1 w.1 ↔ G.target e ∈ U := by
      simpa [he.1, he.2] using hin_w_mem e
    have houtw : e ∈ outStar G1 w.1 ↔ G.source e ∈ U := by
      simpa [he.1, he.2] using hout_w_mem e
    have hincu : e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u := by
      have h1 : e ∈ incidentEdges G1 u1 ↔
          e ∈ inStar G1 u1 ∨ e ∈ outStar G1 u1 := by
        exact incident_iff_stars_G1 e u1 heG1
      have h0 : e ∈ incidentEdges G u ↔
          e ∈ inStar G u ∨ e ∈ outStar G u := by
        exact incident_iff_stars_G e u he.1
      constructor
      · intro h
        rcases h1.mp h with h | h
        · exact h0.mpr (Or.inl (hinG.mpr (hinu.mp h)))
        · exact h0.mpr (Or.inr (houtG.mpr (houtu.mp h)))
      · intro h
        rcases h0.mp h with h | h
        · exact h1.mpr (Or.inl (hinu.mpr (hinG.mp h)))
        · exact h1.mpr (Or.inr (houtu.mpr (houtG.mp h)))
    have hincw : e ∈ incidentEdges G1 w.1 ↔
        G.source e ∈ U ∨ G.target e ∈ U := by
      have h1 : e ∈ incidentEdges G1 w.1 ↔
          e ∈ inStar G1 w.1 ∨ e ∈ outStar G1 w.1 := by
        exact incident_iff_stars_G1 e w.1 heG1
      constructor
      · intro h
        rcases h1.mp h with h | h
        · exact Or.inr (hinw.mp h)
        · exact Or.inl (houtw.mp h)
      · intro h
        rcases h with h | h
        · exact h1.mpr (Or.inr (houtw.mpr h))
        · exact h1.mpr (Or.inl (hinw.mpr h))
    exact ⟨hinu.trans hinG.symm, houtu.trans houtG.symm, hincu,
      hinw, houtw, hincw⟩
  have hstar2 : ∀ e ∈ G1.toGraph.edgeSet \ S,
      (e ∈ inStar G2 u2 ↔
        e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1) ∧
        (e ∈ outStar G2 u2 ↔
          e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1) ∧
        (e ∈ incidentEdges G2 u2 ↔
          e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1) := by
    intro e he
    have heG2 : e ∈ G2.toGraph.edgeSet := (hG2edge e).2 he
    have heinu : e ∈ inStar G1 u1 ↔ G1.target e = u1 := by
      rw [mem_inStar]
      simp [he.1]
    have heinw : e ∈ inStar G1 w.1 ↔ G1.target e = w.1 := by
      rw [mem_inStar]
      simp [he.1]
    have heoutu : e ∈ outStar G1 u1 ↔ G1.source e = u1 := by
      rw [mem_outStar]
      simp [he.1]
    have heoutw : e ∈ outStar G1 w.1 ↔ G1.source e = w.1 := by
      rw [mem_outStar]
      simp [he.1]
    have hinfinal : e ∈ inStar G2 u2 ↔
        e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1 := by
      constructor
      · intro h
        rcases (hin_2_mem e).mp h with ⟨_, _, h⟩
        rcases h with h | h
        · exact Or.inl (heinu.mpr h)
        · exact Or.inr (heinw.mpr h)
      · intro h
        rcases h with h | h
        · exact (hin_2_mem e).mpr ⟨he.1, he.2, Or.inl (heinu.mp h)⟩
        · exact (hin_2_mem e).mpr ⟨he.1, he.2, Or.inr (heinw.mp h)⟩
    have houtfinal : e ∈ outStar G2 u2 ↔
        e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1 := by
      constructor
      · intro h
        rcases (hout_2_mem e).mp h with ⟨_, _, h⟩
        rcases h with h | h
        · exact Or.inl (heoutu.mpr h)
        · exact Or.inr (heoutw.mpr h)
      · intro h
        rcases h with h | h
        · exact (hout_2_mem e).mpr ⟨he.1, he.2, Or.inl (heoutu.mp h)⟩
        · exact (hout_2_mem e).mpr ⟨he.1, he.2, Or.inr (heoutw.mp h)⟩
    have hincfinal : e ∈ incidentEdges G2 u2 ↔
        e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1 := by
      have h2 : e ∈ incidentEdges G2 u2 ↔
          e ∈ inStar G2 u2 ∨ e ∈ outStar G2 u2 := by
        exact incident_iff_stars_G2 e u2 heG2
      have h1u : e ∈ incidentEdges G1 u1 ↔
          e ∈ inStar G1 u1 ∨ e ∈ outStar G1 u1 := by
        exact incident_iff_stars_G1 e u1 he.1
      have h1w : e ∈ incidentEdges G1 w.1 ↔
          e ∈ inStar G1 w.1 ∨ e ∈ outStar G1 w.1 := by
        exact incident_iff_stars_G1 e w.1 he.1
      constructor
      · intro h
        rcases h2.mp h with h | h
        · rcases (hin_2_mem e).mp h with ⟨_, _, h⟩
          rcases h with h | h
          · exact Or.inl (h1u.mpr (Or.inl (heinu.mpr h)))
          · exact Or.inr (h1w.mpr (Or.inl (heinw.mpr h)))
        · rcases (hout_2_mem e).mp h with ⟨_, _, h⟩
          rcases h with h | h
          · exact Or.inl (h1u.mpr (Or.inr (heoutu.mpr h)))
          · exact Or.inr (h1w.mpr (Or.inr (heoutw.mpr h)))
      · intro h
        rcases h with h | h
        · rcases h1u.mp h with h | h
          · exact h2.mpr (Or.inl ((hin_2_mem e).mpr
              ⟨he.1, he.2, Or.inl (heinu.mp h)⟩))
          · exact h2.mpr (Or.inr ((hout_2_mem e).mpr
              ⟨he.1, he.2, Or.inl (heoutu.mp h)⟩))
        · rcases h1w.mp h with h | h
          · exact h2.mpr (Or.inl ((hin_2_mem e).mpr
              ⟨he.1, he.2, Or.inr (heinw.mp h)⟩))
          · exact h2.mpr (Or.inr ((hout_2_mem e).mpr
              ⟨he.1, he.2, Or.inr (heoutw.mp h)⟩))
    exact ⟨hinfinal, houtfinal, hincfinal⟩
  have hfinal :
      w.1 = q x ∧
        u1 ∈ G1.toGraph.vertexSet ∧
        u1 ≠ w.1 ∧
        S.Nonempty ∧
        S ⊆ G.toGraph.edgeSet \ H ∧
        S ⊆ G1.toGraph.edgeSet ∧
        (e1 ≠ e2 ∧ e1 ∈ S ∧ e2 ∈ S) ∧
        (∀ e ∈ S, G1.toGraph.IsLink e u1 w.1) ∧
        IsParallelSet G1 S ∧
        (∀ e, e ∈ G2.toGraph.edgeSet ↔
          e ∈ G1.toGraph.edgeSet ∧ e ∉ S) ∧
        identifyEndsMap G1 S u1 = u2 ∧
        identifyEndsMap G1 S w.1 = u2 ∧
        (∀ z, identifyEndsMap G1 S z = u2 ↔
          z = u1 ∨ z = w.1) ∧
        u2 ∈ G2.toGraph.vertexSet ∧
        IsTwoEdgeConnected G2 ∧
        G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard ∧
        G1.toGraph.vertexSet.ncard ≤ G.toGraph.vertexSet.ncard ∧
        G2.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard ∧
        (∀ e ∈ G.toGraph.edgeSet \ H,
          (e ∈ inStar G1 u1 ↔ e ∈ inStar G u) ∧
            (e ∈ outStar G1 u1 ↔ e ∈ outStar G u) ∧
            (e ∈ incidentEdges G1 u1 ↔ e ∈ incidentEdges G u) ∧
            (e ∈ inStar G1 w.1 ↔ G.target e ∈ U) ∧
            (e ∈ outStar G1 w.1 ↔ G.source e ∈ U) ∧
            (e ∈ incidentEdges G1 w.1 ↔
              G.source e ∈ U ∨ G.target e ∈ U)) ∧
        (∀ e ∈ G1.toGraph.edgeSet \ S,
          (e ∈ inStar G2 u2 ↔
            e ∈ inStar G1 u1 ∨ e ∈ inStar G1 w.1) ∧
            (e ∈ outStar G2 u2 ↔
              e ∈ outStar G1 u1 ∨ e ∈ outStar G1 w.1) ∧
            (e ∈ incidentEdges G2 u2 ↔
              e ∈ incidentEdges G1 u1 ∨ e ∈ incidentEdges G1 w.1)) := by
    refine ⟨hwx', hu1mem', hu1neq', hSnonempty, hSsub, hSsubG1,
      ⟨he12, hS1, hS2⟩, hSlink, hSparallel, hG2edge, ?_, ?_, hfiber2,
      hu2mem, hG2, hG2lt, hmeasure', hG2measure, hstar1, hstar2⟩
    · rfl
    · simpa [u2] using hqS.symm
  refine ⟨w, ?_⟩
  simpa [H, U, G1, q, u1, S, G2, u2] using hfinal
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isAFlow_add -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G, every additive commutative group A, and every pair of edge
functions f and g from the edge type of G to A, if IsAFlow G f and IsAFlow G g, then the pointwise
sum edge function e ↦ f(e) + g(e) also satisfies IsAFlow G (e ↦ f(e) + g(e)).
-/
lemma isAFlow_add {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f g : β → A)
    (hf : IsAFlow G f) (hg : IsAFlow G g) :
    IsAFlow G (fun e => f e + g e) := by
  unfold IsAFlow at hf ⊢
  intro v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf v, hg v]
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isAFlow_neg -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G, every additive commutative group A, and every edge function
f from the edge type of G to A, if IsAFlow G f, then the pointwise negation edge function e ↦ -f(e)
also satisfies IsAFlow G (e ↦ -f(e)).
-/
lemma isAFlow_neg {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (hf : IsAFlow G f) :
    IsAFlow G (fun e => -f e) := by
  unfold IsAFlow at hf ⊢
  intro v
  simpa only [Finset.sum_neg_distrib] using congrArg Neg.neg (hf v)
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.isNowhereZero_neg -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G, every additive commutative group A, and every edge function
f from the edge type of G to A, if IsNowhereZero G f (that is, 0 is not in the image of f on the
edge set of G), then the pointwise negation edge function e ↦ -f(e) also satisfies IsNowhereZero G
(e ↦ -f(e)).
-/
lemma isNowhereZero_neg {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (hf : IsNowhereZero G f) :
    IsNowhereZero G (fun e => -f e) := by
  unfold IsNowhereZero at hf ⊢
  intro h
  rcases h with ⟨e, he, hzero⟩
  apply hf
  exact ⟨e, he, neg_eq_zero.mp hzero⟩
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_partition -/
section
-- lean-constellation: managed-imports-begin








-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every vertex u : α, and
every edge label e : β, if u ∈ G.toGraph.vertexSet and IsOneEdgeCut (deleteVertex G u) e, then there
exist vertex sets V₁, V₂ ⊆ α and edge-label sets E₁, E₂ ⊆ β such that V₁ and V₂ are nonempty and
disjoint, V₁ ∪ V₂ = (deleteVertex G u).toGraph.vertexSet, and cutEdges (deleteVertex G u) V₁ V₂ =
{e}; moreover e ∈ G.toGraph.edgeSet, E₁ ∪ E₂ = G.toGraph.edgeSet \ {e}, and E₁ and E₂ are disjoint.
Every edge label d ∈ E₁ has both canonical ends G.source d and G.target d in V₁ ∪ {u}, and every d ∈
E₂ has both canonical ends G.source d and G.target d in V₂ ∪ {u}. This is the orientation-agnostic
canonical GraphModel statement, so loops at u and parallel edge labels are retained; no SimpleGraph,
two-edge-connectivity, or additional connectedness assumption is made.
-/
lemma oneEdgeCut_partition {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α) (e : β)
    (hu : u ∈ G.toGraph.vertexSet)
    (he : IsOneEdgeCut (deleteVertex G u) e) :
    ∃ (V1 V2 : Set α) (E1 E2 : Set β),
      V1.Nonempty ∧
        V2.Nonempty ∧
        Disjoint V1 V2 ∧
        V1 ∪ V2 = (deleteVertex G u).toGraph.vertexSet ∧
        cutEdges (deleteVertex G u) V1 V2 = {e} ∧
        e ∈ G.toGraph.edgeSet ∧
        E1 ∪ E2 = G.toGraph.edgeSet \ {e} ∧
        Disjoint E1 E2 ∧
        (∀ d ∈ E1,
          G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}) ∧
        (∀ d ∈ E2,
          G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u}) := by
  classical
  rcases he with ⟨V1, V2, hV1, hV2, hdisj, hcover, hcut⟩
  have hdel_vertex :
      (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    change (G.toGraph.deleteVerts {u}).vertexSet = G.toGraph.vertexSet \ {u}
    rw [Graph.vertexSet_deleteVerts]
  have hu_not_del : u ∉ (deleteVertex G u).toGraph.vertexSet := by
    rw [hdel_vertex]
    simp
  have hu_not_V1 : u ∉ V1 := by
    intro hu1
    apply hu_not_del
    rw [← hcover]
    exact Or.inl hu1
  have hu_not_V2 : u ∉ V2 := by
    intro hu2
    apply hu_not_del
    rw [← hcover]
    exact Or.inr hu2
  have hside : ∀ {v : α}, v ∈ G.toGraph.vertexSet → v ≠ u →
      v ∈ V1 ∨ v ∈ V2 := by
    intro v hv hvu
    have hvdel : v ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [hdel_vertex]
      exact ⟨hv, by simpa only [Set.mem_singleton_iff] using hvu⟩
    have hvboth : v ∈ V1 ∪ V2 := by
      rw [hcover]
      exact hvdel
    exact hvboth
  have hdel_link : ∀ {d : β}, d ∈ G.toGraph.edgeSet →
      G.source d ≠ u → G.target d ≠ u →
      (deleteVertex G u).toGraph.IsLink d (G.source d) (G.target d) := by
    intro d hd hsource htarget
    have hd_del : d ∈ (deleteVertex G u).toGraph.edgeSet := by
      change d ∈ (G.toGraph.deleteVerts {u}).edgeSet
      rw [Graph.edgeSet_deleteVerts]
      refine ⟨G.source d, G.target d, G.isLink_source_target d hd, ?_, ?_⟩
      · simpa only [Set.mem_singleton_iff] using hsource
      · simpa only [Set.mem_singleton_iff] using htarget
    exact (deleteVertex G u).isLink_source_target d hd_del
  have hecut : e ∈ cutEdges (deleteVertex G u) V1 V2 := by
    rw [hcut]
    simp
  have heG : e ∈ G.toGraph.edgeSet := by
    change ∃ x y, (deleteVertex G u).toGraph.IsLink e x y ∧
      x ∈ V1 ∧ y ∈ V2 at hecut
    rcases hecut with ⟨x, y, hxy, _, _⟩
    have he_del : e ∈ (deleteVertex G u).toGraph.edgeSet := hxy.edge_mem
    change e ∈ (G.toGraph.deleteVerts {u}).edgeSet at he_del
    rw [Graph.edgeSet_deleteVerts] at he_del
    rcases he_del with ⟨x, y, hxy, _, _⟩
    exact hxy.edge_mem
  have hdeq_of_cross : ∀ {d : β},
      d ∈ G.toGraph.edgeSet \ {e} →
      ((G.source d ∈ V1 ∧ G.target d ∈ V2) ∨
        (G.source d ∈ V2 ∧ G.target d ∈ V1)) → d = e := by
    intro d hd hcross
    have hsource_ne : G.source d ≠ u := by
      intro hsu
      rcases hcross with h12 | h21
      · apply hu_not_V1
        simpa [hsu] using h12.1
      · apply hu_not_V2
        simpa [hsu] using h21.1
    have htarget_ne : G.target d ≠ u := by
      intro htu
      rcases hcross with h12 | h21
      · apply hu_not_V2
        simpa [htu] using h12.2
      · apply hu_not_V1
        simpa [htu] using h21.2
    have hlink := hdel_link hd.1 hsource_ne htarget_ne
    have hcutmem : d ∈ cutEdges (deleteVertex G u) V1 V2 := by
      change ∃ a b, (deleteVertex G u).toGraph.IsLink d a b ∧
        a ∈ V1 ∧ b ∈ V2
      rcases hcross with h12 | h21
      · exact ⟨G.source d, G.target d, hlink, h12.1, h12.2⟩
      · exact ⟨G.target d, G.source d, hlink.symm, h21.2, h21.1⟩
    have hsingleton : d ∈ ({e} : Set β) := by
      rw [← hcut]
      exact hcutmem
    simpa only [Set.mem_singleton_iff] using hsingleton
  have hclass : ∀ {d : β}, d ∈ G.toGraph.edgeSet \ {e} →
      ((G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}) ∨
        (G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u})) := by
    intro d hd
    have hst := G.isLink_source_target d hd.1
    have hsource_class : G.source d = u ∨
        G.source d ∈ V1 ∨ G.source d ∈ V2 := by
      by_cases hsu : G.source d = u
      · exact Or.inl hsu
      · rcases hside hst.left_mem hsu with hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
    have htarget_class : G.target d = u ∨
        G.target d ∈ V1 ∨ G.target d ∈ V2 := by
      by_cases htu : G.target d = u
      · exact Or.inl htu
      · rcases hside hst.right_mem htu with ht | ht
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ht)
    have hu1 : u ∈ V1 ∪ {u} := by
      have hu_or : u ∈ G.toGraph.vertexSet ∨ u ∈ ({u} : Set α) := Or.inl hu
      rcases hu_or with hu_or | hu_or
      · exact Or.inr (by simp)
      · exact Or.inr hu_or
    have hu2 : u ∈ V2 ∪ {u} := by
      have hu_or : u ∈ G.toGraph.vertexSet ∨ u ∈ ({u} : Set α) := Or.inl hu
      rcases hu_or with hu_or | hu_or
      · exact Or.inr (by simp)
      · exact Or.inr hu_or
    rcases hsource_class with hsu | hs1 | hs2
    · have hsource_u : G.source d ∈ V1 ∪ {u} := by
        rw [hsu]
        exact hu1
      have hsource_u2 : G.source d ∈ V2 ∪ {u} := by
        rw [hsu]
        exact hu2
      rcases htarget_class with htu | ht1 | ht2
      · have htarget_u : G.target d ∈ V1 ∪ {u} := by
          rw [htu]
          exact hu1
        exact Or.inl ⟨hsource_u, htarget_u⟩
      · exact Or.inl ⟨hsource_u, Or.inl ht1⟩
      · exact Or.inr ⟨hsource_u2, Or.inl ht2⟩
    · rcases htarget_class with htu | ht1 | ht2
      · have htarget_u : G.target d ∈ V1 ∪ {u} := by
          rw [htu]
          exact hu1
        exact Or.inl ⟨Or.inl hs1, htarget_u⟩
      · exact Or.inl ⟨Or.inl hs1, Or.inl ht1⟩
      · have hfalse := hdeq_of_cross hd (Or.inl ⟨hs1, ht2⟩)
        exact (hd.2 (by simpa only [Set.mem_singleton_iff] using hfalse)).elim
    · rcases htarget_class with htu | ht1 | ht2
      · have htarget_u : G.target d ∈ V2 ∪ {u} := by
          rw [htu]
          exact hu2
        exact Or.inr ⟨Or.inl hs2, htarget_u⟩
      · have hfalse := hdeq_of_cross hd (Or.inr ⟨hs2, ht1⟩)
        exact (hd.2 (by simpa only [Set.mem_singleton_iff] using hfalse)).elim
      · exact Or.inr ⟨Or.inl hs2, Or.inl ht2⟩
  let D : Set β := G.toGraph.edgeSet \ {e}
  let E1 : Set β := {d | d ∈ D ∧
    G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}}
  let E2 : Set β := D \ E1
  have hEunionD : E1 ∪ E2 = D := by
    apply Set.Subset.antisymm
    · intro d hd
      rcases hd with hd | hd
      · exact hd.1
      · exact hd.1
    · intro d hd
      by_cases hE1 : d ∈ E1
      · exact Or.inl hE1
      · exact Or.inr ⟨hd, hE1⟩
  have hEdisj : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    intro d hd1 hd2
    exact hd2.2 hd1
  have hE1ends : ∀ d ∈ E1,
      G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u} := by
    intro d hd
    exact hd.2
  have hE2ends : ∀ d ∈ E2,
      G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u} := by
    intro d hd
    rcases hclass hd.1 with hA | hB
    · exact (hd.2 ⟨hd.1, hA⟩).elim
    · exact hB
  refine ⟨V1, V2, E1, E2, hV1, hV2, hdisj, hcover, hcut, heG, ?_, hEdisj,
    hE1ends, hE2ends⟩
  simpa [D] using hEunionD
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_contraction_data -/
section
-- lean-constellation: managed-imports-begin















-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every vertex u : α, and
every edge label e : β, if IsTwoEdgeConnected G, u ∈ G.toGraph.vertexSet, and IsOneEdgeCut
(deleteVertex G u) e, then there exist vertex sets V₁, V₂ ⊆ α and edge-label sets E₁, E₂ ⊆ β such
that V₁ and V₂ are nonempty and disjoint, V₁ ∪ V₂ = (deleteVertex G u).toGraph.vertexSet, and
cutEdges (deleteVertex G u) V₁ V₂ = {e}; moreover e ∈ G.toGraph.edgeSet, E₁ ∪ E₂ = G.toGraph.edgeSet
\ {e}, and E₁ and E₂ are disjoint. Every d ∈ E₁ has both canonical ends G.source d and G.target d in
V₁ ∪ {u}, and every d ∈ E₂ has both canonical ends G.source d and G.target d in V₂ ∪ {u}.

For i = 1 and i = 2, write Gᵢ = contractEdgeSet G Eᵢ and wᵢ = identifyEndsMap G Eᵢ u. Then
IsTwoEdgeConnected Gᵢ, Gᵢ.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard, and wᵢ ∈
Gᵢ.toGraph.vertexSet. Every x ∈ Vᵢ ∪ {u} has identifyEndsMap G Eᵢ x = wᵢ, and e ∈ Gᵢ.toGraph.edgeSet
∩ incidentEdges Gᵢ wᵢ. Thus the explicit source side, partition, endpoint, canonical quotient,
identified-root, surviving-edge, and root-incident data are all available for the two contractions.
No additional connectedness, endpoint-closure, parallel-set, SimpleGraph, or integer-flow assumption
is made.
-/
lemma oneEdgeCut_contraction_data {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α) (e : β)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (he : IsOneEdgeCut (deleteVertex G u) e) :
    ∃ (V1 V2 : Set α) (E1 E2 : Set β),
      V1.Nonempty ∧
        V2.Nonempty ∧
        Disjoint V1 V2 ∧
        V1 ∪ V2 = (deleteVertex G u).toGraph.vertexSet ∧
        cutEdges (deleteVertex G u) V1 V2 = {e} ∧
        e ∈ G.toGraph.edgeSet ∧
        E1 ∪ E2 = G.toGraph.edgeSet \ {e} ∧
        Disjoint E1 E2 ∧
        (∀ d ∈ E1,
          G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}) ∧
        (∀ d ∈ E2,
          G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u}) ∧
        ∃ (w1 : (contractEdgeSet G E1).toGraph.vertexSet)
          (w2 : (contractEdgeSet G E2).toGraph.vertexSet),
          w1.1 = identifyEndsMap G E1 u ∧
            w2.1 = identifyEndsMap G E2 u ∧
            IsTwoEdgeConnected (contractEdgeSet G E1) ∧
            IsTwoEdgeConnected (contractEdgeSet G E2) ∧
            (contractEdgeSet G E1).toGraph.vertexSet.ncard <
              G.toGraph.vertexSet.ncard ∧
            (contractEdgeSet G E2).toGraph.vertexSet.ncard <
              G.toGraph.vertexSet.ncard ∧
            (∀ x ∈ V1 ∪ {u},
              identifyEndsMap G E1 x = w1) ∧
            (∀ x ∈ V2 ∪ {u},
              identifyEndsMap G E2 x = w2) ∧
            e ∈ (contractEdgeSet G E1).toGraph.edgeSet ∩
              incidentEdges (contractEdgeSet G E1) w1 ∧
            e ∈ (contractEdgeSet G E2).toGraph.edgeSet ∩
              incidentEdges (contractEdgeSet G E2) w2 := by
  classical
  rcases oneEdgeCut_partition G u e hu he with
    ⟨V1, V2, E1, E2, hV1, hV2, hdisj, hcover, hcut, heG,
      hEunion, hEdisj, hE1ends, hE2ends⟩
  have hdel_vertex :
      (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    change (G.toGraph.deleteVerts {u}).vertexSet = G.toGraph.vertexSet \ {u}
    rw [Graph.vertexSet_deleteVerts]
  have hu_not_V1 : u ∉ V1 := by
    intro hu1
    have hu_del : u ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inl hu1
    rw [hdel_vertex] at hu_del
    exact hu_del.2 (by simp)
  have hu_not_V2 : u ∉ V2 := by
    intro hu2
    have hu_del : u ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inr hu2
    rw [hdel_vertex] at hu_del
    exact hu_del.2 (by simp)
  have hV1G : V1 ⊆ G.toGraph.vertexSet := by
    intro v hv
    have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inl hv
    rw [hdel_vertex] at hv_del
    exact hv_del.1
  have hV2G : V2 ⊆ G.toGraph.vertexSet := by
    intro v hv
    have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inr hv
    rw [hdel_vertex] at hv_del
    exact hv_del.1
  have hU1G : V1 ∪ {u} ⊆ G.toGraph.vertexSet := by
    intro v hv
    rcases hv with hv | hv
    · exact hV1G hv
    · have hvu : v = u := by
        simpa only [Set.mem_singleton_iff] using hv
      simpa [hvu] using hu
  have hU2G : V2 ∪ {u} ⊆ G.toGraph.vertexSet := by
    intro v hv
    rcases hv with hv | hv
    · exact hV2G hv
    · have hvu : v = u := by
        simpa only [Set.mem_singleton_iff] using hv
      simpa [hvu] using hu
  have hecut_mem : e ∈ cutEdges (deleteVertex G u) V1 V2 := by
    rw [hcut]
    simp
  change ∃ x y, (deleteVertex G u).toGraph.IsLink e x y ∧
      x ∈ V1 ∧ y ∈ V2 at hecut_mem
  rcases hecut_mem with ⟨x, y, hxy_del, hx1, hy2⟩
  have hxy : G.toGraph.IsLink e x y := by
    have hxy_del' : (G.toGraph.deleteVerts ({u} : Set α)).IsLink e x y := by
      change (deleteVertex G u).toGraph.IsLink e x y
      exact hxy_del
    exact ((Graph.deleteVerts_isLink (G.toGraph) ({u} : Set α)).mp hxy_del').1
  have heorient :
      (G.source e = x ∧ G.target e = y) ∨
        (G.source e = y ∧ G.target e = x) := by
    rcases hxy.eq_and_eq_or_eq_and_eq (G.isLink_source_target e heG) with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.2.symm, h.1.symm⟩
  have hlink_end_mem :
      ∀ {d : β} {a b : α} {U : Set α},
        G.toGraph.IsLink d a b →
          G.source d ∈ U ∧ G.target d ∈ U →
            a ∈ U ∧ b ∈ U := by
    intro d a b U hab hends
    rcases hab.eq_and_eq_or_eq_and_eq
        (G.isLink_source_target d hab.edge_mem) with h | h
    · simpa [h.1, h.2] using hends
    · exact ⟨by simpa [h.1] using hends.2,
        by simpa [h.2] using hends.1⟩
  have hV2u : (V2 ∪ {u}).Nonempty := by
    refine ⟨u, ?_⟩
    exact Or.inr (by simp)
  have hV1u : (V1 ∪ {u}).Nonempty := by
    refine ⟨u, ?_⟩
    exact Or.inr (by simp)
  have hdisj1 : Disjoint V1 (V2 ∪ {u}) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rcases hv2 with hv2 | hvu
    · exact Set.disjoint_left.1 hdisj hv1 hv2
    · have hv_eq : v = u := by
        simpa only [Set.mem_singleton_iff] using hvu
      exact hu_not_V1 (by simpa [hv_eq] using hv1)
  have hdisj2 : Disjoint V2 (V1 ∪ {u}) := by
    rw [Set.disjoint_left]
    intro v hv2 hv1
    rcases hv1 with hv1 | hvu
    · exact Set.disjoint_left.1 hdisj.symm hv2 hv1
    · have hv_eq : v = u := by
        simpa only [Set.mem_singleton_iff] using hvu
      exact hu_not_V2 (by simpa [hv_eq] using hv2)
  have hcover1 : V1 ∪ (V2 ∪ {u}) = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro v hv
      rcases hv with hv | hv
      · exact hV1G hv
      · rcases hv with hv | hv
        · exact hV2G hv
        · have hv_eq : v = u := by
            simpa only [Set.mem_singleton_iff] using hv
          simpa [hv_eq] using hu
    · intro v hv
      by_cases hv_eq : v = u
      · exact Or.inr (Or.inr (by simp [hv_eq]))
      · have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
          rw [hdel_vertex]
          exact ⟨hv, by simpa only [Set.mem_singleton_iff] using hv_eq⟩
        have hv_side : v ∈ V1 ∪ V2 := by
          rw [hcover]
          exact hv_del
        rcases hv_side with hv1 | hv2
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv2)
  have hcover2 : V2 ∪ (V1 ∪ {u}) = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro v hv
      rcases hv with hv | hv
      · exact hV2G hv
      · rcases hv with hv | hv
        · exact hV1G hv
        · have hv_eq : v = u := by
            simpa only [Set.mem_singleton_iff] using hv
          simpa [hv_eq] using hu
    · intro v hv
      by_cases hv_eq : v = u
      · exact Or.inr (Or.inr (by simp [hv_eq]))
      · have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
          rw [hdel_vertex]
          exact ⟨hv, by simpa only [Set.mem_singleton_iff] using hv_eq⟩
        have hv_side : v ∈ V1 ∪ V2 := by
          rw [hcover]
          exact hv_del
        rcases hv_side with hv1 | hv2
        · exact Or.inr (Or.inl hv1)
        · exact Or.inl hv2
  have hcut1_lower : 2 ≤ (cutEdges G V1 (V2 ∪ {u})).ncard :=
    hG V1 (V2 ∪ {u}) hV1 hV2u hdisj1 hcover1
  have hcut2_lower : 2 ≤ (cutEdges G V2 (V1 ∪ {u})).ncard :=
    hG V2 (V1 ∪ {u}) hV2 hV1u hdisj2 hcover2
  have hecut1 : e ∈ cutEdges G V1 (V2 ∪ {u}) := by
    change ∃ a b, G.toGraph.IsLink e a b ∧
      a ∈ V1 ∧ b ∈ V2 ∪ {u}
    exact ⟨x, y, hxy, hx1, Or.inl hy2⟩
  have hecut2 : e ∈ cutEdges G V2 (V1 ∪ {u}) := by
    change ∃ a b, G.toGraph.IsLink e a b ∧
      a ∈ V2 ∧ b ∈ V1 ∪ {u}
    exact ⟨y, x, hxy.symm, hy2, Or.inl hx1⟩
  have hsecond :
      ∀ (A B : Set α), 2 ≤ (cutEdges G A B).ncard →
        ∃ f, f ∈ cutEdges G A B ∧ f ≠ e := by
    intro A B htwo
    by_contra hnone
    have hsub : cutEdges G A B ⊆ ({e} : Set β) := by
      intro f hf
      by_cases hfe : f = e
      · simp [hfe]
      · exact (hnone ⟨f, hf, hfe⟩).elim
    have hle : (cutEdges G A B).ncard ≤ ({e} : Set β).ncard :=
      Set.ncard_le_ncard hsub (by simp)
    have hbad : (2 : Nat) ≤ 1 := by
      calc
        2 ≤ (cutEdges G A B).ncard := htwo
        _ ≤ ({e} : Set β).ncard := hle
        _ = 1 := Set.ncard_singleton e
    omega
  have hnonloop1 :
      ∃ f ∈ E1, ∃ a b : α,
        a ≠ b ∧ f ∈ G.toGraph.edgeSet ∧ G.toGraph.IsLink f a b := by
    rcases hsecond V1 (V2 ∪ {u}) hcut1_lower with
      ⟨f, hfcut, hfne⟩
    change ∃ a b, G.toGraph.IsLink f a b ∧
      a ∈ V1 ∧ b ∈ V2 ∪ {u} at hfcut
    rcases hfcut with ⟨a, b, hflink, ha1, hb⟩
    have hbu : b = u := by
      by_contra hbne
      rcases hb with hb2 | hbu
      · have ha_ne : a ≠ u := by
          intro hau
          exact hu_not_V1 (by simpa [hau] using ha1)
        have hb_ne : b ≠ u := by
          intro hbu'
          exact hu_not_V2 (by simpa [hbu'] using hb2)
        have hfdel : (deleteVertex G u).toGraph.IsLink f a b := by
          change (G.toGraph.deleteVerts ({u} : Set α)).IsLink f a b
          rw [Graph.deleteVerts_isLink]
          exact ⟨hflink,
            (by simpa only [Set.mem_singleton_iff] using ha_ne),
            (by simpa only [Set.mem_singleton_iff] using hb_ne)⟩
        have hfcut : f ∈ cutEdges (deleteVertex G u) V1 V2 := by
          change ∃ c d, (deleteVertex G u).toGraph.IsLink f c d ∧
            c ∈ V1 ∧ d ∈ V2
          exact ⟨a, b, hfdel, ha1, hb2⟩
        have hf_single : f ∈ ({e} : Set β) := by
          rw [← hcut]
          exact hfcut
        have hfe : f = e := by
          simpa only [Set.mem_singleton_iff] using hf_single
        exact (hfne hfe).elim
      · have hbeq : b = u := by
          simpa only [Set.mem_singleton_iff] using hbu
        exact (hbne hbeq).elim
    have hfG : f ∈ G.toGraph.edgeSet := hflink.edge_mem
    have hfD : f ∈ G.toGraph.edgeSet \ {e} := by
      refine ⟨hfG, ?_⟩
      simpa only [Set.mem_singleton_iff] using hfne
    have hfpart : f ∈ E1 ∪ E2 := by
      rw [hEunion]
      exact hfD
    have hfE1 : f ∈ E1 := by
      rcases hfpart with hf1 | hf2
      · exact hf1
      · have hends := hE2ends f hf2
        have hab2 := hlink_end_mem hflink hends
        rcases hab2.1 with ha2 | hau
        · exact (Set.disjoint_left.1 hdisj ha1 ha2).elim
        · have haeq : a = u := by
            simpa only [Set.mem_singleton_iff] using hau
          exact (hu_not_V1 (by simpa [haeq] using ha1)).elim
    have hane : a ≠ u := by
      intro haeq
      exact hu_not_V1 (by simpa [haeq] using ha1)
    refine ⟨f, hfE1, a, u, hane, hfG, ?_⟩
    simpa [hbu] using hflink
  have hnonloop2 :
      ∃ f ∈ E2, ∃ a b : α,
        a ≠ b ∧ f ∈ G.toGraph.edgeSet ∧ G.toGraph.IsLink f a b := by
    rcases hsecond V2 (V1 ∪ {u}) hcut2_lower with
      ⟨f, hfcut, hfne⟩
    change ∃ a b, G.toGraph.IsLink f a b ∧
      a ∈ V2 ∧ b ∈ V1 ∪ {u} at hfcut
    rcases hfcut with ⟨a, b, hflink, ha2, hb⟩
    have hbu : b = u := by
      by_contra hbne
      rcases hb with hb1 | hbu
      · have ha_ne : a ≠ u := by
          intro hau
          exact hu_not_V2 (by simpa [hau] using ha2)
        have hb_ne : b ≠ u := by
          intro hbu'
          exact hu_not_V1 (by simpa [hbu'] using hb1)
        have hfdel : (deleteVertex G u).toGraph.IsLink f a b := by
          change (G.toGraph.deleteVerts ({u} : Set α)).IsLink f a b
          rw [Graph.deleteVerts_isLink]
          exact ⟨hflink,
            (by simpa only [Set.mem_singleton_iff] using ha_ne),
            (by simpa only [Set.mem_singleton_iff] using hb_ne)⟩
        have hfcut : f ∈ cutEdges (deleteVertex G u) V1 V2 := by
          change ∃ c d, (deleteVertex G u).toGraph.IsLink f c d ∧
            c ∈ V1 ∧ d ∈ V2
          exact ⟨b, a, hfdel.symm, hb1, ha2⟩
        have hf_single : f ∈ ({e} : Set β) := by
          rw [← hcut]
          exact hfcut
        have hfe : f = e := by
          simpa only [Set.mem_singleton_iff] using hf_single
        exact (hfne hfe).elim
      · have hbeq : b = u := by
          simpa only [Set.mem_singleton_iff] using hbu
        exact (hbne hbeq).elim
    have hfG : f ∈ G.toGraph.edgeSet := hflink.edge_mem
    have hfD : f ∈ G.toGraph.edgeSet \ {e} := by
      refine ⟨hfG, ?_⟩
      simpa only [Set.mem_singleton_iff] using hfne
    have hfpart : f ∈ E1 ∪ E2 := by
      rw [hEunion]
      exact hfD
    have hfE2 : f ∈ E2 := by
      rcases hfpart with hf1 | hf2
      · have hends := hE1ends f hf1
        have hab1 := hlink_end_mem hflink hends
        rcases hab1.1 with ha1 | hau
        · exact (Set.disjoint_left.1 hdisj.symm ha2 ha1).elim
        · have haeq : a = u := by
            simpa only [Set.mem_singleton_iff] using hau
          exact (hu_not_V2 (by simpa [haeq] using ha2)).elim
      · exact hf2
    have hane : a ≠ u := by
      intro haeq
      exact hu_not_V2 (by simpa [haeq] using ha2)
    refine ⟨f, hfE2, a, u, hane, hfG, ?_⟩
    simpa [hbu] using hflink
  have hE1G : ∀ d ∈ E1, d ∈ G.toGraph.edgeSet := by
    intro d hd
    have hdpart : d ∈ E1 ∪ E2 := Or.inl hd
    rw [hEunion] at hdpart
    exact hdpart.1
  have hE2G : ∀ d ∈ E2, d ∈ G.toGraph.edgeSet := by
    intro d hd
    have hdpart : d ∈ E1 ∪ E2 := Or.inr hd
    rw [hEunion] at hdpart
    exact hdpart.1
  have hcollapse_of_side :
      ∀ (A B : Set α) (EA EB : Set β),
        Disjoint A B →
          (∀ d ∈ EA,
            G.source d ∈ A ∪ {u} ∧ G.target d ∈ A ∪ {u}) →
          (∀ d ∈ EB,
            G.source d ∈ B ∪ {u} ∧ G.target d ∈ B ∪ {u}) →
          EA ∪ EB = G.toGraph.edgeSet \ {e} →
          (∀ d ∈ EA,
            identifyEndsMap G EA (G.source d) =
              identifyEndsMap G EA (G.target d)) →
          A ∪ {u} ⊆ G.toGraph.vertexSet →
          ∀ z ∈ A ∪ {u},
            identifyEndsMap G EA z = identifyEndsMap G EA u := by
    intro A B EA EB hAB hEAends' hEBends' hEunion' hqedge hAsub
    let q := identifyEndsMap G EA
    intro z hz
    change q z = q u
    by_contra hneq
    let C : Set α := {v | q v = q u}
    let X : Set α := (A ∪ {u}) \ C
    let Y : Set α := G.toGraph.vertexSet \ X
    have hzX : z ∈ X := by
      change z ∈ A ∪ {u} ∧ q z ≠ q u
      exact ⟨hz, hneq⟩
    have huY : u ∈ Y := by
      refine ⟨hu, ?_⟩
      intro huX
      exact (huX.2 rfl).elim
    have hXYdisj : Disjoint X Y := by
      rw [Set.disjoint_left]
      intro v hvX hvY
      exact hvY.2 hvX
    have hXYcover : X ∪ Y = G.toGraph.vertexSet := by
      apply Set.Subset.antisymm
      · intro v hv
        rcases hv with hv | hv
        · exact hAsub hv.1
        · exact hv.1
      · intro v hv
        by_cases hvX : v ∈ X
        · exact Or.inl hvX
        · exact Or.inr ⟨hv, hvX⟩
    have hcut_lower : 2 ≤ (cutEdges G X Y).ncard :=
      hG X Y ⟨z, hzX⟩ ⟨u, huY⟩ hXYdisj hXYcover
    have hcut_subset : cutEdges G X Y ⊆ ({e} : Set β) := by
      intro d hd
      change ∃ a b, G.toGraph.IsLink d a b ∧
        a ∈ X ∧ b ∈ Y at hd
      rcases hd with ⟨a, b, hab, haX, hbY⟩
      change a ∈ A ∪ {u} ∧ q a ≠ q u at haX
      have hdG : d ∈ G.toGraph.edgeSet := hab.edge_mem
      have hdeq : d = e := by
        by_contra hdene
        have hdD : d ∈ G.toGraph.edgeSet \ {e} := by
          refine ⟨hdG, ?_⟩
          simpa only [Set.mem_singleton_iff] using hdene
        have hdpart : d ∈ EA ∪ EB := by
          rw [hEunion']
          exact hdD
        rcases hdpart with hdEA | hdEB
        · have habA := hlink_end_mem hab (hEAends' d hdEA)
          have hqab : q a = q b := by
            rcases hab.eq_and_eq_or_eq_and_eq
                (G.isLink_source_target d hdG) with h | h
            · simpa [h.1, h.2] using hqedge d hdEA
            · simpa [h.1, h.2] using (hqedge d hdEA).symm
          have hbX : b ∈ X := by
            change b ∈ A ∪ {u} ∧ q b ≠ q u
            refine ⟨habA.2, ?_⟩
            intro hqb
            exact haX.2 (hqab.trans hqb)
          exact (hbY.2 hbX).elim
        · have habB := hlink_end_mem hab (hEBends' d hdEB)
          have ha_eq : a = u := by
            rcases haX.1 with haA | hau
            · rcases habB.1 with haB | hauB
              · exact (Set.disjoint_left.1 hAB haA haB).elim
              · simpa only [Set.mem_singleton_iff] using hauB
            · simpa only [Set.mem_singleton_iff] using hau
          exact (haX.2 (by rw [ha_eq])).elim
      simpa only [Set.mem_singleton_iff] using hdeq
    have hle : (cutEdges G X Y).ncard ≤ ({e} : Set β).ncard :=
      Set.ncard_le_ncard hcut_subset (by simp)
    have hbad : (2 : Nat) ≤ 1 := by
      calc
        2 ≤ (cutEdges G X Y).ncard := hcut_lower
        _ ≤ ({e} : Set β).ncard := hle
        _ = 1 := Set.ncard_singleton e
    omega
  have hqedge1 :
      ∀ d ∈ E1,
        identifyEndsMap G E1 (G.source d) =
          identifyEndsMap G E1 (G.target d) := by
    intro d hd
    exact identifyEndsMap_source_eq_target_of_mem G E1 d
      ⟨hE1G d hd, hd⟩
  have hqedge2 :
      ∀ d ∈ E2,
        identifyEndsMap G E2 (G.source d) =
          identifyEndsMap G E2 (G.target d) := by
    intro d hd
    exact identifyEndsMap_source_eq_target_of_mem G E2 d
      ⟨hE2G d hd, hd⟩
  have hcollapse1 :
      ∀ z ∈ V1 ∪ {u},
        identifyEndsMap G E1 z = identifyEndsMap G E1 u :=
    hcollapse_of_side V1 V2 E1 E2
      hdisj hE1ends hE2ends hEunion hqedge1 hU1G
  have hcollapse2 :
      ∀ z ∈ V2 ∪ {u},
        identifyEndsMap G E2 z = identifyEndsMap G E2 u :=
    hcollapse_of_side V2 V1 E2 E1
      hdisj.symm hE2ends hE1ends
        (by simpa [Set.union_comm] using hEunion) hqedge2 hU2G
  let w1 : (contractEdgeSet G E1).toGraph.vertexSet :=
    ⟨identifyEndsMap G E1 u, contract_vertex_mem G E1 u hu⟩
  let w2 : (contractEdgeSet G E2).toGraph.vertexSet :=
    ⟨identifyEndsMap G E2 u, contract_vertex_mem G E2 u hu⟩
  have hconn1 : IsTwoEdgeConnected (contractEdgeSet G E1) :=
    contract_isTwoEdgeConnected G E1 hG
  have hconn2 : IsTwoEdgeConnected (contractEdgeSet G E2) :=
    contract_isTwoEdgeConnected G E2 hG
  have hlt1 :
      (contractEdgeSet G E1).toGraph.vertexSet.ncard <
        G.toGraph.vertexSet.ncard :=
    contract_vertexSet_ncard_lt G E1 hnonloop1
  have hlt2 :
      (contractEdgeSet G E2).toGraph.vertexSet.ncard <
        G.toGraph.vertexSet.ncard :=
    contract_vertexSet_ncard_lt G E2 hnonloop2
  have he_not_E1 : e ∉ E1 := by
    intro he1
    have heD : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hEunion]
      exact Or.inl he1
    exact heD.2 (by simp)
  have he_not_E2 : e ∉ E2 := by
    intro he2
    have heD : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hEunion]
      exact Or.inr he2
    exact heD.2 (by simp)
  have heQ1 : e ∈ (contractEdgeSet G E1).toGraph.edgeSet :=
    (contractEdgeSet_edge_mem_iff G E1 e).2 ⟨heG, he_not_E1⟩
  have heQ2 : e ∈ (contractEdgeSet G E2).toGraph.edgeSet :=
    (contractEdgeSet_edge_mem_iff G E2 e).2 ⟨heG, he_not_E2⟩
  have heLink1 :
      (contractEdgeSet G E1).toGraph.IsLink e
        (identifyEndsMap G E1 (G.source e))
        (identifyEndsMap G E1 (G.target e)) :=
    contractEdgeSet_isLink_of_mem G E1 e ⟨heG, he_not_E1⟩
  have heLink2 :
      (contractEdgeSet G E2).toGraph.IsLink e
        (identifyEndsMap G E2 (G.source e))
        (identifyEndsMap G E2 (G.target e)) :=
    contractEdgeSet_isLink_of_mem G E2 e ⟨heG, he_not_E2⟩
  have heInc1 :
      e ∈ incidentEdges (contractEdgeSet G E1) w1 := by
    change ∃ z, (contractEdgeSet G E1).toGraph.IsLink e w1.1 z
    rcases heorient with h | h
    · have hs : identifyEndsMap G E1 (G.source e) = w1.1 := by
        calc
          identifyEndsMap G E1 (G.source e) =
              identifyEndsMap G E1 x := by rw [h.1]
          _ = identifyEndsMap G E1 u := hcollapse1 x (Or.inl hx1)
          _ = w1.1 := by rfl
      refine ⟨identifyEndsMap G E1 (G.target e), ?_⟩
      simpa [hs] using heLink1
    · have ht : identifyEndsMap G E1 (G.target e) = w1.1 := by
        calc
          identifyEndsMap G E1 (G.target e) =
              identifyEndsMap G E1 x := by rw [h.2]
          _ = identifyEndsMap G E1 u := hcollapse1 x (Or.inl hx1)
          _ = w1.1 := by rfl
      refine ⟨identifyEndsMap G E1 (G.source e), ?_⟩
      simpa [ht] using heLink1.symm
  have heInc2 :
      e ∈ incidentEdges (contractEdgeSet G E2) w2 := by
    change ∃ z, (contractEdgeSet G E2).toGraph.IsLink e w2.1 z
    rcases heorient with h | h
    · have ht : identifyEndsMap G E2 (G.target e) = w2.1 := by
        calc
          identifyEndsMap G E2 (G.target e) =
              identifyEndsMap G E2 y := by rw [h.2]
          _ = identifyEndsMap G E2 u := hcollapse2 y (Or.inl hy2)
          _ = w2.1 := by rfl
      refine ⟨identifyEndsMap G E2 (G.source e), ?_⟩
      simpa [ht] using heLink2.symm
    · have hs : identifyEndsMap G E2 (G.source e) = w2.1 := by
        calc
          identifyEndsMap G E2 (G.source e) =
              identifyEndsMap G E2 y := by rw [h.1]
          _ = identifyEndsMap G E2 u := hcollapse2 y (Or.inl hy2)
          _ = w2.1 := by rfl
      refine ⟨identifyEndsMap G E2 (G.target e), ?_⟩
      simpa [hs] using heLink2
  refine ⟨V1, V2, E1, E2, hV1, hV2, hdisj, hcover, hcut, heG,
    hEunion, hEdisj, hE1ends, hE2ends, ?_⟩
  refine ⟨w1, w2, rfl, rfl, hconn1, hconn2, hlt1, hlt2, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simpa [w1] using hcollapse1 z hz
  · intro z hz
    simpa [w2] using hcollapse2 z hz
  · exact ⟨heQ1, heInc1⟩
  · exact ⟨heQ2, heInc2⟩
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_flow_combine -/
section
-- lean-constellation: managed-imports-begin










-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every vertex u of G, and
every edge e with e ∈ G.toGraph.edgeSet, assume IsOneEdgeCut (deleteVertex G u) e, witnessed by
nonempty disjoint vertex sets V₁ and V₂ whose union is the vertex set of deleteVertex G u and for
which cutEdges (deleteVertex G u) V₁ V₂ = {e}. Let E₁ and E₂ be edge sets with E₁ ∪ E₂ =
G.toGraph.edgeSet \\ {e} and Disjoint E₁ E₂; for each i = 1, 2, every edge d ∈ Eᵢ has both canonical
directed ends G.source d and G.target d in Vᵢ ∪ {u}.

For i = 1, 2, set Gᵢ = contractEdgeSet G Eᵢ. Assume there is a quotient vertex wᵢ ∈
Gᵢ.toGraph.vertexSet that is the common image identifyEndsMap G Eᵢ x for every x ∈ Vᵢ ∪ {u}, and
assume e ∈ Gᵢ.toGraph.edgeSet ∩ incidentEdges Gᵢ wᵢ. Let aᵢ : β → ZMod 2 and bᵢ : β → ZMod 3, and
write Fᵢ d = (aᵢ d, bᵢ d). Assume IsAFlow Gᵢ Fᵢ, IsNowhereZero Gᵢ Fᵢ, and incidentEdges Gᵢ wᵢ ∩
support aᵢ = ∅ for each i. Assume also that the common-edge values are aligned, a₁ e = a₂ e and b₁ e
= b₂ e; the equality of the ZMod 3 values is the explicit alignment obtained after the permitted
sign adjustment.

Then there is an edge function F : β → ZMod 2 × ZMod 3 such that IsAFlow G F, IsNowhereZero G F, and
incidentEdges G u ∩ support (fun d ↦ (F d).1) = ∅. On the original edge set, F is the piecewise
combination of the two quotient flows: F d = F₂ d for d ∈ E₁, F d = F₁ d for d ∈ E₂, and F e = F₁ e
= F₂ e.
-/
lemma oneEdgeCut_flow_combine {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α) (e : β)
    (he : e ∈ G.toGraph.edgeSet)
    (hcut : IsOneEdgeCut (deleteVertex G u) e)
    (V1 V2 : Set α)
    (hV1_nonempty : V1.Nonempty) (hV2_nonempty : V2.Nonempty)
    (hV_disjoint : Disjoint V1 V2)
    (hV_union : V1 ∪ V2 = (deleteVertex G u).toGraph.vertexSet)
    (hcut_eq : cutEdges (deleteVertex G u) V1 V2 = {e})
    (E1 E2 : Set β)
    (hE_union : E1 ∪ E2 = G.toGraph.edgeSet \ {e})
    (hE_disjoint : Disjoint E1 E2)
    (hE1_ends :
      ∀ d ∈ E1,
        G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u})
    (hE2_ends :
      ∀ d ∈ E2,
        G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u})
    (w1 : (contractEdgeSet G E1).toGraph.vertexSet)
    (w2 : (contractEdgeSet G E2).toGraph.vertexSet)
    (hw1 :
      ∀ x ∈ V1 ∪ {u}, identifyEndsMap G E1 x = w1)
    (hw2 :
      ∀ x ∈ V2 ∪ {u}, identifyEndsMap G E2 x = w2)
    (he1 :
      e ∈ (contractEdgeSet G E1).toGraph.edgeSet ∩
        incidentEdges (contractEdgeSet G E1) w1)
    (he2 :
      e ∈ (contractEdgeSet G E2).toGraph.edgeSet ∩
        incidentEdges (contractEdgeSet G E2) w2)
    (a1 : β → ZMod 2) (b1 : β → ZMod 3)
    (a2 : β → ZMod 2) (b2 : β → ZMod 3)
    (hflow1 :
      IsAFlow (contractEdgeSet G E1) (fun d => (a1 d, b1 d)))
    (hflow2 :
      IsAFlow (contractEdgeSet G E2) (fun d => (a2 d, b2 d)))
    (hnz1 :
      IsNowhereZero (contractEdgeSet G E1) (fun d => (a1 d, b1 d)))
    (hnz2 :
      IsNowhereZero (contractEdgeSet G E2) (fun d => (a2 d, b2 d)))
    (hroot1 :
      incidentEdges (contractEdgeSet G E1) w1 ∩ support a1 = ∅)
    (hroot2 :
      incidentEdges (contractEdgeSet G E2) w2 ∩ support a2 = ∅)
    (h_align_a : a1 e = a2 e) (h_align_b : b1 e = b2 e) :
    ∃ F : β → ZMod 2 × ZMod 3,
      IsAFlow G F ∧
        IsNowhereZero G F ∧
        incidentEdges G u ∩ support (fun d => (F d).1) = ∅ ∧
        (∀ d ∈ E1, F d = (a2 d, b2 d)) ∧
        (∀ d ∈ E2, F d = (a1 d, b1 d)) ∧
        F e = (a1 e, b1 e) ∧
        F e = (a2 e, b2 e) := by
  classical
  let f1 : β → ZMod 2 × ZMod 3 := fun d => (a1 d, b1 d)
  let f2 : β → ZMod 2 × ZMod 3 := fun d => (a2 d, b2 d)
  let F : β → ZMod 2 × ZMod 3 := fun d =>
    if d ∈ E1 then f2 d else f1 d
  have _hcut_guard : IsOneEdgeCut (deleteVertex G u) e := hcut
  have hf1e : f1 e = f2 e := by
    dsimp [f1, f2]
    exact Prod.ext h_align_a h_align_b
  have hE2_not_E1 : ∀ d ∈ E2, d ∉ E1 := by
    intro d hd2 hd1
    exact (Set.disjoint_left.mp hE_disjoint hd1) hd2
  have he_not_E1 : e ∉ E1 := by
    intro he1
    have he_rest : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hE_union]
      exact Or.inl he1
    exact he_rest.2 (by simp)
  have he_not_E2 : e ∉ E2 := by
    intro he2
    have he_rest : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hE_union]
      exact Or.inr he2
    exact he_rest.2 (by simp)
  have hpart : ∀ d ∈ G.toGraph.edgeSet, d ∈ E1 ∨ d ∈ E2 ∨ d = e := by
    intro d hd
    by_cases hde : d = e
    · exact Or.inr (Or.inr hde)
    have hdrest : d ∈ G.toGraph.edgeSet \ {e} := ⟨hd, by simp [hde]⟩
    have hd12 : d ∈ E1 ∪ E2 := by
      rw [hE_union]
      exact hdrest
    rcases hd12 with hd1 | hd2
    · exact Or.inl hd1
    · exact Or.inr (Or.inl hd2)
  have hdel_vertexSet :
      (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    simp [deleteVertex]
  have hu_not_deleted : u ∉ (deleteVertex G u).toGraph.vertexSet := by
    rw [hdel_vertexSet]
    simp
  have hu_not_V1 : u ∉ V1 := by
    intro hu1
    apply hu_not_deleted
    rw [← hV_union]
    exact Or.inl hu1
  have hu_not_V2 : u ∉ V2 := by
    intro hu2
    apply hu_not_deleted
    rw [← hV_union]
    exact Or.inr hu2
  have he_cut : e ∈ cutEdges (deleteVertex G u) V1 V2 := by
    rw [hcut_eq]
    simp
  have he_cut' :
      ∃ x y, (deleteVertex G u).toGraph.IsLink e x y ∧ x ∈ V1 ∧ y ∈ V2 := by
    simpa [cutEdges] using he_cut
  rcases he_cut' with ⟨x, y, hxy, hx, hy⟩
  have hxyG : G.toGraph.IsLink e x y := by
    exact ((Graph.deleteVerts_isLink G.toGraph ({u} : Set α)).mp hxy).1
  have hxyends :
      (G.source e = x ∧ G.target e = y) ∨
        (G.source e = y ∧ G.target e = x) := by
    exact (G.isLink_source_target e he).eq_and_eq_or_eq_and_eq hxyG
  have hx_not_u : x ≠ u := by
    have hx' := ((Graph.deleteVerts_isLink G.toGraph ({u} : Set α)).mp hxy).2.1
    simpa only [Set.mem_singleton_iff] using hx'
  have hy_not_u : y ≠ u := by
    have hy' := ((Graph.deleteVerts_isLink G.toGraph ({u} : Set α)).mp hxy).2.2
    simpa only [Set.mem_singleton_iff] using hy'
  have he_sides :
      (G.source e ∈ V1 ∧ G.target e ∈ V2) ∨
        (G.source e ∈ V2 ∧ G.target e ∈ V1) := by
    rcases hxyends with h | h
    · left
      constructor
      · rw [h.1]
        exact hx
      · rw [h.2]
        exact hy
    · right
      constructor
      · rw [h.1]
        exact hy
      · rw [h.2]
        exact hx
  have he_not_incident : e ∉ incidentEdges G u := by
    intro heinc
    change ∃ z, G.toGraph.IsLink e u z at heinc
    rcases heinc with ⟨z, huz⟩
    rcases huz.eq_and_eq_or_eq_and_eq hxyG with h | h
    · exact hx_not_u h.1.symm
    · exact hy_not_u h.1.symm
  have he_source_ne_u : G.source e ≠ u := by
    intro hse
    apply he_not_incident
    change ∃ z, G.toGraph.IsLink e u z
    refine ⟨G.target e, ?_⟩
    simpa [hse] using G.isLink_source_target e he
  have he_target_ne_u : G.target e ≠ u := by
    intro hte
    apply he_not_incident
    change ∃ z, G.toGraph.IsLink e u z
    refine ⟨G.source e, ?_⟩
    simpa [hte] using (G.isLink_source_target e he).symm
  have hU_inter : ∀ {z : α}, z ∈ V1 ∪ {u} → z ∈ V2 ∪ {u} → z = u := by
    intro z hz1 hz2
    rcases hz1 with hz1 | hz1
    · rcases hz2 with hz2 | hz2
      · exact False.elim ((Set.disjoint_left.mp hV_disjoint hz1) hz2)
      · simpa using hz2
    · simpa using hz1
  have hU1_closed :
      ∀ s ∈ E1, G.source s ∈ V1 ∪ {u} ↔ G.target s ∈ V1 ∪ {u} := by
    intro s hs
    have hsends := hE1_ends s hs
    exact ⟨fun _ => hsends.2, fun _ => hsends.1⟩
  have hU2_closed :
      ∀ s ∈ E2, G.source s ∈ V2 ∪ {u} ↔ G.target s ∈ V2 ∪ {u} := by
    intro s hs
    have hsends := hE2_ends s hs
    exact ⟨fun _ => hsends.2, fun _ => hsends.1⟩
  have hU1_nonempty : (V1 ∪ {u}).Nonempty := by
    rcases hV1_nonempty with ⟨v, hv⟩
    exact ⟨v, Or.inl hv⟩
  have hU2_nonempty : (V2 ∪ {u}).Nonempty := by
    rcases hV2_nonempty with ⟨v, hv⟩
    exact ⟨v, Or.inl hv⟩
  have hout1 :
      outStar (contractEdgeSet G E1) w1.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ V1 ∪ {u}} := by
    simpa using
      (contractEdgeSet_outStar_eq_of_fiber G E1 (V1 ∪ {u}) w1.1
        hU1_nonempty hU1_closed hw1)
  have hin1 :
      inStar (contractEdgeSet G E1) w1.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ V1 ∪ {u}} := by
    simpa using
      (contractEdgeSet_inStar_eq_of_fiber G E1 (V1 ∪ {u}) w1.1
        hU1_nonempty hU1_closed hw1)
  have hout2 :
      outStar (contractEdgeSet G E2) w2.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ V2 ∪ {u}} := by
    simpa using
      (contractEdgeSet_outStar_eq_of_fiber G E2 (V2 ∪ {u}) w2.1
        hU2_nonempty hU2_closed hw2)
  have hin2 :
      inStar (contractEdgeSet G E2) w2.1 =
        {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ V2 ∪ {u}} := by
    simpa using
      (contractEdgeSet_inStar_eq_of_fiber G E2 (V2 ∪ {u}) w2.1
        hU2_nonempty hU2_closed hw2)
  have sum_set_congr
      (f g : β → ZMod 2 × ZMod 3) (s t : Set β) (hs : s.Finite) (ht : t.Finite)
      (hst : s = t) (hfg : ∀ d ∈ t, f d = g d) :
      Finset.sum hs.toFinset f = Finset.sum ht.toFinset g := by
    subst s
    have hfin : hs.toFinset = ht.toFinset := by
      ext d
      simp
    rw [hfin]
    exact Finset.sum_congr rfl (fun d hd => hfg d (by simpa using hd))
  have sum_union_eq
      (f : β → ZMod 2 × ZMod 3) (s t : Set β) (hs : s.Finite) (ht : t.Finite)
      (hdis : Disjoint s t) :
      Finset.sum hs.toFinset f + Finset.sum ht.toFinset f =
        Finset.sum (hs.union ht).toFinset f := by
    have hdis' : Disjoint hs.toFinset ht.toFinset :=
      (Set.Finite.disjoint_toFinset).2 hdis
    calc
      Finset.sum hs.toFinset f + Finset.sum ht.toFinset f =
          Finset.sum (hs.toFinset ∪ ht.toFinset) f := by
            symm
            exact Finset.sum_union hdis'
      _ = Finset.sum (hs.union ht).toFinset f := by
        rw [Set.Finite.toFinset_union]
  have hside1 :
      ∀ v ∈ V1,
        outStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
            outStar G v ∧
        inStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
            inStar G v ∧
        (∀ d ∈ outStar G v, F d = f2 d) ∧
        (∀ d ∈ inStar G v, F d = f2 d) := by
    intro v hv1
    have hv_not_V2 : v ∉ V2 := Set.disjoint_left.mp hV_disjoint hv1
    have hv_ne_u : v ≠ u := by
      intro hvu
      apply hu_not_V1
      rw [← hvu]
      exact hv1
    have hv_not_U2 : v ∉ V2 ∪ {u} := by
      intro hv
      rcases hv with hv | hv
      · exact hv_not_V2 hv
      · exact hv_ne_u (by simpa using hv)
    have hclosed :
        ∀ s ∈ E2, G.source s ∈ ({v} : Set α) ↔
          G.target s ∈ ({v} : Set α) := by
      intro s hs
      have hsends := hE2_ends s hs
      have hsource : G.source s ∉ ({v} : Set α) := by
        intro hsv
        apply hv_not_U2
        have hsv' : G.source s = v := by simpa using hsv
        rw [← hsv']
        exact hsends.1
      have htarget : G.target s ∉ ({v} : Set α) := by
        intro htv
        apply hv_not_U2
        have htv' : G.target s = v := by simpa using htv
        rw [← htv']
        exact hsends.2
      exact ⟨fun h => (hsource h).elim, fun h => (htarget h).elim⟩
    have hw :
        ∀ x ∈ ({v} : Set α), identifyEndsMap G E2 x =
          identifyEndsMap G E2 v := by
      intro x hx
      have hxv : x = v := by simpa using hx
      rw [hxv]
    have hout_raw :=
      contractEdgeSet_outStar_eq_of_fiber G E2 ({v} : Set α)
        (identifyEndsMap G E2 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hin_raw :=
      contractEdgeSet_inStar_eq_of_fiber G E2 ({v} : Set α)
        (identifyEndsMap G E2 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hnoE2_out : ∀ d ∈ outStar G v, d ∉ E2 := by
      intro d hd hd2
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      apply hv_not_U2
      rw [← hd'.2]
      exact (hE2_ends d hd2).1
    have hnoE2_in : ∀ d ∈ inStar G v, d ∉ E2 := by
      intro d hd hd2
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      apply hv_not_U2
      rw [← hd'.2]
      exact (hE2_ends d hd2).2
    have hout_eq :
        outStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
          outStar G v := by
      rw [hout_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE2_out d hd, by simpa using hd'.2⟩
    have hin_eq :
        inStar (contractEdgeSet G E2) (identifyEndsMap G E2 v) =
          inStar G v := by
      rw [hin_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE2_in d hd, by simpa using hd'.2⟩
    have hF2_out : ∀ d ∈ outStar G v, F d = f2 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      rcases hpart d hd'.1 with hd1 | hd2 | hde
      · simp [F, hd1]
      · exact (hnoE2_out d hd hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
    have hF2_in : ∀ d ∈ inStar G v, F d = f2 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      rcases hpart d hd'.1 with hd1 | hd2 | hde
      · simp [F, hd1]
      · exact (hnoE2_in d hd hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
    exact ⟨hout_eq, hin_eq, hF2_out, hF2_in⟩
  have hside2 :
      ∀ v ∈ V2,
        outStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
            outStar G v ∧
        inStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
            inStar G v ∧
        (∀ d ∈ outStar G v, F d = f1 d) ∧
        (∀ d ∈ inStar G v, F d = f1 d) := by
    intro v hv2
    have hv_not_V1 : v ∉ V1 := by
      intro hv1
      exact (Set.disjoint_left.mp hV_disjoint hv1) hv2
    have hv_ne_u : v ≠ u := by
      intro hvu
      apply hu_not_V2
      rw [← hvu]
      exact hv2
    have hv_not_U1 : v ∉ V1 ∪ {u} := by
      intro hv
      rcases hv with hv | hv
      · exact hv_not_V1 hv
      · exact hv_ne_u (by simpa using hv)
    have hclosed :
        ∀ s ∈ E1, G.source s ∈ ({v} : Set α) ↔
          G.target s ∈ ({v} : Set α) := by
      intro s hs
      have hsends := hE1_ends s hs
      have hsource : G.source s ∉ ({v} : Set α) := by
        intro hsv
        apply hv_not_U1
        have hsv' : G.source s = v := by simpa using hsv
        rw [← hsv']
        exact hsends.1
      have htarget : G.target s ∉ ({v} : Set α) := by
        intro htv
        apply hv_not_U1
        have htv' : G.target s = v := by simpa using htv
        rw [← htv']
        exact hsends.2
      exact ⟨fun h => (hsource h).elim, fun h => (htarget h).elim⟩
    have hw :
        ∀ x ∈ ({v} : Set α), identifyEndsMap G E1 x =
          identifyEndsMap G E1 v := by
      intro x hx
      have hxv : x = v := by simpa using hx
      rw [hxv]
    have hout_raw :=
      contractEdgeSet_outStar_eq_of_fiber G E1 ({v} : Set α)
        (identifyEndsMap G E1 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hin_raw :=
      contractEdgeSet_inStar_eq_of_fiber G E1 ({v} : Set α)
        (identifyEndsMap G E1 v) (by exact ⟨v, by simp⟩) hclosed hw
    have hnoE1_out : ∀ d ∈ outStar G v, d ∉ E1 := by
      intro d hd hd1
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      apply hv_not_U1
      rw [← hd'.2]
      exact (hE1_ends d hd1).1
    have hnoE1_in : ∀ d ∈ inStar G v, d ∉ E1 := by
      intro d hd hd1
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      apply hv_not_U1
      rw [← hd'.2]
      exact (hE1_ends d hd1).2
    have hout_eq :
        outStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
          outStar G v := by
      rw [hout_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE1_out d hd, by simpa using hd'.2⟩
    have hin_eq :
        inStar (contractEdgeSet G E1) (identifyEndsMap G E1 v) =
          inStar G v := by
      rw [hin_raw]
      ext d
      constructor
      · intro hd
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ ({v} : Set α) at hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v
        exact ⟨hd.1, by simpa using hd.2.2⟩
      · intro hd
        have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
        change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ ({v} : Set α)
        exact ⟨hd'.1, hnoE1_in d hd, by simpa using hd'.2⟩
    have hF1_out : ∀ d ∈ outStar G v, F d = f1 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
      simp [F, hnoE1_out d hd]
    have hF1_in : ∀ d ∈ inStar G v, F d = f1 d := by
      intro d hd
      have hd' := hd
      change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
      simp [F, hnoE1_in d hd]
    exact ⟨hout_eq, hin_eq, hF1_out, hF1_in⟩
  have hE1_not_E2 : ∀ d ∈ E1, d ∉ E2 := by
    intro d hd1 hd2
    exact (Set.disjoint_left.mp hE_disjoint hd1) hd2
  let P1out : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.source d ∈ V1 ∪ {u}}
  let P1in : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.target d ∈ V1 ∪ {u}}
  let P2out : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.source d ∈ V2 ∪ {u}}
  let P2in : Set β :=
    {d : β | d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.target d ∈ V2 ∪ {u}}
  have hP1out : outStar (contractEdgeSet G E1) w1.1 = P1out := by
    simpa [P1out] using hout1
  have hP1in : inStar (contractEdgeSet G E1) w1.1 = P1in := by
    simpa [P1in] using hin1
  have hP2out : outStar (contractEdgeSet G E2) w2.1 = P2out := by
    simpa [P2out] using hout2
  have hP2in : inStar (contractEdgeSet G E2) w2.1 = P2in := by
    simpa [P2in] using hin2
  have hF1_P1out : ∀ d ∈ P1out, F d = f1 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.source d ∈ V1 ∪ {u} at hd
    simp [F, hd.2.1]
  have hF1_P1in : ∀ d ∈ P1in, F d = f1 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.target d ∈ V1 ∪ {u} at hd
    simp [F, hd.2.1]
  have hF2_P2out : ∀ d ∈ P2out, F d = f2 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.source d ∈ V2 ∪ {u} at hd
    by_cases hd1 : d ∈ E1
    · simp [F, hd1]
    · rcases hpart d hd.1 with hd1' | hd2 | hde
      · exact (hd1 hd1').elim
      · exact (hd.2.1 hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
  have hF2_P2in : ∀ d ∈ P2in, F d = f2 d := by
    intro d hd
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.target d ∈ V2 ∪ {u} at hd
    by_cases hd1 : d ∈ E1
    · simp [F, hd1]
    · rcases hpart d hd.1 with hd1' | hd2 | hde
      · exact (hd1 hd1').elim
      · exact (hd.2.1 hd2).elim
      · subst d
        simp [F, he_not_E1, hf1e]
  have hPout_disjoint : Disjoint P1out P2out := by
    rw [Set.disjoint_left]
    intro d hd1 hd2
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.source d ∈ V1 ∪ {u} at hd1
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.source d ∈ V2 ∪ {u} at hd2
    rcases hpart d hd1.1 with hdE1 | hdE2 | hde
    · exact (hd1.2.1 hdE1).elim
    · exact (hd2.2.1 hdE2).elim
    · have hsu : G.source e = u := by
        apply hU_inter
        · simpa [hde] using hd1.2.2
        · simpa [hde] using hd2.2.2
      exact he_source_ne_u hsu
  have hPin_disjoint : Disjoint P1in P2in := by
    rw [Set.disjoint_left]
    intro d hd1 hd2
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
      G.target d ∈ V1 ∪ {u} at hd1
    change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
      G.target d ∈ V2 ∪ {u} at hd2
    rcases hpart d hd1.1 with hdE1 | hdE2 | hde
    · exact (hd1.2.1 hdE1).elim
    · exact (hd2.2.1 hdE2).elim
    · have htu : G.target e = u := by
        apply hU_inter
        · simpa [hde] using hd1.2.2
        · simpa [hde] using hd2.2.2
      exact he_target_ne_u htu
  have hPout_union : P1out ∪ P2out = outStar G u ∪ {e} := by
    ext d
    constructor
    · intro hd
      rcases hd with hd | hd
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.source d ∈ V1 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · exact (hd.2.1 hdE1).elim
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.source d = u
          exact ⟨hd.1, hU_inter hd.2.2 (hE2_ends d hdE2).1⟩
        · right
          simp [hde]
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.source d ∈ V2 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.source d = u
          exact ⟨hd.1, hU_inter (hE1_ends d hdE1).1 hd.2.2⟩
        · exact (hd.2.1 hdE2).elim
        · right
          simp [hde]
    · intro hd
      rcases hd with hd | hd
      · have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.source d = u at hd'
        rcases hpart d hd'.1 with hdE1 | hdE2 | hde
        · right
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
            G.source d ∈ V2 ∪ {u}
          exact ⟨hd'.1, hE1_not_E2 d hdE1,
            Or.inr (by simpa using hd'.2)⟩
        · left
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
            G.source d ∈ V1 ∪ {u}
          exact ⟨hd'.1, hE2_not_E1 d hdE2,
            Or.inr (by simpa using hd'.2)⟩
        · exact (he_source_ne_u (by simpa [hde] using hd'.2)).elim
      · have hde : d = e := by simpa using hd
        subst d
        rcases he_sides with hs | hs
        · left
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E1 ∧
            G.source e ∈ V1 ∪ {u}
          exact ⟨he, he_not_E1, Or.inl hs.1⟩
        · right
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E2 ∧
            G.source e ∈ V2 ∪ {u}
          exact ⟨he, he_not_E2, Or.inl hs.1⟩
  have hPin_union : P1in ∪ P2in = inStar G u ∪ {e} := by
    ext d
    constructor
    · intro hd
      rcases hd with hd | hd
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
          G.target d ∈ V1 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · exact (hd.2.1 hdE1).elim
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.target d = u
          exact ⟨hd.1, hU_inter hd.2.2 (hE2_ends d hdE2).2⟩
        · right
          simp [hde]
      · change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
          G.target d ∈ V2 ∪ {u} at hd
        rcases hpart d hd.1 with hdE1 | hdE2 | hde
        · left
          change d ∈ G.toGraph.edgeSet ∧ G.target d = u
          exact ⟨hd.1, hU_inter (hE1_ends d hdE1).2 hd.2.2⟩
        · exact (hd.2.1 hdE2).elim
        · right
          simp [hde]
    · intro hd
      rcases hd with hd | hd
      · have hd' := hd
        change d ∈ G.toGraph.edgeSet ∧ G.target d = u at hd'
        rcases hpart d hd'.1 with hdE1 | hdE2 | hde
        · right
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E2 ∧
            G.target d ∈ V2 ∪ {u}
          exact ⟨hd'.1, hE1_not_E2 d hdE1,
            Or.inr (by simpa using hd'.2)⟩
        · left
          change d ∈ G.toGraph.edgeSet ∧ d ∉ E1 ∧
            G.target d ∈ V1 ∪ {u}
          exact ⟨hd'.1, hE2_not_E1 d hdE2,
            Or.inr (by simpa using hd'.2)⟩
        · exact (he_target_ne_u (by simpa [hde] using hd'.2)).elim
      · have hde : d = e := by simpa using hd
        subst d
        rcases he_sides with hs | hs
        · right
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E2 ∧
            G.target e ∈ V2 ∪ {u}
          exact ⟨he, he_not_E2, Or.inl hs.2⟩
        · left
          change e ∈ G.toGraph.edgeSet ∧ e ∉ E1 ∧
            G.target e ∈ V1 ∪ {u}
          exact ⟨he, he_not_E1, Or.inl hs.2⟩
  have hP1out_finite : P1out.Finite := by
    rw [← hP1out]
    exact finite_outStar (contractEdgeSet G E1) w1.1
  have hP1in_finite : P1in.Finite := by
    rw [← hP1in]
    exact finite_inStar (contractEdgeSet G E1) w1.1
  have hP2out_finite : P2out.Finite := by
    rw [← hP2out]
    exact finite_outStar (contractEdgeSet G E2) w2.1
  have hP2in_finite : P2in.Finite := by
    rw [← hP2in]
    exact finite_inStar (contractEdgeSet G E2) w2.1
  have hroot1_out :
      Finset.sum (Set.Finite.toFinset
          (finite_outStar (contractEdgeSet G E1) w1.1)) f1 =
        Finset.sum hP1out_finite.toFinset F := by
    exact sum_set_congr f1 F
      (outStar (contractEdgeSet G E1) w1.1) P1out
      (finite_outStar (contractEdgeSet G E1) w1.1) hP1out_finite
      hP1out (fun d hd => (hF1_P1out d hd).symm)
  have hroot1_in :
      Finset.sum (Set.Finite.toFinset
          (finite_inStar (contractEdgeSet G E1) w1.1)) f1 =
        Finset.sum hP1in_finite.toFinset F := by
    exact sum_set_congr f1 F
      (inStar (contractEdgeSet G E1) w1.1) P1in
      (finite_inStar (contractEdgeSet G E1) w1.1) hP1in_finite
      hP1in (fun d hd => (hF1_P1in d hd).symm)
  have hroot2_out :
      Finset.sum (Set.Finite.toFinset
          (finite_outStar (contractEdgeSet G E2) w2.1)) f2 =
        Finset.sum hP2out_finite.toFinset F := by
    exact sum_set_congr f2 F
      (outStar (contractEdgeSet G E2) w2.1) P2out
      (finite_outStar (contractEdgeSet G E2) w2.1) hP2out_finite
      hP2out (fun d hd => (hF2_P2out d hd).symm)
  have hroot2_in :
      Finset.sum (Set.Finite.toFinset
          (finite_inStar (contractEdgeSet G E2) w2.1)) f2 =
        Finset.sum hP2in_finite.toFinset F := by
    exact sum_set_congr f2 F
      (inStar (contractEdgeSet G E2) w2.1) P2in
      (finite_inStar (contractEdgeSet G E2) w2.1) hP2in_finite
      hP2in (fun d hd => (hF2_P2in d hd).symm)
  have hsingleton_finite : ({e} : Set β).Finite := Set.finite_singleton e
  have hsingleton_finset : hsingleton_finite.toFinset = {e} := by
    ext d
    simp
  have hout_single_disjoint : Disjoint (outStar G u) ({e} : Set β) := by
    rw [Set.disjoint_singleton_right]
    intro heout
    have heout' := heout
    change e ∈ G.toGraph.edgeSet ∧ G.source e = u at heout'
    exact he_source_ne_u heout'.2
  have hin_single_disjoint : Disjoint (inStar G u) ({e} : Set β) := by
    rw [Set.disjoint_singleton_right]
    intro hein
    have hein' := hein
    change e ∈ G.toGraph.edgeSet ∧ G.target e = u at hein'
    exact he_target_ne_u hein'.2
  have hfin_out_union :
      (hP1out_finite.union hP2out_finite).toFinset =
        ((finite_outStar G u).union hsingleton_finite).toFinset := by
    ext d
    simp only [Set.Finite.mem_toFinset]
    rw [hPout_union]
  have hfin_in_union :
      (hP1in_finite.union hP2in_finite).toFinset =
        ((finite_inStar G u).union hsingleton_finite).toFinset := by
    ext d
    simp only [Set.Finite.mem_toFinset]
    rw [hPin_union]
  have hsum_out_single :
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
        Finset.sum ((finite_outStar G u).union hsingleton_finite).toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
          Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F +
            Finset.sum hsingleton_finite.toFinset F := by
              rw [hsingleton_finset]
              simp
      _ = Finset.sum ((finite_outStar G u).union hsingleton_finite).toFinset F :=
        sum_union_eq F (outStar G u) ({e} : Set β)
          (finite_outStar G u) hsingleton_finite hout_single_disjoint
  have hsum_in_single :
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
        Finset.sum ((finite_inStar G u).union hsingleton_finite).toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
          Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F +
            Finset.sum hsingleton_finite.toFinset F := by
              rw [hsingleton_finset]
              simp
      _ = Finset.sum ((finite_inStar G u).union hsingleton_finite).toFinset F :=
        sum_union_eq F (inStar G u) ({e} : Set β)
          (finite_inStar G u) hsingleton_finite hin_single_disjoint
  have hsum_out_decomp :
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
        Finset.sum hP1out_finite.toFinset F +
          Finset.sum hP2out_finite.toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
          Finset.sum ((finite_outStar G u).union hsingleton_finite).toFinset F :=
            hsum_out_single
      _ = Finset.sum (hP1out_finite.union hP2out_finite).toFinset F := by
            rw [hfin_out_union]
      _ = Finset.sum hP1out_finite.toFinset F +
            Finset.sum hP2out_finite.toFinset F :=
          (sum_union_eq F P1out P2out hP1out_finite hP2out_finite
            hPout_disjoint).symm
  have hsum_in_decomp :
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
        Finset.sum hP1in_finite.toFinset F +
          Finset.sum hP2in_finite.toFinset F := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e =
          Finset.sum ((finite_inStar G u).union hsingleton_finite).toFinset F :=
            hsum_in_single
      _ = Finset.sum (hP1in_finite.union hP2in_finite).toFinset F := by
            rw [hfin_in_union]
      _ = Finset.sum hP1in_finite.toFinset F +
            Finset.sum hP2in_finite.toFinset F :=
          (sum_union_eq F P1in P2in hP1in_finite hP2in_finite
            hPin_disjoint).symm
  have hcons_v1 :
      ∀ v ∈ V1,
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
    intro v hv
    rcases hside1 v hv with ⟨hout, hin, hFout, hFin⟩
    have hflowv :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 := by
      simpa [f2] using hflow2 (identifyEndsMap G E2 v)
    have hout_sum :
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 := by
      exact sum_set_congr F f2 (outStar G v)
        (outStar (contractEdgeSet G E2) (identifyEndsMap G E2 v))
        (finite_outStar G v)
        (finite_outStar (contractEdgeSet G E2)
          (identifyEndsMap G E2 v)) hout.symm
        (fun d hd => hFout d (by rw [hout] at hd; exact hd))
    have hin_sum :
        Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E2)
              (identifyEndsMap G E2 v))) f2 =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
      exact sum_set_congr f2 F
        (inStar (contractEdgeSet G E2) (identifyEndsMap G E2 v))
        (inStar G v)
        (finite_inStar (contractEdgeSet G E2)
          (identifyEndsMap G E2 v)) (finite_inStar G v) hin
        (fun d hd => (hFin d hd).symm)
    exact hout_sum.trans (hflowv.trans hin_sum)
  have hcons_v2 :
      ∀ v ∈ V2,
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
    intro v hv
    rcases hside2 v hv with ⟨hout, hin, hFout, hFin⟩
    have hflowv :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 := by
      simpa [f1] using hflow1 (identifyEndsMap G E1 v)
    have hout_sum :
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) F =
          Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 := by
      exact sum_set_congr F f1 (outStar G v)
        (outStar (contractEdgeSet G E1) (identifyEndsMap G E1 v))
        (finite_outStar G v)
        (finite_outStar (contractEdgeSet G E1)
          (identifyEndsMap G E1 v)) hout.symm
        (fun d hd => hFout d (by rw [hout] at hd; exact hd))
    have hin_sum :
        Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E1)
              (identifyEndsMap G E1 v))) f1 =
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) F := by
      exact sum_set_congr f1 F
        (inStar (contractEdgeSet G E1) (identifyEndsMap G E1 v))
        (inStar G v)
        (finite_inStar (contractEdgeSet G E1)
          (identifyEndsMap G E1 v)) (finite_inStar G v) hin
        (fun d hd => (hFin d hd).symm)
    exact hout_sum.trans (hflowv.trans hin_sum)
  have hcons_u :
      Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F =
        Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F := by
    have hflow1u :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E1) w1.1)) f1 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E1) w1.1)) f1 := by
      simpa [f1] using hflow1 w1.1
    have hflow2u :
        Finset.sum (Set.Finite.toFinset
            (finite_outStar (contractEdgeSet G E2) w2.1)) f2 =
          Finset.sum (Set.Finite.toFinset
            (finite_inStar (contractEdgeSet G E2) w2.1)) f2 := by
      simpa [f2] using hflow2 w2.1
    have h1 :
        Finset.sum hP1out_finite.toFinset F =
          Finset.sum hP1in_finite.toFinset F := by
      exact hroot1_out.symm.trans (hflow1u.trans hroot1_in)
    have h2 :
        Finset.sum hP2out_finite.toFinset F =
          Finset.sum hP2in_finite.toFinset F := by
      exact hroot2_out.symm.trans (hflow2u.trans hroot2_in)
    have hadd := congrArg₂ (fun x y => x + y) h1 h2
    have hcancel :
        Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
          Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e := by
      calc
        Finset.sum (Set.Finite.toFinset (finite_outStar G u)) F + F e =
            Finset.sum hP1out_finite.toFinset F +
              Finset.sum hP2out_finite.toFinset F := hsum_out_decomp
        _ = Finset.sum hP1in_finite.toFinset F +
              Finset.sum hP2in_finite.toFinset F := hadd
        _ = Finset.sum (Set.Finite.toFinset (finite_inStar G u)) F + F e :=
          hsum_in_decomp.symm
    exact add_right_cancel hcancel
  have hflowF : IsAFlow G F := by
    unfold IsAFlow
    intro v
    by_cases hvG : v ∈ G.toGraph.vertexSet
    · by_cases hvu : v = u
      · subst v
        exact hcons_u
      · have hvdel : v ∈ (deleteVertex G u).toGraph.vertexSet := by
          rw [hdel_vertexSet]
          exact ⟨hvG, by simpa using hvu⟩
        have hvside : v ∈ V1 ∪ V2 := by
          rw [hV_union]
          exact hvdel
        rcases hvside with hv1 | hv2
        · exact hcons_v1 v hv1
        · exact hcons_v2 v hv2
    · have hout_empty : outStar G v = ∅ := by
        ext d
        constructor
        · intro hd
          have hd' := hd
          change d ∈ G.toGraph.edgeSet ∧ G.source d = v at hd'
          exfalso
          apply hvG
          have hmem := (G.isLink_source_target d hd'.1).left_mem
          rw [hd'.2] at hmem
          exact hmem
        · intro hd
          simp at hd
      have hin_empty : inStar G v = ∅ := by
        ext d
        constructor
        · intro hd
          have hd' := hd
          change d ∈ G.toGraph.edgeSet ∧ G.target d = v at hd'
          exfalso
          apply hvG
          have hmem := (G.isLink_source_target d hd'.1).right_mem
          rw [hd'.2] at hmem
          exact hmem
        · intro hd
          simp at hd
      have hout_fin_empty :
          (finite_outStar G v).toFinset = ∅ := by
        ext d
        simp [hout_empty]
      have hin_fin_empty :
          (finite_inStar G v).toFinset = ∅ := by
        ext d
        simp [hin_empty]
      rw [hout_fin_empty, hin_fin_empty]
  have hF_E1 : ∀ d ∈ E1, F d = f2 d := by
    intro d hd
    simp [F, hd]
  have hF_E2 : ∀ d ∈ E2, F d = f1 d := by
    intro d hd
    simp [F, hE2_not_E1 d hd]
  have hF_e1 : F e = f1 e := by
    simp [F, he_not_E1]
  have hF_e2 : F e = f2 e := hF_e1.trans hf1e
  have hnzF : IsNowhereZero G F := by
    unfold IsNowhereZero at hnz1 hnz2 ⊢
    intro hz
    rcases hz with ⟨d, hdG, hdz⟩
    rcases hpart d hdG with hd1 | hd2 | hde
    · apply hnz2
      refine ⟨d,
        (contractEdgeSet_edge_mem_iff G E2 d).2
          ⟨hdG, hE1_not_E2 d hd1⟩, ?_⟩
      exact (hF_E1 d hd1).symm.trans hdz
    · apply hnz1
      refine ⟨d,
        (contractEdgeSet_edge_mem_iff G E1 d).2
          ⟨hdG, hE2_not_E1 d hd2⟩, ?_⟩
      exact (hF_E2 d hd2).symm.trans hdz
    · subst d
      have hbad1 : False := hnz1 ⟨e, he1.1, hF_e1.symm.trans hdz⟩
      have _hbad2 : False := hnz2 ⟨e, he2.1, hF_e2.symm.trans hdz⟩
      exact hbad1
  have hrootF :
      incidentEdges G u ∩ support (fun d => (F d).1) = ∅ := by
    ext d
    constructor
    · intro hd
      rcases hd with ⟨hdinc, hdsupp⟩
      have hdG : d ∈ G.toGraph.edgeSet := by
        have hdinc' := hdinc
        change ∃ z, G.toGraph.IsLink d u z at hdinc'
        rcases hdinc' with ⟨z, hlink⟩
        exact hlink.edge_mem
      rcases hpart d hdG with hd1 | hd2 | hde
      · have hsa2 : d ∈ support a2 := by
          change (F d).1 ≠ 0 at hdsupp
          change a2 d ≠ 0
          rw [hF_E1 d hd1] at hdsupp
          simpa [f2] using hdsupp
        have hlink2 :
            (contractEdgeSet G E2).toGraph.IsLink d
              (identifyEndsMap G E2 (G.source d))
              (identifyEndsMap G E2 (G.target d)) :=
          contractEdgeSet_isLink_of_mem G E2 d
            ⟨hdG, hE1_not_E2 d hd1⟩
        have hq2u : identifyEndsMap G E2 u = w2.1 :=
          hw2 u (by simp)
        have hdinc' := hdinc
        change ∃ z, G.toGraph.IsLink d u z at hdinc'
        rcases hdinc' with ⟨z, huz⟩
        have hlinkd := G.isLink_source_target d hdG
        have hinc2 :
            d ∈ incidentEdges (contractEdgeSet G E2) w2.1 := by
          change ∃ z, (contractEdgeSet G E2).toGraph.IsLink d w2.1 z
          rcases huz.eq_and_eq_or_eq_and_eq hlinkd with h | h
          · refine ⟨identifyEndsMap G E2 (G.target d), ?_⟩
            have hs : identifyEndsMap G E2 (G.source d) = w2.1 := by
              rw [← h.1]
              exact hq2u
            simpa [hs] using hlink2
          · refine ⟨identifyEndsMap G E2 (G.source d), ?_⟩
            have ht : identifyEndsMap G E2 (G.target d) = w2.1 := by
              rw [← h.1]
              exact hq2u
            simpa [ht] using hlink2.symm
        have hbad :
            d ∈ incidentEdges (contractEdgeSet G E2) w2.1 ∩
              support a2 := ⟨hinc2, hsa2⟩
        rw [hroot2] at hbad
        exact hbad
      · have hsa1 : d ∈ support a1 := by
          change (F d).1 ≠ 0 at hdsupp
          change a1 d ≠ 0
          rw [hF_E2 d hd2] at hdsupp
          simpa [f1] using hdsupp
        have hlink1 :
            (contractEdgeSet G E1).toGraph.IsLink d
              (identifyEndsMap G E1 (G.source d))
              (identifyEndsMap G E1 (G.target d)) :=
          contractEdgeSet_isLink_of_mem G E1 d
            ⟨hdG, hE2_not_E1 d hd2⟩
        have hq1u : identifyEndsMap G E1 u = w1.1 :=
          hw1 u (by simp)
        have hdinc' := hdinc
        change ∃ z, G.toGraph.IsLink d u z at hdinc'
        rcases hdinc' with ⟨z, huz⟩
        have hlinkd := G.isLink_source_target d hdG
        have hinc1 :
            d ∈ incidentEdges (contractEdgeSet G E1) w1.1 := by
          change ∃ z, (contractEdgeSet G E1).toGraph.IsLink d w1.1 z
          rcases huz.eq_and_eq_or_eq_and_eq hlinkd with h | h
          · refine ⟨identifyEndsMap G E1 (G.target d), ?_⟩
            have hs : identifyEndsMap G E1 (G.source d) = w1.1 := by
              rw [← h.1]
              exact hq1u
            simpa [hs] using hlink1
          · refine ⟨identifyEndsMap G E1 (G.source d), ?_⟩
            have ht : identifyEndsMap G E1 (G.target d) = w1.1 := by
              rw [← h.1]
              exact hq1u
            simpa [ht] using hlink1.symm
        have hbad :
            d ∈ incidentEdges (contractEdgeSet G E1) w1.1 ∩
              support a1 := ⟨hinc1, hsa1⟩
        rw [hroot1] at hbad
        exact hbad
      · subst d
        exact (he_not_incident hdinc).elim
    · intro hd
      simp at hd
  refine ⟨F, hflowF, hnzF, hrootF, ?_, ?_, ?_, ?_⟩
  · intro d hd
    simp [F, f2, hd]
  · intro d hd
    simp [F, f1, hE2_not_E1 d hd]
  · simpa [f1] using hF_e1
  · simpa [f2] using hF_e2
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.parallelSet_extend_nonzero -/
section
-- lean-constellation: managed-imports-begin



-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every edge set S ⊆ β, and
every function f : β → ZMod 3, assume IsParallelSet(G, S), IsAFlow(contractEdgeSet(G, S), f), and
IsNowhereZero(contractEdgeSet(G, S), f). Then there exists a function g : β → ZMod 3 such that:

- for every retained edge e ∈ G.toGraph.edgeSet \ S, one has g(e) = f(e);
- IsAFlow(G, g);
- S ⊆ support(g);
- IsNowhereZero(G, g).

Thus the nowhere-zero ZMod 3-flow on the canonical contraction can be extended across the parallel
edge set S to a nowhere-zero ZMod 3-flow on G, with every edge of S receiving a nonzero value.
-/
lemma parallelSet_extend_nonzero {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hS : IsParallelSet G S) (f : β → ZMod 3)
    (hf : IsAFlow (contractEdgeSet G S) f)
    (hfnz : IsNowhereZero (contractEdgeSet G S) f) :
    ∃ g : β → ZMod 3,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧ S ⊆ support g ∧ IsNowhereZero G g := by
  have hcard : 3 ≤ Fintype.card (ZMod 3) := by
    simp
  exact exists_nonzero_flow_extension_on_parallel_set G S hS hcard f hf hfnz
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.parallelSet_extend_nonzero_of_flow -/
section
-- lean-constellation: managed-imports-begin













-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph G with vertex type α and global edge-label type β,
every edge set S ⊆ β, and every global edge-label function f : β → ZMod 3, assume the following.

- IsParallelSet(G, S).
- IsAFlow(contractEdgeSet(G, S), f). No IsNowhereZero assumption is made about this contracted
scalar flow.

Then there exists a global edge-label function g : β → ZMod 3 such that:

- g(e) = f(e) for every retained global edge label e ∈ G.toGraph.edgeSet \ S;
- IsAFlow(G, g);
- S ⊆ support(g).

Thus any ZMod 3 flow on the canonical contraction extends to a ZMod 3 flow on G that agrees with the
input on every retained global edge label and assigns a nonzero value to every edge in S. The direct
finite directed multigraph and global edge-label representation is unchanged: loops and parallel
edge labels remain allowed, incidence is orientation-agnostic, and no connectivity, SimpleGraph,
integer-flow, endpoint, or alternate flow-representation assumption is added.
-/
lemma parallelSet_extend_nonzero_of_flow {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hS : IsParallelSet G S)
    (f : β → ZMod 3)
    (hf : IsAFlow (contractEdgeSet G S) f) :
    ∃ g : β → ZMod 3,
      (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧
        S ⊆ support g := by
  classical
  rcases exists_flow_extension G S f hf with ⟨g₀, hg₀_agree, hg₀_flow⟩
  have hSfinite : S.Finite := G.edgeSet_finite.subset hS.1
  obtain ⟨e₁, he₁S, e₂, he₂S, he₁₂⟩ :=
    (Set.one_lt_ncard hSfinite).mp hS.2.1
  rcases hS.2.2 with ⟨u, v, huv, hparallel⟩
  have edge_orientation (e : β) (heS : e ∈ S) :
      (G.source e = u ∧ G.target e = v) ∨
        (G.source e = v ∧ G.target e = u) := by
    exact Graph.IsLink.eq_and_eq_or_eq_and_eq
      (G.isLink_source_target e (hS.1 heS)) (hparallel e heS)
  let U : Set α := {u, v}
  let w := identifyEndsMap G S u
  have hq_uv : identifyEndsMap G S u = identifyEndsMap G S v := by
    have hq := identifyEndsMap_source_eq_target_of_mem G S e₁
      ⟨hS.1 he₁S, he₁S⟩
    rcases edge_orientation e₁ he₁S with hor | hor
    · simpa [hor] using hq
    · simpa [hor] using hq.symm
  have hU : U.Nonempty := by
    refine ⟨u, ?_⟩
    simp [U]
  have hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U := by
    intro s hs
    rcases edge_orientation s hs with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
    · simp [U, hsu, htv]
    · simp [U, hsv, htu]
  have hw : ∀ x ∈ U, identifyEndsMap G S x = w := by
    intro x hx
    simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hq_uv.symm
  have hfiber :
      ∀ x, identifyEndsMap G S x = w ↔ x ∈ U :=
    identifyEndsMap_fiber_eq_of_closed G S U w hU hclosed hw
  have hout :
      outStar (contractEdgeSet G S) w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U} :=
    contractEdgeSet_outStar_eq_of_fiber G S U w hU hclosed hw
  have hin :
      inStar (contractEdgeSet G S) w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U} :=
    contractEdgeSet_inStar_eq_of_fiber G S U w hU hclosed hw
  have hquot_out_set (e : β) :
      e ∈ outStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U := by
    rw [hout]
    rfl
  have hquot_in_set (e : β) :
      e ∈ inStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U := by
    rw [hin]
    rfl
  have retained_to_quot_out_raw (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.source e ∈ U) :
      e ∈ outStar (contractEdgeSet G S) w := by
    have hlink := contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
    have heQ : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      hlink.edge_mem
    have hsource : (contractEdgeSet G S).source e = w := by
      exact hw (G.source e) heU
    exact (mem_outStar (contractEdgeSet G S) w e).mpr ⟨heQ, hsource⟩
  have retained_to_quot_in_raw (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.target e ∈ U) :
      e ∈ inStar (contractEdgeSet G S) w := by
    have hlink := contractEdgeSet_isLink_of_mem G S e ⟨heG, heS⟩
    have heQ : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      hlink.edge_mem
    have htarget : (contractEdgeSet G S).target e = w := by
      exact hw (G.target e) heU
    exact (mem_inStar (contractEdgeSet G S) w e).mpr ⟨heQ, htarget⟩
  have hquot_out_mem (e : β) :
      e ∈ outStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U := by
    constructor
    · intro he
      have hset := (hquot_out_set e).mp he
      have hstar := (mem_outStar (contractEdgeSet G S) w e).mp he
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp hstar.1
      have hsourceQ : identifyEndsMap G S (G.source e) = w := by
        exact hstar.2
      have hsourceU := (hfiber (G.source e)).mp hsourceQ
      exact ⟨hset.1, heRet.2, hsourceU⟩
    · rintro ⟨heG, heS, heU⟩
      exact retained_to_quot_out_raw e heG heS heU
  have hquot_in_mem (e : β) :
      e ∈ inStar (contractEdgeSet G S) w ↔
        e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U := by
    constructor
    · intro he
      have hset := (hquot_in_set e).mp he
      have hstar := (mem_inStar (contractEdgeSet G S) w e).mp he
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp hstar.1
      have htargetQ : identifyEndsMap G S (G.target e) = w := by
        exact hstar.2
      have htargetU := (hfiber (G.target e)).mp htargetQ
      exact ⟨hset.1, heRet.2, htargetU⟩
    · rintro ⟨heG, heS, heU⟩
      exact retained_to_quot_in_raw e heG heS heU
  have retained_to_quot_out (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.source e ∈ U) :
      e ∈ outStar (contractEdgeSet G S) w :=
    (hquot_out_mem e).mpr ⟨heG, heS, heU⟩
  have retained_to_quot_in (e : β)
      (heG : e ∈ G.toGraph.edgeSet) (heS : e ∉ S)
      (heU : G.target e ∈ U) :
      e ∈ inStar (contractEdgeSet G S) w :=
    (hquot_in_mem e).mpr ⟨heG, heS, heU⟩
  have hcard : 3 ≤ Fintype.card (ZMod 3) := by
    simp only [ZMod.card]
    exact le_rfl
  have hcard' : 3 ≤ Cardinal.mk (ZMod 3) := by
    rw [Cardinal.mk_fintype (ZMod 3)]
    exact_mod_cast hcard
  let T : Finset β := hSfinite.toFinset
  have he₁T : e₁ ∈ T := by
    simp [T, he₁S]
  have he₂T : e₂ ∈ T := by
    simp [T, he₂S]
  let signed : β → (ZMod 3) → (ZMod 3) := fun e q =>
    if G.source e = u ∧ G.target e = v then q else -q
  have signed_self (e : β) (heS : e ∈ S) (q : (ZMod 3)) :
      signed e (signed e q) = q := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor]
    · simp [signed, hor, huv]
  have signed_ne_zero (e : β) (heS : e ∈ S) (q : (ZMod 3)) (hq : q ≠ 0) :
      signed e q ≠ 0 := by
    rcases edge_orientation e heS with hor | hor
    · simp [signed, hor, hq]
    · simp [signed, hor, huv, hq]
  have signed_sub (e : β) (x y : (ZMod 3)) :
      signed e (x - y) = signed e x - signed e y := by
    by_cases hor : G.source e = u ∧ G.target e = v
    · simp [signed, hor]
    · simp [signed, hor, sub_eq_add_neg, add_comm]
  let gbase : β → (ZMod 3) := fun e =>
    if e ∈ S then 1 else g₀ e
  let C : (ZMod 3) :=
    Finset.sum ((T.erase e₁).erase e₂) (fun e => signed e 1)
  let D₀ : (ZMod 3) := Finset.sum T (fun e => signed e (g₀ e))
  let c : (ZMod 3) := D₀ - C
  obtain ⟨z, hz0, hzc⟩ :=
    Cardinal.exists_ne_ne_of_three_le hcard' (0 : (ZMod 3)) c
  have hcz0 : c - z ≠ 0 := by
    intro h
    apply hzc
    exact (sub_eq_zero.mp h).symm
  let g : β → (ZMod 3) :=
    Function.update (Function.update gbase e₁ (signed e₁ z)) e₂
      (signed e₂ (c - z))
  have he₂_erase : e₂ ∈ T.erase e₁ := by
    exact Finset.mem_erase.mpr ⟨he₁₂.symm, he₂T⟩
  have hg_e₁ : g e₁ = signed e₁ z := by
    simp [g, he₁₂]
  have hg_e₂ : g e₂ = signed e₂ (c - z) := by
    simp [g]
  have hsum_g :
      Finset.sum T (fun e => signed e (g e)) = D₀ := by
    have hrest :
        Finset.sum ((T.erase e₁).erase e₂)
            (fun e => signed e (g e)) = C := by
      apply Finset.sum_congr rfl
      intro e he
      have he₂' : e ≠ e₂ := (Finset.mem_erase.mp he).1
      have he₁' : e ≠ e₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
      have heT : e ∈ T :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
      have heS : e ∈ S := by simpa [T] using heT
      simp [g, gbase, he₂', he₁', heS]
    calc
      Finset.sum T (fun e => signed e (g e)) =
          (Finset.sum ((T.erase e₁).erase e₂)
              (fun e => signed e (g e)) + signed e₂ (g e₂)) +
            signed e₁ (g e₁) := by
        rw [← Finset.sum_erase_add T (fun e => signed e (g e)) he₁T]
        rw [← Finset.sum_erase_add (T.erase e₁)
          (fun e => signed e (g e)) he₂_erase]
      _ = C + (c - z) + z := by
        rw [hrest, hg_e₂, hg_e₁,
          signed_self e₂ he₂S (c - z), signed_self e₁ he₁S z]
      _ = D₀ := by simp [c, sub_eq_add_neg, add_comm, add_left_comm]
  let delta : β → (ZMod 3) := fun e => g e - g₀ e
  have hdelta_zero (e : β) (heS : e ∉ S) : delta e = 0 := by
    have he₁ : e ≠ e₁ := by
      intro h
      subst e
      exact heS he₁S
    have he₂ : e ≠ e₂ := by
      intro h
      subst e
      exact heS he₂S
    simp [delta, g, gbase, heS, he₁, he₂]
  have hsum_delta :
      Finset.sum T (fun e => signed e (delta e)) = 0 := by
    calc
      Finset.sum T (fun e => signed e (delta e)) =
          Finset.sum T (fun e => signed e (g e) - signed e (g₀ e)) := by
        apply Finset.sum_congr rfl
        intro e he
        change signed e (g e - g₀ e) = _
        exact signed_sub e (g e) (g₀ e)
      _ = Finset.sum T (fun e => signed e (g e)) -
          Finset.sum T (fun e => signed e (g₀ e)) := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by simp [hsum_g, D₀]
  let E : Finset β := G.edgeSet_finite.toFinset
  have hT_E : T ⊆ E := by
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    simpa [E] using hS.1 heS
  have out_star_filter (x : α) :
      Set.Finite.toFinset (finite_outStar G x) =
        E.filter (fun e => G.source e = x) := by
    ext e
    simp [E, mem_outStar]
  have in_star_filter (x : α) :
      Set.Finite.toFinset (finite_inStar G x) =
        E.filter (fun e => G.target e = x) := by
    ext e
    simp [E, mem_inStar]
  have out_split (x : α) (k : β → ZMod 3) :
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) k =
        Finset.sum
            ((Set.Finite.toFinset (finite_outStar G x)).filter
              (fun e => e ∉ S)) k +
          Finset.sum
            ((Set.Finite.toFinset (finite_outStar G x)).filter
              (fun e => e ∈ S)) k := by
    have hdisjoint :
        Disjoint
          ((Set.Finite.toFinset (finite_outStar G x)).filter
            (fun e => e ∉ S))
          ((Set.Finite.toFinset (finite_outStar G x)).filter
            (fun e => e ∈ S)) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he₁ he₂
      exact (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) k =
          Finset.sum
            (((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∉ S)) ∪
              (Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S)) k := by
        congr 1
        ext e
        by_cases heS : e ∈ S <;> simp [heS]
      _ = _ := Finset.sum_union hdisjoint
  have in_split (x : α) (k : β → ZMod 3) :
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) k =
        Finset.sum
            ((Set.Finite.toFinset (finite_inStar G x)).filter
              (fun e => e ∉ S)) k +
          Finset.sum
            ((Set.Finite.toFinset (finite_inStar G x)).filter
              (fun e => e ∈ S)) k := by
    have hdisjoint :
        Disjoint
          ((Set.Finite.toFinset (finite_inStar G x)).filter
            (fun e => e ∉ S))
          ((Set.Finite.toFinset (finite_inStar G x)).filter
            (fun e => e ∈ S)) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he₁ he₂
      exact (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) k =
          Finset.sum
            (((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∉ S)) ∪
              (Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S)) k := by
        congr 1
        ext e
        by_cases heS : e ∈ S <;> simp [heS]
      _ = _ := Finset.sum_union hdisjoint
  have out_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta =
        Finset.sum T (fun e => if G.source e = x then delta e else 0) := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta =
          Finset.sum
              ((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∉ S)) delta +
            Finset.sum
              ((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S)) delta := out_split x delta
      _ = 0 +
            Finset.sum
              ((Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S)) delta := by
        congr 1
        apply Finset.sum_eq_zero
        intro e he
        exact hdelta_zero e (Finset.mem_filter.mp he).2
      _ = Finset.sum T
            (fun e => if G.source e = x then delta e else 0) := by
        have hfilter :
            (Set.Finite.toFinset (finite_outStar G x)).filter
                (fun e => e ∈ S) =
              T.filter (fun e => G.source e = x) := by
          ext e
          constructor
          · intro he
            have heOut :=
              (mem_outStar G x e).mp
                ((finite_outStar G x).mem_toFinset.mp
                  (Finset.mem_filter.mp he).1)
            have heS := (Finset.mem_filter.mp he).2
            have heT : e ∈ T := by
              change e ∈ hSfinite.toFinset
              exact hSfinite.mem_toFinset.mpr heS
            exact Finset.mem_filter.mpr ⟨heT, heOut.2⟩
          · intro he
            have heT := (Finset.mem_filter.mp he).1
            have heSource := (Finset.mem_filter.mp he).2
            have heS : e ∈ S := by
              change e ∈ hSfinite.toFinset at heT
              exact hSfinite.mem_toFinset.mp heT
            have heOut : e ∈ outStar G x :=
              (mem_outStar G x e).mpr ⟨hS.1 heS, heSource⟩
            exact Finset.mem_filter.mpr
              ⟨(finite_outStar G x).mem_toFinset.mpr heOut, heS⟩
        rw [hfilter, Finset.sum_filter]
        simp [delta]
  have in_sum (x : α) :
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta =
        Finset.sum T (fun e => if G.target e = x then delta e else 0) := by
    calc
      Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta =
          Finset.sum
              ((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∉ S)) delta +
            Finset.sum
              ((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S)) delta := in_split x delta
      _ = 0 +
            Finset.sum
              ((Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S)) delta := by
        congr 1
        apply Finset.sum_eq_zero
        intro e he
        exact hdelta_zero e (Finset.mem_filter.mp he).2
      _ = Finset.sum T
            (fun e => if G.target e = x then delta e else 0) := by
        have hfilter :
            (Set.Finite.toFinset (finite_inStar G x)).filter
                (fun e => e ∈ S) =
              T.filter (fun e => G.target e = x) := by
          ext e
          constructor
          · intro he
            have heIn :=
              (mem_inStar G x e).mp
                ((finite_inStar G x).mem_toFinset.mp
                  (Finset.mem_filter.mp he).1)
            have heS := (Finset.mem_filter.mp he).2
            have heT : e ∈ T := by
              change e ∈ hSfinite.toFinset
              exact hSfinite.mem_toFinset.mpr heS
            exact Finset.mem_filter.mpr ⟨heT, heIn.2⟩
          · intro he
            have heT := (Finset.mem_filter.mp he).1
            have heTarget := (Finset.mem_filter.mp he).2
            have heS : e ∈ S := by
              change e ∈ hSfinite.toFinset at heT
              exact hSfinite.mem_toFinset.mp heT
            have heIn : e ∈ inStar G x :=
              (mem_inStar G x e).mpr ⟨hS.1 heS, heTarget⟩
            exact Finset.mem_filter.mpr
              ⟨(finite_inStar G x).mem_toFinset.mpr heIn, heS⟩
        rw [hfilter, Finset.sum_filter]
        simp [delta]
  have out_in_u :
      Finset.sum T (fun e => if G.source e = u then delta e else 0) -
          Finset.sum T (fun e => if G.target e = u then delta e else 0) =
        Finset.sum T (fun e => signed e (delta e)) := by
    calc
      _ = Finset.sum T (fun e =>
          (if G.source e = u then delta e else 0) -
            (if G.target e = u then delta e else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = Finset.sum T (fun e => signed e (delta e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have heS : e ∈ S := by simpa [T] using he
        have hvu : v ≠ u := Ne.symm huv
        rcases edge_orientation e heS with hor | hor
        · simp [signed, hor, hvu]
        · simp [signed, hor, hvu]
  have out_in_v :
      Finset.sum T (fun e => if G.source e = v then delta e else 0) -
          Finset.sum T (fun e => if G.target e = v then delta e else 0) =
        -Finset.sum T (fun e => signed e (delta e)) := by
    calc
      _ = Finset.sum T (fun e =>
          (if G.source e = v then delta e else 0) -
            (if G.target e = v then delta e else 0)) := by
        rw [Finset.sum_sub_distrib]
      _ = Finset.sum T (fun e => -signed e (delta e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have heS : e ∈ S := by simpa [T] using he
        rcases edge_orientation e heS with hor | hor
        · simp [signed, hor, huv]
        · simp [signed, hor, huv]
      _ = -Finset.sum T (fun e => signed e (delta e)) := by
        simp
  have singleton_star_transport (x : α) (hx : x ∉ U) :
      outStar G x =
          outStar (contractEdgeSet G S) (identifyEndsMap G S x) ∧
        inStar G x =
          inStar (contractEdgeSet G S) (identifyEndsMap G S x) := by
    let V : Set α := {x}
    have hV : V.Nonempty := by
      refine ⟨x, ?_⟩
      simp [V]
    have hclosedV :
        ∀ s ∈ S, G.source s ∈ V ↔ G.target s ∈ V := by
      intro s hs
      have hxu : x ≠ u := by
        intro h
        apply hx
        simp [U, h]
      have hxv : x ≠ v := by
        intro h
        apply hx
        simp [U, h]
      have hux : u ≠ x := hxu.symm
      have hvx : v ≠ x := hxv.symm
      rcases edge_orientation s hs with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
      · simp [V, hsu, htv, hux, hvx]
      · simp [V, hsv, htu, hux, hvx]
    have hwV :
        ∀ y ∈ V, identifyEndsMap G S y = identifyEndsMap G S x := by
      intro y hy
      have hyx : y = x := by simpa [V] using hy
      simp [hyx]
    have hfiberV :
        ∀ y, identifyEndsMap G S y = identifyEndsMap G S x ↔ y ∈ V :=
      identifyEndsMap_fiber_eq_of_closed G S V
        (identifyEndsMap G S x) hV hclosedV hwV
    have houtV :
        outStar (contractEdgeSet G S) (identifyEndsMap G S x) =
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ V} :=
      contractEdgeSet_outStar_eq_of_fiber G S V
        (identifyEndsMap G S x) hV hclosedV hwV
    have hinV :
        inStar (contractEdgeSet G S) (identifyEndsMap G S x) =
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ V} :=
      contractEdgeSet_inStar_eq_of_fiber G S V
        (identifyEndsMap G S x) hV hclosedV hwV
    have hout_eq :
        outStar G x =
          outStar (contractEdgeSet G S) (identifyEndsMap G S x) := by
      ext e
      constructor
      · intro he
        have heG := (mem_outStar G x e).mp he
        have heS : e ∉ S := by
          intro heS
          rcases edge_orientation e heS with hor | hor
          · apply hx
            have hxu' : x = u := heG.2.symm.trans hor.1
            simp [U, hxu']
          · apply hx
            have hxv' : x = v := heG.2.symm.trans hor.1
            simp [U, hxv']
        have heV : G.source e ∈ V := by simp [V, heG.2]
        have heSet :
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.source e ∈ V} :=
          ⟨heG.1, heS, heV⟩
        rw [houtV]
        exact heSet
      · intro he
        have heQ :=
          (mem_outStar (contractEdgeSet G S)
            (identifyEndsMap G S x) e).mp he
        have heRet :=
          (contractEdgeSet_edge_mem_iff G S e).mp heQ.1
        have hsourceQ :
            identifyEndsMap G S (G.source e) =
              identifyEndsMap G S x := by
          exact heQ.2
        have hsourceV := (hfiberV (G.source e)).mp hsourceQ
        have hsource : G.source e = x := by simpa [V] using hsourceV
        exact (mem_outStar G x e).mpr ⟨heRet.1, hsource⟩
    have hin_eq :
        inStar G x =
          inStar (contractEdgeSet G S) (identifyEndsMap G S x) := by
      ext e
      constructor
      · intro he
        have heG := (mem_inStar G x e).mp he
        have heS : e ∉ S := by
          intro heS
          rcases edge_orientation e heS with hor | hor
          · apply hx
            have hxv' : x = v := heG.2.symm.trans hor.2
            simp [U, hxv']
          · apply hx
            have hxu' : x = u := heG.2.symm.trans hor.2
            simp [U, hxu']
        have heV : G.target e ∈ V := by simp [V, heG.2]
        have heSet :
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.target e ∈ V} :=
          ⟨heG.1, heS, heV⟩
        rw [hinV]
        exact heSet
      · intro he
        have heQ :=
          (mem_inStar (contractEdgeSet G S)
            (identifyEndsMap G S x) e).mp he
        have heRet :=
          (contractEdgeSet_edge_mem_iff G S e).mp heQ.1
        have htargetQ :
            identifyEndsMap G S (G.target e) =
              identifyEndsMap G S x := by
          exact heQ.2
        have htargetV := (hfiberV (G.target e)).mp htargetQ
        have htarget : G.target e = x := by simpa [V] using htargetV
        exact (mem_inStar G x e).mpr ⟨heRet.1, htarget⟩
    exact ⟨hout_eq, hin_eq⟩
  have out_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.source e = x then delta e else 0) = 0 := by
    have hxU : x ∉ U := by
      intro hx'
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
    have hstar_out := (singleton_star_transport x hxU).1
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    by_cases hsource : G.source e = x
    · have heG : e ∈ G.toGraph.edgeSet := hS.1 heS
      have heOut : e ∈ outStar G x :=
        (mem_outStar G x e).mpr ⟨heG, hsource⟩
      have heQ : e ∈ outStar (contractEdgeSet G S)
          (identifyEndsMap G S x) := by
        rw [← hstar_out]
        exact heOut
      have heQ' :=
        (mem_outStar (contractEdgeSet G S)
          (identifyEndsMap G S x) e).mp heQ
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp heQ'.1
      simp [hsource, hdelta_zero e heRet.2]
    · simp [hsource]
  have in_zero (x : α) (hxu : x ≠ u) (hxv : x ≠ v) :
      Finset.sum T (fun e => if G.target e = x then delta e else 0) = 0 := by
    have hxU : x ∉ U := by
      intro hx'
      simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact hxu rfl
      · exact hxv rfl
    have hstar_in := (singleton_star_transport x hxU).2
    apply Finset.sum_eq_zero
    intro e he
    have heS : e ∈ S := by simpa [T] using he
    by_cases htarget : G.target e = x
    · have heG : e ∈ G.toGraph.edgeSet := hS.1 heS
      have heIn : e ∈ inStar G x :=
        (mem_inStar G x e).mpr ⟨heG, htarget⟩
      have heQ : e ∈ inStar (contractEdgeSet G S)
          (identifyEndsMap G S x) := by
        rw [← hstar_in]
        exact heIn
      have heQ' :=
        (mem_inStar (contractEdgeSet G S)
          (identifyEndsMap G S x) e).mp heQ
      have heRet :=
        (contractEdgeSet_edge_mem_iff G S e).mp heQ'.1
      simp [htarget, hdelta_zero e heRet.2]
    · simp [htarget]
  have hdelta_flow : IsAFlow G delta := by
    unfold IsAFlow
    intro x
    rw [out_sum x, in_sum x]
    by_cases hxu : x = u
    · subst x
      rw [← sub_eq_zero, out_in_u, hsum_delta]
    · by_cases hxv : x = v
      · subst x
        rw [← sub_eq_zero, out_in_v, hsum_delta]
        simp
      · rw [out_zero x hxu hxv, in_zero x hxu hxv]
  have hg_flow : IsAFlow G g := by
    have hfun : (fun e => g₀ e + delta e) = g := by
      funext e
      simp [delta, sub_eq_add_neg, add_comm]
    unfold IsAFlow at hg₀_flow ⊢
    intro x
    calc
      Finset.sum (Set.Finite.toFinset (finite_outStar G x)) g =
          Finset.sum (Set.Finite.toFinset (finite_outStar G x))
            (fun e => g₀ e + delta e) := by
        rw [hfun]
      _ = Finset.sum (Set.Finite.toFinset (finite_outStar G x)) g₀ +
          Finset.sum (Set.Finite.toFinset (finite_outStar G x)) delta := by
        rw [Finset.sum_add_distrib]
      _ = Finset.sum (Set.Finite.toFinset (finite_inStar G x)) g₀ +
          Finset.sum (Set.Finite.toFinset (finite_inStar G x)) delta := by
        rw [hg₀_flow x, hdelta_flow x]
      _ = Finset.sum (Set.Finite.toFinset (finite_inStar G x))
            (fun e => g₀ e + delta e) := by
        rw [Finset.sum_add_distrib]
      _ = Finset.sum (Set.Finite.toFinset (finite_inStar G x)) g := by
        rw [hfun]
  have hg_agree (e : β) (he : e ∈ G.toGraph.edgeSet \ S) : g e = f e := by
    have heS : e ∉ S := he.2
    have he₁ : e ≠ e₁ := by
      intro h
      subst e
      exact heS he₁S
    have he₂ : e ≠ e₂ := by
      intro h
      subst e
      exact heS he₂S
    simp [g, gbase, heS, he₁, he₂, hg₀_agree e he]
  have hg_nonzero_S (e : β) (heS : e ∈ S) : g e ≠ 0 := by
    by_cases he₁ : e = e₁
    · subst e
      rw [hg_e₁]
      exact signed_ne_zero e₁ he₁S z hz0
    · by_cases he₂ : e = e₂
      · subst e
        rw [hg_e₂]
        exact signed_ne_zero e₂ he₂S (c - z) hcz0
      · have hge : g e = 1 := by
          simp [g, gbase, heS, he₁, he₂]
        rw [hge]
        simp
  have hg_support : S ⊆ support g := by
    intro e heS
    change g e ≠ 0
    exact hg_nonzero_S e heS
  exact ⟨g, hg_agree, hg_flow, hg_support⟩
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.parallelSet_extend_zero -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph G with vertex type α and global edge-label type β,
every edge set S ⊆ β, and distinct vertices a,b : α, assume the following.

- S ⊆ G.toGraph.edgeSet and IsParallelSet(G, S). Every e ∈ S has the canonical orientation-agnostic
link G.toGraph.IsLink e a b, so S is a parallel set of global edge labels joining the explicit
distinct vertices a and b.
- Let Ḡ = contractEdgeSet(G, S), and write w = identifyEndsMap(G, S)(a). The two S-contracted
endpoints have the same quotient image, identifyEndsMap(G, S)(b) = w.
- A global edge-label function f : β → ZMod 2 satisfies IsAFlow(Ḡ, f), and its support avoids the
identified contracted vertex: incidentEdges(Ḡ, w) ∩ support(f) = ∅.

Then there exists a global edge-label function g : β → ZMod 2 such that:

- g(e) = 0 for every e ∈ S;
- g(e) = f(e) for every retained global edge label e ∈ G.toGraph.edgeSet \\ S;
- IsAFlow(G, g);
- incidentEdges(G, a) ∩ support(g) = ∅ and incidentEdges(G, b) ∩ support(g) = ∅.

Thus g is the canonical zero-on-S extension of f from contractEdgeSet(G, S) to G, with the exact
retained-edge agreement and support avoidance at both original endpoints. The finite directed
multigraph and global edge-label representation are unchanged: loops and parallel edge labels remain
allowed, the links are orientation-agnostic, and no simple-graph, connectivity, path, or alternate
flow representation is assumed.
-/
lemma parallelSet_extend_zero {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (a b : α)
    (hab : a ≠ b)
    (hS_edges : S ⊆ G.toGraph.edgeSet)
    (hS : IsParallelSet G S)
    (hS_link : ∀ e ∈ S, G.toGraph.IsLink e a b)
    (hquot : identifyEndsMap G S b = identifyEndsMap G S a)
    (f : β → ZMod 2)
    (hf : IsAFlow (contractEdgeSet G S) f)
    (hroot :
      incidentEdges (contractEdgeSet G S) (identifyEndsMap G S a) ∩
          support f = ∅) :
    ∃ g : β → ZMod 2,
      (∀ e ∈ S, g e = 0) ∧
        (∀ e ∈ G.toGraph.edgeSet \ S, g e = f e) ∧
        IsAFlow G g ∧
        incidentEdges G a ∩ support g = ∅ ∧
        incidentEdges G b ∩ support g = ∅ := by
  classical
  have _hS_edges := hS_edges
  have _hS := hS
  let Q := contractEdgeSet G S
  let q := identifyEndsMap G S
  let U : Set α := {a, b}
  let w := q a
  let g : β → ZMod 2 := fun e => if e ∈ S then 0 else f e
  have hrootQ : incidentEdges Q w ∩ support f = ∅ := by
    simpa [Q, q, w] using hroot
  have hS_ends :
      ∀ e ∈ S, G.source e ∈ U ∧ G.target e ∈ U := by
    intro e he
    have hlink := hS_link e he
    have hst := G.isLink_source_target e hlink.edge_mem
    rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
    · constructor
      · rw [← h.1]
        simp [U]
      · rw [← h.2]
        simp [U]
    · constructor
      · rw [← h.2]
        simp [U]
      · rw [← h.1]
        simp [U]
  have hclosedU :
      ∀ e ∈ S, G.source e ∈ U ↔ G.target e ∈ U := by
    intro e he
    exact ⟨fun _ => (hS_ends e he).2, fun _ => (hS_ends e he).1⟩
  have hU_nonempty : U.Nonempty := by
    exact ⟨a, by simp [U]⟩
  have hwU : ∀ v ∈ U, q v = w := by
    intro v hv
    have hv' : v = a ∨ v = b := by
      simpa [U] using hv
    rcases hv' with rfl | rfl
    · rfl
    · exact hquot
  have hfiberU0 :
      ∀ v, identifyEndsMap G S v = identifyEndsMap G S a ↔ v ∈ U :=
    identifyEndsMap_fiber_eq_of_closed G S U (identifyEndsMap G S a)
      hU_nonempty hclosedU (by
        intro v hv
        simpa [q] using hwU v hv)
  have hfiberU : ∀ v, q v = w ↔ v ∈ U := by
    simpa [q, w] using hfiberU0
  have houtU0 :=
    contractEdgeSet_outStar_eq_of_fiber G S U
      (identifyEndsMap G S a) hU_nonempty hclosedU (by
        intro v hv
        simpa [q] using hwU v hv)
  have houtU :
      outStar Q w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U} := by
    simpa [Q, q, w] using houtU0
  have hinU0 :=
    contractEdgeSet_inStar_eq_of_fiber G S U
      (identifyEndsMap G S a) hU_nonempty hclosedU (by
        intro v hv
        simpa [q] using hwU v hv)
  have hinU :
      inStar Q w =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U} := by
    simpa [Q, q, w] using hinU0
  have hgS : ∀ e ∈ S, g e = 0 := by
    intro e he
    simp [g, he]
  have hgRet :
      ∀ e ∈ G.toGraph.edgeSet \ S, g e = f e := by
    intro e he
    simp [g, he.2]
  have q_out_inc :
      ∀ {e : β}, e ∈ outStar Q w → e ∈ incidentEdges Q w := by
    intro e he
    have he' := (mem_outStar Q w e).mp he
    apply (mem_incidentEdges Q w e).1.mpr
    refine ⟨Q.target e, ?_⟩
    have hlink := Q.isLink_source_target e he'.1
    simpa [he'.2] using hlink
  have q_in_inc :
      ∀ {e : β}, e ∈ inStar Q w → e ∈ incidentEdges Q w := by
    intro e he
    have he' := (mem_inStar Q w e).mp he
    apply (mem_incidentEdges Q w e).1.mpr
    refine ⟨Q.source e, ?_⟩
    have hlink := Q.isLink_source_target e he'.1
    simpa [he'.2] using hlink.symm
  have hzero_of_incident :
      ∀ {e : β}, e ∈ incidentEdges Q w → f e = 0 := by
    intro e he
    by_contra hne
    have hfsupp : e ∈ support f := by
      change f e ≠ 0
      exact hne
    have hempty : e ∈ (∅ : Set β) := by
      rw [← hrootQ]
      exact ⟨he, hfsupp⟩
    simp at hempty
  have hzero_out_U :
      ∀ v ∈ U, ∀ e ∈ outStar G v, g e = 0 := by
    intro v hv e he
    by_cases heS : e ∈ S
    · exact hgS e heS
    · have heG := (mem_outStar G v e).mp he
      have heQ : e ∈ outStar Q w := by
        rw [houtU]
        exact ⟨heG.1, heS, by simpa [heG.2] using hv⟩
      have hfzero := hzero_of_incident (q_out_inc heQ)
      simp [g, heS, hfzero]
  have hzero_in_U :
      ∀ v ∈ U, ∀ e ∈ inStar G v, g e = 0 := by
    intro v hv e he
    by_cases heS : e ∈ S
    · exact hgS e heS
    · have heG := (mem_inStar G v e).mp he
      have heQ : e ∈ inStar Q w := by
        rw [hinU]
        exact ⟨heG.1, heS, by simpa [heG.2] using hv⟩
      have hfzero := hzero_of_incident (q_in_inc heQ)
      simp [g, heS, hfzero]
  have hstar_out_notU :
      ∀ v, v ∉ U → outStar G v = outStar Q (q v) := by
    intro v hv
    have hclosedv :
        ∀ e ∈ S,
          G.source e ∈ ({v} : Set α) ↔ G.target e ∈ ({v} : Set α) := by
      intro e he
      have hsU := (hS_ends e he).1
      have htU := (hS_ends e he).2
      have hsne : G.source e ≠ v := by
        intro hsource
        apply hv
        rw [← hsource]
        exact hsU
      have htne : G.target e ≠ v := by
        intro htarget
        apply hv
        rw [← htarget]
        exact htU
      simp [hsne, htne]
    have hwv :
        ∀ z ∈ ({v} : Set α),
          identifyEndsMap G S z = identifyEndsMap G S v := by
      intro z hz
      have hz' : z = v := by simpa using hz
      subst z
      rfl
    have houtv0 :=
      contractEdgeSet_outStar_eq_of_fiber G S ({v} : Set α)
        (identifyEndsMap G S v) ⟨v, by simp⟩ hclosedv hwv
    have houtv :
        outStar Q (q v) =
          {e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.source e ∈ ({v} : Set α)} := by
      simpa [Q, q] using houtv0
    ext e
    constructor
    · intro he
      have heG := (mem_outStar G v e).mp he
      have heS : e ∉ S := by
        intro heS
        apply hv
        rw [← heG.2]
        exact (hS_ends e heS).1
      rw [houtv]
      exact ⟨heG.1, heS, by simp [heG.2]⟩
    · intro he
      have heSet :
          e ∈ ({e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.source e ∈ ({v} : Set α)} : Set β) := by
        rw [← houtv]
        exact he
      have he' :
          e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
            G.source e ∈ ({v} : Set α) := heSet
      apply (mem_outStar G v e).2
      exact ⟨he'.1, by simpa using he'.2.2⟩
  have hstar_in_notU :
      ∀ v, v ∉ U → inStar G v = inStar Q (q v) := by
    intro v hv
    have hclosedv :
        ∀ e ∈ S,
          G.source e ∈ ({v} : Set α) ↔ G.target e ∈ ({v} : Set α) := by
      intro e he
      have hsU := (hS_ends e he).1
      have htU := (hS_ends e he).2
      have hsne : G.source e ≠ v := by
        intro hsource
        apply hv
        rw [← hsource]
        exact hsU
      have htne : G.target e ≠ v := by
        intro htarget
        apply hv
        rw [← htarget]
        exact htU
      simp [hsne, htne]
    have hwv :
        ∀ z ∈ ({v} : Set α),
          identifyEndsMap G S z = identifyEndsMap G S v := by
      intro z hz
      have hz' : z = v := by simpa using hz
      subst z
      rfl
    have hinv0 :=
      contractEdgeSet_inStar_eq_of_fiber G S ({v} : Set α)
        (identifyEndsMap G S v) ⟨v, by simp⟩ hclosedv hwv
    have hinv :
        inStar Q (q v) =
          {e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.target e ∈ ({v} : Set α)} := by
      simpa [Q, q] using hinv0
    ext e
    constructor
    · intro he
      have heG := (mem_inStar G v e).mp he
      have heS : e ∉ S := by
        intro heS
        apply hv
        rw [← heG.2]
        exact (hS_ends e heS).2
      rw [hinv]
      exact ⟨heG.1, heS, by simp [heG.2]⟩
    · intro he
      have heSet :
          e ∈ ({e : β |
            e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
              G.target e ∈ ({v} : Set α)} : Set β) := by
        rw [← hinv]
        exact he
      have he' :
          e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧
            G.target e ∈ ({v} : Set α) := heSet
      apply (mem_inStar G v e).2
      exact ⟨he'.1, by simpa using he'.2.2⟩
  have hsum_out_notU :
      ∀ v, v ∉ U →
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) g =
          Finset.sum (Set.Finite.toFinset (finite_outStar Q (q v))) f := by
    intro v hv
    have hstar := hstar_out_notU v hv
    have hfin :
        Set.Finite.toFinset (finite_outStar Q (q v)) =
          Set.Finite.toFinset (finite_outStar G v) := by
      ext e
      simp only [Set.Finite.mem_toFinset]
      rw [hstar]
    rw [hfin]
    refine Finset.sum_congr rfl ?_
    intro e he
    have heG : e ∈ outStar G v :=
      (finite_outStar G v).mem_toFinset.mp he
    have heG' := (mem_outStar G v e).mp heG
    have heS : e ∉ S := by
      intro heS
      apply hv
      rw [← heG'.2]
      exact (hS_ends e heS).1
    simp [g, heS]
  have hsum_in_notU :
      ∀ v, v ∉ U →
        Finset.sum (Set.Finite.toFinset (finite_inStar G v)) g =
          Finset.sum (Set.Finite.toFinset (finite_inStar Q (q v))) f := by
    intro v hv
    have hstar := hstar_in_notU v hv
    have hfin :
        Set.Finite.toFinset (finite_inStar Q (q v)) =
          Set.Finite.toFinset (finite_inStar G v) := by
      ext e
      simp only [Set.Finite.mem_toFinset]
      rw [hstar]
    rw [hfin]
    refine Finset.sum_congr rfl ?_
    intro e he
    have heG : e ∈ inStar G v :=
      (finite_inStar G v).mem_toFinset.mp he
    have heG' := (mem_inStar G v e).mp heG
    have heS : e ∉ S := by
      intro heS
      apply hv
      rw [← heG'.2]
      exact (hS_ends e heS).2
    simp [g, heS]
  have hfQ : IsAFlow Q f := by
    simpa [Q] using hf
  have hgflow : IsAFlow G g := by
    unfold IsAFlow
    intro v
    by_cases hv : v ∈ U
    · have hout_zero :
          Finset.sum (Set.Finite.toFinset (finite_outStar G v)) g = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        exact hzero_out_U v hv e
          ((finite_outStar G v).mem_toFinset.mp he)
      have hin_zero :
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) g = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        exact hzero_in_U v hv e
          ((finite_inStar G v).mem_toFinset.mp he)
      rw [hout_zero, hin_zero]
    · calc
        Finset.sum (Set.Finite.toFinset (finite_outStar G v)) g =
            Finset.sum (Set.Finite.toFinset (finite_outStar Q (q v))) f :=
          hsum_out_notU v hv
        _ = Finset.sum (Set.Finite.toFinset (finite_inStar Q (q v))) f :=
          hfQ (q v)
        _ = Finset.sum (Set.Finite.toFinset (finite_inStar G v)) g :=
          (hsum_in_notU v hv).symm
  have hsupport_at_U :
      ∀ v ∈ U, incidentEdges G v ∩ support g = ∅ := by
    intro v hv
    ext e
    constructor
    · intro he
      exfalso
      have hsupport : e ∈ support g := he.2
      have hgne : g e ≠ 0 := by
        change g e ≠ 0 at hsupport
        exact hsupport
      have heInc : G.toGraph.Inc e v :=
        (mem_incidentEdges G v e).1.mp he.1
      rcases heInc with ⟨z, hlink⟩
      have heG := hlink.edge_mem
      have hst := G.isLink_source_target e heG
      rcases hlink.eq_and_eq_or_eq_and_eq hst with h | h
      · have heOut : e ∈ outStar G v := by
          apply (mem_outStar G v e).2
          exact ⟨heG, h.1.symm⟩
        exact hgne (hzero_out_U v hv e heOut)
      · have heIn : e ∈ inStar G v := by
          apply (mem_inStar G v e).2
          exact ⟨heG, h.1.symm⟩
        exact hgne (hzero_in_U v hv e heIn)
    · intro he
      simp at he
  refine ⟨g, hgS, hgRet, hgflow, ?_, ?_⟩
  · exact hsupport_at_U a (by simp [U])
  · exact hsupport_at_U b (by simp [U])
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.pathUnion_extend_one -/
section
-- lean-constellation: managed-imports-begin










-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every root vertex u : α,
every vertex set U ⊆ α, and every edge set H ⊆ β, assume the following.

- U is nonempty and u ∉ U.
- H consists of actual edges of G, and every e ∈ H has both G.source(e) and G.target(e) in U. The
endpoint region is explicitly closed under the contracted edges: for every e ∈ H, G.source(e) ∈ U if
and only if G.target(e) ∈ U. Also H ∩ incidentEdges(G, u) = ∅.
- For every v ∈ U, the H-incidence number, namely the number of edges of H counted once at their
source and once at their target,
  |{e ∈ H : G.source(e) = v}| + |{e ∈ H : G.target(e) = v}|,
  is even. Thus a loop contributes twice to this incidence number.
- Let Ḡ = contractEdgeSet(G, H). There is a quotient vertex w of Ḡ such that identifyEndsMap(G,
H)(v) = w for every v ∈ U. Write ū = identifyEndsMap(G, H)(u).
- A function a : β → ZMod 2 is a ZMod 2-flow on Ḡ, namely IsAFlow(Ḡ, a), and its support avoids
both relevant quotient-side incident sets:
  incidentEdges(Ḡ, ū) ∩ support(a) = ∅
  and
  incidentEdges(Ḡ, w) ∩ support(a) = ∅.

Define a⁺ : β → ZMod 2 by a⁺(e) = 1 for e ∈ H and a⁺(e) = a(e) for e ∉ H. Then a⁺ is a ZMod 2-flow
on G, namely IsAFlow(G, a⁺), and it retains the exact root support avoidance
incidentEdges(G, u) ∩ support(a⁺) = ∅.
-/
lemma pathUnion_extend_one {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (U : Set α) (H : Set β)
    (hU_nonempty : U.Nonempty) (hu_not_mem_U : u ∉ U)
    (hH_edges : ∀ e ∈ H, e ∈ G.toGraph.edgeSet)
    (hH_ends :
      ∀ e ∈ H,
        G.source e ∈ U ∧ G.target e ∈ U)
    (hH_closed :
      ∀ e ∈ H, G.source e ∈ U ↔ G.target e ∈ U)
    (hH_root : H ∩ incidentEdges G u = ∅)
    (hH_even :
      ∀ v ∈ U,
        Even
          ((H ∩ {e : β | G.source e = v}).ncard +
            (H ∩ {e : β | G.target e = v}).ncard))
    (w : (contractEdgeSet G H).toGraph.vertexSet)
    (hw : ∀ v ∈ U, identifyEndsMap G H v = w.1)
    (a : β → ZMod 2)
    (hflow : IsAFlow (contractEdgeSet G H) a)
    (hroot_u :
    incidentEdges (contractEdgeSet G H) (identifyEndsMap G H u) ∩
        support a = ∅)
    (hroot_w :
      incidentEdges (contractEdgeSet G H) w.1 ∩ support a = ∅) :
    letI : DecidablePred (fun e : β => e ∈ H) := Classical.decPred _
    IsAFlow G
        (fun e => if e ∈ H then (1 : ZMod 2) else a e) ∧
      incidentEdges G u ∩
          support (fun e => if e ∈ H then (1 : ZMod 2) else a e) =
        ∅ := by
  classical
  let fplus : β → ZMod 2 := fun e => if e ∈ H then (1 : ZMod 2) else a e
  change IsAFlow G fplus ∧ incidentEdges G u ∩ support fplus = ∅
  have hH_finite : H.Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact hH_edges e he
  have hfiber :
      ∀ v : α, identifyEndsMap G H v = w.1 ↔ v ∈ U :=
    identifyEndsMap_fiber_eq_of_closed G H U w.1 hU_nonempty hH_closed hw
  have hstar_out :
      outStar (contractEdgeSet G H) w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e ∈ U} :=
    contractEdgeSet_outStar_eq_of_fiber G H U w.1
      hU_nonempty hH_closed hw
  have hstar_in :
      inStar (contractEdgeSet G H) w.1 =
        {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e ∈ U} :=
    contractEdgeSet_inStar_eq_of_fiber G H U w.1
      hU_nonempty hH_closed hw
  have hHout_finite (v : α) :
      (H ∩ {e : β | G.source e = v}).Finite := by
    apply hH_finite.subset
    intro e he
    exact he.1
  have hHin_finite (v : α) :
      (H ∩ {e : β | G.target e = v}).Finite := by
    apply hH_finite.subset
    intro e he
    exact he.1
  have hRetout_finite (v : α) :
      ({e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v}).Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact he.1
  have hRetin_finite (v : α) :
      ({e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v}).Finite := by
    apply G.edgeSet_finite.subset
    intro e he
    exact he.1
  have hout_decomp (v : α) :
      outStar G v =
        (H ∩ {e : β | G.source e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
    ext e
    rw [mem_outStar]
    constructor
    · intro he
      by_cases heH : e ∈ H
      · exact Or.inl ⟨heH, he.2⟩
      · exact Or.inr ⟨he.1, heH, he.2⟩
    · intro he
      rcases he with he | he
      · exact ⟨hH_edges e he.1, he.2⟩
      · exact ⟨he.1, he.2.2⟩
  have hin_decomp (v : α) :
      inStar G v =
        (H ∩ {e : β | G.target e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
    ext e
    rw [mem_inStar]
    constructor
    · intro he
      by_cases heH : e ∈ H
      · exact Or.inl ⟨heH, he.2⟩
      · exact Or.inr ⟨he.1, heH, he.2⟩
    · intro he
      rcases he with he | he
      · exact ⟨hH_edges e he.1, he.2⟩
      · exact ⟨he.1, he.2.2⟩
  have hout_finset (v : α) :
      (finite_outStar G v).toFinset =
        (hHout_finite v).toFinset ∪ (hRetout_finite v).toFinset := by
    ext e
    have hset :
        e ∈ outStar G v ↔
          e ∈ H ∩ {e : β | G.source e = v} ∨
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
      change e ∈ outStar G v ↔
        e ∈ (H ∩ {e : β | G.source e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v}
      exact (Set.ext_iff.mp (hout_decomp v) e)
    simpa only [Set.Finite.mem_toFinset, Finset.mem_union] using
      hset
  have hin_finset (v : α) :
      (finite_inStar G v).toFinset =
        (hHin_finite v).toFinset ∪ (hRetin_finite v).toFinset := by
    ext e
    have hset :
        e ∈ inStar G v ↔
          e ∈ H ∩ {e : β | G.target e = v} ∨
            e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
      change e ∈ inStar G v ↔
        e ∈ (H ∩ {e : β | G.target e = v}) ∪
          {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v}
      exact (Set.ext_iff.mp (hin_decomp v) e)
    simpa only [Set.Finite.mem_toFinset, Finset.mem_union] using
      hset
  have hout_disjoint (v : α) :
      Disjoint (hHout_finite v).toFinset (hRetout_finite v).toFinset := by
    refine Finset.disjoint_left.2 ?_
    intro e heH heRet
    have heH' : e ∈ H ∩ {e : β | G.source e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heH
    have heRet' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heRet
    exact heRet'.2.1 heH'.1
  have hin_disjoint (v : α) :
      Disjoint (hHin_finite v).toFinset (hRetin_finite v).toFinset := by
    refine Finset.disjoint_left.2 ?_
    intro e heH heRet
    have heH' : e ∈ H ∩ {e : β | G.target e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heH
    have heRet' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
      simpa only [Set.Finite.mem_toFinset] using heRet
    exact heRet'.2.1 heH'.1
  have hzero_out {v : α} (hv : v ∈ U) {e : β}
      (he : e ∈ outStar G v) (heH : e ∉ H) : a e = 0 := by
    have he' : e ∈ G.toGraph.edgeSet ∧ G.source e = v :=
      (mem_outStar G v e).mp he
    have hebar : e ∈ outStar (contractEdgeSet G H) w.1 := by
      rw [hstar_out]
      exact ⟨he'.1, heH, by simpa [he'.2] using hv⟩
    have hebar' :
        e ∈ (contractEdgeSet G H).toGraph.edgeSet ∧
          (contractEdgeSet G H).source e = w.1 :=
      (mem_outStar (contractEdgeSet G H) w.1 e).mp hebar
    have hinc : e ∈ incidentEdges (contractEdgeSet G H) w.1 := by
      change ∃ y, (contractEdgeSet G H).toGraph.IsLink e w.1 y
      refine ⟨(contractEdgeSet G H).target e, ?_⟩
      have hlink :=
        (contractEdgeSet G H).isLink_source_target e hebar'.1
      simpa [hebar'.2] using hlink
    have hnot : e ∉ support a := by
      intro hea
      have heint :
          e ∈ incidentEdges (contractEdgeSet G H) w.1 ∩ support a :=
        ⟨hinc, hea⟩
      rw [hroot_w] at heint
      exact heint.elim
    by_contra hne
    apply hnot
    change a e ≠ 0
    exact hne
  have hzero_in {v : α} (hv : v ∈ U) {e : β}
      (he : e ∈ inStar G v) (heH : e ∉ H) : a e = 0 := by
    have he' : e ∈ G.toGraph.edgeSet ∧ G.target e = v :=
      (mem_inStar G v e).mp he
    have hebar : e ∈ inStar (contractEdgeSet G H) w.1 := by
      rw [hstar_in]
      exact ⟨he'.1, heH, by simpa [he'.2] using hv⟩
    have hebar' :
        e ∈ (contractEdgeSet G H).toGraph.edgeSet ∧
          (contractEdgeSet G H).target e = w.1 :=
      (mem_inStar (contractEdgeSet G H) w.1 e).mp hebar
    have hinc : e ∈ incidentEdges (contractEdgeSet G H) w.1 := by
      change ∃ y, (contractEdgeSet G H).toGraph.IsLink e w.1 y
      refine ⟨(contractEdgeSet G H).source e, ?_⟩
      have hlink :=
        (contractEdgeSet G H).isLink_source_target e hebar'.1
      simpa [hebar'.2] using hlink.symm
    have hnot : e ∉ support a := by
      intro hea
      have heint :
          e ∈ incidentEdges (contractEdgeSet G H) w.1 ∩ support a :=
        ⟨hinc, hea⟩
      rw [hroot_w] at heint
      exact heint.elim
    by_contra hne
    apply hnot
    change a e ≠ 0
    exact hne
  have hsum_Hout (v : α) :
      Finset.sum (hHout_finite v).toFinset fplus =
        (hHout_finite v).toFinset.card • (1 : ZMod 2) := by
    calc
      Finset.sum (hHout_finite v).toFinset fplus =
          Finset.sum (hHout_finite v).toFinset
            (fun _ : β => (1 : ZMod 2)) := by
        apply Finset.sum_congr rfl
        intro e he
        have he' : e ∈ H ∩ {e : β | G.source e = v} := by
          simpa only [Set.Finite.mem_toFinset] using he
        simp [fplus, he'.1]
      _ = (hHout_finite v).toFinset.card • (1 : ZMod 2) := by
        exact Finset.sum_const (s := (hHout_finite v).toFinset)
          (b := (1 : ZMod 2))
  have hsum_Hin (v : α) :
      Finset.sum (hHin_finite v).toFinset fplus =
        (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
    calc
      Finset.sum (hHin_finite v).toFinset fplus =
          Finset.sum (hHin_finite v).toFinset
            (fun _ : β => (1 : ZMod 2)) := by
        apply Finset.sum_congr rfl
        intro e he
        have he' : e ∈ H ∩ {e : β | G.target e = v} := by
          simpa only [Set.Finite.mem_toFinset] using he
        simp [fplus, he'.1]
      _ = (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
        exact Finset.sum_const (s := (hHin_finite v).toFinset)
          (b := (1 : ZMod 2))
  have hsum_Rout (v : α) (hv : v ∈ U) :
      Finset.sum (hRetout_finite v).toFinset fplus = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have he' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.source e = v} := by
      simpa only [Set.Finite.mem_toFinset] using he
    have heout : e ∈ outStar G v :=
      (mem_outStar G v e).mpr ⟨he'.1, he'.2.2⟩
    have hezero : a e = 0 := hzero_out hv heout he'.2.1
    simp [he'.2.1, hezero]
  have hsum_Rin (v : α) (hv : v ∈ U) :
      Finset.sum (hRetin_finite v).toFinset fplus = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    have he' :
        e ∈ {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ H ∧ G.target e = v} := by
      simpa only [Set.Finite.mem_toFinset] using he
    have hein : e ∈ inStar G v :=
      (mem_inStar G v e).mpr ⟨he'.1, he'.2.2⟩
    have hezero : a e = 0 := hzero_in hv hein he'.2.1
    simp [he'.2.1, hezero]
  have hsum_out_decomp (v : α) :
      Finset.sum (finite_outStar G v).toFinset fplus =
        Finset.sum (hHout_finite v).toFinset fplus +
          Finset.sum (hRetout_finite v).toFinset fplus := by
    calc
      Finset.sum (finite_outStar G v).toFinset fplus =
          Finset.sum
            ((hHout_finite v).toFinset ∪ (hRetout_finite v).toFinset) fplus := by
        rw [hout_finset v]
      _ = Finset.sum (hHout_finite v).toFinset fplus +
          Finset.sum (hRetout_finite v).toFinset fplus :=
        Finset.sum_union (hout_disjoint v)
  have hsum_in_decomp (v : α) :
      Finset.sum (finite_inStar G v).toFinset fplus =
        Finset.sum (hHin_finite v).toFinset fplus +
          Finset.sum (hRetin_finite v).toFinset fplus := by
    calc
      Finset.sum (finite_inStar G v).toFinset fplus =
          Finset.sum
            ((hHin_finite v).toFinset ∪ (hRetin_finite v).toFinset) fplus := by
        rw [hin_finset v]
      _ = Finset.sum (hHin_finite v).toFinset fplus +
          Finset.sum (hRetin_finite v).toFinset fplus :=
        Finset.sum_union (hin_disjoint v)
  have hsum_out (v : α) (hv : v ∈ U) :
      Finset.sum (finite_outStar G v).toFinset fplus =
        (hHout_finite v).toFinset.card • (1 : ZMod 2) := by
    rw [hsum_out_decomp, hsum_Hout, hsum_Rout v hv, add_zero]
  have hsum_in (v : α) (hv : v ∈ U) :
      Finset.sum (finite_inStar G v).toFinset fplus =
        (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
    rw [hsum_in_decomp, hsum_Hin, hsum_Rin v hv, add_zero]
  have hU_even_cards (v : α) (hv : v ∈ U) :
      Even ((hHout_finite v).toFinset.card +
        (hHin_finite v).toFinset.card) := by
    have hout_ncard :=
      Set.ncard_eq_toFinset_card
        (H ∩ {e : β | G.source e = v}) (hHout_finite v)
    have hin_ncard :=
      Set.ncard_eq_toFinset_card
        (H ∩ {e : β | G.target e = v}) (hHin_finite v)
    rw [← hout_ncard, ← hin_ncard]
    exact hH_even v hv
  have hU_card_sum_zero (v : α) (hv : v ∈ U) :
      (hHout_finite v).toFinset.card • (1 : ZMod 2) +
          (hHin_finite v).toFinset.card • (1 : ZMod 2) = 0 := by
    have hcast :
        (((hHout_finite v).toFinset.card +
          (hHin_finite v).toFinset.card : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff_even).2 (hU_even_cards v hv)
    calc
      (hHout_finite v).toFinset.card • (1 : ZMod 2) +
          (hHin_finite v).toFinset.card • (1 : ZMod 2) =
          ((hHout_finite v).toFinset.card +
            (hHin_finite v).toFinset.card) • (1 : ZMod 2) := by
        rw [add_nsmul]
      _ = (((hHout_finite v).toFinset.card +
          (hHin_finite v).toFinset.card : ℕ) : ZMod 2) :=
        Nat.smul_one_eq_cast _
      _ = 0 := hcast
  have hU_card_eq (v : α) (hv : v ∈ U) :
      (hHout_finite v).toFinset.card • (1 : ZMod 2) =
        (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
    calc
      (hHout_finite v).toFinset.card • (1 : ZMod 2) =
          -((hHin_finite v).toFinset.card • (1 : ZMod 2)) :=
        eq_neg_of_add_eq_zero_left (hU_card_sum_zero v hv)
      _ = (hHin_finite v).toFinset.card • (1 : ZMod 2) := by
        exact ZMod.neg_eq_self_mod_two _
  have hsingleton_closed {v : α} (hv : v ∉ U) :
      ∀ e ∈ H,
        G.source e ∈ ({v} : Set α) ↔ G.target e ∈ ({v} : Set α) := by
    intro e he
    have hsource_not : G.source e ∉ ({v} : Set α) := by
      intro hsource
      apply hv
      have hsource_eq : G.source e = v := by simpa using hsource
      simpa [hsource_eq] using (hH_ends e he).1
    have htarget_not : G.target e ∉ ({v} : Set α) := by
      intro htarget
      apply hv
      have htarget_eq : G.target e = v := by simpa using htarget
      simpa [htarget_eq] using (hH_ends e he).2
    exact ⟨fun hsource => (hsource_not hsource).elim,
      fun htarget => (htarget_not htarget).elim⟩
  have hflow_plus : IsAFlow G fplus := by
    unfold IsAFlow
    intro v
    by_cases hv : v ∈ U
    · calc
        Finset.sum (finite_outStar G v).toFinset fplus =
            (hHout_finite v).toFinset.card • (1 : ZMod 2) :=
          hsum_out v hv
        _ = (hHin_finite v).toFinset.card • (1 : ZMod 2) :=
          hU_card_eq v hv
        _ = Finset.sum (finite_inStar G v).toFinset fplus :=
          (hsum_in v hv).symm
    · have hsingleton_nonempty : ({v} : Set α).Nonempty := by
        exact ⟨v, by simp⟩
      have hsingleton_w :
          ∀ x ∈ ({v} : Set α), identifyEndsMap G H x =
            identifyEndsMap G H v := by
        intro x hx
        have hxv : x = v := by simpa using hx
        rw [hxv]
      have hsingle_out :
          outStar (contractEdgeSet G H) (identifyEndsMap G H v) =
            outStar G v := by
        rw [contractEdgeSet_outStar_eq_of_fiber G H ({v} : Set α)
          (identifyEndsMap G H v) hsingleton_nonempty
          (hsingleton_closed hv) hsingleton_w]
        ext e
        constructor
        · intro he
          have hsource : G.source e = v := by simpa using he.2.2
          exact (mem_outStar G v e).mpr ⟨he.1, hsource⟩
        · intro he
          have he' : e ∈ G.toGraph.edgeSet ∧ G.source e = v :=
            (mem_outStar G v e).mp he
          have heH : e ∉ H := by
            intro heH
            apply hv
            have hsourceU := (hH_ends e heH).1
            rw [he'.2] at hsourceU
            exact hsourceU
          exact ⟨he'.1, heH, by simp [he'.2]⟩
      have hsingle_in :
          inStar (contractEdgeSet G H) (identifyEndsMap G H v) =
            inStar G v := by
        rw [contractEdgeSet_inStar_eq_of_fiber G H ({v} : Set α)
          (identifyEndsMap G H v) hsingleton_nonempty
          (hsingleton_closed hv) hsingleton_w]
        ext e
        constructor
        · intro he
          have htarget : G.target e = v := by simpa using he.2.2
          exact (mem_inStar G v e).mpr ⟨he.1, htarget⟩
        · intro he
          have he' : e ∈ G.toGraph.edgeSet ∧ G.target e = v :=
            (mem_inStar G v e).mp he
          have heH : e ∉ H := by
            intro heH
            apply hv
            have htargetU := (hH_ends e heH).2
            rw [he'.2] at htargetU
            exact htargetU
          exact ⟨he'.1, heH, by simp [he'.2]⟩
      have hsingle_out_fin :
          (finite_outStar (contractEdgeSet G H)
            (identifyEndsMap G H v)).toFinset =
            (finite_outStar G v).toFinset := by
        ext e
        have hset :
            e ∈ outStar (contractEdgeSet G H) (identifyEndsMap G H v) ↔
              e ∈ outStar G v := by
          exact Set.ext_iff.mp hsingle_out e
        simpa only [Set.Finite.mem_toFinset] using
          hset
      have hsingle_in_fin :
          (finite_inStar (contractEdgeSet G H)
            (identifyEndsMap G H v)).toFinset =
            (finite_inStar G v).toFinset := by
        ext e
        have hset :
            e ∈ inStar (contractEdgeSet G H) (identifyEndsMap G H v) ↔
              e ∈ inStar G v := by
          exact Set.ext_iff.mp hsingle_in e
        simpa only [Set.Finite.mem_toFinset] using
          hset
      have hplus_out_eq_a :
          Finset.sum (finite_outStar G v).toFinset fplus =
            Finset.sum (finite_outStar G v).toFinset a := by
        apply Finset.sum_congr rfl
        intro e he
        have heout : e ∈ outStar G v := by
          simpa only [Set.Finite.mem_toFinset] using he
        have he' := (mem_outStar G v e).mp heout
        have heH : e ∉ H := by
          intro heH
          apply hv
          simpa [he'.2] using (hH_ends e heH).1
        simp [fplus, heH]
      have hplus_in_eq_a :
          Finset.sum (finite_inStar G v).toFinset fplus =
            Finset.sum (finite_inStar G v).toFinset a := by
        apply Finset.sum_congr rfl
        intro e he
        have hein : e ∈ inStar G v := by
          simpa only [Set.Finite.mem_toFinset] using he
        have he' := (mem_inStar G v e).mp hein
        have heH : e ∉ H := by
          intro heH
          apply hv
          simpa [he'.2] using (hH_ends e heH).2
        simp [fplus, heH]
      have hquot_flow := hflow (identifyEndsMap G H v)
      rw [hsingle_out_fin, hsingle_in_fin] at hquot_flow
      calc
        Finset.sum (finite_outStar G v).toFinset fplus =
            Finset.sum (finite_outStar G v).toFinset a := hplus_out_eq_a
        _ = Finset.sum (finite_inStar G v).toFinset a := hquot_flow
        _ = Finset.sum (finite_inStar G v).toFinset fplus :=
          hplus_in_eq_a.symm
  refine ⟨hflow_plus, ?_⟩
  ext e
  constructor
  · rintro ⟨heinc, he_support⟩
    exfalso
    have heinc' := heinc
    change ∃ x, G.toGraph.IsLink e u x at heinc'
    rcases heinc' with ⟨x, hlink⟩
    have heH : e ∉ H := by
      intro heH
      have heint : e ∈ H ∩ incidentEdges G u := ⟨heH, heinc⟩
      rw [hH_root] at heint
      exact heint.elim
    have heE : e ∈ G.toGraph.edgeSet := by
      exact hlink.edge_mem
    have hbar_link :
        (contractEdgeSet G H).toGraph.IsLink e
          (identifyEndsMap G H (G.source e))
          (identifyEndsMap G H (G.target e)) :=
      contractEdgeSet_isLink_of_mem G H e ⟨heE, heH⟩
    have hbar_inc :
        e ∈ incidentEdges (contractEdgeSet G H)
          (identifyEndsMap G H u) := by
      change ∃ y, (contractEdgeSet G H).toGraph.IsLink e
        (identifyEndsMap G H u) y
      have hsource_target := G.isLink_source_target e heE
      rcases hlink.eq_and_eq_or_eq_and_eq hsource_target with h | h
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨identifyEndsMap G H (G.target e), hbar_link⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨identifyEndsMap G H (G.source e), hbar_link.symm⟩
    change fplus e ≠ 0 at he_support
    have ha_support : a e ≠ 0 := by
      simpa [fplus, heH] using he_support
    have ha_mem : e ∈ support a := by
      change a e ≠ 0
      exact ha_support
    have heint :
        e ∈ incidentEdges (contractEdgeSet G H)
          (identifyEndsMap G H u) ∩ support a :=
      ⟨hbar_inc, ha_mem⟩
    rw [hroot_u] at heint
    exact heint.elim
  · intro he
    exact he.elim
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Theorems.main -/
section
-- lean-constellation: managed-imports-begin

























-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, if IsTwoEdgeConnected(G),
then for every vertex u ∈ G.toGraph.vertexSet there exists a function f : β → (ZMod 2 × ZMod 3) such
that:

- IsAFlow(G, f);
- IsNowhereZero(G, f);
- the support of the first coordinate is disjoint from the edges incident with u:
  incidentEdges(G, u) ∩ support(fun e ↦ (f(e)).1) = ∅.

Equivalently, G has a nowhere-zero flow with values in the direct product ZMod 2 × ZMod 3 whose ZMod
2 coordinate vanishes on every edge incident with the chosen root u.
-/
theorem main {α β : Type*}
    (G : FiniteDirectedMultigraph α β)
    (hG : IsTwoEdgeConnected G)
    (u : α) (hu : u ∈ G.toGraph.vertexSet) :
    ∃ f : β → ZMod 2 × ZMod 3,
      IsAFlow G f ∧
        IsNowhereZero G f ∧
        incidentEdges G u ∩ support (fun e => (f e).1) = ∅ := by
  classical
  induction hcard : G.toGraph.vertexSet.ncard using Nat.strong_induction_on
      generalizing α β G u hG hu with
    | ind n ih =>
        let α' := α
        let β' := β
        let G' := G
        let u' := u
        have hn : G'.toGraph.vertexSet.ncard = n := by
          simpa [G'] using hcard
        have hG' : IsTwoEdgeConnected G' := by
          simpa [G'] using hG
        have hu' : u' ∈ G'.toGraph.vertexSet := by
          simpa [G', u'] using hu
        by_cases hn0 : n = 0
        · have hpos : 0 < G'.toGraph.vertexSet.ncard :=
            (Set.ncard_pos G'.vertexSet_finite).2 ⟨u', hu'⟩
          omega
        by_cases hn1 : n = 1
        · have hsingleton : G'.toGraph.vertexSet = {u'} := by
            have hncard : G'.toGraph.vertexSet.ncard = 1 := hn.trans hn1
            rcases (Set.ncard_eq_one.mp hncard) with ⟨v, hv⟩
            have hvu : v = u' := by
              have : u' ∈ ({v} : Set α') := by simpa [← hv] using hu'
              simpa using this.symm
            simpa [hvu] using hv
          have hends : ∀ e ∈ G'.toGraph.edgeSet,
              G'.source e = u' ∧ G'.target e = u' := by
            intro e he
            have hlink := G'.isLink_source_target e he
            have hs : G'.source e ∈ G'.toGraph.vertexSet := hlink.left_mem
            have ht : G'.target e ∈ G'.toGraph.vertexSet := hlink.right_mem
            rw [hsingleton] at hs ht
            exact ⟨by simpa using hs, by simpa using ht⟩
          have hstars : ∀ v : α', outStar G' v = inStar G' v := by
            intro v
            ext e
            rw [mem_outStar, mem_inStar]
            constructor
            · rintro ⟨he, hsource⟩
              refine ⟨he, ?_⟩
              calc
                G'.target e = u' := (hends e he).2
                _ = G'.source e := (hends e he).1.symm
                _ = v := hsource
            · rintro ⟨he, htarget⟩
              refine ⟨he, ?_⟩
              calc
                G'.source e = u' := (hends e he).1
                _ = G'.target e := (hends e he).2.symm
                _ = v := htarget
          refine ⟨(fun _ => (0, 1)), ?_, ?_, ?_⟩
          · unfold IsAFlow
            intro v
            have hfin_eq :
                (finite_outStar G' v).toFinset =
                  (finite_inStar G' v).toFinset := by
              ext e
              simp only [Set.Finite.mem_toFinset]
              rw [hstars v]
            rw [hfin_eq]
          · unfold IsNowhereZero
            intro hz
            rcases hz with ⟨e, he, heq⟩
            have hsecond := congrArg Prod.snd heq
            simp at hsecond
          · simp [support]
        · have hn2 : 2 ≤ n := by omega
          have hsize : 1 < G'.toGraph.vertexSet.ncard := by omega
          by_cases hcut_exists : ∃ e : β', IsOneEdgeCut (deleteVertex G' u') e
          · rcases hcut_exists with ⟨e, hecut⟩
            rcases oneEdgeCut_contraction_data G' u' e hG' hu' hecut with
              ⟨V1, V2, E1, E2, hV1, hV2, hVdisj, hVunion, hcut_eq, he,
                hEunion, hEdisj, hE1ends, hE2ends,
                ⟨w1, w2, hw1eq, hw2eq, hQ1, hQ2, hlt1, hlt2,
                  hw1, hw2, he1, he2⟩⟩
            have hQ1lt :
                (contractEdgeSet G' E1).toGraph.vertexSet.ncard < n := by
              rw [← hn]
              exact hlt1
            have hQ2lt :
                (contractEdgeSet G' E2).toGraph.vertexSet.ncard < n := by
              rw [← hn]
              exact hlt2
            have hIH1 := ih _ hQ1lt (G := contractEdgeSet G' E1)
              (u := w1.1) hQ1 w1.2 rfl
            have hIH2 := ih _ hQ2lt (G := contractEdgeSet G' E2)
              (u := w2.1) hQ2 w2.2 rfl
            rcases hIH1 with ⟨F1, hF1, hF1nz, hF1root⟩
            rcases hIH2 with ⟨F2, hF2, hF2nz, hF2root⟩
            let a1 : β' → ZMod 2 := fun d => (F1 d).1
            let b1 : β' → ZMod 3 := fun d => (F1 d).2
            let a2 : β' → ZMod 2 := fun d => (F2 d).1
            let b2 : β' → ZMod 3 := fun d => (F2 d).2
            have hF1' : IsAFlow (contractEdgeSet G' E1)
                (fun d => (a1 d, b1 d)) := by
              simpa [a1, b1] using hF1
            have hF2' : IsAFlow (contractEdgeSet G' E2)
                (fun d => (a2 d, b2 d)) := by
              simpa [a2, b2] using hF2
            have hF1nz' : IsNowhereZero (contractEdgeSet G' E1)
                (fun d => (a1 d, b1 d)) := by
              simpa [a1, b1] using hF1nz
            have hF2nz' : IsNowhereZero (contractEdgeSet G' E2)
                (fun d => (a2 d, b2 d)) := by
              simpa [a2, b2] using hF2nz
            have hF1root' :
                incidentEdges (contractEdgeSet G' E1) w1.1 ∩
                    support a1 = ∅ := by
              simpa [a1] using hF1root
            have hF2root' :
                incidentEdges (contractEdgeSet G' E2) w2.1 ∩
                    support a2 = ∅ := by
              simpa [a2] using hF2root
            have ha1e : a1 e = 0 := by
              by_contra hne
              have hbad : e ∈ incidentEdges (contractEdgeSet G' E1) w1.1 ∩
                  support a1 := by
                refine ⟨he1.2, ?_⟩
                exact hne
              rw [hF1root'] at hbad
              exact hbad
            have ha2e : a2 e = 0 := by
              by_contra hne
              have hbad : e ∈ incidentEdges (contractEdgeSet G' E2) w2.1 ∩
                  support a2 := by
                refine ⟨he2.2, ?_⟩
                exact hne
              rw [hF2root'] at hbad
              exact hbad
            have hb1e : b1 e ≠ 0 := by
              intro hzero
              apply hF1nz'
              exact ⟨e, he1.1, by simp [ha1e, hzero]⟩
            have hb2e : b2 e ≠ 0 := by
              intro hzero
              apply hF2nz'
              exact ⟨e, he2.1, by simp [ha2e, hzero]⟩
            have hbalign : b1 e = b2 e ∨ b1 e = -b2 e := by
              have hZMod3 : ∀ (a b : ZMod 3), a ≠ 0 → b ≠ 0 →
                  a = b ∨ a = -b := by decide
              exact hZMod3 (b1 e) (b2 e) hb1e hb2e
            rcases hbalign with hbalign | hbalign
            · have hcombine := oneEdgeCut_flow_combine G' u' e he hecut V1 V2 hV1 hV2
                hVdisj hVunion hcut_eq E1 E2 hEunion hEdisj hE1ends hE2ends
                w1 w2 hw1 hw2 he1 he2 a1 b1 a2 b2 hF1' hF2' hF1nz' hF2nz'
                hF1root' hF2root' (ha1e.trans ha2e.symm) hbalign
              rcases hcombine with ⟨F, hflow, hnz, hroot, hE1, hE2,
                he1F, he2F⟩
              exact ⟨F, hflow, hnz, hroot⟩
            · have hF2neg :
                  IsAFlow (contractEdgeSet G' E2)
                    (fun d => (-a2 d, -b2 d)) := by
                simpa using
                  (isAFlow_neg (contractEdgeSet G' E2)
                    (fun d => (a2 d, b2 d)) hF2')
              have hF2nzneg :
                  IsNowhereZero (contractEdgeSet G' E2)
                    (fun d => (-a2 d, -b2 d)) := by
                simpa using
                  (isNowhereZero_neg (contractEdgeSet G' E2)
                    (fun d => (a2 d, b2 d)) hF2nz')
              have hF2rootneg :
                  incidentEdges (contractEdgeSet G' E2) w2.1 ∩
                    support (fun d => -a2 d) = ∅ := by
                simpa [support] using hF2root'
              have hcombine := oneEdgeCut_flow_combine G' u' e he hecut V1 V2 hV1 hV2
                hVdisj hVunion hcut_eq E1 E2 hEunion hEdisj hE1ends hE2ends
                w1 w2 hw1 hw2 he1 he2 a1 b1
                (fun d => -a2 d) (fun d => -b2 d) hF1' hF2neg hF1nz'
                hF2nzneg hF1root' hF2rootneg
                (by simpa using ha1e.trans ha2e.symm) hbalign
              rcases hcombine with ⟨F, hflow, hnz, hroot, hE1, hE2,
                he1F, he2F⟩
              exact ⟨F, hflow, hnz, hroot⟩
          · have hno_cut : ∀ d : β', ¬ IsOneEdgeCut (deleteVertex G' u') d := by
              intro d hd
              exact hcut_exists ⟨d, hd⟩
            rcases bridgeFree_path_selection G' u' hG' hu' hsize hno_cut with
              ⟨e1, e2, x, x', R, P, P', he12, he1, he2, hlink1, hlink2,
                hx, hx', hRhead, hRlast, hPhead, hPlast, hP'head, hP'last,
                hdisj, hP_nodup, hP'_nodup⟩
            let H : Set β' := ↑(pathEdgeSet P) ∪ ↑(pathEdgeSet P')
            let U : Set α' := ↑(pathVertexSet P) ∪ ↑(pathVertexSet P')
            let G1 := contractEdgeSet G' H
            let u1 := identifyEndsMap G' H u'
            have hunion := bridgeFree_path_union_data G' u' hG' hu' e1 e2 x x'
              R P P' he12 he1 he2 hlink1 hlink2 hx hx' hRhead hRlast hPhead
              hPlast hP'head hP'last hdisj hP_nodup hP'_nodup
            dsimp only at hunion
            rcases hunion with
              ⟨w, hw, hHfinite, hUfinite, hxU, hx'U, hUdel, hdelG, huU,
                hHedge, hHends, hHclosed, hHroot, hparity, hset_even, hfiber,
                hu1ne, hu1mem, hG1conn, hG1le⟩
            have hpar := bridgeFree_parallel_contraction_data G' u' hG' hu' e1 e2
              x x' R P P' he12 he1 he2 hlink1 hlink2 hx hx' hRhead hRlast
              hPhead hPlast hP'head hP'last hdisj (by
                exact ⟨w, hw, hHfinite, hUfinite, hxU, hx'U, hUdel, hdelG,
                  huU, hHedge, hHends, hHclosed, hHroot, hparity, hfiber,
                  hu1ne, hu1mem, hG1conn, hG1le⟩)
            dsimp only at hpar
            rcases hpar with
              ⟨wpar, hwpar, hu1mem', hu1ne', hSnonempty, hSsubGH,
                hSsubG1, he12S, hSlink, hSparallel, hG2edge, hq_u, hq_w,
                hfiberS, hu2mem, hG2conn, hG2ltG1, hG1le', hG2ltG,
                hstarsOuter, hstarsInner⟩
            let S : Set β' :=
              {e : β' | e ∈ G'.toGraph.edgeSet ∧
                ∃ v ∈ U, G'.toGraph.IsLink e u' v}
            let G2 := contractEdgeSet G1 S
            let u2 := identifyEndsMap G1 S u1
            have hcontract_witness :
                ∃ e ∈ S, ∃ a b,
                  a ≠ b ∧ e ∈ G1.toGraph.edgeSet ∧
                    G1.toGraph.IsLink e a b := by
              refine ⟨e1, he12S.2.1, u1, wpar.1, hu1ne',
                hSsubG1 he12S.2.1, hSlink e1 he12S.2.1⟩
            have hG2conn_direct : IsTwoEdgeConnected G2 :=
              contract_isTwoEdgeConnected G1 S hG1conn
            have hu2mem_direct : u2 ∈ G2.toGraph.vertexSet :=
              contract_vertex_mem G1 S u1 hu1mem'
            have hG2lt_direct :
                G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard :=
              contract_vertexSet_ncard_lt G1 S hcontract_witness
            have hG2lt : G2.toGraph.vertexSet.ncard < n := by
              calc
                G2.toGraph.vertexSet.ncard < G1.toGraph.vertexSet.ncard :=
                  hG2lt_direct
                _ ≤ G'.toGraph.vertexSet.ncard := hG1le'
                _ = n := hn
            have hIH2 := ih _ hG2lt (G := G2) (u := u2)
              hG2conn_direct hu2mem_direct rfl
            rcases hIH2 with ⟨F2, hF2, hF2nz, hF2root⟩
            let a2 : β' → ZMod 2 := fun d => (F2 d).1
            let b2 : β' → ZMod 3 := fun d => (F2 d).2
            have hF2a : IsAFlow G2 a2 := by
              unfold IsAFlow at hF2 ⊢
              intro v
              simpa only [Prod.fst_sum] using congrArg Prod.fst (hF2 v)
            have hF2b : IsAFlow G2 b2 := by
              unfold IsAFlow at hF2 ⊢
              intro v
              simpa only [Prod.snd_sum] using congrArg Prod.snd (hF2 v)
            have hF2root' :
                incidentEdges G2 u2 ∩ support a2 = ∅ := by
              simpa [a2] using hF2root
            have hBext : ∃ b1 : β' → ZMod 3,
                (∀ d ∈ G1.toGraph.edgeSet \ S, b1 d = b2 d) ∧
                  IsAFlow G1 b1 ∧ S ⊆ support b1 := by
              by_cases hb3 : IsNowhereZero G2 b2
              · rcases parallelSet_extend_nonzero G1 S hSparallel b2 hF2b hb3 with
                  ⟨b1, hb1_agree, hb1_flow, hS_support, hb1_nz⟩
                exact ⟨b1, hb1_agree, hb1_flow, hS_support⟩
              · exact parallelSet_extend_nonzero_of_flow G1 S hSparallel b2 hF2b
            obtain ⟨b1, hb1_agree, hb1_flow, hS_support⟩ := hBext
            have hS_edges : S ⊆ G1.toGraph.edgeSet := hSsubG1
            have hquot : identifyEndsMap G1 S wpar.1 =
                identifyEndsMap G1 S u1 := hq_w.trans hq_u.symm
            have hroot_u1 : incidentEdges G2 (identifyEndsMap G1 S u1) ∩
                support a2 = ∅ := by
              simpa [u2, hq_u, a2] using hF2root
            obtain ⟨a1, hS_zero, ha1_agree, ha1_flow, ha1_root_u,
              ha1_root_w⟩ :=
              parallelSet_extend_zero G1 S u1 wpar.1 hu1ne' hS_edges
                hSparallel hSlink hquot a2 hF2a hroot_u1
            have hU_nonempty : U.Nonempty := ⟨x, hxU⟩
            have hfiber_U : ∀ v ∈ U,
                identifyEndsMap G' H v = w.1 := by
              intro v hv
              exact (hfiber v).2 hv
            have hww : wpar.1 = w.1 := hwpar.trans hw.symm
            have ha1_root_w' : incidentEdges G1 w.1 ∩ support a1 = ∅ := by
              simpa [hww] using ha1_root_w
            have hset_even' : ∀ v ∈ U,
                Even
                  ((H ∩ {e : β' | G'.source e = v}).ncard +
                    (H ∩ {e : β' | G'.target e = v}).ncard) := by
              intro v hv
              exact hset_even v
            let aG : β' → ZMod 2 := fun d =>
              if d ∈ H then (1 : ZMod 2) else a1 d
            have hpath := pathUnion_extend_one G' u' U H hU_nonempty huU
              hHedge hHends hHclosed hHroot hset_even' w hfiber_U a1 ha1_flow
              ha1_root_u ha1_root_w'
            have hfun :
                (fun d =>
                  @ite (ZMod 2) (d ∈ H)
                    (Classical.decPred (fun e : β' => e ∈ H) d)
                    (1 : ZMod 2) (a1 d)) = aG := by
              funext d
              by_cases hd : d ∈ H <;> simp [aG, hd]
            have haG_flow : IsAFlow G' aG := by
              exact hfun ▸ hpath.1
            have haG_root : incidentEdges G' u' ∩ support aG = ∅ := by
              exact hfun ▸ hpath.2
            obtain ⟨bG, hbG_agree, hbG_flow⟩ :=
              exists_flow_extension G' H b1 hb1_flow
            have hS_supportG : S ⊆ support bG := by
              intro d hd
              have hdGH : d ∈ G'.toGraph.edgeSet \ H := hSsubGH hd
              have hag := hbG_agree d hdGH
              change bG d ≠ 0
              rw [hag]
              exact hS_support hd
            let F : β' → ZMod 2 × ZMod 3 := fun d => (aG d, bG d)
            have hAprod : IsAFlow G' (fun d => (aG d, (0 : ZMod 3))) := by
              unfold IsAFlow at haG_flow ⊢
              intro v
              apply Prod.ext
              · simpa only [Prod.fst_sum] using haG_flow v
              · simp [Prod.snd_sum]
            have hBprod : IsAFlow G' (fun d => ((0 : ZMod 2), bG d)) := by
              unfold IsAFlow at hbG_flow ⊢
              intro v
              apply Prod.ext
              · simp [Prod.fst_sum]
              · simpa only [Prod.snd_sum] using hbG_flow v
            have hFflow : IsAFlow G' F := by
              have hadd := isAFlow_add G' (fun d => (aG d, (0 : ZMod 3)))
                (fun d => ((0 : ZMod 2), bG d)) hAprod hBprod
              simpa [F] using hadd
            have hFnz : IsNowhereZero G' F := by
              unfold IsNowhereZero
              intro hz
              rcases hz with ⟨d, hd, hzero⟩
              by_cases hdH : d ∈ H
              · have hfirst := congrArg Prod.fst hzero
                have hone : (1 : ZMod 2) = 0 := by
                  have hFd : (F d).1 = (1 : ZMod 2) := by
                    simp [F, aG, hdH]
                  rw [hFd] at hfirst
                  exact hfirst
                exact one_ne_zero hone
              · have hdGH : d ∈ G'.toGraph.edgeSet \ H := ⟨hd, hdH⟩
                have hdG1 : d ∈ G1.toGraph.edgeSet :=
                  (contractEdgeSet_edge_mem_iff G' H d).2 ⟨hd, hdH⟩
                by_cases hdS : d ∈ S
                · have hbnonzero : bG d ≠ 0 := by
                    rw [hbG_agree d hdGH]
                    exact hS_support hdS
                  have hsecond := congrArg Prod.snd hzero
                  exact hbnonzero (by simpa [F] using hsecond)
                · have hdG2 : d ∈ G2.toGraph.edgeSet :=
                    (contractEdgeSet_edge_mem_iff G1 S d).2 ⟨hdG1, hdS⟩
                  have haeq : a1 d = a2 d := ha1_agree d ⟨hdG1, hdS⟩
                  have hbeq : bG d = b2 d := by
                    rw [hbG_agree d hdGH, hb1_agree d ⟨hdG1, hdS⟩]
                  have hFeq : F d = F2 d := by
                    apply Prod.ext
                    · simp [F, aG, hdH, haeq, a2]
                    · change bG d = b2 d
                      exact hbeq
                  apply hF2nz
                  exact ⟨d, hdG2, hFeq.symm.trans hzero⟩
            have hFroot :
                incidentEdges G' u' ∩ support (fun d => (F d).1) = ∅ := by
              simpa [F] using haG_root
            exact ⟨F, hFflow, hFnz, hFroot⟩
end

/- Module SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Theorems.Seymour -/
section
-- lean-constellation: managed-imports-begin






-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph G with vertex type α and global edge-label type β, if
IsTwoEdgeConnected(G), then there exists a global edge-label function f : β → (ZMod 2 × ZMod 3) such
that:

- IsAFlow(G, f);
- IsNowhereZero(G, f).

This public conclusion has no chosen root and no support-avoidance condition. The direct coefficient
group is ZMod 2 × ZMod 3 on the canonical finite directed multigraph with global edge labels; loops
and parallel edge labels remain allowed, and no SimpleGraph, integer-flow, or alternate
representation assumption is added.
-/
theorem Seymour {α β : Type*}
    (G : FiniteDirectedMultigraph α β)
    (hG : IsTwoEdgeConnected G) :
    ∃ f : β → ZMod 2 × ZMod 3,
      IsAFlow G f ∧
        IsNowhereZero G f := by
  classical
  by_cases hV : G.toGraph.vertexSet.Nonempty
  · rcases hV with ⟨u, hu⟩
    rcases main G hG u hu with ⟨f, hf, hfnz, _⟩
    exact ⟨f, hf, hfnz⟩
  · have hVempty : G.toGraph.vertexSet = ∅ := by
      ext v
      constructor
      · intro hv
        exact (hV ⟨v, hv⟩).elim
      · intro hv
        simp at hv
    have hEempty : G.toGraph.edgeSet = ∅ := by
      ext e
      constructor
      · intro he
        have hlink := G.isLink_source_target e he
        have hs : G.source e ∈ G.toGraph.vertexSet := hlink.left_mem
        exact (hV ⟨G.source e, hs⟩).elim
      · intro he
        simp at he
    have hout_empty : ∀ v : α, outStar G v = ∅ := by
      intro v
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet := (mem_outStar G v e).mp he |>.1
        simp [hEempty] at he'
      · intro he
        simp at he
    have hin_empty : ∀ v : α, inStar G v = ∅ := by
      intro v
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet := (mem_inStar G v e).mp he |>.1
        simp [hEempty] at he'
      · intro he
        simp at he
    refine ⟨(fun _ => (0, 0)), ?_, ?_⟩
    · unfold IsAFlow
      intro v
      simp [hout_empty v, hin_empty v]
    · unfold IsNowhereZero
      rw [hEempty]
      simp
end

namespace Mode5Seymour
open scoped BigOperators

variable {n m : ℕ} (u v : Fin m → Fin n)

def Step (x y : Fin n) : Prop := ∃ e, u e = x ∧ v e = y

abbrev Reach := Relation.EqvGen (Step u v)

def component (x : Fin n) : Set (Fin n) := { y | Reach u v x y }

theorem reach_edge (e : Fin m) : Reach u v (u e) (v e) :=
  Relation.EqvGen.rel _ _ ⟨e, rfl, rfl⟩

theorem component_eq {x y : Fin n} (h : Reach u v x y) :
    component u v x = component u v y := by
  ext z
  exact ⟨fun hz => Relation.EqvGen.trans _ _ _ h.symm hz, fun hz => Relation.EqvGen.trans _ _ _ h hz⟩

theorem edge_closed (x : Fin n) (e : Fin m) :
    u e ∈ component u v x ↔ v e ∈ component u v x :=
  ⟨fun h => Relation.EqvGen.trans _ _ _ h (reach_edge u v e),
   fun h => Relation.EqvGen.trans _ _ _ h (reach_edge u v e).symm⟩

def inducedGraph (S : Set (Fin n)) (hS : ∀ e, u e ∈ S ↔ v e ∈ S) : FiniteDirectedMultigraph (Fin n) (Fin m) where
  toGraph :=
    { vertexSet := S
      edgeSet := { e | u e ∈ S }
      IsLink := fun e a b => u e ∈ S ∧
        ((a = u e ∧ b = v e) ∨ (a = v e ∧ b = u e))
      isLink_symm := by
        intro e he
        constructor
        intro a b h
        rcases h.2 with h' | h'
        · exact ⟨h.1, Or.inr ⟨h'.2, h'.1⟩⟩
        · exact ⟨h.1, Or.inl ⟨h'.2, h'.1⟩⟩
      eq_or_eq_of_isLink_of_isLink := by
        rintro e a b c d ⟨_, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
            ⟨_, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ <;> simp
      edge_mem_iff_exists_isLink := by
        intro e
        exact ⟨fun h => ⟨u e,v e,h,Or.inl ⟨rfl,rfl⟩⟩, fun ⟨_,_,h,_⟩ => h⟩
      left_mem_of_isLink := by
        rintro e a b ⟨he, (⟨rfl,_⟩ | ⟨rfl,_⟩)⟩
        · exact he
        · exact (hS e).mp he }
  source := u
  target := v
  isLink_source_target := fun e h => ⟨h, Or.inl ⟨rfl,rfl⟩⟩
  vertexSet_finite := Set.toFinite _
  edgeSet_finite := Set.toFinite _

abbrev componentGraph (x : Fin n) := inducedGraph u v (component u v x) (edge_closed u v x)

theorem partition_cut (x : Fin n) (A B : Set (Fin n))
    (hd : Disjoint A B) (hp : A ∪ B = component u v x) (e : Fin m) :
    e ∈ cutEdges (componentGraph u v x) A B ↔
      ((u e ∈ A ∧ v e ∉ A) ∨ (u e ∉ A ∧ v e ∈ A)) := by
  have hinA : ∀ {a}, a ∈ A → a ∈ component u v x :=
    fun h => hp ▸ Or.inl h
  have hpart : ∀ {a}, a ∈ component u v x → a ∉ A → a ∈ B :=
    fun h hn => ((hp.symm ▸ h) : _ ∈ A ∪ B).resolve_left hn
  have hd' : ∀ {a}, a ∈ B → a ∉ A := fun hB hA => Set.disjoint_left.mp hd hA hB
  constructor
  · rintro ⟨a,b,⟨_,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩,ha,hb⟩
    · exact Or.inl ⟨ha,hd' hb⟩
    · exact Or.inr ⟨hd' hb,ha⟩
  · rintro (⟨hu,hv⟩ | ⟨hu,hv⟩)
    · have huc := hinA hu
      have hvb := hpart ((edge_closed u v x e).mp huc) hv
      exact ⟨u e,v e,⟨huc,Or.inl ⟨rfl,rfl⟩⟩,hu,hvb⟩
    · have huc := (edge_closed u v x e).mpr (hinA hv)
      exact ⟨v e,u e,⟨huc,Or.inr ⟨rfl,rfl⟩⟩,hv,hpart huc hu⟩

theorem membership_along_paths (A : Set (Fin n))
    (h : ∀ e, u e ∈ A ↔ v e ∈ A) {a b : Fin n} (hab : Reach u v a b) :
    a ∈ A ↔ b ∈ A := by
  induction hab with
  | rel a b h' =>
    obtain ⟨e,rfl,rfl⟩ := h'
    exact h e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem component_two_edge_connected
    (hcut : ∀ S : Finset (Fin n), ((Finset.univ.filter (fun e : Fin m =>
      (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))).card) ≠ 1)
    (x : Fin n) : IsTwoEdgeConnected (componentGraph u v x) := by
  classical
  intro A B ⟨a,ha⟩ ⟨b,hb⟩ hd hp
  change A ∪ B = component u v x at hp
  let t := (Set.toFinite A).toFinset
  have ht (z : Fin n) : z ∈ t ↔ z ∈ A := Set.Finite.mem_toFinset _
  let E := cutEdges (componentGraph u v x) A B
  have hE : (Set.toFinite E).toFinset =
      Finset.univ.filter (fun e : Fin m => (u e ∈ t ∧ v e ∉ t) ∨ (u e ∉ t ∧ v e ∈ t)) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, ht]
    exact partition_cut u v x A B hd hp e
  change 2 ≤ E.ncard
  rw [Set.ncard_eq_toFinset_card E (Set.toFinite E), hE]
  have hn := hcut t
  have hpos : 0 < (Finset.univ.filter (fun e : Fin m =>
      (u e ∈ t ∧ v e ∉ t) ∨ (u e ∉ t ∧ v e ∈ t))).card := by
    apply Finset.card_pos.mpr
    by_contra hnone
    have hsame (e : Fin m) : u e ∈ A ↔ v e ∈ A := by
      constructor
      · intro hu
        by_contra hv
        exact hnone ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨(ht _).mpr hu,
          fun he => hv ((ht _).mp he)⟩⟩⟩
      · intro hv
        by_contra hu
        exact hnone ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨
          fun he => hu ((ht _).mp he), (ht _).mpr hv⟩⟩⟩
    have hxa : a ∈ component u v x := hp ▸ (Or.inl ha : a ∈ A ∪ B)
    have hxb : b ∈ component u v x := hp ▸ (Or.inr hb : b ∈ A ∪ B)
    exact Set.disjoint_left.mp hd ((membership_along_paths u v A hsame (Relation.EqvGen.trans a x b (Relation.EqvGen.symm x a hxa) hxb)).mp ha) hb
  omega

theorem seymour_components
    (hcut : ∀ S : Finset (Fin n), ((Finset.univ.filter (fun e : Fin m =>
      (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))).card) ≠ 1) :
    ∃ g : Fin m → ZMod 6, (∀ e, g e ≠ 0) ∧
    (∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), g e) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), g e)) := by
  classical
  have hex (x : Fin n) : ∃ f : Fin m → ZMod 2 × ZMod 3,
      IsAFlow (componentGraph u v x) f ∧ IsNowhereZero (componentGraph u v x) f :=
    Seymour _ (component_two_edge_connected u v hcut x)
  let f (x : Fin n) := Classical.choose (hex x)
  have hchoose {x y : Fin n} (h : Reach u v x y) : f x = f y := by
    have hc : component u v x = component u v y := component_eq u v h
    have hG : componentGraph u v x = componentGraph u v y := by
      have eqGraph (A B : Set (Fin n)) (hAB : A = B)
          (hA : ∀ e, u e ∈ A ↔ v e ∈ A) (hB : ∀ e, u e ∈ B ↔ v e ∈ B) :
          inducedGraph u v A hA = inducedGraph u v B hB := by cases hAB; rfl
      exact eqGraph _ _ hc _ _
    let select (G : FiniteDirectedMultigraph (Fin n) (Fin m)) :=
      fun h : IsTwoEdgeConnected G => Classical.choose (Seymour G h)
    have hTransport (G H : FiniteDirectedMultigraph (Fin n) (Fin m))
        (h : G = H) (hg : IsTwoEdgeConnected G) (hh : IsTwoEdgeConnected H) :
        select G hg = select H hh := by cases h; rfl
    exact hTransport _ _ hG (component_two_edge_connected u v hcut x)
      (component_two_edge_connected u v hcut y)
  let cr : ZMod 2 × ZMod 3 ≃+* ZMod 6 :=
    (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
  refine ⟨fun e => cr (f (u e) e), ?_, ?_⟩
  · intro e he
    have hf := (Classical.choose_spec (hex (u e))).2
    apply hf
    exact ⟨e, Relation.EqvGen.refl _, cr.injective (he.trans cr.map_zero.symm)⟩
  · intro x
    let G := componentGraph u v x
    have hf := (Classical.choose_spec (hex x)).1 x
    have hout : (finite_outStar G x).toFinset = Finset.univ.filter (fun e : Fin m => u e = x) := by
      ext e
      simp only [Set.Finite.mem_toFinset, mem_outStar, Finset.mem_filter, Finset.mem_univ, true_and]
      change (u e ∈ component u v x ∧ u e = x) ↔ u e = x
      exact ⟨And.right, fun h => ⟨h.symm ▸ Relation.EqvGen.refl _, h⟩⟩
    have hin : (finite_inStar G x).toFinset = Finset.univ.filter (fun e : Fin m => v e = x) := by
      ext e
      simp only [Set.Finite.mem_toFinset, mem_inStar, Finset.mem_filter, Finset.mem_univ, true_and]
      change (u e ∈ component u v x ∧ v e = x) ↔ v e = x
      exact ⟨And.right, fun h => ⟨(edge_closed u v x e).mpr
        (h.symm ▸ Relation.EqvGen.refl _), h⟩⟩
    change (∑ e ∈ (finite_outStar G x).toFinset, f x e) =
      ∑ e ∈ (finite_inStar G x).toFinset, f x e at hf
    rw [hout, hin] at hf
    rw [← map_sum cr, ← map_sum cr]
    apply congrArg cr
    calc
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f (u e) e) =
          ∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f x e := by
            apply Finset.sum_congr rfl
            intro e he
            rw [(Finset.mem_filter.mp he).2]
      _ = ∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f x e := hf
      _ = ∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f (u e) e := by
            apply Finset.sum_congr rfl
            intro e he
            have hv := (Finset.mem_filter.mp he).2
            rw [hchoose (show Reach u v (u e) x from hv ▸ reach_edge u v e)]

end Mode5Seymour
#print axioms Mode5Seymour.seymour_components

/- CrowdSharp Locked Root Specification Module: `Tutte5flowDag.Specs`
   Parent Summit: `summit-tutte-nowhere-zero-5flow` (Tutte's 1954 Nowhere-Zero `5`-Flow Conjecture for Bridgeless Graphs)
   Read-only 0-sorry specification proving Directed-Eulerian `2`-Flow Elimination (`f ≡ 1`), Flow Linear-Superposition `{±1, ±2} -> {±1..±3}` `4`-Flow Builder, Small-Edge `m ≤ 2` Elimination, and Snark `5`-Flow Gate. -/








open scoped Classical

namespace Tutte5flowDag.Specs

def IsKirchhoffConserved (n m : ℕ) (u v : Fin m → Fin n) (f : Fin m → ℤ) : Prop :=
  ∀ x : Fin n,
    (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f e) =
    (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f e)

def HasNowhereZero5Flow (n m : ℕ) (u v : Fin m → Fin n) : Prop :=
  ∃ f : Fin m → ℤ,
    (∀ e : Fin m, f e ≠ 0 ∧ |(f e)| < 5) ∧
    IsKirchhoffConserved n m u v f

/-- Balanced Out-Degree = In-Degree Nowhere-Zero `2`-Flow Eliminator: whenever `(u, v)` has equal out-degree and in-degree at every vertex `x : Fin n`, the constant unit flow `f e = 1` (`|1| = 1 < 5`) immediately gives `HasNowhereZero5Flow`! -/
def BalancedOrientationUnitFlowEliminatorSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    (∀ x : Fin n,
      (Finset.univ.filter (fun e : Fin m => u e = x)).card =
      (Finset.univ.filter (fun e : Fin m => v e = x)).card) →
    HasNowhereZero5Flow n m u v

/-- Double-Flow `f = f₁ + 2 * f₂` Nowhere-Zero `4`-Flow Superposition Adapter: if `f₁, f₂ : Fin m → ℤ` are both Kirchhoff-conserved with `f₁ e ∈ {-1, 0, 1}`, `f₂ e ∈ {-1, 0, 1}`, and `(f₁ e ≠ 0 ∨ f₂ e ≠ 0)` on every edge `e`, then `f e := f₁ e + 2 * f₂ e` is Kirchhoff-conserved with `0 < |f e| ≤ 3 < 5`! -/
def TwoTernaryFlowsToFourFlowAdapterSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n) (f₁ f₂ : Fin m → ℤ),
    IsKirchhoffConserved n m u v f₁ →
    IsKirchhoffConserved n m u v f₂ →
    (∀ e : Fin m, |(f₁ e)| ≤ 1 ∧ |(f₂ e)| ≤ 1 ∧ (f₁ e ≠ 0 ∨ f₂ e ≠ 0)) →
    HasNowhereZero5Flow n m u v

/-- Small-Edge Bridgeless Graphs Eliminator (`m ≤ 2`): every loopless bridgeless graph with `m ≤ 2` edges (`m = 0` empty or `m = 2` parallel digon, since `m = 1` with `u 0 ≠ v 0` has cut-size `1`!) unconditionally admits a nowhere-zero `5`-flow! -/
def SmallEdgesUpToTwoBridgelessEliminatorSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    m ≤ 2 →
    (∀ e : Fin m, u e ≠ v e) →
    (∀ S : Finset (Fin n),
      ((Finset.univ.filter (fun e : Fin m => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))).card) ≠ 1) →
    HasNowhereZero5Flow n m u v

/-- Exact Summit Target Conjecture (`summit-tutte-nowhere-zero-5flow`). -/
def ApexTargetSpec : Prop :=
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    (∀ e : Fin m, u e ≠ v e) →
    (∀ S : Finset (Fin n),
      ((Finset.univ.filter (fun e : Fin m => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))).card) ≠ 1) →
    ∃ f : Fin m → ℤ,
      (∀ e : Fin m, f e ≠ 0 ∧ |(f e)| < 5) ∧
      (∀ x : Fin n,
        (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f e) =
        (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f e))

/-- Conditional Sufficiency Gate: reduces Tutte's `5`-Flow Conjecture to `m ≥ 3` bridgeless graphs without a ternary pair `(f₁, f₂)` `4`-flow decomposition. -/
def ThreePlusEdgesNonFourFlowTutteGateSpec : Prop :=
  BalancedOrientationUnitFlowEliminatorSpec →
  TwoTernaryFlowsToFourFlowAdapterSpec →
  SmallEdgesUpToTwoBridgelessEliminatorSpec →
  (∀ (n m : ℕ) (u v : Fin m → Fin n),
    3 ≤ m →
    (∀ e : Fin m, u e ≠ v e) →
    (∀ S : Finset (Fin n),
      ((Finset.univ.filter (fun e : Fin m => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))).card) ≠ 1) →
    HasNowhereZero5Flow n m u v) →
  ApexTargetSpec

end Tutte5flowDag.Specs


namespace Mode5Tutte
open Tutte5flowDag.Specs
open scoped Classical

def divAt {V E : Type} [Fintype E] [DecidableEq V]
    (u v : E → V) (f : E → ℤ) (x : V) : ℤ :=
  ∑ e, ((if u e = x then f e else 0) - (if v e = x then f e else 0))

theorem divAt_eq {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ) (x : Fin n) :
    divAt u v f x =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f e) -
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f e) := by
  simp only [divAt, Finset.sum_sub_distrib, Finset.sum_filter]

theorem conserved_iff {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ) :
    IsKirchhoffConserved n m u v f ↔ ∀ x, divAt u v f x = 0 := by
  simp only [IsKirchhoffConserved, divAt_eq, sub_eq_zero]

def flipEnds {V E : Type} (u v : E → V) (s : E → Bool) : E → V :=
  fun e => if s e then v e else u e
def flipFlow {E : Type} (f : E → ℤ) (s : E → Bool) : E → ℤ :=
  fun e => if s e then -f e else f e

theorem reverse_any_edges {n m : ℕ} (u v : Fin m → Fin n) (s : Fin m → Bool) :
    HasNowhereZero5Flow n m u v ↔
      HasNowhereZero5Flow n m (flipEnds u v s) (flipEnds v u s) := by
  have normalize (u v : Fin m → Fin n) :
      HasNowhereZero5Flow n m u v →
        HasNowhereZero5Flow n m (flipEnds u v s) (flipEnds v u s) := by
    rintro ⟨f,hf,hcon⟩
    refine ⟨flipFlow f s, ?_, (conserved_iff _ _ _).mpr fun x => ?_⟩
    · intro e
      have h := hf e
      cases he : s e <;> simpa only [flipFlow, he, Bool.false_eq_true, ite_false,
        ite_true, neg_ne_zero, abs_neg] using h
    · have h := (conserved_iff u v f).mp hcon x
      rw [← h]
      apply Finset.sum_congr rfl
      intro e _
      cases he : s e
      · simp only [flipEnds, flipFlow, he, Bool.false_eq_true, ite_false]
      · simp only [flipEnds, flipFlow, he, ite_true]
        split <;> split <;> omega
  constructor
  · exact normalize u v
  · intro h
    have h' := normalize _ _ h
    have hflip (u v : Fin m → Fin n) :
        flipEnds (flipEnds u v s) (flipEnds v u s) s = u := by
      funext e
      cases he : s e <;> simp [flipEnds, he]
    rwa [hflip u v,hflip v u] at h'

theorem conserved_zero_on_cut {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ)
    (h : IsKirchhoffConserved n m u v f) (S : Finset (Fin n)) :
    (∑ e ∈ Finset.univ.filter (fun e => u e ∈ S ∧ v e ∉ S), f e) =
    (∑ e ∈ Finset.univ.filter (fun e => u e ∉ S ∧ v e ∈ S), f e) := by
  classical
  have augment (a : Fin m → Fin n) (e : Fin m) :
      (∑ x ∈ S, if a e = x then f e else 0) = if a e ∈ S then f e else 0 := by
    rw [Finset.sum_ite_eq]
  have he : ∑ x ∈ S, divAt u v f x = 0 := by
    simpa only [Finset.sum_const_zero] using
      (Finset.sum_congr rfl (fun x _ => (conserved_iff u v f).mp h x) :
        ∑ x ∈ S, divAt u v f x = ∑ _x ∈ S, (0 : ℤ))
  simp only [divAt, Finset.sum_sub_distrib] at he
  rw [Finset.sum_comm, Finset.sum_comm (s := S)] at he
  simp only [augment] at he
  apply sub_eq_zero.mp
  rw [← he]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : u e ∈ S <;> by_cases hv : v e ∈ S <;> simp [hu,hv]

end Mode5Tutte

namespace Mode5Tutte
open scoped Classical
open Tutte5flowDag.Specs

def follows {V E : Type} (u v : E → V) : V → List E → V → Prop
  | s, [], t => s = t
  | s, e :: es, t => u e = s ∧ follows u v (v e) es t

theorem follows_append {V E : Type} (u v : E → V) (s t : V) (a b : List E) :
    follows u v s (a ++ b) t ↔ ∃ w, follows u v s a w ∧ follows u v w b t := by
  induction a generalizing s with
  | nil => simp [follows]
  | cons e es ih =>
    simp only [List.cons_append, follows, ih]
    constructor
    · rintro ⟨he,w,ha,hb⟩
      exact ⟨w,⟨he,ha⟩,hb⟩
    · rintro ⟨w, ⟨he,ha⟩,hb⟩
      exact ⟨he,w,ha,hb⟩

theorem shorten {V E : Type} (u v : E → V) {s t : V} (a : List E)
    (h : follows u v s a t) (hd : ¬ a.Nodup) :
    ∃ b : List E, follows u v s b t ∧ b.length < a.length := by
  classical
  induction a generalizing s with
  | nil => exact (hd List.nodup_nil).elim
  | cons e es ih =>
    rcases h with ⟨he,hw⟩
    by_cases hm : e ∈ es
    · obtain ⟨a,b,hb⟩ := List.append_of_mem hm
      have hn := (follows_append u v (v e) t a (e :: b)).mp (hb ▸ hw)
      obtain ⟨w,_,_,hf⟩ := hn
      refine ⟨e::b,⟨he,hf⟩,?_⟩
      rw [hb]
      simp only [List.length_cons, List.length_append]
      omega
    · have htail : ¬ es.Nodup := fun hn => hd (List.nodup_cons.mpr ⟨hm,hn⟩)
      obtain ⟨b,hb,hs⟩ := ih hw htail
      exact ⟨e::b,⟨he,hb⟩,Nat.succ_lt_succ hs⟩

theorem path_without_repeated_edges {V E : Type} {u v : E → V} {s t : V}
    (h : ∃ a, follows u v s a t) :
    ∃ a, follows u v s a t ∧ a.Nodup := by
  classical
  have hex : ∃ n : ℕ, ∃ a : List E, a.length = n ∧ follows u v s a t := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a.length,a,rfl,ha⟩
  obtain ⟨a,hlen,ha⟩ := Nat.find_spec hex
  refine ⟨a,ha,?_⟩
  by_contra hnd
  obtain ⟨b,hb,hlt⟩ := shorten u v a ha hnd
  have hn := Nat.find_min' hex ⟨b,rfl,hb⟩
  omega

theorem path_divergence {n m : ℕ} {u v : Fin m → Fin n} {s t x : Fin n}
    (a : List (Fin m)) (ha : follows u v s a t) (hnd : a.Nodup) (k : ℤ) :
    (∑ e ∈ a.toFinset, ((if u e = x then k else 0) - (if v e = x then k else 0))) =
      (if s = x then k else 0) - (if t = x then k else 0) := by
  classical
  induction a generalizing s with
  | nil =>
    change s = t at ha
    subst t
    simp
  | cons e es ih =>
    obtain ⟨he,hw⟩ := ha
    obtain ⟨hen,hes⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa only [List.mem_toFinset] using hen), ih hw hes, he]
    omega

end Mode5Tutte


namespace Mode5Tutte
open scoped Classical

theorem sum_div_eq_cut {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ) (S : Finset (Fin n)) :
    (∑ x ∈ S, divAt u v f x) =
      (∑ e ∈ Finset.univ.filter (fun e => u e ∈ S ∧ v e ∉ S), f e) -
      (∑ e ∈ Finset.univ.filter (fun e => u e ∉ S ∧ v e ∈ S), f e) := by
  classical
  have augment (a : Fin m → Fin n) (e : Fin m) :
      (∑ x ∈ S, if a e = x then f e else 0) = if a e ∈ S then f e else 0 := by
    rw [Finset.sum_ite_eq]
  simp only [divAt, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  simp only [augment, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : u e ∈ S <;> by_cases hv : v e ∈ S <;> simp [hu,hv]

def residual (u v : E → V) (f : E → ℤ) (e : E) : V := if f e < 0 then v e else u e

theorem residual_positive_to_negative {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ)
    (s : Fin n) (hs : 0 < divAt u v f s) :
    ∃ t : Fin n, divAt u v f t < 0 ∧
      ∃ a, follows (residual u v f) (residual v u f) s a t ∧ a.Nodup := by
  classical
  by_contra! hno
  let r (x : Fin n) : Prop := ∃ a, follows (residual u v f) (residual v u f) s a x
  let S := Finset.univ.filter r
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨[],rfl⟩⟩
  have hnext (e : Fin m) (he : residual u v f e ∈ S) : residual v u f e ∈ S := by
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a ++ [e], ?_⟩
    exact (follows_append _ _ _ _ _ _).mpr ⟨_,ha,rfl,rfl⟩
  have hnonneg (x : Fin n) (hx : x ∈ S) : 0 ≤ divAt u v f x := by
    by_contra! hn
    have hreach := (Finset.mem_filter.mp hx).2
    obtain ⟨a,ha,hnd⟩ := path_without_repeated_edges hreach
    exact hno x hn a ha hnd
  have hsum : 0 < ∑ x ∈ S, divAt u v f x := Finset.sum_pos' hnonneg ⟨s,hsS,hs⟩
  rw [sum_div_eq_cut] at hsum
  have hOut : (∑ e ∈ Finset.univ.filter (fun e => u e ∈ S ∧ v e ∉ S), f e) ≤ 0 := by
    apply Finset.sum_nonpos
    intro e he
    obtain ⟨hu,hv⟩ := (Finset.mem_filter.mp he).2
    by_contra! hp
    apply hv
    simpa [residual, not_lt_of_ge hp.le] using
      hnext e (by simpa [residual, not_lt_of_ge hp.le] using hu)
  have hIn : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => u e ∉ S ∧ v e ∈ S), f e := by
    apply Finset.sum_nonneg
    intro e he
    obtain ⟨hu,hv⟩ := (Finset.mem_filter.mp he).2
    by_contra! hn
    apply hu
    simpa [residual,hn] using hnext e (by simpa [residual,hn] using hv)
  omega

end Mode5Tutte


namespace Mode5Tutte
open scoped Classical
open Tutte5flowDag.Specs

def adjust {m : ℕ} (f : Fin m → ℤ) (a : List (Fin m)) (k : ℤ) (e : Fin m) : ℤ :=
  if e ∈ a.toFinset then (if f e < 0 then f e+k else f e-k) else f e

theorem adjust_divergence {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ) (k : ℤ)
    {s t : Fin n} {a : List (Fin m)}
    (ha : follows (residual u v f) (residual v u f) s a t) (hnd : a.Nodup) (x : Fin n) :
    divAt u v (adjust f a k) x = divAt u v f x -
      ((if s = x then k else 0) - (if t = x then k else 0)) := by
  have hp := path_divergence (x := x) a ha hnd k
  rw [← hp]
  simp only [divAt]
  rw [show a.toFinset = Finset.univ.filter (fun e => e ∈ a.toFinset) by ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and],
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ha : e ∈ a.toFinset
  · by_cases hf : f e < 0
    all_goals
      simp only [adjust, residual, ha, hf, ite_false, ite_true]
      by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp [hu,hv] <;> omega
  · simp [adjust,ha]

private theorem int_ge_of_pos_and_dvd {k a : ℤ} (hk : 0 < k) (ha : 0 < a) (hd : k ∣ a) :
    k ≤ a := by
  obtain ⟨x,rfl⟩ := hd
  have hx : 0 < x := pos_of_mul_pos_right ha hk.le
  exact le_mul_of_one_le_right hk.le (by omega)

def score {n m : ℕ} (u v : Fin m → Fin n) (f : Fin m → ℤ) : ℕ :=
  ∑ x, (divAt u v f x).natAbs

theorem integer_flow_of_divisibility {n m : ℕ} (u v : Fin m → Fin n) (k : ℤ) (hk : 0 < k)
    (f₀ : Fin m → ℤ) (h₀ : ∀ e, f₀ e ≠ 0 ∧ |f₀ e| < k)
    (hdiv₀ : ∀ x, k ∣ divAt u v f₀ x) :
    ∃ f : Fin m → ℤ, (∀ e, f e ≠ 0 ∧ |f e| < k) ∧ IsKirchhoffConserved n m u v f := by
  classical
  let OK (f : Fin m → ℤ) := (∀ e, f e ≠ 0 ∧ |f e| < k) ∧ ∀ x, k ∣ divAt u v f x
  have hAny : ∃ a : ℕ, ∃ f : Fin m → ℤ, score u v f = a ∧ OK f :=
    ⟨score u v f₀,f₀,rfl,⟨h₀,hdiv₀⟩⟩
  obtain ⟨f,hscore,hf,hd⟩ := Nat.find_spec hAny
  refine ⟨f,hf,(conserved_iff u v f).mpr ?_⟩
  by_contra! hnonzero
  have hzero : ∑ x, divAt u v f x = 0 := by
    simpa using sum_div_eq_cut u v f Finset.univ
  obtain ⟨s,hs⟩ : ∃ s, 0 < divAt u v f s := by
    by_contra! hnonpos
    obtain ⟨x,hx⟩ := hnonzero
    have hneg : divAt u v f x < 0 := lt_of_le_of_ne (hnonpos x) hx
    have hh := Finset.sum_lt_sum (s := Finset.univ) (f := divAt u v f)
      (g := fun _ => (0:ℤ)) (fun x _ => hnonpos x) ⟨x,Finset.mem_univ _,hneg⟩
    simp only [Finset.sum_const_zero,hzero] at hh
    omega
  obtain ⟨t,ht,a,ha,hnd⟩ := residual_positive_to_negative u v f s hs
  have hst : s ≠ t := fun h => (not_lt_of_ge hs.le) (h ▸ ht)
  have hsk : k ≤ divAt u v f s := int_ge_of_pos_and_dvd hk hs (hd s)
  have htk : k ≤ -divAt u v f t := int_ge_of_pos_and_dvd hk (neg_pos.mpr ht) (dvd_neg.mpr (hd t))
  let g := adjust f a k
  have hg (x : Fin n) := adjust_divergence u v f k ha hnd x
  have hgOK : OK g := by
    constructor
    · intro e
      have he := hf e
      rcases abs_lt.mp he.2 with ⟨hlo,hhi⟩
      change adjust f a k e ≠ 0 ∧ |adjust f a k e| < k
      by_cases hm : e ∈ a.toFinset
      · by_cases hn : f e < 0
        all_goals
          simp only [adjust,hm,hn,ite_true,ite_false]
          exact ⟨by omega,abs_lt.mpr ⟨by omega,by omega⟩⟩
      · simpa only [adjust,hm,ite_false] using he
    · intro x
      change k ∣ divAt u v (adjust f a k) x
      rw [hg]
      apply dvd_sub (hd x)
      apply dvd_sub <;> split <;> simp
  have hdecrease (x : Fin n) : (divAt u v g x).natAbs ≤ (divAt u v f x).natAbs := by
    have he : divAt u v g x = divAt u v f x -
          ((if s = x then k else 0) - (if t = x then k else 0)) := hg x
    by_cases hxs : s = x
    · subst x
      have hts : t ≠ s := hst.symm
      simp only [ite_true, hts, ite_false, sub_zero] at he
      omega
    · by_cases hxt : t = x
      · subst x
        simp only [hxs, ite_true, ite_false, zero_sub] at he
        omega
      · simp only [hxs,hxt,ite_false,sub_zero] at he
        rw [he]
  have hstrict : (divAt u v g s).natAbs < (divAt u v f s).natAbs := by
    have he := hg s
    change divAt u v g s = _ at he
    simp only [hst.symm,ite_true,ite_false,sub_zero] at he
    omega
  have hlt : score u v g < score u v f :=
    Finset.sum_lt_sum (fun x _ => hdecrease x) ⟨s,Finset.mem_univ _,hstrict⟩
  have hmin := Nat.find_min' hAny ⟨g,rfl,hgOK⟩
  omega

end Mode5Tutte


namespace Mode5Tutte

theorem lift_zmod_flow {k n m : ℕ} [NeZero k] (u v : Fin m → Fin n)
    (g : Fin m → ZMod k) (hnz : ∀ e, g e ≠ 0)
    (hcon : ∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), g e) =
      (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), g e)) :
    ∃ f : Fin m → ℤ, (∀ e, f e ≠ 0 ∧ |f e| < (k : ℤ)) ∧
      Tutte5flowDag.Specs.IsKirchhoffConserved n m u v f := by
  let f₀ (e : Fin m) : ℤ := ((g e).val : ℕ)
  have hk : (0 : ℤ) < k := by exact_mod_cast NeZero.pos k
  have h0 (e : Fin m) : 0 < f₀ e := by
    change (0 : ℤ) < ((g e).val : ℤ)
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hnz e ((ZMod.val_eq_zero _).mp h))
  have hl (e : Fin m) : f₀ e < (k : ℤ) := by
    change ((g e).val : ℤ) < (k : ℤ)
    exact_mod_cast ZMod.val_lt (g e)
  apply integer_flow_of_divisibility u v (k : ℤ) hk f₀
  · exact fun e => ⟨(h0 e).ne', (abs_of_pos (h0 e)).symm ▸ hl e⟩
  · intro x
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
    rw [divAt_eq, Int.cast_sub, Int.cast_sum, Int.cast_sum]
    simp only [f₀, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact sub_eq_zero.mpr (hcon x)

end Mode5Tutte

#print axioms Mode5Tutte.lift_zmod_flow

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BridgelessUniversalNowhereZeroFlowKBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BridgelessUniversalNowhereZeroFlowKBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/bridgeless-universal-nowhere-zero-flow-k/ (exclude .lake/) -/



open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Universal Bridgeless Nowhere-Zero k-Flow Modulus (Every Bridgeless Graph Admits a Nowhere-Zero C-Flow) (`bridgeless-universal-nowhere-zero-flow-k`):
    Smallest integer k = C such that every finite bridgeless graph admits a nowhere-zero k-flow. -/
def BridgelessUniversalNowhereZeroFlowKBound (C : ℝ) : Prop :=
  5 ≤ C ∧
  ∀ (n m : ℕ) (u v : Fin m → Fin n),
    (∀ e : Fin m, u e ≠ v e) →
    (∀ S : Finset (Fin n),
      ((Finset.univ.filter (fun e : Fin m => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S))).card) ≠ 1) →
    ∃ f : Fin m → ℤ,
      (∀ e : Fin m, f e ≠ 0 ∧ ((|(f e)| : ℤ) : ℝ) < C) ∧
      (∀ x : Fin n,
        (∑ e ∈ Finset.univ.filter (fun e : Fin m => u e = x), f e) =
        (∑ e ∈ Finset.univ.filter (fun e : Fin m => v e = x), f e))

end SharpBounds

namespace SharpBounds

theorem target_bound : BridgelessUniversalNowhereZeroFlowKBound (6 : ℝ) := by
  refine ⟨by exact_mod_cast Nat.le_succ 5, ?_⟩
  intro n m u v _ hcut
  obtain ⟨g, hnz, hcon⟩ := Mode5Seymour.seymour_components u v hcut
  obtain ⟨f, hf, hkirchhoff⟩ := Mode5Tutte.lift_zmod_flow u v g hnz hcon
  refine ⟨f, fun e => ⟨(hf e).1, ?_⟩, hkirchhoff⟩
  exact_mod_cast (hf e).2

end SharpBounds

#print axioms SharpBounds.target_bound
