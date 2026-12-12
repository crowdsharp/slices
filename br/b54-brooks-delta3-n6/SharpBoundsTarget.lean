import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- Sources from the Lean Pool project, https://github.com/jtraverso/lean-pool.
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

/- LeanPool.BrooksSubcubic.ColouringGlue -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: ColouringGlue

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Glue lemma at a cut vertex.** If A and B cover V, x belongs to both,
no G-edge joins A∖{x} to B∖{x}, and both induced subgraphs
`G[A]`, `G[B]` are 3-colourable, then `G` is 3-colourable. Proof: pick colourings `cA, cB`;
recolour `B` by the transposition `swap (cB x) (cA x)` so both agree at `x`; glue with `A` taking
priority. Every edge lies inside `A` or inside `B` — a cross edge would violate the no-cross
hypothesis — so the glued map inherits properness, and the alignment at `x` handles the boundary. -/
theorem colorable_glue_at_vertex (G : SimpleGraph V)
    (A B : Finset V) (x : V)
    (hcover : A ∪ B = Finset.univ)
    (hxA : x ∈ A) (hxB : x ∈ B)
    (hcross : ∀ u ∈ A, ∀ w ∈ B, u ≠ x → w ≠ x → ¬ G.Adj u w)
    (hA : (G.induce (A : Set V)).Colorable 3)
    (hB : (G.induce (B : Set V)).Colorable 3) :
    G.Colorable 3 := by
  classical
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  set α : Fin 3 := cA ⟨x, by exact_mod_cast hxA⟩ with hα
  set β : Fin 3 := cB ⟨x, by exact_mod_cast hxB⟩ with hβ
  set σ : Equiv.Perm (Fin 3) := Equiv.swap β α with hσ
  have hmemB : ∀ v : V, v ∉ A → v ∈ B := by
    intro v hv
    have h : v ∈ A ∪ B := by rw [hcover]; exact Finset.mem_univ v
    exact (Finset.mem_union.mp h).resolve_left hv
  let c : V → Fin 3 := fun v =>
    if hv : v ∈ A then cA ⟨v, by exact_mod_cast hv⟩
    else σ (cB ⟨v, by exact_mod_cast hmemB v hv⟩)
  have hcA_val : ∀ (v : V) (hv : v ∈ A), c v = cA ⟨v, by exact_mod_cast hv⟩ := by
    intro v hv; simp only [c, dite_eq_left hv]
  have hcB_val : ∀ (v : V) (hv : v ∉ A),
      c v = σ (cB ⟨v, by exact_mod_cast hmemB v hv⟩) := by
    intro v hv; simp only [c, dite_eq_right hv]
  have hAadj : ∀ (u v : V) (hu : u ∈ A) (hv : v ∈ A), G.Adj u v →
      cA ⟨u, by exact_mod_cast hu⟩ ≠ cA ⟨v, by exact_mod_cast hv⟩ := by
    intro u v hu hv hadj
    exact cA.valid (by simpa using hadj)
  have hBadj : ∀ (u v : V) (hu : u ∈ B) (hv : v ∈ B), G.Adj u v →
      cB ⟨u, by exact_mod_cast hu⟩ ≠ cB ⟨v, by exact_mod_cast hv⟩ := by
    intro u v hu hv hadj
    exact cB.valid (by simpa using hadj)
  have hαβ : α = σ β := by rw [hσ, Equiv.swap_apply_left]
  refine ⟨Coloring.mk c ?_⟩
  intro u v hadj
  by_cases hua : u ∈ A
  · by_cases hva : v ∈ A
    · rw [hcA_val u hua, hcA_val v hva]
      exact hAadj u v hua hva hadj
    · have hvB : v ∈ B := hmemB v hva
      have hvx : v ≠ x := fun h => hva (h ▸ hxA)
      by_cases hux : u = x
      · subst hux
        rw [hcA_val u hua, hcB_val v hva]
        have hxeq : cA ⟨u, by exact_mod_cast hua⟩ = α := by rw [hα]
        rw [hxeq, hαβ]
        intro hcontra
        have hinj : β = cB ⟨v, by exact_mod_cast hvB⟩ := σ.injective hcontra
        exact hBadj u v hxB hvB hadj (by rw [← hβ]; exact hinj)
      · exact absurd hadj (hcross u hua v hvB hux hvx)
  · have huB : u ∈ B := hmemB u hua
    have hux : u ≠ x := fun h => hua (h ▸ hxA)
    by_cases hva : v ∈ A
    · by_cases hvx : v = x
      · subst hvx
        rw [hcA_val v hva, hcB_val u hua]
        have hxeq : cA ⟨v, by exact_mod_cast hva⟩ = α := by rw [hα]
        rw [hxeq, hαβ]
        intro hcontra
        have hinj : cB ⟨u, by exact_mod_cast huB⟩ = β := σ.injective hcontra
        exact hBadj u v huB hxB hadj (by rw [← hβ]; exact hinj)
      · exact absurd hadj.symm (hcross v hva u huB hvx hux)
    · have hvB : v ∈ B := hmemB v hva
      rw [hcB_val u hua, hcB_val v hva]
      intro hcontra
      have hinj : cB ⟨u, by exact_mod_cast huB⟩ = cB ⟨v, by exact_mod_cast hvB⟩ :=
        σ.injective hcontra
      exact hBadj u v huB hvB hadj hinj

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.Greedy -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: Greedy

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

/-- Greedy colouring picking the LEAST unused colour, with control: a vertex whose set of
strictly-lower-ranked neighbours is empty receives colour `0`. -/
theorem greedy_coloring_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (rank : V → ℕ) (hrank : Function.Injective rank)
    (h : ∀ v, ((G.neighborFinset v).filter fun w => rank w < rank v).card < k) :
    ∃ c : V → Fin k, (∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∀ v, ((G.neighborFinset v).filter fun w => rank w < rank v).card = 0 → c v = ⟨0, hk⟩) := by
  classical
  have hwf : WellFounded (fun v w : V => rank v < rank w) := by
    constructor
    intro a
    have key : ∀ n, ∀ a, rank a = n → Acc (fun v w : V => rank v < rank w) a := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih => intro a ha; subst ha; exact Acc.intro a fun b hb => ih (rank b) hb b rfl
    exact key (rank a) a rfl
  let f : (v : V) → ((w : V) → rank w < rank v → Fin k) → Fin k := fun v x =>
    let lower : Finset V := (G.neighborFinset v).filter fun w => rank w < rank v
    let used : Finset (Fin k) := lower.attach.image fun ⟨w, hw⟩ => x w (Finset.mem_filter.mp hw).2
    let free : Finset (Fin k) := Finset.univ \ used
    have hfree : free.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have hcard_le : (Finset.univ : Finset (Fin k)).card ≤ used.card := Finset.card_le_card hsub
      have h1 : used.card ≤ lower.card := (Finset.card_image_le).trans (by rw [Finset.card_attach])
      have h2 : lower.card < k := h v
      rw [Finset.card_univ, Fintype.card_fin] at hcard_le
      omega
    free.min' hfree
  let c : V → Fin k := hwf.fix f
  have hc_eq : ∀ v, c v = f v (fun w _ => c w) := fun v => WellFounded.fix_eq hwf f v
  have hnotused : ∀ v, c v ∉ ((G.neighborFinset v).filter fun w => rank w < rank v).attach.image
      (fun p => c p.1) := by
    intro v hmem
    rw [hc_eq v] at hmem
    have hmin := Finset.min'_mem
      (Finset.univ \ (((G.neighborFinset v).filter fun w => rank w < rank v).attach.image
        (fun p => c p.1)))
      (by
        rw [Finset.sdiff_nonempty]; intro hsub
        have hcard_le := Finset.card_le_card hsub
        have h1 : (((G.neighborFinset v).filter fun w => rank w < rank v).attach.image
            (fun p => c p.1)).card ≤ ((G.neighborFinset v).filter fun w => rank w < rank v).card :=
          (Finset.card_image_le).trans (by rw [Finset.card_attach])
        have h2 := h v
        rw [Finset.card_univ, Fintype.card_fin] at hcard_le
        omega)
    rw [Finset.mem_sdiff] at hmin
    exact hmin.2 hmem
  refine ⟨c, ?_, ?_⟩
  · -- properness
    intro u v huv
    rcases lt_trichotomy (rank u) (rank v) with hlt | heq | hgt
    · have hu_low : u ∈ (G.neighborFinset v).filter fun w => rank w < rank v := by
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨huv.symm, hlt⟩
      intro hcuv
      apply hnotused v
      rw [Finset.mem_image]
      exact ⟨⟨u, hu_low⟩, Finset.mem_attach _ _, hcuv⟩
    · exact absurd (hrank heq) huv.ne
    · have hv_low : v ∈ (G.neighborFinset u).filter fun w => rank w < rank u := by
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨huv, hgt⟩
      intro hcuv
      apply hnotused u
      rw [Finset.mem_image]
      exact ⟨⟨v, hv_low⟩, Finset.mem_attach _ _, hcuv.symm⟩
  · -- control: empty lower ⟹ colour 0
    intro v hv0
    have hempty : ((G.neighborFinset v).filter fun w => rank w < rank v) = ∅ :=
      Finset.card_eq_zero.mp hv0
    have himg : (((G.neighborFinset v).filter fun w => rank w < rank v).attach.image
        (fun p => c p.1)) = ∅ := by rw [hempty]; simp
    rw [hc_eq v]
    change (Finset.univ \ (((G.neighborFinset v).filter fun w => rank w < rank v).attach.image
        (fun p => c p.1))).min' _ = ⟨0, hk⟩
    have hmem0 : (⟨0, hk⟩ : Fin k) ∈ Finset.univ \ (((G.neighborFinset v).filter
        fun w => rank w < rank v).attach.image (fun p => c p.1)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rw [himg]; simp⟩
    apply le_antisymm
    · exact Finset.min'_le _ _ hmem0
    · exact Fin.le_def.mpr (Nat.zero_le _)

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.NonRegular -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: NonRegular

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

/-- Greedy colouring along an injective rank (helper). -/
theorem colorable_of_lower_neighbors_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (rank : V → ℕ) (hrank : Function.Injective rank)
    (h : ∀ v, ((G.neighborFinset v).filter fun w => rank w < rank v).card < k) :
    G.Colorable k := by
  classical
  by_cases hk : 0 < k
  · obtain ⟨c, hc, _⟩ := greedy_coloring_zero G k hk rank hrank h
    exact ⟨⟨c, fun {u v} huv => hc u v huv⟩⟩
  · have : IsEmpty V := ⟨fun v => by have hv := h v; omega⟩
    exact SimpleGraph.Colorable.of_isEmpty k

omit [Fintype V] in
/-- In a connected graph, any `u ≠ v₀` has a neighbour `w`
strictly closer to `v₀` (the second vertex of a geodesic from `u` to `v₀`). -/
theorem exists_closer_neighbor (G : SimpleGraph V)
    (hconn : G.Connected) (v₀ u : V) (hu : u ≠ v₀) :
    ∃ w, G.Adj u w ∧ G.dist v₀ w < G.dist v₀ u := by
  classical
  have hreach : G.Reachable u v₀ := hconn.preconnected u v₀
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hne0 : G.dist u v₀ ≠ 0 := by
    rw [ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable, not_or, not_not]
    exact ⟨hu, hreach⟩
  have hnp : ¬ q.Nil := by
    rw [SimpleGraph.Walk.not_nil_iff_lt_length]; omega
  refine ⟨q.snd, ?_, ?_⟩
  · exact q.adj_snd hnp
  · have htail : G.dist q.snd v₀ ≤ q.tail.length := SimpleGraph.dist_le q.tail
    have hlen : q.tail.length + 1 = q.length := q.length_tail_add_one hnp
    have hc1 : G.dist v₀ q.snd = G.dist q.snd v₀ := SimpleGraph.dist_comm
    have hc2 : G.dist v₀ u = G.dist u v₀ := SimpleGraph.dist_comm
    rw [hc1, hc2, ← hq]
    omega

/-- A connected subcubic graph with a vertex of degree below three is three-colourable. -/
theorem connected_colorable_three_of_exists_degree_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 3) (hlow : ∃ v, G.degree v < 3) : G.Colorable 3 := by
  classical
  obtain ⟨v₀, hv₀⟩ := hlow
  set N := Fintype.card V with hN
  let e : V → ℕ := fun x => ((Fintype.equivFin V) x : ℕ)
  have he_lt : ∀ x, e x < N := fun x => ((Fintype.equivFin V) x).isLt
  have he_inj : Function.Injective e := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  set rank : V → ℕ := fun x => N * (N - G.dist v₀ x) + e x with hrank_def
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    have hmod : ∀ x, rank x % N = e x := fun x => by
      simp only [hrank_def, Nat.mul_add_mod, Nat.mod_eq_of_lt (he_lt x)]
    have : e a = e b := by rw [← hmod a, ← hmod b, hab]
    exact he_inj this
  have hdist_lt : ∀ u, G.dist v₀ u < N := by
    intro u
    obtain ⟨p, hp, hlen⟩ := (hconn.preconnected v₀ u).exists_path_of_dist
    rw [← hlen]; exact hp.length_lt
  apply colorable_of_lower_neighbors_lt G 3 rank hrank_inj
  intro u
  by_cases hu : u = v₀
  · subst hu
    calc ((G.neighborFinset u).filter fun w => rank w < rank u).card
        ≤ (G.neighborFinset u).card := Finset.card_filter_le _ _
      _ = G.degree u := (G.card_neighborFinset_eq_degree u)
      _ < 3 := hv₀
  · obtain ⟨w, hadj, hwlt⟩ := exists_closer_neighbor G hconn v₀ u hu
    have hblock : N - G.dist v₀ u < N - G.dist v₀ w := by have := hdist_lt u; omega
    have hrank_wu : rank u < rank w := by
      rw [hrank_def]; simp only
      have h1 : N * (N - G.dist v₀ u) + e u < N * (N - G.dist v₀ u) + N := by
        have := he_lt u; omega
      have h2 : N * (N - G.dist v₀ u) + N ≤ N * (N - G.dist v₀ w) := by
        have hb : (N - G.dist v₀ u) + 1 ≤ (N - G.dist v₀ w) := by omega
        calc N * (N - G.dist v₀ u) + N = N * ((N - G.dist v₀ u) + 1) := by ring
          _ ≤ N * (N - G.dist v₀ w) := by gcongr
      omega
    have hwmem : w ∈ G.neighborFinset u := by rw [SimpleGraph.mem_neighborFinset]; exact hadj
    have hsub : ((G.neighborFinset u).filter fun x => rank x < rank u)
        ⊆ (G.neighborFinset u).erase w := by
      intro x hx
      rw [Finset.mem_filter] at hx; rw [Finset.mem_erase]
      refine ⟨?_, hx.1⟩
      rintro rfl; omega
    calc ((G.neighborFinset u).filter fun x => rank x < rank u).card
        ≤ ((G.neighborFinset u).erase w).card := Finset.card_le_card hsub
      _ = G.degree u - 1 := by rw [Finset.card_erase_of_mem hwmem, G.card_neighborFinset_eq_degree]
      _ < 3 := by have := hdeg u; omega

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.CutColouring -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: CutColouring

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Induced degree never exceeds the ambient degree. -/
theorem induce_degree_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [DecidablePred (· ∈ S)] [DecidableRel (G.induce S).Adj] (w : ↥S) :
    (G.induce S).degree w ≤ G.degree w.val := by
  classical
  have hsub : ((G.induce S).neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.val := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [mem_neighborFinset] at hy ⊢
    simpa [SimpleGraph.induce, SimpleGraph.comap] using hy
  calc (G.induce S).degree w
      = ((G.induce S).neighborFinset w).card := ((G.induce S).card_neighborFinset_eq_degree w).symm
    _ = (((G.induce S).neighborFinset w).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset w.val).card := Finset.card_le_card hsub
    _ = G.degree w.val := G.card_neighborFinset_eq_degree _

omit [DecidableEq V] in
/-- An outside neighbour supplies the low-degree vertex needed to colour a connected piece. -/
private theorem colorable_induce_of_outside_neighbor (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) (hconn : (G.induce S).Connected)
    (hdeg : ∀ v, G.degree v ≤ 3) (x : ↥S) (z : V)
    (hz : z ∉ S) (hadj : G.Adj x.val z) : (G.induce S).Colorable 3 := by
  classical
  apply connected_colorable_three_of_exists_degree_lt _ hconn
  · intro v
    exact (induce_degree_le G S v).trans (hdeg v.val)
  · refine ⟨x, ?_⟩
    have hsub : ((G.induce S).neighborFinset x).image Subtype.val
        ⊆ (G.neighborFinset x.val).erase z := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_erase, mem_neighborFinset]
      refine ⟨?_, ?_⟩
      · intro h
        exact hz (h ▸ w.property)
      · rw [mem_neighborFinset] at hw
        simpa [SimpleGraph.induce, SimpleGraph.comap] using hw
    have hzmem : z ∈ G.neighborFinset x.val := by rw [mem_neighborFinset]; exact hadj
    calc (G.induce S).degree x
        = ((G.induce S).neighborFinset x).card :=
          ((G.induce S).card_neighborFinset_eq_degree x).symm
      _ = (((G.induce S).neighborFinset x).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((G.neighborFinset x.val).erase z).card := Finset.card_le_card hsub
      _ = G.degree x.val - 1 := by
          rw [Finset.card_erase_of_mem hzmem, G.card_neighborFinset_eq_degree]
      _ < 3 := by have := hdeg x.val; omega

/-- **B, cut-vertex reduction (structural half).** Given a 3-regular `G`, a vertex `x`, and a
partition of `V∖{x}` into nonempty `A₀,B₀` with no edge crossing between them, such that both
`G[{x}∪A₀]` and `G[{x}∪B₀]` are connected, `G` is 3-colourable: each side has `x` at degree `< 3`
(it has a neighbour on the other side), so the non-regular case colours it, and the glue lemma
merges them at `x`. This discharges everything downstream of the Lovász cut-existence step. -/
theorem colorable_of_cut_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3)
    (x : V) (A₀ B₀ : Finset V)
    (hAne : A₀.Nonempty) (hBne : B₀.Nonempty)
    (hxnA : x ∉ A₀) (hxnB : x ∉ B₀)
    (hdisj : Disjoint A₀ B₀)
    (hcov : insert x (A₀ ∪ B₀) = Finset.univ)
    (hnocross : ∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b)
    (hAconn : (G.induce ((insert x A₀ : Finset V) : Set V)).Connected)
    (hBconn : (G.induce ((insert x B₀ : Finset V) : Set V)).Connected) :
    G.Colorable 3 := by
  classical
  set A : Finset V := insert x A₀ with hA
  set B : Finset V := insert x B₀ with hB
  have hxA : x ∈ A := Finset.mem_insert_self _ _
  have hxB : x ∈ B := Finset.mem_insert_self _ _
  have hcover : A ∪ B = Finset.univ := by
    rw [hA, hB, Finset.insert_union, Finset.union_insert, ← hcov]
    rw [Finset.insert_idem]
  have : DecidableRel (G.induce ((A : Finset V) : Set V)).Adj := Classical.decRel _
  have : DecidableRel (G.induce ((B : Finset V) : Set V)).Adj := Classical.decRel _
  have hxneighbor : ∀ (C₀ : Finset V), C₀.Nonempty → x ∉ C₀ →
      (G.induce ((insert x C₀ : Finset V) : Set V)).Connected →
      ∃ z ∈ C₀, G.Adj x z := by
    intro C₀ hCne hxnC hCconn
    obtain ⟨c₀, hc₀⟩ := hCne
    have hxmem : x ∈ ((insert x C₀ : Finset V) : Set V) := by
      simp
    have hcmem : c₀ ∈ ((insert x C₀ : Finset V) : Set V) := by
      simp [hc₀]
    have hne : (⟨x, hxmem⟩ : ↥((insert x C₀ : Finset V) : Set V)) ≠ ⟨c₀, hcmem⟩ := by
      intro h
      apply hxnC
      have : x = c₀ := congrArg Subtype.val h
      rw [this]; exact hc₀
    obtain ⟨p⟩ := hCconn.preconnected ⟨x, hxmem⟩ ⟨c₀, hcmem⟩
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj q =>
        rename_i z
        refine ⟨z.val, ?_, ?_⟩
        · have hzmem := z.property
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hzmem
          have hzx : z.val ≠ x := by
            intro h
            have : G.Adj x x := by
              have : G.Adj x z.val := by simpa [SimpleGraph.induce, SimpleGraph.comap] using hadj
              rw [h] at this
              exact this
            exact this.ne rfl
          rcases hzmem with h | h
          · exact absurd h hzx
          · exact h
        · simpa [SimpleGraph.induce, SimpleGraph.comap] using hadj
  obtain ⟨bz, hbz0, hxbz⟩ := hxneighbor B₀ hBne hxnB hBconn
  obtain ⟨az, haz0, hxaz⟩ := hxneighbor A₀ hAne hxnA hAconn
  have hbznotA : bz ∉ A := by
    rw [hA, Finset.mem_insert]; push Not
    exact ⟨fun h => hxnB (h ▸ hbz0), fun h => (Finset.disjoint_left.mp hdisj h) hbz0⟩
  have haznotB : az ∉ B := by
    rw [hB, Finset.mem_insert]; push Not
    exact ⟨fun h => hxnA (h ▸ haz0), fun h => (Finset.disjoint_right.mp hdisj h) haz0⟩
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  have hApiece := colorable_induce_of_outside_neighbor G (A : Set V) hAconn
    hdeg ⟨x, hxA⟩ bz hbznotA hxbz
  have hBpiece := colorable_induce_of_outside_neighbor G (B : Set V) hBconn
    hdeg ⟨x, hxB⟩ az haznotB hxaz
  have hcross : ∀ u ∈ A, ∀ w ∈ B, u ≠ x → w ≠ x → ¬ G.Adj u w := by
    intro u hu w hw hux hwx
    have huA0 : u ∈ A₀ := by
      rw [hA, Finset.mem_insert] at hu; exact hu.resolve_left hux
    have hwB0 : w ∈ B₀ := by
      rw [hB, Finset.mem_insert] at hw; exact hw.resolve_left hwx
    exact hnocross u huA0 w hwB0
  exact colorable_glue_at_vertex G A B x hcover hxA hxB hcross hApiece hBpiece

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.ComponentAttachments -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: ComponentAttachments

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- If `W` is closed under `G`-adjacency, a walk starting in `W` stays in `W`. -/
theorem mem_of_walk_closed (G : SimpleGraph V) (W : Set V)
    (hW : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ W) {u v : V} (p : G.Walk u v) :
    u ∈ W → v ∈ W := by
  classical
  induction p with
  | nil => exact id
  | @cons a b c hadj q ih => exact fun ha => ih (hW a ha b hadj)

omit [Fintype V] in
/-- **Linchpin.** In a connected `G`, for any `d ≠ x`, `x` is adjacent to some vertex `z` in the
same `G−x`-component as `d`. -/
theorem exists_adj_in_class (G : SimpleGraph V) (hconn : G.Connected)
    {x d : V} (hd : d ≠ x) :
    ∃ z, G.Adj x z ∧ ∃ hz : z ≠ x,
      (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨d, hd⟩ =
      (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨z, hz⟩ := by
  classical
  by_contra hcon
  push Not at hcon
  set D := (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨d, hd⟩ with hD
  set W : Set V := {v | ∃ hv : v ≠ x,
      (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = D} with hWdef
  have hdW : d ∈ W := ⟨hd, rfl⟩
  have hxW : x ∉ W := by rintro ⟨hx, _⟩; exact hx rfl
  have hclosed : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ W := by
    rintro w ⟨hwx, hwD⟩ y hadj
    by_cases hyx : y = x
    · subst hyx
      exact absurd (hwD ▸ rfl) (hcon w hadj.symm hwx)
    · refine ⟨hyx, ?_⟩
      have hadj' : (G.induce ({x}ᶜ : Set V)).Adj ⟨w, hwx⟩ ⟨y, hyx⟩ := by
        simpa [SimpleGraph.induce, SimpleGraph.comap] using hadj
      rw [← hwD]
      exact (ConnectedComponent.eq.mpr hadj'.reachable).symm
  obtain ⟨p⟩ := hconn.preconnected d x
  exact hxW (mem_of_walk_closed G W hclosed p hdW)

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.CutPartition -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: CutPartition

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A union of components of the vertex-deleted graph, each attached to the deleted vertex,
becomes connected when that vertex is inserted. -/
lemma connected_induce_insert_of_component_neighbors (G : SimpleGraph V)
    (x : V) (A : Finset V)
    (P : (G.induce ({x}ᶜ : Set V)).ConnectedComponent → Prop)
    (hmem : ∀ v, v ∈ A ↔ ∃ hv : v ≠ x,
      P ((G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨v, hv⟩))
    (hneigh : ∀ C, P C → ∃ z, G.Adj x z ∧ ∃ hz : z ≠ x,
      (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨z, hz⟩ = C) :
    (G.induce ((insert x A : Finset V) : Set V)).Connected := by
  classical
  have hx_reach : ∀ (v : V) (hv : v ∈ A),
      (G.induce (↑(insert x A))).Reachable ⟨x, by simp⟩ ⟨v, by simp [hv]⟩ := by
    intro v hvA
    obtain ⟨hvx, hPC⟩ := (hmem v).mp hvA
    obtain ⟨z, hxz, hzx, hzcomp⟩ := hneigh _ hPC
    have hzA : z ∈ A := (hmem z).mpr ⟨hzx, hzcomp ▸ hPC⟩
    obtain ⟨p⟩ := ConnectedComponent.eq.mp hzcomp
    have hpA : ∀ w ∈ p.support, w.val ∈ A := by
      intro w hw
      apply (hmem w.val).mpr
      refine ⟨w.property, ?_⟩
      have hcomp := ConnectedComponent.eq.mpr (p.takeUntil w hw).reachable
      rw [← hcomp, hzcomp]
      exact hPC
    let q := p.map (Embedding.induce ({x}ᶜ : Set V)).toHom
    have hq : ∀ w ∈ q.support, w ∈ (↑(insert x A) : Set V) := by
      intro w hw
      change w ∈ (p.map (Embedding.induce ({x}ᶜ : Set V)).toHom).support at hw
      rw [SimpleGraph.Walk.support_map] at hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact Finset.mem_insert_of_mem (hpA w' hw')
    have hzv : (G.induce (↑(insert x A))).Reachable
        ⟨z, by simp [hzA]⟩ ⟨v, by simp [hvA]⟩ := ⟨q.induce _ hq⟩
    exact (show (G.induce (↑(insert x A))).Adj
      ⟨x, by simp⟩ ⟨z, by simp [hzA]⟩ from hxz).reachable.trans hzv
  rw [connected_iff]
  constructor
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Finset.mem_insert, Finset.mem_coe] at hu hv
    rcases hu with rfl | huA <;> rcases hv with rfl | hvA
    · exact Reachable.rfl
    · exact hx_reach v hvA
    · exact (hx_reach u huA).symm
    · exact (hx_reach u huA).symm.trans (hx_reach v hvA)
  · exact ⟨⟨x, by simp⟩⟩

theorem cut_partition_of_unreachable (G : SimpleGraph V)
    (hconn : G.Connected) (x d e : V) (hd : d ≠ x) (he : e ≠ x)
    (hsep : ¬ (G.induce ({x}ᶜ : Set V)).Reachable ⟨d, hd⟩ ⟨e, he⟩) :
    ∃ (A₀ B₀ : Finset V), A₀.Nonempty ∧ B₀.Nonempty ∧ x ∉ A₀ ∧ x ∉ B₀ ∧
      Disjoint A₀ B₀ ∧ insert x (A₀ ∪ B₀) = Finset.univ ∧
      (∀ a ∈ A₀, ∀ b ∈ B₀, ¬ G.Adj a b) ∧
      (G.induce ((insert x A₀ : Finset V) : Set V)).Connected ∧
      (G.induce ((insert x B₀ : Finset V) : Set V)).Connected := by
  classical
  let preB₀ : Finset {v : V // v ≠ x} :=
    Finset.univ.filter (fun v => (G.induce ({x}ᶜ : Set V)).Reachable ⟨e, he⟩ v)
  let B₀ : Finset V := preB₀.map ⟨Subtype.val, Subtype.val_injective⟩
  let A₀ : Finset V := (Finset.univ \ {x}) \ B₀
  have hB₀_mem : ∀ v, v ∈ B₀ ↔ ∃ (w : {v : V // v ≠ x}), w ∈ preB₀ ∧ w.val = v :=
    fun v => Finset.mem_map
  have hA₀_mem : ∀ v, v ∈ A₀ ↔ v ≠ x ∧ v ∉ B₀ := fun v => by simp [A₀]
  refine ⟨A₀, B₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · use d
    simp only [hA₀_mem]
    refine ⟨hd, ?_⟩
    simp only [hB₀_mem]
    intro ⟨w, hw_mem, hw_eq⟩
    simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
    have hw_eq' : w = ⟨d, hd⟩ := Subtype.ext hw_eq
    rw [hw_eq'] at hw_mem
    exact hsep hw_mem.symm
  · use e
    simp only [hB₀_mem]
    use ⟨e, he⟩
    simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact SimpleGraph.Reachable.rfl
  · rw [hA₀_mem]
    simp
  · rw [hB₀_mem]
    intro ⟨w, _, hw_eq⟩
    have : w.val = x := hw_eq
    exact w.property this
  · rw [Finset.disjoint_left]
    intro a haA haB
    rw [hA₀_mem] at haA
    exact haA.2 haB
  · ext v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hvx : v = x
    case pos => left; exact hvx
    case neg =>
      by_cases hvB₀ : v ∈ B₀
      · right; exact Or.inr hvB₀
      · right
        rw [hA₀_mem]
        exact Or.inl ⟨hvx, hvB₀⟩
  · intro a haA b hbB hab
    rw [hA₀_mem] at haA
    rw [hB₀_mem] at hbB
    obtain ⟨⟨vb, hvb⟩, hve_mem, hvb_eq⟩ := hbB
    simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and] at hve_mem
    have h_a_in_B₀ : a ∈ B₀ := by
      rw [hB₀_mem]
      use ⟨a, haA.1⟩
      simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hb_eq : b = vb := hvb_eq.symm
      have hab' : (G.induce ({x}ᶜ : Set V)).Adj ⟨a, haA.1⟩ ⟨vb, hvb⟩ := by
        rw [hb_eq] at hab
        change G.Adj a vb
        exact hab
      exact SimpleGraph.Reachable.trans hve_mem hab'.reachable.symm
    exact haA.2 h_a_in_B₀
  · apply connected_induce_insert_of_component_neighbors G x A₀
      (fun C => C ≠ (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨e, he⟩)
    · intro v
      rw [hA₀_mem]
      apply Iff.intro
      · intro ⟨hvx, hvB₀⟩
        refine ⟨hvx, ?_⟩
        intro h
        apply hvB₀
        apply (hB₀_mem v).mpr
        refine ⟨⟨v, hvx⟩, ?_, rfl⟩
        simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ConnectedComponent.eq.mp h.symm
      · intro ⟨hvx, hPC⟩
        refine ⟨hvx, ?_⟩
        intro hvB₀
        rw [hB₀_mem] at hvB₀
        obtain ⟨w, hw_mem, hw_eq⟩ := hvB₀
        simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        have h_mk_eq : (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨e, he⟩ =
            (G.induce ({x}ᶜ : Set V)).connectedComponentMk w :=
          ConnectedComponent.eq.mpr hw_mem
        have hw_eq' : w = (⟨v, hvx⟩ : {v : V // v ≠ x}) := Subtype.ext hw_eq
        rw [hw_eq'] at h_mk_eq
        exact hPC h_mk_eq.symm
    · intro C hC
      obtain ⟨⟨v, hv⟩, hv_rep⟩ := C.exists_rep
      have hvx : v ≠ x := hv
      have hC_eq : C = (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨v, hvx⟩ := by
        rw [← hv_rep]
        rfl
      obtain ⟨z, hzx, hzx_ne, hz_comp⟩ := exists_adj_in_class G hconn hvx
      refine ⟨z, hzx, hzx_ne, ?_⟩
      exact Eq.trans hz_comp.symm hC_eq.symm
  · apply connected_induce_insert_of_component_neighbors G x B₀
      (fun C => C = (G.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨e, he⟩)
    · intro v
      rw [hB₀_mem]
      constructor
      · rintro ⟨⟨w, hw⟩, hw_mem, hw_eq⟩
        simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        have hw_ne : v ≠ x := hw_eq ▸ hw
        refine ⟨hw_ne, ?_⟩
        simp only [← hw_eq]
        exact (ConnectedComponent.eq.mpr hw_mem.symm)
      · rintro ⟨hvx, hPC⟩
        use ⟨v, hvx⟩
        simp only [preB₀, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact (ConnectedComponent.eq.mp hPC).symm
    · intro C hCeq
      rw [hCeq]
      obtain ⟨z, hzx, hzx_ne, hz_comp⟩ := exists_adj_in_class G hconn he
      exact ⟨z, hzx, hzx_ne, hz_comp.symm⟩

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.CandidatePair -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: CandidatePair

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- **P2 (distance-2 candidate).** In a connected `G`, if `x` has a non-neighbour `w ≠ x`, then `x`
has a neighbour `u` which has a neighbour `b` with `¬ G.Adj x b` and `b ≠ x`. (I.e. a vertex `b` at
distance 2 from `x`, with common neighbour `u`.) Proof: the set `{x} ∪ N(x)` is not closed under
adjacency (it omits `w` yet `x` reaches `w`), so some neighbour of `x` has an edge leaving it. -/
theorem exists_dist2_pair (G : SimpleGraph V) (hconn : G.Connected)
    {x w : V} (hwx : w ≠ x) (hxw : ¬ G.Adj x w) :
    ∃ u b, G.Adj x u ∧ G.Adj u b ∧ ¬ G.Adj x b ∧ b ≠ x := by
  classical
  set S : Set V := {y | y = x ∨ G.Adj x y} with hSdef
  have hxS : x ∈ S := Or.inl rfl
  have hwS : w ∉ S := by
    intro hmem; rcases hmem with heq | hadj
    · exact hwx heq
    · exact hxw hadj
  have hnotclosed : ¬ ∀ s ∈ S, ∀ y, G.Adj s y → y ∈ S := by
    intro hcl
    obtain ⟨p⟩ := hconn.preconnected x w
    exact hwS (mem_of_walk_closed G S hcl p hxS)
  push Not at hnotclosed
  obtain ⟨s, hsS, y, hsy, hyS⟩ := hnotclosed
  have hyx : y ≠ x := by rintro rfl; exact hyS (Or.inl rfl)
  have hxy : ¬ G.Adj x y := fun h => hyS (Or.inr h)
  rcases hsS with rfl | hxs
  · exact absurd hsy hxy
  · exact ⟨s, y, hxs, hsy, hxy, hyx⟩

omit [Fintype V] in
/-- G ≠ ⊤ ⇒ some vertex has a non-neighbour (≠ itself). -/
theorem exists_nonneighbor_of_ne_top (G : SimpleGraph V)
    (hne : G ≠ ⊤) : ∃ x w, w ≠ x ∧ ¬ G.Adj x w := by
  classical
  by_contra hcon
  push Not at hcon
  apply hne
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · exact fun h => h.ne
  · intro huv
    exact hcon u v huv.symm

omit [Fintype V] in
/-- **Reduction of the bad-graph lemma to its kernel.** Contrapositive shape: if `G` is connected,
`G ≠ ⊤`, and `G` has no good triple, then every good-triple *candidate* `(v₀,a,b)` has `G−{a,b}`
disconnected. In particular a candidate exists (via `exists_dist2_pair`), so the residual content
is purely: "every distance-2 pair is a 2-cut ⇒ `G` is 2-regular". -/
theorem exists_candidate_of_ne_top (G : SimpleGraph V)
    (hconn : G.Connected) (hne : G ≠ ⊤) :
    ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  classical
  obtain ⟨x, w, hwx, hxw⟩ := exists_nonneighbor_of_ne_top G hne
  obtain ⟨u, b, hxu, hub, hxb, hbx⟩ := exists_dist2_pair G hconn hwx hxw
  exact ⟨u, x, b, hxu.symm, hub, hbx.symm, hxb⟩

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.CutVertex -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: CutVertex

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

/-- `x` is a cut vertex of `G` when deleting it disconnects `G`. -/
def IsCutVertex (G : SimpleGraph V) (x : V) : Prop :=
  ¬ (G.induce ({x}ᶜ : Set V)).Connected

omit [Fintype V] in
/-- A cut vertex with nonempty complement yields two mutually unreachable vertices. -/
theorem exists_unreachable_of_cutVertex (G : SimpleGraph V) (x : V)
    (w : V) (hw : w ≠ x) (hcut : IsCutVertex G x) :
    ∃ (d e : V) (hd : d ≠ x) (he : e ≠ x),
      ¬ (G.induce ({x}ᶜ : Set V)).Reachable ⟨d, hd⟩ ⟨e, he⟩ := by
  classical
  have hwmem : w ∈ ({x}ᶜ : Set V) := by simpa using hw
  have : Nonempty ↥({x}ᶜ : Set V) := ⟨⟨w, hwmem⟩⟩
  have hnp : ¬ (G.induce ({x}ᶜ : Set V)).Preconnected := by
    intro hp
    exact hcut ((SimpleGraph.connected_iff _).mpr ⟨hp, inferInstance⟩)
  simp only [SimpleGraph.Preconnected, not_forall] at hnp
  obtain ⟨u, v, huv⟩ := hnp
  exact ⟨u.val, v.val, u.property, v.property, huv⟩

omit [Fintype V] in
/-- If deleting a set `S` disconnects `G` (and `Sᶜ` is nonempty via
`w ∉ S`), there are two vertices outside `S` that are mutually unreachable in `G − S`. The 2-cut
case `S = {a₀, y}` feeds the endblock analysis of Lovász Case 2. -/
theorem exists_unreachable_of_notConnected (G : SimpleGraph V)
    (S : Set V) (w : V) (hw : w ∉ S)
    (hdis : ¬ (G.induce (Sᶜ : Set V)).Connected) :
    ∃ (d e : V) (hd : d ∉ S) (he : e ∉ S),
      ¬ (G.induce (Sᶜ : Set V)).Reachable ⟨d, hd⟩ ⟨e, he⟩ := by
  classical
  have : Nonempty ↥(Sᶜ : Set V) := ⟨⟨w, hw⟩⟩
  have hnp : ¬ (G.induce (Sᶜ : Set V)).Preconnected := by
    intro hp
    exact hdis ((SimpleGraph.connected_iff _).mpr ⟨hp, inferInstance⟩)
  simp only [SimpleGraph.Preconnected, not_forall] at hnp
  obtain ⟨u, v, huv⟩ := hnp
  exact ⟨u.val, v.val, u.property, v.property, huv⟩

omit [Fintype V] in
/-- **Component touches the cut.** In a connected `G`, for any separating set `S` (nonempty, witness
`s0 ∈ S`) and any `d ∉ S`, the `G−S`-component of `d` contains a vertex adjacent to some cut vertex
`s ∈ S`. (Else that component is closed under all `G`-adjacency, hence unreachable from `S`,
contradicting connectedness.) With `S = {a₀, y}` this says every component of `G−{a₀,y}` touches
`a₀` or `y` — the entry point to Lovász's endblock analysis. -/
theorem class_touches_cut (G : SimpleGraph V) (hconn : G.Connected)
    (S : Set V) {d : V} (hd : d ∉ S) {s0 : V} (hs0 : s0 ∈ S) :
    ∃ (w : ↥(Sᶜ : Set V)) (s : V), s ∈ S ∧ G.Adj w.val s ∧
      (G.induce (Sᶜ : Set V)).connectedComponentMk w =
      (G.induce (Sᶜ : Set V)).connectedComponentMk ⟨d, hd⟩ := by
  classical
  by_contra hcon
  push Not at hcon
  set D := (G.induce (Sᶜ : Set V)).connectedComponentMk ⟨d, hd⟩ with hDdef
  set W : Set V := {v | ∃ hv : v ∈ (Sᶜ : Set V),
      (G.induce (Sᶜ : Set V)).connectedComponentMk ⟨v, hv⟩ = D} with hWdef
  have hdW : d ∈ W := ⟨hd, rfl⟩
  have hs0W : s0 ∉ W := by rintro ⟨hv, _⟩; exact hv hs0
  have hclosed : ∀ w ∈ W, ∀ y, G.Adj w y → y ∈ W := by
    rintro w ⟨hwS, hwD⟩ y hadj
    by_cases hyS : y ∈ S
    · exact absurd hwD (hcon ⟨w, hwS⟩ y hyS hadj)
    · have hyc : y ∈ (Sᶜ : Set V) := hyS
      refine ⟨hyc, ?_⟩
      have hadj' : (G.induce (Sᶜ : Set V)).Adj ⟨w, hwS⟩ ⟨y, hyc⟩ := by
        simpa [SimpleGraph.induce, SimpleGraph.comap] using hadj
      rw [← hwD]
      exact (ConnectedComponent.eq.mpr hadj'.reachable).symm
  obtain ⟨p⟩ := hconn.preconnected d s0
  exact hs0W (mem_of_walk_closed G W hclosed p hdW)

omit [Fintype V] in
/-- **`a₀` reaches every component of `G−{a₀,y}`.** If `G−y` is connected and `a₀ ≠ y`, then for
every `d ∉ {a₀,y}`, `a₀` has a neighbour in `d`'s `G−{a₀,y}`-component. (In `H = G−y`, `a₀` is a
cut vertex and every component of `H−a₀ = G−{a₀,y}` hangs off `a₀`.) This yields the candidate pair
`a,b ∈ N(a₀)` in two distinct components for Lovász Case 2. -/
theorem a0_adj_component (G : SimpleGraph V)
    {a0 y : V} (hay : a0 ≠ y) (hHconn : (G.induce ({y}ᶜ : Set V)).Connected)
    {d : V} (hd : d ∈ (({a0, y} : Set V)ᶜ)) :
    ∃ (z : V) (hz : z ∈ (({a0, y} : Set V)ᶜ)), G.Adj a0 z ∧
      (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ =
      (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨z, hz⟩ := by
  classical
  by_contra hcon
  push Not at hcon
  set D := (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ with hDdef
  set W : Set V := {v | ∃ hv : v ∈ (({a0, y} : Set V)ᶜ),
      (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨v, hv⟩ = D} with hWdef
  have hdy : d ≠ y := fun h => hd (by rw [h]; exact Or.inr rfl)
  have hay' : a0 ≠ y := hay
  set W' : Set ↥({y}ᶜ : Set V) := {v' | v'.val ∈ W} with hW'def
  have hdmem : d ∈ ({y}ᶜ : Set V) := hdy
  have hdW' : (⟨d, hdmem⟩ : ↥({y}ᶜ : Set V)) ∈ W' := ⟨hd, rfl⟩
  have hamem : a0 ∈ ({y}ᶜ : Set V) := hay'
  have haW' : (⟨a0, hamem⟩ : ↥({y}ᶜ : Set V)) ∉ W' := by
    rintro ⟨hv, _⟩
    exact hv (Or.inl rfl)
  have hclosed : ∀ w' ∈ W', ∀ z', (G.induce ({y}ᶜ : Set V)).Adj w' z' → z' ∈ W' := by
    rintro w' ⟨hwS, hwD⟩ z' hadj
    have hadjG : G.Adj w'.val z'.val := by
      simpa [SimpleGraph.induce, SimpleGraph.comap] using hadj
    have hz'y : z'.val ≠ y := z'.property
    by_cases hz'a0 : z'.val = a0
    · -- a0 adjacent to w'.val ∈ D's class ⇒ contradicts hcon
      exfalso
      have : G.Adj a0 w'.val := by rw [← hz'a0]; exact hadjG.symm
      exact (hcon w'.val hwS this) hwD.symm
    · have hz'mem : z'.val ∈ (({a0, y} : Set V)ᶜ) := by
        intro hmem; rcases hmem with h | h
        · exact hz'a0 h
        · exact hz'y h
      refine ⟨hz'mem, ?_⟩
      have hadj' : (G.induce (({a0, y} : Set V)ᶜ)).Adj ⟨w'.val, hwS⟩ ⟨z'.val, hz'mem⟩ := by
        simpa [SimpleGraph.induce, SimpleGraph.comap] using hadjG
      rw [← hwD]
      exact (ConnectedComponent.eq.mpr hadj'.reachable).symm
  obtain ⟨p⟩ := hHconn.preconnected ⟨d, hdmem⟩ ⟨a0, hamem⟩
  exact haW' (mem_of_walk_closed _ W' hclosed p hdW')

omit [Fintype V] in
/-- **Candidate pair for Lovász Case 2.** If `{a₀,y}` is a 2-cut (`G−{a₀,y}` disconnected, witnessed
by `w ∉ {a₀,y}`) and `G−y` is connected, then `a₀` has two neighbours `a,b` in distinct
`G−{a₀,y}`-components — hence `a ≠ b` and `¬ G.Adj a b`. Everything of Lovász Case 2 except
`G−{a,b}` connected (the leaf/non-cut refinement). -/
theorem exists_cut_candidate_pair (G : SimpleGraph V)
    {a0 y : V} (hay : a0 ≠ y)
    (hHy : (G.induce ({y}ᶜ : Set V)).Connected)
    (w : V) (hw : w ∉ ({a0, y} : Set V))
    (hcut : ¬ (G.induce (({a0, y} : Set V)ᶜ)).Connected) :
    ∃ a b, G.Adj a0 a ∧ G.Adj a0 b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  classical
  obtain ⟨d, e, hd, he, huv⟩ := exists_unreachable_of_notConnected G ({a0, y} : Set V) w hw hcut
  obtain ⟨a, ha_mem, hAa, hcomp_a⟩ := a0_adj_component G hay hHy hd
  obtain ⟨b, hb_mem, hAb, hcomp_b⟩ := a0_adj_component G hay hHy he
  have hde : (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ ≠
      (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨e, he⟩ :=
    fun h => huv (ConnectedComponent.eq.mp h)
  have hab_comp : (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha_mem⟩ ≠
      (G.induce (({a0, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb_mem⟩ := by
    rw [← hcomp_a, ← hcomp_b]; exact hde
  refine ⟨a, b, hAa, hAb, ?_, ?_⟩
  · -- a ≠ b
    intro h; apply hab_comp; subst h
    congr 1
  · -- ¬ G.Adj a b
    intro hadj
    apply hab_comp
    have hadj' : (G.induce (({a0, y} : Set V)ᶜ)).Adj ⟨a, ha_mem⟩ ⟨b, hb_mem⟩ := by
      simpa [SimpleGraph.induce, SimpleGraph.comap] using hadj
    exact ConnectedComponent.eq.mpr hadj'.reachable

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.Endblock -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: Endblock

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section
open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Extract the two disequalities from membership in the complement of an unordered pair. -/
private lemma pair_compl_ne {a b x : V} (h : x ∈ (({a, b} : Set V)ᶜ)) : x ≠ a ∧ x ≠ b := by
  classical
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact h

omit [Fintype V] in
private lemma delete_pair_component_misses_an_attachment
    (G : SimpleGraph V)
    {a₀ y a b d : V}
    (ha : a ∈ (({a₀, y} : Set V)ᶜ)) (hb : b ∈ (({a₀, y} : Set V)ᶜ))
    (hcomp : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩)
    (hd : d ∈ (({a, b} : Set V)ᶜ))
    (hda₀ : (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ ≠
      (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk
        ⟨a₀, by simpa using And.intro (pair_compl_ne ha).1.symm (pair_compl_ne hb).1.symm⟩)
    (hdy : (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ ≠
      (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk
        ⟨y, by simpa using And.intro (pair_compl_ne ha).2.symm (pair_compl_ne hb).2.symm⟩) :
    (∀ (z : V) (hz : z ∈ (({a, b} : Set V)ᶜ)),
        (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨z, hz⟩ =
          (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ →
        ¬ G.Adj z a) ∨
    (∀ (z : V) (hz : z ∈ (({a, b} : Set V)ᶜ)),
        (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨z, hz⟩ =
          (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ →
        ¬ G.Adj z b) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨za, hza, hzaD, hzaa⟩ := h.1
  obtain ⟨zb, hzb, hzbD, hzbb⟩ := h.2
  have hzab : (G.induce (({a, b} : Set V)ᶜ)).Reachable ⟨za, hza⟩ ⟨zb, hzb⟩ := by
    apply ConnectedComponent.eq.mp
    exact hzaD.trans hzbD.symm
  obtain ⟨p⟩ := hzab
  have hpavoid : ∀ x ∈ p.support, x.val ∈ (({a₀, y} : Set V)ᶜ) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro hxa₀
      apply hda₀
      rw [← hzaD]
      apply ConnectedComponent.eq.mpr
      have hreach : (G.induce (({a, b} : Set V)ᶜ)).Reachable ⟨za, hza⟩ x := by
        exact ⟨p.takeUntil x hx⟩
      rw [show x =
        ⟨a₀, by simpa using And.intro (pair_compl_ne ha).1.symm (pair_compl_ne hb).1.symm⟩
        from Subtype.ext hxa₀] at hreach
      exact hreach
    · intro hxy
      apply hdy
      rw [← hzaD]
      apply ConnectedComponent.eq.mpr
      have hreach : (G.induce (({a, b} : Set V)ᶜ)).Reachable ⟨za, hza⟩ x := by
        exact ⟨p.takeUntil x hx⟩
      rw [show x = ⟨y, by simpa using And.intro (pair_compl_ne ha).2.symm (pair_compl_ne hb).2.symm⟩
        from Subtype.ext hxy] at hreach
      exact hreach
  let q := (p.map (Embedding.induce (({a, b} : Set V)ᶜ)).toHom).induce
    (({a₀, y} : Set V)ᶜ) (by
      intro x hx
      rw [SimpleGraph.Walk.support_map] at hx
      obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
      exact hpavoid x' hx')
  have hza_mem : za ∈ (({a₀, y} : Set V)ᶜ) := hpavoid ⟨za, hza⟩ p.start_mem_support
  have hzb_mem : zb ∈ (({a₀, y} : Set V)ᶜ) := hpavoid ⟨zb, hzb⟩ p.end_mem_support
  have haa : a ∈ (({a₀, y} : Set V)ᶜ) := ha
  have hbb : b ∈ (({a₀, y} : Set V)ᶜ) := hb
  have haedge : (G.induce (({a₀, y} : Set V)ᶜ)).Adj ⟨a, haa⟩ ⟨za, hza_mem⟩ := by
    simpa using hzaa.symm
  have hbedge : (G.induce (({a₀, y} : Set V)ᶜ)).Adj ⟨zb, hzb_mem⟩ ⟨b, hbb⟩ := by
    simpa using hzbb
  apply hcomp
  apply ConnectedComponent.eq.mpr
  exact haedge.reachable.trans (q.reachable.trans hbedge.reachable)

omit [Fintype V] in
private lemma delete_pair_component_cannot_be_closed_at_attachment
    (G : SimpleGraph V)
    {p q d s : V}
    (hconn : (G.induce ({q}ᶜ : Set V)).Connected)
    (hd : d ∈ (({p, q} : Set V)ᶜ)) (hs : s ∈ (({p, q} : Set V)ᶜ))
    (hds : (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ ≠
      (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨s, hs⟩)
    (hno : ∀ (z : V) (hz : z ∈ (({p, q} : Set V)ᶜ)),
      (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨z, hz⟩ =
        (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ →
      ¬ G.Adj z p) : False := by
  classical
  let D := (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩
  let W : Set ↥({q}ᶜ : Set V) := {z | ∃ hz : z.val ∈ (({p, q} : Set V)ᶜ),
    (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨z.val, hz⟩ = D}
  have hdq : d ∈ ({q}ᶜ : Set V) := by simpa using (pair_compl_ne hd).2
  have hsq : s ∈ ({q}ᶜ : Set V) := by simpa using (pair_compl_ne hs).2
  have hdW : (⟨d, hdq⟩ : ↥({q}ᶜ : Set V)) ∈ W := ⟨hd, rfl⟩
  have hsW : (⟨s, hsq⟩ : ↥({q}ᶜ : Set V)) ∉ W := by
    rintro ⟨hs', hsD⟩
    apply hds
    exact hsD.symm
  have hclosed : ∀ z ∈ W, ∀ x, (G.induce ({q}ᶜ : Set V)).Adj z x → x ∈ W := by
    rintro z ⟨hz, hzD⟩ x hzx
    have hzxG : G.Adj z.val x.val := by simpa using hzx
    by_cases hxp : x.val = p
    · exfalso
      have hzcomp : (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨z.val, hz⟩ =
          (G.induce (({p, q} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ := hzD
      exact hno z.val hz hzcomp (by simpa [hxp] using hzxG)
    · have hxmem : x.val ∈ (({p, q} : Set V)ᶜ) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hxp, x.property⟩
      refine ⟨hxmem, ?_⟩
      rw [← hzD]
      apply ConnectedComponent.eq.mpr
      exact (show (G.induce (({p, q} : Set V)ᶜ)).Adj ⟨z.val, hz⟩ ⟨x.val, hxmem⟩ by
        simpa using hzxG).reachable.symm
  obtain ⟨walk⟩ := hconn.preconnected ⟨d, hdq⟩ ⟨s, hsq⟩
  exact hsW (mem_of_walk_closed _ W hclosed walk hdW)

omit [Fintype V] in
private lemma component_of_delete_pair_contains_separator
    (G : SimpleGraph V)
    (hnocut : ∀ z, (G.induce ({z}ᶜ : Set V)).Connected)
    {a₀ y a b d : V}
    (ha : a ∈ (({a₀, y} : Set V)ᶜ)) (hb : b ∈ (({a₀, y} : Set V)ᶜ))
    (hcomp : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩)
    (hd : d ∈ (({a, b} : Set V)ᶜ)) :
    (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ =
        (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk
          ⟨a₀, by simpa using And.intro (pair_compl_ne ha).1.symm (pair_compl_ne hb).1.symm⟩ ∨
    (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk ⟨d, hd⟩ =
        (G.induce (({a, b} : Set V)ᶜ)).connectedComponentMk
          ⟨y, by simpa using And.intro (pair_compl_ne ha).2.symm (pair_compl_ne hb).2.symm⟩ := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hda₀, hdy⟩ := h
  have hm := delete_pair_component_misses_an_attachment G ha hb hcomp hd hda₀ hdy
  rcases hm with hm | hm
  · -- hm: no vertex in d's component is adjacent to a
    have ha₀_mem : a₀ ∈ (({a, b} : Set V)ᶜ) := by
      simpa using And.intro (pair_compl_ne ha).1.symm (pair_compl_ne hb).1.symm
    exact delete_pair_component_cannot_be_closed_at_attachment G (hnocut b) hd ha₀_mem hda₀ hm
  · -- hm: no vertex in d's component is adjacent to b
    have hy_mem : y ∈ (({a, b} : Set V)ᶜ) := by
      simpa using And.intro (pair_compl_ne ha).2.symm (pair_compl_ne hb).2.symm
    have hcomp' : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩ ≠
        (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩ := hcomp.symm
    have hd' : d ∈ (({b, a} : Set V)ᶜ) := by simpa [Set.pair_comm] using hd
    have hy' : y ∈ (({b, a} : Set V)ᶜ) := by simpa [Set.pair_comm] using hy_mem
    have hset : ({b, a} : Set V) = ({a, b} : Set V) := Set.pair_comm _ _
    have hsetc : ({b, a} : Set V)ᶜ = ({a, b} : Set V)ᶜ := hset.symm ▸ rfl
    have hsetc' : ({a, b} : Set V)ᶜ = ({b, a} : Set V)ᶜ := hsetc.symm
    let φ : G.induce ({b, a} : Set V)ᶜ →g G.induce ({a, b} : Set V)ᶜ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, hsetc'.symm ▸ hx⟩
        map_rel' := by
          intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          exact SimpleGraph.induce_adj.mp hxy }
    let φsymm : G.induce ({a, b} : Set V)ᶜ →g G.induce ({b, a} : Set V)ᶜ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, hsetc' ▸ hx⟩
        map_rel' := by
          intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          exact SimpleGraph.induce_adj.mp hxy }
    have heq_reach : ∀ {u v : V} {hu : u ∈ ({b, a} : Set V)ᶜ} {hv : v ∈ ({b, a} : Set V)ᶜ}
        {hu' : u ∈ ({a, b} : Set V)ᶜ} {hv' : v ∈ ({a, b} : Set V)ᶜ},
        (G.induce (({b, a} : Set V)ᶜ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
        (G.induce (({a, b} : Set V)ᶜ)).Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ := by
      intro u v hu hv hu' hv'
      constructor
      · intro ⟨w⟩
        exact ⟨w.map φ⟩
      · intro ⟨w⟩
        exact ⟨w.map φsymm⟩
    have hdy' : (G.induce (({b, a} : Set V)ᶜ)).connectedComponentMk ⟨d, hd'⟩ ≠
        (G.induce (({b, a} : Set V)ᶜ)).connectedComponentMk ⟨y, hy'⟩ := by
      intro heq
      apply hdy
      have heq_reach : (G.induce (({b, a} : Set V)ᶜ)).Reachable ⟨d, hd'⟩ ⟨y, hy'⟩ :=
        ConnectedComponent.eq.mp heq
      have heq' : (G.induce (({a, b} : Set V)ᶜ)).Reachable ⟨d, hd⟩ ⟨y, hy_mem⟩ :=
        heq_reach.elim fun w => ⟨w.map φ⟩
      exact ConnectedComponent.eq.mpr heq'
    have hm' : ∀ (z : V) (hz : z ∈ (({b, a} : Set V)ᶜ)),
        (G.induce (({b, a} : Set V)ᶜ)).connectedComponentMk ⟨z, hz⟩ =
          (G.induce (({b, a} : Set V)ᶜ)).connectedComponentMk ⟨d, hd'⟩ → ¬G.Adj z b := by
      intro z hz heq
      have hz' : z ∈ (({a, b} : Set V)ᶜ) := by simpa [Set.pair_comm] using hz
      apply hm z hz'
      have hr := ConnectedComponent.eq.mp heq
      have hr' : (G.induce (({a, b} : Set V)ᶜ)).Reachable ⟨z, hz'⟩ ⟨d, hd⟩ :=
        heq_reach.mp hr
      exact ConnectedComponent.eq.mpr hr'
    exact delete_pair_component_cannot_be_closed_at_attachment G
      (p := b) (q := a) (d := d) (s := y) (hnocut a) hd' hy' hdy' hm'

omit [Fintype V] in
/-- The prefix ending at the earlier neighbour avoids the later neighbour. -/
private lemma reachable_avoiding_later_neighbor [DecidableEq V] (G : SimpleGraph V)
    {x y a r b : V} (hxa : G.Adj x a) (hxr : G.Adj x r) (har : a ≠ r)
    (hry : r ≠ y) (hab : a ≠ b) (hrb : r ≠ b) (hxb : x ≠ b) (hyb : y ≠ b)
    (w : (G.induce ({b}ᶜ : Set V)).Walk ⟨y, hyb⟩ ⟨x, hxb⟩)
    (ham : (⟨a, hab⟩ : ↥({b}ᶜ : Set V)) ∈ w.support)
    (hrm : (⟨r, hrb⟩ : ↥({b}ᶜ : Set V)) ∈ w.support)
    (hord : (w.takeUntil ⟨a, hab⟩ ham).length < (w.takeUntil ⟨r, hrb⟩ hrm).length) :
    (G.induce (({r, b} : Set V)ᶜ)).Reachable
      ⟨x, by simp [hxr.ne, hxb]⟩ ⟨y, by simp [hry.symm, hyb]⟩ := by
  classical
  let hprefix := w.takeUntil ⟨a, hab⟩ ham
  have hprefix_avoid_r : ∀ z ∈ hprefix.support, z.val ≠ r := by
    intro z hz hzr
    have hz_eq : z = (⟨r, hrb⟩ : ↥({b}ᶜ : Set V)) := Subtype.ext hzr
    subst z
    have hle : ((w.takeUntil ⟨a, hab⟩ ham).takeUntil ⟨r, hrb⟩
        (show ⟨r, hrb⟩ ∈ (w.takeUntil ⟨a, hab⟩ ham).support by
          simpa only [hprefix] using hz)).length ≤
        (w.takeUntil ⟨a, hab⟩ ham).length :=
      SimpleGraph.Walk.length_takeUntil_le_length _ _
    rw [w.takeUntil_takeUntil ham] at hle
    exact (Nat.not_lt_of_ge hle) hord
  have hp_mem : ∀ z ∈ hprefix.support, z.val ∈ (({r, b} : Set V)ᶜ) := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hprefix_avoid_r z hz, z.property⟩
  let pg := hprefix.map (Embedding.induce ({b}ᶜ : Set V)).toHom
  let pi := pg.induce (({r, b} : Set V)ᶜ) (by
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
    exact hp_mem z' hz')
  have hxa' : (G.induce (({r, b} : Set V)ᶜ)).Adj
      ⟨x, by simp [hxr.ne, hxb]⟩ ⟨a, by simp [har, hab]⟩ := by
    simpa using hxa
  exact hxa'.reachable.trans ⟨pi.reverse⟩

omit [Fintype V] in
private lemma parallel_neighbors_not_both_separating
    (G : SimpleGraph V)
    {x y a r b : V}
    (hconn : (G.induce ({b}ᶜ : Set V)).Connected)
    (hxa : G.Adj x a) (hxr : G.Adj x r) (har : a ≠ r)
    (hay : a ≠ y) (hry : r ≠ y)
    (hab : a ≠ b) (hrb : r ≠ b) (hxb : x ≠ b) (hyb : y ≠ b)
 :
    (G.induce (({a, b} : Set V)ᶜ)).Reachable
      ⟨x, by simp [hxa.ne, hxb]⟩ ⟨y, by simp [hay.symm, hyb]⟩ ∨
    (G.induce (({r, b} : Set V)ᶜ)).Reachable
      ⟨x, by simp [hxr.ne, hxb]⟩ ⟨y, by simp [hry.symm, hyb]⟩ := by
  classical
  let X : ↥({b}ᶜ : Set V) := ⟨x, hxb⟩
  let Y : ↥({b}ᶜ : Set V) := ⟨y, hyb⟩
  obtain ⟨w₀⟩ := hconn.preconnected Y X
  let wp := w₀.toPath
  let w : (G.induce ({b}ᶜ : Set V)).Walk Y X := wp
  let : BEq ↥({b}ᶜ : Set V) := instBEqOfDecidableEq
  have hnodup : w.support.Nodup := wp.nodup_support
  by_cases ham : (⟨a, hab⟩ : ↥({b}ᶜ : Set V)) ∈ w.support
  · by_cases hrm : (⟨r, hrb⟩ : ↥({b}ᶜ : Set V)) ∈ w.support
    · by_cases hord : w.support.idxOf ⟨a, hab⟩ < w.support.idxOf ⟨r, hrb⟩
      · right
        exact reachable_avoiding_later_neighbor G hxa hxr har hry hab hrb hxb hyb w ham hrm
          (by simpa only [w.length_takeUntil ham, w.length_takeUntil hrm] using hord)
      · left
        have hord' : w.support.idxOf ⟨r, hrb⟩ < w.support.idxOf ⟨a, hab⟩ := by
          have hne : w.support.idxOf ⟨r, hrb⟩ ≠ w.support.idxOf ⟨a, hab⟩ := by
            intro heq
            have := (List.idxOf_inj hrm).mp heq
            exact har (Subtype.ext_iff.mp this).symm
          omega
        exact reachable_avoiding_later_neighbor G hxr hxa har.symm hay hrb hab hxb hyb
          w hrm ham (by simpa only [w.length_takeUntil hrm, w.length_takeUntil ham] using hord')
    · right
      have havoidr : ∀ z ∈ w.support, z.val ∈ (({r, b} : Set V)ᶜ) := by
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun hzr => by
          apply hrm
          simpa [show z = (⟨r, hrb⟩ : ↥({b}ᶜ : Set V)) from Subtype.ext hzr] using hz,
          z.property⟩
      exact ⟨(w.map (Embedding.induce ({b}ᶜ : Set V)).toHom).induce (({r, b} : Set V)ᶜ)
        (by intro z hz; rw [SimpleGraph.Walk.support_map] at hz
            obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
            exact havoidr z' hz') |>.reverse⟩
  · left
    have havida : ∀ z ∈ w.support, z.val ∈ (({a, b} : Set V)ᶜ) := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun hza => by
        apply ham
        simpa [show z = (⟨a, hab⟩ : ↥({b}ᶜ : Set V)) from Subtype.ext hza] using hz,
        z.property⟩
    exact ⟨(w.map (Embedding.induce ({b}ᶜ : Set V)).toHom).induce (({a, b} : Set V)ᶜ)
      (by intro z hz; rw [SimpleGraph.Walk.support_map] at hz
          obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
          exact havida z' hz') |>.reverse⟩

omit [Fintype V] in
private lemma connected_delete_pair_of_separator_reachable
    (G : SimpleGraph V)
    (hnocut : ∀ z, (G.induce ({z}ᶜ : Set V)).Connected)
    {a₀ y p q : V}
    (hp : p ∈ (({a₀, y} : Set V)ᶜ)) (hq : q ∈ (({a₀, y} : Set V)ᶜ))
    (hcomp : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨p, hp⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨q, hq⟩)
    (hreach : (G.induce (({p, q} : Set V)ᶜ)).Reachable
      ⟨a₀, by simpa using And.intro (pair_compl_ne hp).1.symm (pair_compl_ne hq).1.symm⟩
      ⟨y, by simpa using And.intro (pair_compl_ne hp).2.symm (pair_compl_ne hq).2.symm⟩) :
    (G.induce (({p, q} : Set V)ᶜ)).Connected := by
  classical
  have : Nonempty ↥(({p, q} : Set V)ᶜ) :=
    ⟨⟨a₀, by simpa using And.intro (pair_compl_ne hp).1.symm (pair_compl_ne hq).1.symm⟩⟩
  apply SimpleGraph.Connected.mk
  intro u v
  have hu := component_of_delete_pair_contains_separator G hnocut hp hq hcomp u.property
  have hv := component_of_delete_pair_contains_separator G hnocut hp hq hcomp v.property
  rcases hu with hua | huy <;> rcases hv with hva | hvy
  · exact (ConnectedComponent.eq.mp hua).trans (ConnectedComponent.eq.mp hva).symm
  · exact ((ConnectedComponent.eq.mp hua).trans hreach).trans (ConnectedComponent.eq.mp hvy).symm
  · exact ((ConnectedComponent.eq.mp huy).trans hreach.symm).trans
      (ConnectedComponent.eq.mp hva).symm
  · exact (ConnectedComponent.eq.mp huy).trans (ConnectedComponent.eq.mp hvy).symm

omit [Fintype V] in
private lemma one_of_two_cross_pairs_connected
    (G : SimpleGraph V)
    (hnocut : ∀ z, (G.induce ({z}ᶜ : Set V)).Connected)
    {a₀ y a r b : V}
    (ha : a ∈ (({a₀, y} : Set V)ᶜ)) (hr : r ∈ (({a₀, y} : Set V)ᶜ))
    (hb : b ∈ (({a₀, y} : Set V)ᶜ)) (har_ne : a ≠ r)
    (hAa : G.Adj a₀ a) (hAr : G.Adj a₀ r) (hAb : G.Adj a₀ b)
    (hN : ∀ z, G.Adj a₀ z → z = a ∨ z = r ∨ z = b)
    (hab : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩)
    (hrbcomp : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨r, hr⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩) :
    (G.induce (({a, b} : Set V)ᶜ)).Connected ∨
      (G.induce (({r, b} : Set V)ᶜ)).Connected := by
  classical
  have hab_ne : a ≠ b := by
    intro e
    apply hab
    subst b
    rfl
  have hrb_ne : r ≠ b := by
    intro e
    apply hrbcomp
    subst b
    rfl
  have har_ne' : a ≠ r := har_ne
  have hxb : a₀ ≠ b := hAb.ne
  have hyb : y ≠ b := (pair_compl_ne hb).2.symm
  rcases parallel_neighbors_not_both_separating G (hnocut b) hAa hAr har_ne'
      (pair_compl_ne ha).2 (pair_compl_ne hr).2 hab_ne hrb_ne hxb hyb with hreach | hreach
  · left
    exact connected_delete_pair_of_separator_reachable G hnocut ha hb hab hreach
  · right
    exact connected_delete_pair_of_separator_reachable G hnocut hr hb hrbcomp hreach

omit [Fintype V] in
private lemma component_eq_of_adj_in_induce
    (G : SimpleGraph V) {S : Set V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
    (G.induce S).connectedComponentMk ⟨x, hx⟩ =
      (G.induce S).connectedComponentMk ⟨y, hy⟩ := by
  classical
  apply ConnectedComponent.eq.mpr
  exact (show (G.induce S).Adj ⟨x, hx⟩ ⟨y, hy⟩ by simpa using hxy).reachable

private lemma good_pair_at_separator
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {a₀ y a b : V} (hdeg : G.degree a₀ = 3)
    (hnocut : ∀ z, (G.induce ({z}ᶜ : Set V)).Connected)
    (ha : a ∈ (({a₀, y} : Set V)ᶜ)) (hb : b ∈ (({a₀, y} : Set V)ᶜ))
    (hAa : G.Adj a₀ a) (hAb : G.Adj a₀ b)
    (hcomp : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩) :
    ∃ p q : V, G.Adj a₀ p ∧ G.Adj a₀ q ∧ p ≠ q ∧ ¬ G.Adj p q ∧
      (G.induce (({p, q} : Set V)ᶜ)).Connected := by
  classical
  have hcard : (G.neighborFinset a₀).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hdeg]
  have haN : a ∈ G.neighborFinset a₀ := by simpa using hAa
  have hbN : b ∈ G.neighborFinset a₀ := by simpa using hAb
  have hab_ne : a ≠ b := by
    intro e
    apply hcomp
    subst b
    rfl
  obtain ⟨r, hrN, hra, hrb, hNset⟩ : ∃ r, r ∈ G.neighborFinset a₀ ∧ r ≠ a ∧ r ≠ b ∧
      G.neighborFinset a₀ = {a, b, r} := by
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset a₀ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact haN
      · rw [Finset.mem_singleton] at hz'; subst hz'; exact hbN
    have hcard_diff : (G.neighborFinset a₀ \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hab_ne]
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard_diff
    have hrmem_diff : r ∈ G.neighborFinset a₀ \ {a, b} := by
      rw [hr_eq]; exact Finset.mem_singleton_self r
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hrmem_diff
    obtain ⟨hrN, hrab⟩ := hrmem_diff
    push Not at hrab
    refine ⟨r, hrN, hrab.1, hrab.2, ?_⟩
    have hcard_abr : ({a, b, r} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hab_ne, fun h => hrab.1 h.symm⟩),
          Finset.card_insert_of_notMem (by
            simp only [Finset.mem_singleton]; exact fun h => hrab.2 h.symm),
          Finset.card_singleton]
    have habr_sub : ({a, b, r} : Finset V) ⊆ G.neighborFinset a₀ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact haN
      · exact hbN
      · exact hrN
    exact (Finset.eq_of_subset_of_card_le habr_sub (by rw [hcard, hcard_abr])).symm
  have hAr : G.Adj a₀ r := by simpa using hrN
  by_cases hry_eq : r = y
  · subst r
    have hAy : G.Adj a₀ y := hAr
    have hreach : (G.induce (({a, b} : Set V)ᶜ)).Reachable
        ⟨a₀, by simpa using (And.intro (pair_compl_ne ha).1.symm
          (pair_compl_ne hb).1.symm)⟩
        ⟨y, by simpa using (And.intro (pair_compl_ne ha).2.symm
          (pair_compl_ne hb).2.symm)⟩ := by
      apply SimpleGraph.Adj.reachable
      simpa using hAy
    have hc := connected_delete_pair_of_separator_reachable G hnocut ha hb hcomp hreach
    have hnon : ¬ G.Adj a b := by
      intro e
      apply hcomp
      exact component_eq_of_adj_in_induce G ha hb e
    exact ⟨a, b, hAa, hAb, hab_ne, hnon, hc⟩
  · have hrmem : r ∈ (({a₀, y} : Set V)ᶜ) := by
      simpa using And.intro hAr.ne' hry_eq
    have hN : ∀ z, G.Adj a₀ z → z = a ∨ z = b ∨ z = r := by
      intro z hz
      have : z ∈ G.neighborFinset a₀ := by simpa using hz
      rw [hNset] at this
      simpa using this
    let Ca := (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩
    let Cb := (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩
    let Cr := (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨r, hrmem⟩
    by_cases hraComp : Ca = Cr
    · have hrb_ne_comp : Cr ≠ Cb := by
        intro h
        apply hcomp
        change Ca = Cb
        exact hraComp.trans h
      rcases one_of_two_cross_pairs_connected G hnocut ha hrmem hb hra.symm
          hAa hAr hAb (by intro z hz; rcases hN z hz with h | h | h <;> simp_all)
          hcomp hrb_ne_comp with hc | hc
      · have hnon : ¬ G.Adj a b := by
          intro e
          apply hcomp
          exact component_eq_of_adj_in_induce G ha hb e
        exact ⟨a, b, hAa, hAb, hab_ne, hnon, hc⟩
      · have hnon : ¬ G.Adj r b := by
          intro e
          apply hrb_ne_comp
          exact component_eq_of_adj_in_induce G hrmem hb e
        exact ⟨r, b, hAr, hAb, hrb, hnon, hc⟩
    · by_cases hrbComp : Cr = Cb
      · have hba : Cb ≠ Ca := by
          intro h
          exact hcomp h.symm
        have hra_ne : Cr ≠ Ca := by
          intro h
          exact hraComp h.symm
        rcases one_of_two_cross_pairs_connected G hnocut hb hrmem ha hrb.symm
            hAb hAr hAa (by intro z hz; rcases hN z hz with h | h | h <;> simp_all)
            hba hra_ne with hc | hc
        · have hnon : ¬ G.Adj b a := by
            intro e
            apply hcomp
            exact component_eq_of_adj_in_induce G ha hb e.symm
          exact ⟨b, a, hAb, hAa, hab_ne.symm, hnon, by simpa [Set.pair_comm] using hc⟩
        · have hnon : ¬ G.Adj r a := by
            intro e
            apply hraComp
            exact (component_eq_of_adj_in_induce G hrmem ha e).symm
          exact ⟨r, a, hAr, hAa, hra, hnon, hc⟩
      · have hbr : Cb ≠ Cr := fun h => hrbComp h.symm
        rcases one_of_two_cross_pairs_connected G hnocut ha hb hrmem hab_ne
            hAa hAb hAr (by intro z hz; rcases hN z hz with h | h | h <;> simp_all)
            hraComp hbr with hc | hc
        · have hnon : ¬ G.Adj a r := by
            intro e
            apply hraComp
            exact component_eq_of_adj_in_induce G ha hrmem e
          exact ⟨a, r, hAa, hAr, hra.symm, hnon, hc⟩
        · have hnon : ¬ G.Adj b r := by
            intro e
            apply hrbComp
            exact (component_eq_of_adj_in_induce G hb hrmem e).symm
          exact ⟨b, r, hAb, hAr, hrb.symm, hnon, hc⟩

/-- Lovász's endblock case: in a cubic graph with no cut vertex, if some pair `{a₀,y}`
separates the graph, an end component supplies a good triple. -/
theorem good_triple_of_two_cut
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3)
    (hnocut : ∀ z, (G.induce ({z}ᶜ : Set V)).Connected)
    (a₀ y w : V) (hay : a₀ ≠ y) (hw : w ∉ ({a₀, y} : Set V))
    (hcut : ¬ (G.induce (({a₀, y} : Set V)ᶜ)).Connected) :
    ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce (({a, b} : Set V)ᶜ)).Connected := by
  classical
  obtain ⟨d, e, hd, he, hde⟩ :=
    exists_unreachable_of_notConnected G ({a₀, y} : Set V) w hw hcut
  obtain ⟨a, ha, hAa, hda⟩ := a0_adj_component G hay (hnocut y) hd
  obtain ⟨b, hb, hAb, heb⟩ := a0_adj_component G hay (hnocut y) he
  have hcomp : (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨a, ha⟩ ≠
      (G.induce (({a₀, y} : Set V)ᶜ)).connectedComponentMk ⟨b, hb⟩ := by
    intro hab
    apply hde
    apply ConnectedComponent.eq.mp
    rw [hda, heb]
    exact hab
  obtain ⟨p, q, hAap, hAaq, hpq, hnpq, hconn'⟩ :=
    good_pair_at_separator G (hreg a₀) hnocut ha hb hAa hAb hcomp
  exact ⟨a₀, p, q, hAap, hAaq, hpq, hnpq, hconn'⟩

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.K4Free -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: K4Free

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

/-- In a K₄-free graph, a degree-3 vertex has two non-adjacent neighbours. -/
theorem exists_nonadj_pair_of_cubic_K4free (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK4 : G.CliqueFree 4) {v₀ : V} (hdeg : G.degree v₀ = 3) :
    ∃ a b, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  classical
  have hcard : (G.neighborFinset v₀).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ w ∈ G.neighborFinset v₀, G.Adj v₀ w := fun w hw => by
    rw [mem_neighborFinset] at hw
    exact hw
  have ha : G.Adj v₀ a := hmem a (by rw [hset]; exact Finset.mem_insert_self _ _)
  have hb : G.Adj v₀ b := hmem b (by rw [hset]; simp)
  have hc : G.Adj v₀ c := hmem c (by rw [hset]; simp)
  by_contra hcon
  push Not at hcon
  have hnab : G.Adj a b := hcon a b ha hb hab
  have hnac : G.Adj a c := hcon a c ha hc hac
  have hnbc : G.Adj b c := hcon b c hb hc hbc
  have hv0a : v₀ ≠ a := ha.ne
  have hv0b : v₀ ≠ b := hb.ne
  have hv0c : v₀ ≠ c := hc.ne
  refine hK4 {v₀, a, b, c} ?_
  refine ⟨?_, ?_⟩
  · intro y hy z hz hyz
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
      Set.mem_singleton_iff] at hy hz
    rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hyz
        | assumption
        | (exact ha.symm) | (exact hb.symm) | (exact hc.symm)
        | (exact hnab.symm) | (exact hnac.symm) | (exact hnbc.symm)
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hac, hab]
    · simp [hv0a, hv0b, hv0c]

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.NoCutTriple -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# A good triple in a cubic graph without cut vertices

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section
open SimpleGraph Finset

namespace BrooksSubcubic

theorem cubic_good_triple_of_no_cut {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    (hK4 : G.CliqueFree 4)
    (hnocut : ∀ x : V, (G.induce ({x}ᶜ : Set V)).Connected) :
    ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce (({a, b} : Set V)ᶜ)).Connected := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨a₀, b₀, hva, hvb, hab, hnab⟩ :=
    BrooksSubcubic.exists_nonadj_pair_of_cubic_K4free G hK4 (hreg v)
  obtain ⟨u, b, hua, hub, hnab', hba⟩ :=
    BrooksSubcubic.exists_dist2_pair G hconn hab.symm hnab
  by_cases hall : ∀ y, y ≠ a₀ → (G.induce (({a₀, y} : Set V)ᶜ)).Connected
  · exact ⟨u, a₀, b, hua.symm, hub, hba.symm, hnab', hall b hba⟩
  · push Not at hall
    obtain ⟨y, hay, hcut⟩ := hall
    by_cases hb0y : b₀ = y
    · have hvay : v ∉ ({a₀, y} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hva.ne, fun hvy => hvb.ne (hvy.trans hb0y.symm)⟩
      exact BrooksSubcubic.good_triple_of_two_cut G hreg hnocut a₀ y v hay.symm hvay hcut
    · have hb0ay : b₀ ∉ ({a₀, y} : Set V) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hab.symm, hb0y⟩
      exact BrooksSubcubic.good_triple_of_two_cut G hreg hnocut a₀ y b₀ hay.symm hb0ay hcut
end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.GoodTriple -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: GoodTriple

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section
open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A bad induced path can be moved across its first endpoint: deleting its endpoints gives
a 2-cut, and `exists_cut_candidate_pair` supplies a new induced path centred at that endpoint. -/
theorem next_cut_candidate
    (G : SimpleGraph V)
    (hdel : ∀ x, (G.induce ({x}ᶜ : Set V)).Connected)
    (v a b : V) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (hcut : ¬ (G.induce (({a, b} : Set V)ᶜ)).Connected) :
    ∃ c d, G.Adj a c ∧ G.Adj a d ∧ c ≠ d ∧ ¬ G.Adj c d := by
  classical
  have hvab : v ∉ ({a, b} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hva.ne, hvb.ne⟩
  exact exists_cut_candidate_pair G hab (hdel b) v hvab hcut

/-- Contrapositive form of the Lovász lemma specialized to cubic K₄-free graphs. -/
theorem good_triple_of_all_vertex_deletions_connected
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3) (hK4 : G.CliqueFree 4)
    (hdel : ∀ x, (G.induce ({x}ᶜ : Set V)).Connected) :
    ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce (({a, b} : Set V)ᶜ)).Connected :=
  cubic_good_triple_of_no_cut G hconn hreg hK4 hdel

/-- **Lovász cut-existence step.** A connected cubic K₄-free graph with no good triple
has a cut vertex, presented directly by two unreachable vertices after deletion. -/
theorem cut_witness_of_no_good_triple
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3) (hK4 : G.CliqueFree 4)
    (hng : ¬ ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce (({a, b} : Set V)ᶜ)).Connected) :
    ∃ (x d e : V) (hd : d ≠ x) (he : e ≠ x),
      ¬ (G.induce ({x}ᶜ : Set V)).Reachable ⟨d, hd⟩ ⟨e, he⟩ := by
  classical
  have hcut : ∃ x, ¬ (G.induce ({x}ᶜ : Set V)).Connected := by
    by_contra h
    push Not at h
    exact hng (good_triple_of_all_vertex_deletions_connected G hconn hreg hK4 h)
  obtain ⟨x, hx⟩ := hcut
  obtain ⟨a, b, hxa, hxb, hab, hnab⟩ :=
    exists_nonadj_pair_of_cubic_K4free G hK4 (hreg x)
  obtain ⟨d, e, hd, he, hde⟩ := exists_unreachable_of_cutVertex G x a hxa.ne' hx
  exact ⟨x, d, e, hd, he, hde⟩

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.CubicColouring -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: CubicColouring

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` with all edges incident to `v₀` removed (same vertex set). -/
def deleteStar (G : SimpleGraph V) (v₀ : V) : SimpleGraph V :=
  G.deleteIncidenceSet v₀

omit [Fintype V] [DecidableEq V] in
/-- Adjacency in the graph with the edges at v₀ removed. -/
theorem deleteStar_adj (G : SimpleGraph V) (v₀ x y : V) :
    (deleteStar G v₀).Adj x y ↔ G.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀ :=
  SimpleGraph.deleteIncidenceSet_adj

omit [Fintype V] in
instance (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    DecidableRel (deleteStar G v₀).Adj := fun x y =>
  decidable_of_iff (G.Adj x y ∧ x ≠ v₀ ∧ y ≠ v₀) (deleteStar_adj G v₀ x y).symm

/-- Neighbours of `x ≠ v₀` in `deleteStar G v₀` are exactly `N_G(x)` with `v₀` erased. -/
theorem deleteStar_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ x : V)
    (hx : x ≠ v₀) :
    (deleteStar G v₀).neighborFinset x = (G.neighborFinset x).erase v₀ := by
  classical
  ext w
  simp only [SimpleGraph.mem_neighborFinset, deleteStar_adj, Finset.mem_erase]
  constructor
  · rintro ⟨hadj, _, hw⟩; exact ⟨hw, hadj⟩
  · rintro ⟨hw, hadj⟩; exact ⟨hadj, hx, hw⟩

/-- **A2 (rank from a descent function).** Given `v₀` with non-adjacent neighbours `a,b`, a
3-regular `G`, and a level function `lvl` (think: BFS distance in `G−{a,b}` from `v₀`) with
`lvl x < |V|` and the descent property (every non-`v₀` non-neighbour of `v₀`, other than `a,b`,
has a `G`-neighbour `≠ v₀,a,b` of strictly smaller level), there is an injective `rank` giving
the `deleteStar G v₀` greedy conditions with `a,b` as sinks. This is the crux-INDEPENDENT
mechanical core of the Lovász ordering; producing `lvl` from 2-connectivity is the (A1) kernel. -/
theorem exists_brooks_rank_of_descent (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ a b : V)
    (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (hva : G.Adj v₀ a) (hvb : G.Adj v₀ b)
    (hreg : ∀ v, G.degree v = 3)
    (lvl : V → ℕ) (hlvl_lt : ∀ x, lvl x < Fintype.card V)
    (hdesc : ∀ u, u ≠ v₀ → u ≠ a → u ≠ b → ¬ G.Adj v₀ u →
        ∃ w, G.Adj u w ∧ w ≠ v₀ ∧ w ≠ a ∧ w ≠ b ∧ lvl w < lvl u) :
    ∃ rank : V → ℕ, Function.Injective rank ∧
      (∀ u, (((deleteStar G v₀).neighborFinset u).filter fun w => rank w < rank u).card < 3) ∧
      (((deleteStar G v₀).neighborFinset a).filter fun w => rank w < rank a).card = 0 ∧
      (((deleteStar G v₀).neighborFinset b).filter fun w => rank w < rank b).card = 0 := by
  classical
  set N := Fintype.card V with hN
  set e : V → ℕ := fun x => (Fintype.equivFin V x : ℕ) with he
  have he_lt : ∀ x, e x < N := fun x => (Fintype.equivFin V x).isLt
  have he_inj : Function.Injective e := by
    intro x y hxy
    exact (Fintype.equivFin V).injective (Fin.val_injective hxy)
  have hv0a : v₀ ≠ a := hva.ne
  have hv0b : v₀ ≠ b := hvb.ne
  set rank : V → ℕ := fun x =>
    if x = a then 0 else if x = b then 1 else N * (N - lvl x) + e x with hrank
  have hra : rank a = 0 := by simp [hrank]
  have hrb : rank b = 1 := by simp [hrank, hab.symm]
  have hrf : ∀ x, x ≠ a → x ≠ b → rank x = N * (N - lvl x) + e x := by
    intro x hxa hxb; simp [hrank, hxa, hxb]
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hrf_ge : ∀ x, x ≠ a → x ≠ b → N ≤ rank x := by
    intro x hxa hxb
    rw [hrf x hxa hxb]
    have h1 : 1 ≤ N - lvl x := by have := hlvl_lt x; omega
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * (N - lvl x) := by gcongr
      _ ≤ N * (N - lvl x) + e x := Nat.le_add_right _ _
  have hmod : ∀ x, x ≠ a → x ≠ b → rank x % N = e x := by
    intro x hxa hxb
    rw [hrf x hxa hxb, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (he_lt x)
  have hN2 : 2 ≤ N := by
    have h := Finset.card_le_univ ({a, b} : Finset V)
    rw [Finset.card_pair hab] at h
    exact h
  have hinj : Function.Injective rank := by
    intro x y hxy
    by_cases hxa : x = a
    · by_cases hya : y = a
      · rw [hxa, hya]
      · by_cases hyb : y = b
        · rw [hxa, hra, hyb, hrb] at hxy; exact absurd hxy (by norm_num)
        · have := hrf_ge y hya hyb; rw [hxa, hra] at hxy; omega
    · by_cases hxb : x = b
      · by_cases hya : y = a
        · rw [hxb, hrb, hya, hra] at hxy; exact absurd hxy (by norm_num)
        · by_cases hyb : y = b
          · rw [hxb, hyb]
          · have := hrf_ge y hya hyb; rw [hxb, hrb] at hxy; omega
      · by_cases hya : y = a
        · have := hrf_ge x hxa hxb; rw [hya, hra] at hxy; omega
        · by_cases hyb : y = b
          · have := hrf_ge x hxa hxb; rw [hyb, hrb] at hxy; omega
          · have hex : rank x % N = e x := hmod x hxa hxb
            have hey : rank y % N = e y := hmod y hya hyb
            rw [hxy] at hex
            exact he_inj (hex.symm.trans hey)
  have hbcard : ((deleteStar G v₀).neighborFinset b).filter (fun w => rank w < rank b) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro w hw
    rw [SimpleGraph.mem_neighborFinset, deleteStar_adj] at hw
    have hwa : w ≠ a := by rintro rfl; exact hnadj hw.1.symm
    rw [hrb]; intro hlt
    by_cases hwb : w = b
    · rw [hwb, hrb] at hlt; omega
    · have := hrf_ge w hwa hwb; omega
  have hacard : ((deleteStar G v₀).neighborFinset a).filter (fun w => rank w < rank a) = ∅ := by
    rw [hra]; apply Finset.filter_false_of_mem; intro w _; omega
  refine ⟨rank, hinj, ?_, ?_, ?_⟩
  · intro u
    by_cases hua : u = a
    · rw [hua, hacard]; simp
    · by_cases hub : u = b
      · rw [hub, hbcard]; simp
      · by_cases huv : u = v₀
        · rw [huv]
          have hemp : (deleteStar G v₀).neighborFinset v₀ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            rw [SimpleGraph.mem_neighborFinset, deleteStar_adj] at hw; exact hw.2.1 rfl
          rw [hemp]; simp
        · rw [deleteStar_neighborFinset G v₀ u huv]
          by_cases hun : G.Adj v₀ u
          · have hmem : v₀ ∈ G.neighborFinset u := by
              rw [SimpleGraph.mem_neighborFinset]; exact hun.symm
            have hcard : ((G.neighborFinset u).erase v₀).card = 2 := by
              rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree, hreg u]
            calc (((G.neighborFinset u).erase v₀).filter (fun w => rank w < rank u)).card
                ≤ ((G.neighborFinset u).erase v₀).card := Finset.card_filter_le _ _
              _ = 2 := hcard
              _ < 3 := by norm_num
          · obtain ⟨w, hadj, hwv, hwa, hwb, hlt⟩ := hdesc u huv hua hub hun
            have hwmem : w ∈ (G.neighborFinset u).erase v₀ := by
              rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hwv, hadj⟩
            have hru : rank u = N * (N - lvl u) + e u := hrf u hua hub
            have hrw : rank w = N * (N - lvl w) + e w := hrf w hwa hwb
            have hgt : rank u < rank w := by
              rw [hru, hrw]
              have hstep : (N - lvl u) + 1 ≤ N - lvl w := by have := hlvl_lt u; omega
              calc N * (N - lvl u) + e u
                  < N * (N - lvl u) + N := by have := he_lt u; omega
                _ = N * ((N - lvl u) + 1) := by ring
                _ ≤ N * (N - lvl w) := by gcongr
                _ ≤ N * (N - lvl w) + e w := Nat.le_add_right _ _
            have hwnot : w ∉ ((G.neighborFinset u).erase v₀).filter (fun z => rank z < rank u) := by
              rw [Finset.mem_filter]; rintro ⟨_, hlt2⟩; omega
            have hsub : ((G.neighborFinset u).erase v₀).filter (fun z => rank z < rank u)
                ⊆ ((G.neighborFinset u).erase v₀).erase w := by
              intro z hz
              rw [Finset.mem_erase]
              refine ⟨?_, (Finset.mem_filter.mp hz).1⟩
              rintro rfl; exact hwnot hz
            have hnotmem : v₀ ∉ G.neighborFinset u := by
              rw [SimpleGraph.mem_neighborFinset]; exact fun h => hun h.symm
            have hcard3 : ((G.neighborFinset u).erase v₀).card = 3 := by
              rw [Finset.erase_eq_of_notMem hnotmem, G.card_neighborFinset_eq_degree, hreg u]
            calc (((G.neighborFinset u).erase v₀).filter (fun z => rank z < rank u)).card
                ≤ (((G.neighborFinset u).erase v₀).erase w).card := Finset.card_le_card hsub
              _ = ((G.neighborFinset u).erase v₀).card - 1 := Finset.card_erase_of_mem hwmem
              _ = 2 := by rw [hcard3]
              _ < 3 := by norm_num
  · rw [hacard]; simp
  · rw [hbcard]; simp

omit [DecidableEq V] in
/-- **A1 completion: good triple ⇒ 3-colourable.** If `v₀` has non-adjacent neighbours `a,b`
with `G−{a,b}` (the induced subgraph on `{a,b}ᶜ`) connected, then `G` is 3-colourable: BFS from
`v₀` in `G−{a,b}` yields a level function whose descent feeds `exists_brooks_rank_of_descent` (A2);
colour-controlled greedy gives `c(a)=c(b)=0`, so `v₀` sees ≤2 colours and a free colour extends the
colouring.  The (A1) kernel — the BFS level construction — is carried out below from the graph
distance in `G−{a,b}`, so this theorem is proved unconditionally (no gap remains). -/
theorem colorable_of_good_triple (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ a b : V)
    (hreg : ∀ v, G.degree v = 3)
    (hva : G.Adj v₀ a) (hvb : G.Adj v₀ b) (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hgood : (G.induce (({a, b} : Set V)ᶜ)).Connected) : G.Colorable 3 := by
  classical
  obtain ⟨lvl, hlvl_lt, hdesc⟩ :
      ∃ lvl : V → ℕ, (∀ x, lvl x < Fintype.card V) ∧
        (∀ u, u ≠ v₀ → u ≠ a → u ≠ b → ¬ G.Adj v₀ u →
          ∃ w, G.Adj u w ∧ w ≠ v₀ ∧ w ≠ a ∧ w ≠ b ∧ lvl w < lvl u) := by
    let S : Set V := ({a, b} : Set V)ᶜ
    let H : SimpleGraph S := G.induce S
    have hv₀S : v₀ ∈ S := by
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hva.ne, hvb.ne⟩
    let root : S := ⟨v₀, hv₀S⟩
    let lvl : V → ℕ := fun x => if hx : x ∈ S then H.dist root ⟨x, hx⟩ else 0
    refine ⟨lvl, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · obtain ⟨p, hp, hplen⟩ := hgood.exists_path_of_dist root ⟨x, hx⟩
        rw [show lvl x = H.dist root ⟨x, hx⟩ by simp [lvl, hx], ← hplen]
        exact lt_of_lt_of_le hp.length_lt
          (Fintype.card_le_of_injective (fun x : S => x.1) Subtype.val_injective)
      · rw [show lvl x = 0 by simp [lvl, hx]]
        exact Fintype.card_pos_iff.mpr ⟨v₀⟩
    · intro u huv hua hub hun
      have huS : u ∈ S := by
        simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hua, hub⟩
      have huroot : (⟨u, huS⟩ : S) ≠ root := by
        intro h
        exact huv (congrArg Subtype.val h)
      obtain ⟨w, huw, hwlt⟩ := exists_closer_neighbor H hgood root ⟨u, huS⟩ huroot
      refine ⟨w.1, huw, ?_, ?_, ?_, ?_⟩
      · intro hwv
        apply hun
        have hGuW : G.Adj u w.1 := huw
        rw [hwv] at hGuW
        exact hGuW.symm
      · exact fun hwa => w.property (by simp [S, hwa])
      · exact fun hwb => w.property (by simp [S, hwb])
      · simpa only [lvl, huS, w.property, ↓reduceDIte] using hwlt
  obtain ⟨rank, hrank_inj, hcond, ha0, hb0⟩ :=
    exists_brooks_rank_of_descent G v₀ a b hab hnadj hva hvb hreg lvl hlvl_lt hdesc
  obtain ⟨c', hproper, hctrl⟩ :=
    greedy_coloring_zero (deleteStar G v₀) 3 (by norm_num) rank hrank_inj hcond
  have hca : c' a = ⟨0, by norm_num⟩ := hctrl a ha0
  have hcb : c' b = ⟨0, by norm_num⟩ := hctrl b hb0
  have haN : a ∈ G.neighborFinset v₀ := by rw [SimpleGraph.mem_neighborFinset]; exact hva
  have hbN : b ∈ G.neighborFinset v₀ := by rw [SimpleGraph.mem_neighborFinset]; exact hvb
  have himg : ((G.neighborFinset v₀).image c').card ≤ 2 := by
    have hset : (G.neighborFinset v₀).image c' = ((G.neighborFinset v₀).erase b).image c' := by
      apply Finset.Subset.antisymm
      · intro col hcol
        rw [Finset.mem_image] at hcol ⊢
        obtain ⟨w, hw, rfl⟩ := hcol
        by_cases hwb : w = b
        · exact ⟨a, Finset.mem_erase.mpr ⟨hab, haN⟩, by rw [hca, ← hcb, hwb]⟩
        · exact ⟨w, Finset.mem_erase.mpr ⟨hwb, hw⟩, rfl⟩
      · exact Finset.image_subset_image (Finset.erase_subset _ _)
    rw [hset]
    calc (((G.neighborFinset v₀).erase b).image c').card
        ≤ ((G.neighborFinset v₀).erase b).card := Finset.card_image_le
      _ = G.degree v₀ - 1 := by rw [Finset.card_erase_of_mem hbN, G.card_neighborFinset_eq_degree]
      _ = 2 := by rw [hreg v₀]
  have hfree : ∃ col : Fin 3, col ∉ (G.neighborFinset v₀).image c' := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin 3)) ⊆ (G.neighborFinset v₀).image c' :=
      fun col _ => hcon col
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨col₀, hcol₀⟩ := hfree
  refine ⟨⟨Function.update c' v₀ col₀, ?_⟩⟩
  intro x y hxy
  by_cases hxv : x = v₀
  · subst hxv
    have hyv : y ≠ x := (hxy).ne'
    rw [Function.update_self, Function.update_of_ne hyv]
    intro heq
    exact hcol₀ (Finset.mem_image.mpr
      ⟨y, by rw [SimpleGraph.mem_neighborFinset]; exact hxy, heq.symm⟩)
  · by_cases hyv : y = v₀
    · subst hyv
      rw [Function.update_of_ne hxv, Function.update_self]
      intro heq
      exact hcol₀ (Finset.mem_image.mpr
        ⟨x, by rw [SimpleGraph.mem_neighborFinset]; exact hxy.symm, heq⟩)
    · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
      exact hproper x y ((deleteStar_adj G v₀ x y).mpr ⟨hxy, hxv, hyv⟩)

omit [DecidableEq V] in
/-- **B (reduction, non-2-connected case).** A connected cubic K₄-free graph with no good
triple has a cut vertex and is three-colourable by a cut-vertex/block
reduction. The mechanical and structural halves are fully proved by hand:
`colorable_of_cut_partition` (each component-plus-`x` has `x` at degree `< 3`, so the non-regular
case colours it, and `colorable_glue_at_vertex` merges at `x`), with Lovász cut-existence providing
the cut witness from `¬ ∃ good triple`. -/
theorem colorable_three_cubic_no_good_triple (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3) (hK4 : G.CliqueFree 4)
    (hng : ¬ ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
        (G.induce (({a, b} : Set V)ᶜ)).Connected) : G.Colorable 3 := by
  classical
  obtain ⟨x, d, e, hd, he, hsep⟩ :=
    cut_witness_of_no_good_triple G hconn hreg hK4 hng
  obtain ⟨A₀, B₀, hAne, hBne, hxnA, hxnB, hdisj, hcov, hnocross, hAconn, hBconn⟩ :=
    cut_partition_of_unreachable G hconn x d e hd he hsep
  exact colorable_of_cut_partition G hreg x A₀ B₀ hAne hBne hxnA hxnB hdisj hcov hnocross
    hAconn hBconn

omit [DecidableEq V] in
/-- **B8 (3-regular case).** A connected 3-regular graph with no 4-clique is 3-colourable.
Case split on the existence of a Lovász "good triple" `(v₀,a,b)` with `G−{a,b}` connected:
present ⇒ `colorable_of_good_triple` (A1); absent ⇒ `colorable_three_cubic_no_good_triple` (B). -/
theorem connected_colorable_three_of_degree_eq_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3) (hK4 : G.CliqueFree 4) :
    G.Colorable 3 := by
  classical
  by_cases hgt : ∃ v₀ a b : V, G.Adj v₀ a ∧ G.Adj v₀ b ∧ a ≠ b ∧ ¬ G.Adj a b ∧
      (G.induce (({a, b} : Set V)ᶜ)).Connected
  · obtain ⟨v₀, a, b, hva, hvb, hab, hnadj, hgood⟩ := hgt
    exact colorable_of_good_triple G v₀ a b hreg hva hvb hab hnadj hgood
  · exact colorable_three_cubic_no_good_triple G hconn hreg hK4 hgt

end BrooksSubcubic
end
end

/- LeanPool.BrooksSubcubic.Main -/
section
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-!
# Subcubic Brooks theorem: Main

Part of the proof that a finite subcubic K₄-free graph is three-colourable.
-/

section

open SimpleGraph Finset

namespace BrooksSubcubic

variable {V : Type*} [Fintype V]

/-- Brooks' theorem for subcubic graphs: a finite simple graph with maximum degree `≤ 3` and no
4-clique is 3-colourable. -/
theorem brooks_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : G.maxDegree ≤ 3) (hK4 : G.CliqueFree 4) : G.Colorable 3 := by
  classical
  rw [G.colorable_iff_forall_connectedComponent]
  intro c
  let : Fintype c := Fintype.ofFinite c
  let H := c.toSimpleGraph
  let : DecidableRel H.Adj := Classical.decRel _
  have hconn : H.Connected := c.connected_toSimpleGraph
  have hemb : H ↪g G := SimpleGraph.Embedding.induce c.supp
  have hdeg : ∀ v, H.degree v ≤ 3 := by
    intro v
    -- Cardinality is independent of the component's chosen finite enumeration.
    simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card,
      Fintype.card_eq_nat_card, H, ConnectedComponent.toSimpleGraph] using
      (induce_degree_le G c.supp v).trans ((G.degree_le_maxDegree v.val).trans hΔ)
  have hfree : H.CliqueFree 4 := hK4.comap ⟨hemb.toCopy⟩
  by_cases hlow : ∃ v, H.degree v < 3
  · exact connected_colorable_three_of_exists_degree_lt H hconn hdeg hlow
  · apply connected_colorable_three_of_degree_eq_three H hconn _ hfree
    intro v
    exact Nat.le_antisymm (hdeg v) (not_lt.mp (not_exists.mp hlow v))

end BrooksSubcubic
end
end

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under br/b54-brooks-delta3-n6/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Brooks's Theorem on `Fin 6` (`Δ ≤ 3`, `K_4`-free):
    there exists `k ≤ C` (exact `3`) such that every `K_4`-free graph on 6 vertices of max degree `≤ 3` is `k`-colorable. -/
def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ C ∧
    ∀ adj : Fin 6 → Fin 6 → Bool,
      (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
      (∀ u, (Finset.univ.filter (fun v : Fin 6 => adj u v = true)).card ≤ 3) →
      (¬ ∃ S : Finset (Fin 6), S.card = 4 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) →
      ∃ col : Fin 6 → Fin k, ∀ u v : Fin 6, adj u v = true → col u ≠ col v

private def graphOfBool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u, adj u u = false) (hsymm : ∀ u v, adj u v = adj v u) :
    SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun {u v} h => by rwa [← hsymm u v]⟩
  loopless := ⟨fun u h => by simp only [hloop u, Bool.false_eq_true] at h⟩

private theorem degreesOfBool {n Δ : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u, adj u u = false) (hsymm : ∀ u v, adj u v = adj v u)
    (hdegree : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card ≤ Δ) :
    ∀ u, (graphOfBool adj hloop hsymm).degree u ≤ Δ := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : (graphOfBool adj hloop hsymm).neighborFinset u =
      Finset.univ.filter (fun v : Fin n => adj u v = true) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hEq]
  exact hdegree u

theorem target_bound : target_pred (3) := by
  refine ⟨3,by norm_num,?_⟩
  intro adj hlo hsym hdeg hNoK4
  let G := graphOfBool adj hlo hsym
  have hd := degreesOfBool adj hlo hsym hdeg
  have hf : G.CliqueFree 4 := by
    intro S hS
    exact hNoK4 ⟨S,hS.2,hS.1⟩
  obtain ⟨col⟩ := BrooksSubcubic.brooks_cubic G (G.maxDegree_le_of_forall_degree_le _ hd) hf
  exact ⟨col,fun u v huv => col.map_rel' huv⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
