import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Tauto

/-
Ported to Lean 4.36.0 and combined into a standalone file. Original authors and per-file notices are retained below.
Source: https://github.com/mathdiscoveries/tuza-triangle-cover/tree/99d6d074efc267612ba2e5c6ee0a6e06fd4aeb81

MIT License

Copyright (c) 2026 Sichen Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

section
-- TuzaBound.Basic.Geometry
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Triangle edges and the geometry of two and three pages. -/


namespace TuzaBound

variable {V : Type*} [DecidableEq V]

/-- The three unoriented edges on the listed vertices. -/
def triangleEdges (u v w : V) : Finset (Sym2 V) :=
  {s(u, v), s(u, w), s(v, w)}

@[simp]
theorem mem_triangleEdges {e : Sym2 V} {u v w : V} :
    e ∈ triangleEdges u v w ↔ e = s(u, v) ∨ e = s(u, w) ∨ e = s(v, w) := by
  simp [triangleEdges]

/-- A triangle is an edge set on three distinct vertices. -/
def IsTriangle (T : Finset (Sym2 V)) : Prop :=
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ T = triangleEdges u v w

theorem isTriangle_triangleEdges {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    IsTriangle (triangleEdges u v w) :=
  ⟨u, v, w, huv, huw, hvw, rfl⟩

theorem triangleEdges_card {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (triangleEdges u v w).card = 3 := by
  have h₁ : s(u, v) ≠ s(u, w) := by
    intro h
    exact hvw (Sym2.congr_right.mp h)
  have h₂ : s(u, v) ≠ s(v, w) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact huv h.1
    · exact huw h.1
  have h₃ : s(u, w) ≠ s(v, w) := by
    intro h
    exact huv (Sym2.congr_left.mp h)
  simp [triangleEdges, h₁, h₂, h₃]

theorem IsTriangle.card_eq_three {T : Finset (Sym2 V)} (hT : IsTriangle T) :
    T.card = 3 := by
  rcases hT with ⟨u, v, w, huv, huw, hvw, rfl⟩
  exact triangleEdges_card huv huw hvw

theorem IsTriangle.not_mem_diag {T : Finset (Sym2 V)}
    (hT : IsTriangle T) (z : V) : s(z, z) ∉ T := by
  rcases hT with ⟨u, v, w, huv, huw, hvw, rfl⟩
  simp only [mem_triangleEdges, Sym2.eq_iff]
  aesop

theorem IsTriangle.ne_of_mem {T : Finset (Sym2 V)} (hT : IsTriangle T)
    {u v : V} (h : s(u, v) ∈ T) : u ≠ v := by
  rintro rfl
  exact hT.not_mem_diag u h

/-- Any two edges of a triangle have a common endpoint. -/
theorem IsTriangle.edges_incident {T : Finset (Sym2 V)} (hT : IsTriangle T)
    {e f : Sym2 V} (he : e ∈ T) (hf : f ∈ T) :
    ∃ z : V, z ∈ e ∧ z ∈ f := by
  rcases hT with ⟨u, v, w, huv, huw, hvw, rfl⟩
  rcases mem_triangleEdges.mp he with rfl | rfl | rfl <;>
    rcases mem_triangleEdges.mp hf with rfl | rfl | rfl
  · exact ⟨u, by simp, by simp⟩
  · exact ⟨u, by simp, by simp⟩
  · exact ⟨v, by simp, by simp⟩
  · exact ⟨u, by simp, by simp⟩
  · exact ⟨u, by simp, by simp⟩
  · exact ⟨w, by simp, by simp⟩
  · exact ⟨v, by simp, by simp⟩
  · exact ⟨w, by simp, by simp⟩
  · exact ⟨v, by simp, by simp⟩

/-- Two distinct edges incident at a vertex determine the triangle. -/
theorem IsTriangle.eq_of_spokes {T : Finset (Sym2 V)} (hT : IsTriangle T)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : s(u, v) ∈ T) (hf : s(u, w) ∈ T) :
    T = triangleEdges u v w := by
  rcases hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  simp only [mem_triangleEdges, Sym2.eq_iff] at he hf
  rcases he with h | h | h <;>
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hf with h | h | h <;>
    rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    subst_vars <;>
    simp_all [triangleEdges, Sym2.eq_swap, Finset.insert_comm]
  all_goals
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

theorem IsTriangle.exists_third_of_mem {T : Finset (Sym2 V)}
    (hT : IsTriangle T) {u v : V} (he : s(u, v) ∈ T) :
    ∃ w, u ≠ w ∧ v ≠ w ∧ T = triangleEdges u v w := by
  rcases hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  simp only [mem_triangleEdges, Sym2.eq_iff] at he
  rcases he with h | h | h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨c, hac, hbc, rfl⟩
    · refine ⟨c, hbc, hac, ?_⟩
      ext e
      simp [triangleEdges, Sym2.eq_swap, or_comm]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨b, hab, hbc.symm, ?_⟩
      ext e
      simp [triangleEdges, Sym2.eq_swap, or_left_comm]
    · refine ⟨b, hbc.symm, hab, ?_⟩
      ext e
      simp [triangleEdges, Sym2.eq_swap, or_comm, or_assoc]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨a, hab.symm, hac.symm, ?_⟩
      ext e
      simp [triangleEdges, Sym2.eq_swap, or_comm, or_left_comm]
    · refine ⟨a, hac.symm, hab.symm, ?_⟩
      ext e
      simp [triangleEdges, Sym2.eq_swap, or_comm, or_assoc]

theorem IsTriangle.eq_of_two_common_edges {T U : Finset (Sym2 V)}
    (hT : IsTriangle T) (hU : IsTriangle U) {e f : Sym2 V}
    (hef : e ≠ f) (heT : e ∈ T) (hfT : f ∈ T)
    (heU : e ∈ U) (hfU : f ∈ U) : T = U := by
  obtain ⟨u, hue, huf⟩ := hT.edges_incident heT hfT
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp huf
  have huv : u ≠ v := hT.ne_of_mem heT
  have huw : u ≠ w := hT.ne_of_mem hfT
  have hvw : v ≠ w := by
    rintro rfl
    exact hef rfl
  exact (hT.eq_of_spokes huv huw hvw heT hfT).trans
    (hU.eq_of_spokes huv huw hvw heU hfU).symm

theorem IsTriangle.inter_card_le_one {T U : Finset (Sym2 V)}
    (hT : IsTriangle T) (hU : IsTriangle U) (hne : T ≠ U) :
    (T ∩ U).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro e he f hf
  by_contra hef
  exact hne (hT.eq_of_two_common_edges hU hef
    (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1
    (Finset.mem_inter.mp he).2 (Finset.mem_inter.mp hf).2)

/-- Triangles whose listed vertices have only the first vertex in common share no edge. -/
theorem triangleEdges_disjoint_of_five_distinct {u v w x y : V}
    (hvertices : [u, v, w, x, y].Nodup) :
    Disjoint (triangleEdges u v w) (triangleEdges u x y) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  rcases mem_triangleEdges.mp he with rfl | rfl | rfl <;>
    simp_all [mem_triangleEdges, List.nodup_cons]

/-- A triangle meeting both pages and missing their spine uses the opposite edge. -/
theorem two_page_triangle {T : Finset (Sym2 V)} (hT : IsTriangle T)
    {u v x y : V} (hvertices : [u, v, x, y].Nodup)
    (hspine : s(u, v) ∉ T)
    (hx : (T ∩ triangleEdges u v x).Nonempty)
    (hy : (T ∩ triangleEdges u v y).Nonempty) :
    T = triangleEdges u x y ∨ T = triangleEdges v x y := by
  have hdistinct : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
    simpa [List.nodup_cons, and_assoc] using hvertices
  rcases hdistinct with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  obtain ⟨e, he⟩ := hx
  obtain ⟨heT, heX⟩ := Finset.mem_inter.mp he
  obtain ⟨f, hf⟩ := hy
  obtain ⟨hfT, hfY⟩ := Finset.mem_inter.mp hf
  rcases mem_triangleEdges.mp heX with rfl | rfl | rfl <;>
    rcases mem_triangleEdges.mp hfY with rfl | rfl | rfl
  all_goals try exact (hspine heT).elim
  all_goals try exact (hspine hfT).elim
  · exact Or.inl (hT.eq_of_spokes hux huy hxy heT hfT)
  · obtain ⟨z, hz, hz'⟩ := hT.edges_incident heT hfT
    simp only [Sym2.mem_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h <;> simp_all
  · obtain ⟨z, hz, hz'⟩ := hT.edges_incident heT hfT
    simp only [Sym2.mem_iff] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h <;> simp_all
  · exact Or.inr (hT.eq_of_spokes hvx hvy hxy heT hfT)

theorem two_page_opposite_mem {T : Finset (Sym2 V)} (hT : IsTriangle T)
    {u v x y : V} (hvertices : [u, v, x, y].Nodup)
    (hspine : s(u, v) ∉ T)
    (hx : (T ∩ triangleEdges u v x).Nonempty)
    (hy : (T ∩ triangleEdges u v y).Nonempty) : s(x, y) ∈ T := by
  rcases two_page_triangle hT hvertices hspine hx hy with rfl | rfl <;> simp

/-- A triangle meeting three distinct pages must contain their common spine. -/
theorem three_page_spine {T : Finset (Sym2 V)} (hT : IsTriangle T)
    {u v x y z : V} (hvertices : [u, v, x, y, z].Nodup)
    (hx : (T ∩ triangleEdges u v x).Nonempty)
    (hy : (T ∩ triangleEdges u v y).Nonempty)
    (hz : (T ∩ triangleEdges u v z).Nonempty) : s(u, v) ∈ T := by
  by_contra hspine
  have hfour : [u, v, x, y].Nodup := by
    simp_all [List.nodup_cons]
  obtain ⟨e, he⟩ := hz
  obtain ⟨heT, heZ⟩ := Finset.mem_inter.mp he
  rcases two_page_triangle hT hfour hspine hx hy with h | h <;>
    rw [h] at heT <;>
    rcases mem_triangleEdges.mp heT with rfl | rfl | rfl <;>
    simp_all [mem_triangleEdges, List.nodup_cons] <;> aesop

end TuzaBound
end

section
-- TuzaBound.Basic.Packing
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
Finite families of edge sets. These definitions are independent of graph geometry.
Graph triangles are connected to them in the graph module.
-/


namespace TuzaBound

open Finset

variable {E : Type*} [DecidableEq E]

/-- The union of the edges used by a family. -/
def support (P : Finset (Finset E)) : Finset E := P.biUnion id

@[simp] theorem mem_support {e : E} {P : Finset (Finset E)} :
    e ∈ support P ↔ ∃ T ∈ P, e ∈ T := by
  simp [support]

@[simp] theorem support_insert (T : Finset E) (P : Finset (Finset E)) :
    support (insert T P) = T ∪ support P := by
  simp [support]

theorem support_mono {P Q : Finset (Finset E)} (h : P ⊆ Q) :
    support P ⊆ support Q := by
  intro e he
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  exact mem_support.mpr ⟨T, h hT, heT⟩

/-- A packing consists of members of the family that are pairwise edge-disjoint. -/
def IsPacking (F P : Finset (Finset E)) : Prop :=
  P ⊆ F ∧ (P : Set (Finset E)).Pairwise Disjoint

/-- Maximum is with respect to the number of triangles. -/
def IsMaximumPacking (F P : Finset (Finset E)) : Prop :=
  IsPacking F P ∧ ∀ Q, IsPacking F Q → Q.card ≤ P.card

/-- A transversal meets every member in an edge. -/
def IsCover (F : Finset (Finset E)) (C : Finset E) : Prop :=
  ∀ T ∈ F, (T ∩ C).Nonempty

/-- Deleting selected edges removes every member that meets one of them. -/
def residual (F : Finset (Finset E)) (C : Finset E) : Finset (Finset E) :=
  F.filter (fun T => Disjoint T C)

@[simp] theorem mem_residual {F : Finset (Finset E)} {C T : Finset E} :
    T ∈ residual F C ↔ T ∈ F ∧ Disjoint T C := by
  simp [residual]

omit [DecidableEq E] in
theorem packing_empty (F : Finset (Finset E)) : IsPacking F ∅ := by
  simp [IsPacking, Set.Pairwise]

omit [DecidableEq E] in
theorem IsPacking.subfamily {F P Q : Finset (Finset E)}
    (hP : IsPacking F P) (hQ : Q ⊆ P) : IsPacking F Q := by
  exact ⟨hQ.trans hP.1, fun T hT U hU hne => hP.2 (hQ hT) (hQ hU) hne⟩

omit [DecidableEq E] in
theorem IsPacking.mono_family {F F' P : Finset (Finset E)}
    (hP : IsPacking F P) (hF : F ⊆ F') : IsPacking F' P :=
  ⟨hP.1.trans hF, hP.2⟩

theorem IsPacking.union {F P Q : Finset (Finset E)}
    (hP : IsPacking F P) (hQ : IsPacking F Q)
    (hd : Disjoint (support P) (support Q)) : IsPacking F (P ∪ Q) := by
  refine ⟨union_subset hP.1 hQ.1, ?_⟩
  have hcross : ∀ T ∈ P, ∀ U ∈ Q, Disjoint T U := by
    intro T hT U hU
    exact hd.mono (fun e he => mem_support.mpr ⟨T, hT, he⟩)
      (fun e he => mem_support.mpr ⟨U, hU, he⟩)
  intro T hT U hU hne
  rcases mem_union.mp hT with hT | hT <;> rcases mem_union.mp hU with hU | hU
  · exact hP.2 hT hU hne
  · exact hcross T hT U hU
  · exact (hcross U hU T hT).symm
  · exact hQ.2 hT hU hne

theorem disjoint_of_support_disjoint {P Q : Finset (Finset E)}
    (hne : ∀ T ∈ P, T.Nonempty) (hd : Disjoint (support P) (support Q)) :
    Disjoint P Q := by
  apply disjoint_left.mpr
  intro T hT hU
  obtain ⟨e, he⟩ := hne T hT
  exact disjoint_left.mp hd (mem_support.mpr ⟨T, hT, he⟩)
    (mem_support.mpr ⟨T, hU, he⟩)

omit [DecidableEq E] in
theorem exists_maximumPacking (F : Finset (Finset E)) :
    ∃ P, IsMaximumPacking F P := by
  classical
  let candidates := F.powerset.filter (IsPacking F)
  have hc : (∅ : Finset (Finset E)) ∈ candidates := by
    simp [candidates, packing_empty]
  obtain ⟨P, hP, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hc⟩
  refine ⟨P, (mem_filter.mp hP).2, ?_⟩
  intro Q hQ
  exact hmax Q (mem_filter.mpr ⟨mem_powerset.mpr hQ.1, hQ⟩)

/-- One maximum packing, chosen from the finite collection of all packings. -/
noncomputable def maximumPacking (F : Finset (Finset E)) : Finset (Finset E) :=
  Classical.choose (exists_maximumPacking F)

omit [DecidableEq E] in
theorem maximumPacking_spec (F : Finset (Finset E)) :
    IsMaximumPacking F (maximumPacking F) :=
  Classical.choose_spec (exists_maximumPacking F)

/-- The maximum packing size. -/
noncomputable def packingNumber (F : Finset (Finset E)) : ℕ :=
  (maximumPacking F).card

omit [DecidableEq E] in
theorem IsPacking.card_le {F P : Finset (Finset E)} (hP : IsPacking F P) :
    P.card ≤ packingNumber F :=
  (maximumPacking_spec F).2 P hP

omit [DecidableEq E] in
theorem IsMaximumPacking.card_eq {F P : Finset (Finset E)}
    (hP : IsMaximumPacking F P) : P.card = packingNumber F := by
  apply Nat.le_antisymm hP.1.card_le
  exact hP.2 _ (maximumPacking_spec F).1

omit [DecidableEq E] in
theorem IsPacking.maximum_of_card_eq {F P : Finset (Finset E)}
    (hP : IsPacking F P) (hc : P.card = packingNumber F) :
    IsMaximumPacking F P := by
  refine ⟨hP, fun Q hQ => ?_⟩
  rw [hc]
  exact hQ.card_le

theorem packing_insert {F P : Finset (Finset E)} {T : Finset E}
    (hP : IsPacking F P) (hT : T ∈ F) (hd : Disjoint T (support P)) :
    IsPacking F (insert T P) := by
  refine ⟨insert_subset hT hP.1, ?_⟩
  intro U hU V hV hne
  have hdis : ∀ U ∈ P, Disjoint T U := by
    intro U hU
    exact hd.mono_right (fun e he => mem_support.mpr ⟨U, hU, he⟩)
  simp only [mem_coe, mem_insert] at hU hV
  rcases hU with rfl | hU
  · rcases hV with rfl | hV
    · exact False.elim (hne rfl)
    · exact hdis V hV
  · rcases hV with rfl | hV
    · exact (hdis U hU).symm
    · exact hP.2 hU hV hne

theorem IsMaximumPacking.meets_support {F P : Finset (Finset E)}
    (hP : IsMaximumPacking F P) {T : Finset E} (hT : T ∈ F)
    (hne : T.Nonempty) : (T ∩ support P).Nonempty := by
  by_contra hn
  have hd : Disjoint T (support P) := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp hn)
  have hnot : T ∉ P := by
    intro hmem
    obtain ⟨e, he⟩ := hne
    exact disjoint_left.mp hd he (mem_support.mpr ⟨T, hmem, he⟩)
  have hlt := hP.2 (insert T P) (packing_insert hP.1 hT hd)
  simp [hnot] at hlt

theorem IsMaximumPacking.support_covers {F P : Finset (Finset E)}
    (hP : IsMaximumPacking F P) (hF : ∀ T ∈ F, T.Nonempty) :
    IsCover F (support P) :=
  fun T hT => hP.meets_support hT (hF T hT)

theorem IsPacking.disjoint_support_erase {F P : Finset (Finset E)}
    (hP : IsPacking F P) {S T : Finset E} (hS : S ∈ P)
    (hT : ∀ e ∈ T, e ∈ support P → e ∈ S) :
    Disjoint T (support (P.erase S)) := by
  apply disjoint_left.mpr
  intro e heT heP
  obtain ⟨U, hU, heU⟩ := mem_support.mp heP
  obtain ⟨hUS, hUP⟩ := mem_erase.mp hU
  have heS := hT e heT (mem_support.mpr ⟨U, hUP, heU⟩)
  exact disjoint_left.mp (hP.2 hUP hS hUS) heU heS

/-- Replacing one member of a maximum packing by two disjoint members is impossible. -/
theorem IsMaximumPacking.no_two_for_one {F P : Finset (Finset E)}
    (hP : IsMaximumPacking F P) {S T U : Finset E}
    (hS : S ∈ P) (hT : T ∈ F) (hU : U ∈ F)
    (hneT : T.Nonempty) (hneU : U.Nonempty) (hdTU : Disjoint T U)
    (hdT : Disjoint T (support (P.erase S)))
    (hdU : Disjoint U (support (P.erase S))) : False := by
  have hbase := hP.1.subfamily (erase_subset S P)
  have hfirst := packing_insert hbase hT hdT
  have hsecond : IsPacking F (insert U (insert T (P.erase S))) := by
    apply packing_insert hfirst hU
    rw [support_insert]
    exact disjoint_union_right.mpr ⟨hdTU.symm, hdU⟩
  have ht : T ∉ P.erase S := by
    intro hmem
    obtain ⟨e, he⟩ := hneT
    exact disjoint_left.mp hdT he (mem_support.mpr ⟨T, hmem, he⟩)
  have hu : U ∉ P.erase S := by
    intro hmem
    obtain ⟨e, he⟩ := hneU
    exact disjoint_left.mp hdU he (mem_support.mpr ⟨U, hmem, he⟩)
  have hUT : U ≠ T := by
    rintro rfl
    obtain ⟨e, he⟩ := hneU
    exact disjoint_left.mp hdTU he he
  have hbound := hP.2 _ hsecond
  have hsize := card_erase_add_one hS
  simp only [card_insert_of_notMem ht,
    card_insert_of_notMem (by simp [hu, hUT] : U ∉ insert T (P.erase S))] at hbound
  omega

theorem support_covers (F : Finset (Finset E))
    (hF : ∀ T ∈ F, T.Nonempty) : IsCover F (support F) := by
  intro T hT
  obtain ⟨e, he⟩ := hF T hT
  exact ⟨e, mem_inter.mpr ⟨he, mem_support.mpr ⟨T, hT, he⟩⟩⟩

/-- Minimum transversal size; the theorems below ensure attainment for
families of nonempty edge sets, in particular for triangle families. -/
noncomputable def transversalNumber (F : Finset (Finset E)) : ℕ :=
  sInf {n : ℕ | ∃ C : Finset E, IsCover F C ∧ C.card = n}

theorem IsCover.number_le {F : Finset (Finset E)} {C : Finset E}
    (hC : IsCover F C) : transversalNumber F ≤ C.card := by
  exact csInf_le (OrderBot.bddBelow _) ⟨C, hC, rfl⟩

theorem exists_minimumCover (F : Finset (Finset E))
    (hF : ∀ T ∈ F, T.Nonempty) :
    ∃ C, IsCover F C ∧ C.card = transversalNumber F := by
  have hex : {n : ℕ | ∃ C : Finset E, IsCover F C ∧ C.card = n}.Nonempty :=
    ⟨(support F).card, support F, support_covers F hF, rfl⟩
  exact csInf_mem hex

theorem IsCover.mono {F : Finset (Finset E)} {C D : Finset E}
    (hC : IsCover F C) (hCD : C ⊆ D) : IsCover F D := by
  intro T hT
  obtain ⟨e, he⟩ := hC T hT
  exact ⟨e, mem_inter.mpr ⟨(mem_inter.mp he).1, hCD (mem_inter.mp he).2⟩⟩

theorem IsCover.mono_family {F F' : Finset (Finset E)} {C : Finset E}
    (hC : IsCover F C) (hF : F' ⊆ F) : IsCover F' C :=
  fun T hT => hC T (hF hT)

/-- Extraneous edges never help a transversal: every cover can be restricted
to the edges that actually occur in the family. -/
theorem IsCover.inter_support {F : Finset (Finset E)} {C : Finset E}
    (hC : IsCover F C) : IsCover F (C ∩ support F) := by
  intro T hT
  obtain ⟨e, he⟩ := hC T hT
  obtain ⟨heT, heC⟩ := mem_inter.mp he
  exact ⟨e, mem_inter.mpr ⟨heT,
    mem_inter.mpr ⟨heC, mem_support.mpr ⟨T, hT, heT⟩⟩⟩⟩

theorem exists_minimumCover_subset_support (F : Finset (Finset E))
    (hF : ∀ T ∈ F, T.Nonempty) :
    ∃ C, C ⊆ support F ∧ IsCover F C ∧ C.card = transversalNumber F := by
  obtain ⟨C, hC, hc⟩ := exists_minimumCover F hF
  refine ⟨C ∩ support F, inter_subset_right, hC.inter_support, ?_⟩
  exact Nat.le_antisymm ((card_le_card inter_subset_left).trans_eq hc)
    hC.inter_support.number_le

theorem cover_union_residual {F : Finset (Finset E)} {C D : Finset E}
    (hD : IsCover (residual F C) D) : IsCover F (C ∪ D) := by
  intro T hT
  by_cases hd : Disjoint T C
  · obtain ⟨e, he⟩ := hD T (mem_residual.mpr ⟨hT, hd⟩)
    exact ⟨e, mem_inter.mpr ⟨(mem_inter.mp he).1,
      mem_union_right _ (mem_inter.mp he).2⟩⟩
  · obtain ⟨e, heT, heC⟩ := not_disjoint_iff.mp hd
    exact ⟨e, mem_inter.mpr ⟨heT, mem_union_left _ heC⟩⟩

theorem transversalNumber_le_add_residual (F : Finset (Finset E)) (C : Finset E)
    (hF : ∀ T ∈ F, T.Nonempty) :
    transversalNumber F ≤ C.card + transversalNumber (residual F C) := by
  obtain ⟨D, hD, hcard⟩ := exists_minimumCover (residual F C)
    (fun T hT => hF T (mem_residual.mp hT).1)
  calc
    transversalNumber F ≤ (C ∪ D).card := (cover_union_residual hD).number_le
    _ ≤ C.card + D.card := card_union_le C D
    _ = _ := by rw [hcard]

theorem IsPacking.card_support {F P : Finset (Finset E)} (hP : IsPacking F P) :
    (support P).card = ∑ T ∈ P, T.card := by
  exact card_biUnion hP.2

theorem IsPacking.card_support_uniform {F P : Finset (Finset E)}
    (hP : IsPacking F P) {k : ℕ} (hcard : ∀ T ∈ P, T.card = k) :
    (support P).card = k * P.card := by
  rw [hP.card_support]
  calc
    ∑ T ∈ P, T.card = ∑ _T ∈ P, k := sum_congr rfl hcard
    _ = k * P.card := by simp [Nat.mul_comm]

theorem transversalNumber_le_three_packingNumber (F : Finset (Finset E))
    (hF : ∀ T ∈ F, T.card = 3) :
    transversalNumber F ≤ 3 * packingNumber F := by
  have hne : ∀ T ∈ F, T.Nonempty := by
    intro T hT
    exact card_pos.mp (by rw [hF T hT]; decide)
  have hP := maximumPacking_spec F
  calc
    transversalNumber F ≤ (support (maximumPacking F)).card :=
      (hP.support_covers hne).number_le
    _ = 3 * packingNumber F :=
      hP.1.card_support_uniform (fun T hT => hF T (hP.1.1 hT))

/-- First maximize the number of members in S, then the total packing size. -/
def IsLexMaximumPacking (F S P : Finset (Finset E)) : Prop :=
  IsPacking F P ∧ ∀ Q, IsPacking F Q →
    (Q ∩ S).card ≤ (P ∩ S).card ∧
    ((Q ∩ S).card = (P ∩ S).card → Q.card ≤ P.card)

theorem exists_lexMaximumPacking (F S : Finset (Finset E)) :
    ∃ P, IsLexMaximumPacking F S P := by
  classical
  let candidates := F.powerset.filter (IsPacking F)
  have hc : (∅ : Finset (Finset E)) ∈ candidates := by
    simp [candidates, packing_empty]
  obtain ⟨P₀, hP₀, hmax₀⟩ := candidates.exists_max_image
    (fun P => (P ∩ S).card) ⟨∅, hc⟩
  let tied := candidates.filter (fun P => (P ∩ S).card = (P₀ ∩ S).card)
  have htied : P₀ ∈ tied := by simp [tied, hP₀]
  obtain ⟨P, hP, hmax⟩ := tied.exists_max_image Finset.card ⟨P₀, htied⟩
  obtain ⟨hPc, hPeq⟩ := mem_filter.mp hP
  refine ⟨P, (mem_filter.mp hPc).2, ?_⟩
  intro Q hQ
  have hQc : Q ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr hQ.1, hQ⟩
  refine ⟨?_, ?_⟩
  · rw [hPeq]
    exact hmax₀ Q hQc
  · intro hQeq
    exact hmax Q (mem_filter.mpr ⟨hQc, hQeq.trans hPeq⟩)

theorem IsLexMaximumPacking.typePart_maximum {F S P : Finset (Finset E)}
    (hP : IsLexMaximumPacking F S P) (hSF : S ⊆ F) :
    IsMaximumPacking S (P ∩ S) := by
  have hp : IsPacking S (P ∩ S) :=
    ⟨inter_subset_right, fun T hT U hU hne =>
      hP.1.2 (mem_inter.mp hT).1 (mem_inter.mp hU).1 hne⟩
  refine ⟨hp, fun Q hQ => ?_⟩
  have hbound := (hP.2 Q (hQ.mono_family hSF)).1
  simpa [inter_eq_left.mpr hQ.1] using hbound

theorem IsLexMaximumPacking.meets_support {F S P : Finset (Finset E)}
    (hP : IsLexMaximumPacking F S P) {T : Finset E}
    (hT : T ∈ F) (hne : T.Nonempty) : (T ∩ support P).Nonempty := by
  by_contra hn
  have hd : Disjoint T (support P) := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp hn)
  have hnot : T ∉ P := by
    intro hmem
    obtain ⟨e, he⟩ := hne
    exact disjoint_left.mp hd he (mem_support.mpr ⟨T, hmem, he⟩)
  have hins := packing_insert hP.1 hT hd
  have hlex := hP.2 (insert T P) hins
  have hmono : (P ∩ S).card ≤ (insert T P ∩ S).card :=
    card_le_card (inter_subset_inter (subset_insert T P) Subset.rfl)
  have heq := Nat.le_antisymm hlex.1 hmono
  have hcard := hlex.2 heq
  simp [hnot] at hcard

theorem IsLexMaximumPacking.support_covers {F S P : Finset (Finset E)}
    (hP : IsLexMaximumPacking F S P) (hF : ∀ T ∈ F, T.Nonempty) :
    IsCover F (support P) :=
  fun T hT => hP.meets_support hT (hF T hT)

/-- Any packing with the same two optimal counts retains the same maximality. -/
theorem IsLexMaximumPacking.of_same_counts {F S P Q : Finset (Finset E)}
    (hP : IsLexMaximumPacking F S P) (hQ : IsPacking F Q)
    (hfirst : (Q ∩ S).card = (P ∩ S).card) (hsecond : Q.card = P.card) :
    IsLexMaximumPacking F S Q := by
  refine ⟨hQ, fun U hU => ?_⟩
  obtain ⟨hu₁, hu₂⟩ := hP.2 U hU
  rw [hfirst, hsecond]
  exact ⟨hu₁, hu₂⟩

end TuzaBound
end

section
-- TuzaBound.Basic.Graph
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The connection between finite edge families and ordinary finite simple graphs. -/


namespace TuzaBound

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All actual triangles whose edges belong to the given edge set. -/
noncomputable def trianglesOn (A : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) := by
  classical
  exact univ.filter (fun T => IsTriangle T ∧ T ⊆ A)

@[simp] theorem mem_trianglesOn {A T : Finset (Sym2 V)} :
    T ∈ trianglesOn A ↔ IsTriangle T ∧ T ⊆ A := by
  classical
  simp [trianglesOn]

theorem trianglesOn_card {A T : Finset (Sym2 V)} (hT : T ∈ trianglesOn A) :
    T.card = 3 := (mem_trianglesOn.mp hT).1.card_eq_three

theorem trianglesOn_nonempty {A T : Finset (Sym2 V)} (hT : T ∈ trianglesOn A) :
    T.Nonempty := card_pos.mp (by rw [trianglesOn_card hT]; decide)

theorem trianglesOn_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) :
    trianglesOn A ⊆ trianglesOn B := by
  intro T hT
  obtain ⟨ht, hta⟩ := mem_trianglesOn.mp hT
  exact mem_trianglesOn.mpr ⟨ht, hta.trans h⟩

/-- Edge deletion removes precisely the triangles meeting a deleted edge. -/
theorem trianglesOn_sdiff (A C : Finset (Sym2 V)) :
    trianglesOn (A \ C) = residual (trianglesOn A) C := by
  ext T
  simp only [mem_trianglesOn, mem_residual]
  constructor
  · rintro ⟨hT, hsub⟩
    refine ⟨⟨hT, fun e he => (mem_sdiff.mp (hsub he)).1⟩, disjoint_left.mpr ?_⟩
    intro e heT heC
    exact (mem_sdiff.mp (hsub heT)).2 heC
  · rintro ⟨⟨hT, hsub⟩, hd⟩
    refine ⟨hT, fun e he => mem_sdiff.mpr ⟨hsub he, ?_⟩⟩
    exact fun heC => disjoint_left.mp hd he heC

/-- The edge set of a finite simple graph. -/
noncomputable def graphEdges (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeSet.toFinset

omit [DecidableEq V] in
@[simp] theorem mem_graphEdges {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdges G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdges]

omit [DecidableEq V] in
@[simp] theorem pair_mem_graphEdges {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ graphEdges G ↔ G.Adj u v := by
  simp

/-- The family used to define the graph's packing and transversal numbers. -/
noncomputable def graphTriangles (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  trianglesOn (graphEdges G)

/-- Membership means exactly three pairwise adjacent vertices and their three edges. -/
theorem mem_graphTriangles_iff {G : SimpleGraph V} {T : Finset (Sym2 V)} :
    T ∈ graphTriangles G ↔
      ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ T = triangleEdges u v w := by
  constructor
  · intro hT
    obtain ⟨⟨u, v, w, huv, huw, hvw, rfl⟩, hsub⟩ := mem_trianglesOn.mp hT
    refine ⟨u, v, w, ?_, ?_, ?_, rfl⟩
    all_goals apply pair_mem_graphEdges.mp; apply hsub; simp
  · rintro ⟨u, v, w, huv, huw, hvw, rfl⟩
    apply mem_trianglesOn.mpr
    refine ⟨isTriangle_triangleEdges huv.ne huw.ne hvw.ne, ?_⟩
    intro e he
    rcases mem_triangleEdges.mp he with rfl | rfl | rfl
    · exact pair_mem_graphEdges.mpr huv
    · exact pair_mem_graphEdges.mpr huw
    · exact pair_mem_graphEdges.mpr hvw

/-- The representation agrees with mathlib's standard three-vertex clique predicate. -/
theorem triangleEdges_mem_graphTriangles_iff {G : SimpleGraph V} {u v w : V} :
    triangleEdges u v w ∈ graphTriangles G ↔ G.IsNClique 3 {u, v, w} := by
  rw [SimpleGraph.is3Clique_triple_iff]
  constructor
  · intro h
    have hsub := (mem_trianglesOn.mp h).2
    exact ⟨pair_mem_graphEdges.mp (hsub (by simp)),
      pair_mem_graphEdges.mp (hsub (by simp)),
      pair_mem_graphEdges.mp (hsub (by simp))⟩
  · rintro ⟨hab, hac, hbc⟩
    exact mem_graphTriangles_iff.mpr ⟨u, v, w, hab, hac, hbc, rfl⟩

/-- The paper's ν(G). -/
noncomputable def nu (G : SimpleGraph V) : ℕ := packingNumber (graphTriangles G)

/-- The paper's τ(G). -/
noncomputable def tau (G : SimpleGraph V) : ℕ := transversalNumber (graphTriangles G)

theorem graph_trivial_bound (G : SimpleGraph V) : tau G ≤ 3 * nu G :=
  transversalNumber_le_three_packingNumber _ (fun _ hT => trianglesOn_card hT)

/-- The finite-family cover condition is exactly the usual requirement on
every triple of pairwise adjacent vertices. -/
theorem graph_cover_iff_adj (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    IsCover (graphTriangles G) C ↔
      ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C := by
  constructor
  · intro hC u v w huv huw hvw
    obtain ⟨e, he⟩ := hC (triangleEdges u v w)
      (mem_graphTriangles_iff.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩)
    obtain ⟨heT, heC⟩ := mem_inter.mp he
    rcases mem_triangleEdges.mp heT with rfl | rfl | rfl
    · exact Or.inl heC
    · exact Or.inr (Or.inl heC)
    · exact Or.inr (Or.inr heC)
  · intro hC T hT
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := mem_graphTriangles_iff.mp hT
    rcases hC u v w huv huw hvw with he | he | he
    · exact ⟨s(u, v), mem_inter.mpr ⟨by simp, he⟩⟩
    · exact ⟨s(u, w), mem_inter.mpr ⟨by simp, he⟩⟩
    · exact ⟨s(v, w), mem_inter.mpr ⟨by simp, he⟩⟩

theorem graphTriangles_support_subset (G : SimpleGraph V) :
    support (graphTriangles G) ⊆ graphEdges G := by
  intro e he
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  exact (mem_trianglesOn.mp hT).2 heT

/-- A minimum cover can be chosen from the graph's edges. -/
theorem exists_graph_minimumCover (G : SimpleGraph V) :
    ∃ C, C ⊆ graphEdges G ∧ IsCover (graphTriangles G) C ∧ C.card = tau G := by
  obtain ⟨C, hsub, hC, hc⟩ := exists_minimumCover_subset_support (graphTriangles G)
    (fun _ hT => trianglesOn_nonempty hT)
  exact ⟨C, hsub.trans (graphTriangles_support_subset G), hC, hc⟩

/-- An upper bound on the formal τ is equivalent to an ordinary graph-edge
transversal of that size. -/
theorem tau_le_iff (G : SimpleGraph V) (n : ℕ) :
    tau G ≤ n ↔ ∃ C, C ⊆ graphEdges G ∧
      IsCover (graphTriangles G) C ∧ C.card ≤ n := by
  constructor
  · intro h
    obtain ⟨C, hsub, hC, hc⟩ := exists_graph_minimumCover G
    exact ⟨C, hsub, hC, hc ▸ h⟩
  · rintro ⟨C, _, hC, hc⟩
    exact hC.number_le.trans hc

/-- The formal ν is the maximum size over actual edge-disjoint graph triangles. -/
theorem le_nu_iff (G : SimpleGraph V) (n : ℕ) :
    n ≤ nu G ↔ ∃ P, IsPacking (graphTriangles G) P ∧ n ≤ P.card := by
  constructor
  · intro h
    exact ⟨maximumPacking (graphTriangles G), (maximumPacking_spec _).1, h⟩
  · rintro ⟨P, hP, hc⟩
    exact hc.trans hP.card_le

end TuzaBound
end

section
-- TuzaBound.Basic.Coloring
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Red and blue edges in finite families of three-edge sets. -/


namespace TuzaBound

open Finset

variable {E : Type*} [DecidableEq E]

/-- The red edges used by a family. -/
def redEdges (R : Finset E) (P : Finset (Finset E)) : Finset E :=
  support P ∩ R

/-- Every edge outside the specified red set is blue. -/
def blueEdges (R : Finset E) (P : Finset (Finset E)) : Finset E :=
  support P \ R

/-- Each member has exactly three edges, exactly one of which is red. -/
def ColoredFamily (F : Finset (Finset E)) (R : Finset E) : Prop :=
  ∀ T ∈ F, T.card = 3 ∧ (T ∩ R).card = 1

@[simp] theorem mem_redEdges {R : Finset E} {P : Finset (Finset E)} {e : E} :
    e ∈ redEdges R P ↔ e ∈ support P ∧ e ∈ R := by
  simp [redEdges]

@[simp] theorem mem_blueEdges {R : Finset E} {P : Finset (Finset E)} {e : E} :
    e ∈ blueEdges R P ↔ e ∈ support P ∧ e ∉ R := by
  simp [blueEdges]

theorem redEdges_subset_support (R : Finset E) (P : Finset (Finset E)) :
    redEdges R P ⊆ support P := inter_subset_left

theorem redEdges_subset_red (R : Finset E) (P : Finset (Finset E)) :
    redEdges R P ⊆ R := inter_subset_right

theorem blueEdges_subset_support (R : Finset E) (P : Finset (Finset E)) :
    blueEdges R P ⊆ support P := sdiff_subset

theorem redEdges_disjoint_blueEdges (R : Finset E) (P : Finset (Finset E)) :
    Disjoint (redEdges R P) (blueEdges R P) := by
  apply disjoint_left.mpr
  intro e heR heB
  exact (mem_blueEdges.mp heB).2 (mem_redEdges.mp heR).2

theorem blueEdges_disjoint_red (R : Finset E) (P : Finset (Finset E)) :
    Disjoint (blueEdges R P) R := by
  apply disjoint_left.mpr
  intro e heB heR
  exact (mem_blueEdges.mp heB).2 heR

@[simp] theorem redEdges_union_blueEdges (R : Finset E) (P : Finset (Finset E)) :
    redEdges R P ∪ blueEdges R P = support P := by
  ext e
  by_cases he : e ∈ R <;> simp [redEdges, blueEdges, he]

theorem card_blueEdges_add_card_redEdges (R : Finset E) (P : Finset (Finset E)) :
    (blueEdges R P).card + (redEdges R P).card = (support P).card := by
  exact card_sdiff_add_card_inter (support P) R

theorem redEdges_eq_biUnion (R : Finset E) (P : Finset (Finset E)) :
    redEdges R P = P.biUnion (fun T => T ∩ R) := by
  ext e
  constructor
  · intro he
    obtain ⟨heP, heR⟩ := mem_redEdges.mp he
    obtain ⟨T, hT, heT⟩ := mem_support.mp heP
    exact mem_biUnion.mpr ⟨T, hT, mem_inter.mpr ⟨heT, heR⟩⟩
  · intro he
    obtain ⟨T, hT, heTR⟩ := mem_biUnion.mp he
    obtain ⟨heT, heR⟩ := mem_inter.mp heTR
    exact mem_redEdges.mpr ⟨mem_support.mpr ⟨T, hT, heT⟩, heR⟩

theorem ColoredFamily.subfamily {F F' : Finset (Finset E)} {R : Finset E}
    (hF : ColoredFamily F R) (hsub : F' ⊆ F) : ColoredFamily F' R :=
  fun T hT => hF T (hsub hT)

theorem ColoredFamily.residual {F : Finset (Finset E)} {R C : Finset E}
    (hF : ColoredFamily F R) : ColoredFamily (residual F C) R :=
  hF.subfamily (filter_subset _ _)

theorem ColoredFamily.member_nonempty {F : Finset (Finset E)} {R T : Finset E}
    (hF : ColoredFamily F R) (hT : T ∈ F) : T.Nonempty := by
  apply card_pos.mp
  rw [(hF T hT).1]
  decide

theorem ColoredFamily.member_blue_card {F : Finset (Finset E)} {R T : Finset E}
    (hF : ColoredFamily F R) (hT : T ∈ F) : (T \ R).card = 2 := by
  have hsum := card_sdiff_add_card_inter T R
  obtain ⟨hthree, hone⟩ := hF T hT
  omega

theorem ColoredFamily.red_eq_singleton {F : Finset (Finset E)} {R T : Finset E}
    {e : E} (hF : ColoredFamily F R) (hT : T ∈ F) (heT : e ∈ T) (heR : e ∈ R) :
    T ∩ R = {e} := by
  obtain ⟨r, hr⟩ := card_eq_one.mp (hF T hT).2
  have he : e ∈ ({r} : Finset E) := hr ▸ mem_inter.mpr ⟨heT, heR⟩
  have her : e = r := mem_singleton.mp he
  subst e
  exact hr

/-- Different members of a packing have different singleton red intersections. -/
theorem IsPacking.red_inter_injective {F P : Finset (Finset E)} {R : Finset E}
    (hP : IsPacking F P) (hF : ColoredFamily F R) {T U : Finset E}
    (hT : T ∈ P) (hU : U ∈ P) (heq : T ∩ R = U ∩ R) : T = U := by
  by_contra hne
  have hn : (T ∩ R).Nonempty := card_pos.mp (by rw [(hF T (hP.1 hT)).2]; decide)
  obtain ⟨e, he⟩ := hn
  have heU : e ∈ U ∩ R := heq ▸ he
  exact disjoint_left.mp (hP.2 hT hU hne) (mem_inter.mp he).1 (mem_inter.mp heU).1

theorem IsPacking.card_redEdges {F P : Finset (Finset E)} {R : Finset E}
    (hP : IsPacking F P) (hF : ColoredFamily F R) :
    (redEdges R P).card = P.card := by
  rw [redEdges_eq_biUnion]
  have hd : (P : Set (Finset E)).Pairwise
      (fun T U => Disjoint (T ∩ R) (U ∩ R)) := by
    intro T hT U hU hne
    exact (hP.2 hT hU hne).mono inter_subset_left inter_subset_left
  rw [card_biUnion hd]
  calc
    ∑ T ∈ P, (T ∩ R).card = ∑ _T ∈ P, 1 := by
      apply sum_congr rfl
      intro T hT
      exact (hF T (hP.1 hT)).2
    _ = P.card := by simp

theorem IsPacking.card_blueEdges {F P : Finset (Finset E)} {R : Finset E}
    (hP : IsPacking F P) (hF : ColoredFamily F R) :
    (blueEdges R P).card = 2 * P.card := by
  have hsum := card_blueEdges_add_card_redEdges R P
  have hred := hP.card_redEdges hF
  have hsupport := hP.card_support_uniform (fun T hT => (hF T (hP.1 hT)).1)
  omega

/-- A residual member meets the parent support precisely in its unique red
edge. Maximality supplies a nonempty intersection; the color count identifies it. -/
theorem residual_inter_support_eq_inter_red {F P : Finset (Finset E)}
    {R T : Finset E} (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hT : T ∈ residual F (blueEdges R P)) : T ∩ support P = T ∩ R := by
  obtain ⟨hTF, hdis⟩ := mem_residual.mp hT
  have hsub : T ∩ support P ⊆ T ∩ R := by
    intro e he
    obtain ⟨heT, heP⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨heT, ?_⟩
    by_contra heR
    exact disjoint_left.mp hdis heT (mem_blueEdges.mpr ⟨heP, heR⟩)
  apply Subset.antisymm hsub
  intro e he
  obtain ⟨f, hf⟩ := hP.meets_support hTF (hF.member_nonempty hTF)
  have hsmall : (T ∩ R).card ≤ 1 := by rw [(hF T hTF).2]
  have hef : e = f := card_le_one.mp hsmall e he f (hsub hf)
  subst e
  exact hf

/-- The residual consists of the family members meeting the parent support
exactly in their red edge. -/
theorem mem_residual_blueEdges_iff {F P : Finset (Finset E)} {R T : Finset E}
    (hF : ColoredFamily F R) (hP : IsMaximumPacking F P) :
    T ∈ residual F (blueEdges R P) ↔ T ∈ F ∧ T ∩ support P = T ∩ R := by
  constructor
  · intro hT
    exact ⟨(mem_residual.mp hT).1, residual_inter_support_eq_inter_red hF hP hT⟩
  · rintro ⟨hTF, heq⟩
    refine mem_residual.mpr ⟨hTF, disjoint_left.mpr ?_⟩
    intro e heT heB
    obtain ⟨heP, heR⟩ := mem_blueEdges.mp heB
    have he : e ∈ T ∩ R := heq ▸ mem_inter.mpr ⟨heT, heP⟩
    exact heR (mem_inter.mp he).2

theorem residual_red_subset_parent_red {F P : Finset (Finset E)} {R T : Finset E}
    (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hT : T ∈ residual F (blueEdges R P)) : T ∩ R ⊆ redEdges R P := by
  intro e he
  have heP : e ∈ T ∩ support P :=
    (residual_inter_support_eq_inter_red hF hP hT).symm ▸ he
  exact mem_redEdges.mpr ⟨(mem_inter.mp heP).2, (mem_inter.mp he).2⟩

theorem IsPacking.redEdges_subset_parent {F P Q : Finset (Finset E)}
    {R : Finset E} (hQ : IsPacking (residual F (blueEdges R P)) Q)
    (hF : ColoredFamily F R) (hP : IsMaximumPacking F P) :
    redEdges R Q ⊆ redEdges R P := by
  intro e he
  obtain ⟨heQ, heR⟩ := mem_redEdges.mp he
  obtain ⟨T, hT, heT⟩ := mem_support.mp heQ
  exact residual_red_subset_parent_red hF hP (hQ.1 hT)
    (mem_inter.mpr ⟨heT, heR⟩)

/-- Blue residual edges avoid the parent support. -/
theorem IsPacking.blueEdges_disjoint_parent_support {F P Q : Finset (Finset E)}
    {R : Finset E} (hQ : IsPacking (residual F (blueEdges R P)) Q) :
    Disjoint (blueEdges R Q) (support P) := by
  apply disjoint_left.mpr
  intro e heQ heP
  obtain ⟨heQ, heR⟩ := mem_blueEdges.mp heQ
  obtain ⟨T, hT, heT⟩ := mem_support.mp heQ
  have hdis := (mem_residual.mp (hQ.1 hT)).2
  exact disjoint_left.mp hdis heT (mem_blueEdges.mpr ⟨heP, heR⟩)

theorem IsPacking.support_inter_parent_eq_redEdges {F P Q : Finset (Finset E)}
    {R : Finset E} (hQ : IsPacking (residual F (blueEdges R P)) Q)
    (hF : ColoredFamily F R) (hP : IsMaximumPacking F P) :
    support Q ∩ support P = redEdges R Q := by
  ext e
  constructor
  · intro he
    obtain ⟨heQ, heP⟩ := mem_inter.mp he
    refine mem_redEdges.mpr ⟨heQ, ?_⟩
    by_contra heR
    exact disjoint_left.mp hQ.blueEdges_disjoint_parent_support
      (mem_blueEdges.mpr ⟨heQ, heR⟩) heP
  · intro he
    exact mem_inter.mpr ⟨(mem_redEdges.mp he).1,
      (mem_redEdges.mp (hQ.redEdges_subset_parent hF hP he)).1⟩

/-- Packing members whose red edge occurs in no other member of the family. -/
noncomputable def privateRedPages (F : Finset (Finset E)) (R : Finset E)
    (P : Finset (Finset E)) : Finset (Finset E) := by
  classical
  exact P.filter (fun T => ∀ U ∈ F, U ∩ R = T ∩ R → U = T)

@[simp] theorem mem_privateRedPages {F P : Finset (Finset E)} {R T : Finset E} :
    T ∈ privateRedPages F R P ↔ T ∈ P ∧ ∀ U ∈ F, U ∩ R = T ∩ R → U = T := by
  classical
  simp [privateRedPages]

theorem privateRedPages_subset (F : Finset (Finset E)) (R : Finset E)
    (P : Finset (Finset E)) : privateRedPages F R P ⊆ P := by
  intro T hT
  exact (mem_privateRedPages.mp hT).1

/-- A cover may omit these private red edges if it contains the corresponding
blue edges. Only their own triangles could lose a selected red edge. -/
theorem IsCover.sdiff_privateRed {F P U : Finset (Finset E)} {R C : Finset E}
    (hC : IsCover F C) (hF : ColoredFamily F R) (hP : IsPacking F P)
    (hU : U ⊆ privateRedPages F R P) (hblue : blueEdges R U ⊆ C) :
    IsCover F (C \ redEdges R U) := by
  intro T hT
  obtain ⟨e, he⟩ := hC T hT
  obtain ⟨heT, heC⟩ := mem_inter.mp he
  by_cases heU : e ∈ redEdges R U
  · obtain ⟨heSupport, heR⟩ := mem_redEdges.mp heU
    obtain ⟨S, hS, heS⟩ := mem_support.mp heSupport
    obtain ⟨hSP, hprivate⟩ := mem_privateRedPages.mp (hU hS)
    have hTS : T = S := hprivate T hT
      ((hF.red_eq_singleton hT heT heR).trans
        (hF.red_eq_singleton (hP.1 hSP) heS heR).symm)
    subst T
    have hblueCard := hF.member_blue_card (hP.1 hSP)
    obtain ⟨f, hf⟩ := card_pos.mp (show 0 < (S \ R).card by omega)
    obtain ⟨hfS, hfR⟩ := mem_sdiff.mp hf
    have hfC := hblue (mem_blueEdges.mpr ⟨mem_support.mpr ⟨S, hS, hfS⟩, hfR⟩)
    exact ⟨f, mem_inter.mpr ⟨hfS, mem_sdiff.mpr ⟨hfC,
      fun hfRed => hfR (mem_redEdges.mp hfRed).2⟩⟩⟩
  · exact ⟨e, mem_inter.mpr ⟨heT, mem_sdiff.mpr ⟨heC, heU⟩⟩⟩

theorem card_sdiff_privateRed {F P U : Finset (Finset E)} {R C : Finset E}
    (hF : ColoredFamily F R) (hP : IsPacking F P)
    (hU : U ⊆ privateRedPages F R P) (hred : redEdges R U ⊆ C) :
    (C \ redEdges R U).card + U.card = C.card := by
  have hpack := hP.subfamily (hU.trans (privateRedPages_subset F R P))
  have hcard := card_sdiff_add_card_inter C (redEdges R U)
  rw [inter_eq_right.mpr hred, hpack.card_redEdges hF] at hcard
  exact hcard

/-- The second colored cover is the parent blue edges and a residual maximum
packing, with every residual-private red edge deleted. -/
theorem second_colored_cover {F P Q : Finset (Finset E)} {R : Finset E}
    (hF : ColoredFamily F R) (hP : IsPacking F P)
    (hQ : IsMaximumPacking (residual F (blueEdges R P)) Q) :
    transversalNumber F + (privateRedPages (residual F (blueEdges R P)) R Q).card
      ≤ 2 * P.card + 3 * Q.card := by
  let S := residual F (blueEdges R P)
  let U := privateRedPages S R Q
  have hS : ColoredFamily S R := hF.residual
  have hU : U ⊆ privateRedPages S R Q := Subset.refl _
  have hUP : U ⊆ Q := privateRedPages_subset S R Q
  have hcover : IsCover S (support Q) :=
    hQ.support_covers (fun _ hT => hS.member_nonempty hT)
  have hblue : blueEdges R U ⊆ support Q :=
    (blueEdges_subset_support _ _).trans (support_mono hUP)
  have hred : redEdges R U ⊆ support Q :=
    (redEdges_subset_support _ _).trans (support_mono hUP)
  have hremoved := hcover.sdiff_privateRed hS hQ.1 hU hblue
  have hsize := card_sdiff_privateRed hS hQ.1 hU hred
  have hQsize := hQ.1.card_support_uniform (fun T hT => (hS T (hQ.1.1 hT)).1)
  have hPblue := hP.card_blueEdges hF
  have hbound := (cover_union_residual hremoved).number_le
  have hunion := card_union_le (blueEdges R P) (support Q \ redEdges R U)
  change transversalNumber F + U.card ≤ _
  omega

end TuzaBound
end

section
-- TuzaBound.Colored.Family
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The complete family of triangles with one red edge. -/


namespace TuzaBound

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete family of triangles with exactly one red edge.
The ambient graph has edge set A; membership in R means red. -/
noncomputable def oneRedTriangles (A R : Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (trianglesOn A).filter (fun T => (T ∩ R).card = 1)

@[simp] theorem mem_oneRedTriangles {A R T : Finset (Sym2 V)} :
    T ∈ oneRedTriangles A R ↔ IsTriangle T ∧ T ⊆ A ∧ (T ∩ R).card = 1 := by
  classical
  simp [oneRedTriangles, and_assoc]

theorem oneRedTriangles_colored (A R : Finset (Sym2 V)) :
    ColoredFamily (oneRedTriangles A R) R := by
  intro T hT
  obtain ⟨ht, _, hr⟩ := mem_oneRedTriangles.mp hT
  exact ⟨ht.card_eq_three, hr⟩

/-- Deleting any edge set preserves completeness of the colored family. -/
theorem oneRedTriangles_sdiff (A R C : Finset (Sym2 V)) :
    oneRedTriangles (A \ C) R = residual (oneRedTriangles A R) C := by
  classical
  ext T
  simp only [oneRedTriangles, mem_filter, trianglesOn_sdiff, mem_residual]
  tauto

theorem oneRedTriangles_subset {A R : Finset (Sym2 V)} :
    oneRedTriangles A R ⊆ trianglesOn A := by
  classical
  exact filter_subset _ _

end TuzaBound
end

section
-- TuzaBound.Construction.Types
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Triangle types relative to the edges of a maximum packing. -/


namespace TuzaBound

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Type j means exactly j edges in the fixed old edge set O. -/
noncomputable def typeFamily (A O : Finset (Sym2 V)) (j : ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (trianglesOn A).filter (fun T => (T ∩ O).card = j)

@[simp] theorem mem_typeFamily {A O T : Finset (Sym2 V)} {j : ℕ} :
    T ∈ typeFamily A O j ↔ T ∈ trianglesOn A ∧ (T ∩ O).card = j := by
  classical
  simp [typeFamily]

theorem typeFamily_subset (A O : Finset (Sym2 V)) (j : ℕ) :
    typeFamily A O j ⊆ trianglesOn A := by
  classical
  exact filter_subset _ _

theorem typeFamily_sdiff (A O C : Finset (Sym2 V)) (j : ℕ) :
    typeFamily (A \ C) O j = residual (typeFamily A O j) C := by
  classical
  ext T
  simp only [typeFamily, mem_filter, trianglesOn_sdiff, mem_residual]
  tauto

theorem typeOne_colored (A O : Finset (Sym2 V)) :
    ColoredFamily (typeFamily A O 1) O := by
  intro T hT
  obtain ⟨ht, hc⟩ := mem_typeFamily.mp hT
  exact ⟨trianglesOn_card ht, hc⟩

/-- In a triangle, two old edges are equivalent to one new edge. -/
theorem typeTwo_eq_oneRed (A O : Finset (Sym2 V)) :
    typeFamily A O 2 = oneRedTriangles A (A \ O) := by
  ext T
  simp only [mem_typeFamily, mem_oneRedTriangles, mem_trianglesOn]
  constructor
  · rintro ⟨⟨hT, hsub⟩, hold⟩
    refine ⟨hT, hsub, ?_⟩
    have heq : T ∩ (A \ O) = T \ O := by
      ext e
      simp only [mem_inter, mem_sdiff]
      constructor
      · tauto
      · exact fun ⟨he, hno⟩ => ⟨he, hsub he, hno⟩
    rw [heq]
    have hpartition := card_sdiff_add_card_inter T O
    have hcard := hT.card_eq_three
    omega
  · rintro ⟨hT, hsub, hnew⟩
    refine ⟨⟨hT, hsub⟩, ?_⟩
    have heq : T ∩ (A \ O) = T \ O := by
      ext e
      simp only [mem_inter, mem_sdiff]
      constructor
      · tauto
      · exact fun ⟨he, hno⟩ => ⟨he, hsub he, hno⟩
    rw [heq] at hnew
    have hpartition := card_sdiff_add_card_inter T O
    have hcard := hT.card_eq_three
    omega

theorem typeTwo_colored (A O : Finset (Sym2 V)) :
    ColoredFamily (typeFamily A O 2) (A \ O) := by
  rw [typeTwo_eq_oneRed]
  exact oneRedTriangles_colored _ _

theorem new_edge_forces_typeTwo {A O T : Finset (Sym2 V)}
    (hT : T ∈ trianglesOn A) (hold : 2 ≤ (T ∩ O).card)
    {e : Sym2 V} (he : e ∈ T \ O) : T ∈ typeFamily A O 2 := by
  refine mem_typeFamily.mpr ⟨hT, ?_⟩
  have hnew : 0 < (T \ O).card := card_pos.mpr ⟨e, he⟩
  have hpartition := card_sdiff_add_card_inter T O
  have hcard := trianglesOn_card hT
  omega

theorem maximumPacking_old_nonempty {A : Finset (Sym2 V)}
    {P : Finset (Finset (Sym2 V))} (hP : IsMaximumPacking (trianglesOn A) P)
    {T : Finset (Sym2 V)} (hT : T ∈ trianglesOn A) :
    1 ≤ (T ∩ support P).card := by
  exact card_pos.mpr (hP.meets_support hT (trianglesOn_nonempty hT))

/-- After deleting a maximum packing of type-1 triangles, every remaining
triangle has at least two old edges. -/
theorem old_card_ge_two_after_typeOne {A : Finset (Sym2 V)}
    {P Q : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsMaximumPacking (typeFamily A (support P) 1) Q)
    {T : Finset (Sym2 V)} (hT : T ∈ trianglesOn (A \ support Q)) :
    2 ≤ (T ∩ support P).card := by
  rw [trianglesOn_sdiff] at hT
  obtain ⟨ht, hd⟩ := mem_residual.mp hT
  have hpos := maximumPacking_old_nonempty hP ht
  by_contra hn
  have hone : (T ∩ support P).card = 1 := by omega
  have htype : T ∈ typeFamily A (support P) 1 := mem_typeFamily.mpr ⟨ht, hone⟩
  obtain ⟨e, he⟩ := hQ.meets_support htype (trianglesOn_nonempty ht)
  exact disjoint_left.mp hd (mem_inter.mp he).1 (mem_inter.mp he).2

/-- The old edges left after deleting the type-1 packing are counted exactly. -/
theorem remaining_old_card {A : Finset (Sym2 V)}
    {P Q : Finset (Finset (Sym2 V))}
    (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    (support P \ support Q).card + Q.card = 3 * P.card := by
  have hred := hQ.card_redEdges (typeOne_colored A (support P))
  have hpartition := card_sdiff_add_card_inter (support P) (support Q)
  have hp := hP.card_support_uniform (fun T hT => trianglesOn_card (hP.1 hT))
  change (support Q ∩ support P).card = Q.card at hred
  rw [inter_comm] at hred
  omega

/-- A packing in the remaining graph can be combined with the deleted packing. -/
theorem deleted_packing_card_add_le {A : Finset (Sym2 V)}
    {P Q : Finset (Finset (Sym2 V))}
    (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (trianglesOn (A \ support P)) Q) :
    P.card + Q.card ≤ packingNumber (trianglesOn A) := by
  have hQ' : IsPacking (trianglesOn A) Q :=
    hQ.mono_family (trianglesOn_mono sdiff_subset)
  have hd : Disjoint (support P) (support Q) := by
    apply disjoint_left.mpr
    intro e heP heQ
    obtain ⟨T, hT, heT⟩ := mem_support.mp heQ
    exact (mem_sdiff.mp ((mem_trianglesOn.mp (hQ.1 hT)).2 heT)).2 heP
  have hPQ := hP.union hQ' hd
  have hdis := disjoint_of_support_disjoint
    (fun T hT => trianglesOn_nonempty (hP.1 hT)) hd
  simpa [card_union_of_disjoint hdis] using hPQ.card_le

end TuzaBound
end

section
-- TuzaBound.Books.Families
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Finite page choices in books. -/


namespace TuzaBound
namespace Books

open Finset

variable {E I : Type*} [DecidableEq E] [Fintype I]

/-- One page is selected for each index. -/
def ChoosesPages (pages : I → Finset (Finset E)) (f : I → Finset E) : Prop :=
  ∀ i, f i ∈ pages i

/-- The family obtained by choosing one page from each book. -/
def choice (f : I → Finset E) : Finset (Finset E) :=
  Finset.univ.image f

@[simp] theorem mem_choice {f : I → Finset E} {T : Finset E} :
    T ∈ choice f ↔ ∃ i, f i = T := by
  simp [choice]

/-- Distinct books may share original vertices, but not edges. -/
def DisjointSupports (pages : I → Finset (Finset E)) : Prop :=
  Pairwise (fun i j => Disjoint (support (pages i)) (support (pages j)))

omit [Fintype I] in
theorem page_subset_support {pages : I → Finset (Finset E)} {i : I}
    {T : Finset E} (hT : T ∈ pages i) : T ⊆ support (pages i) := by
  intro e he
  exact mem_support.mpr ⟨T, hT, he⟩

omit [DecidableEq E] [Fintype I] in
theorem exists_choice {pages : I → Finset (Finset E)}
    (hne : ∀ i, (pages i).Nonempty) :
    ∃ f, ChoosesPages pages f := by
  classical
  choose f hf using hne
  exact ⟨f, hf⟩

omit [Fintype I] in
theorem choices_pairwise_disjoint {pages : I → Finset (Finset E)}
    (hd : DisjointSupports pages) {f : I → Finset E}
    (hf : ChoosesPages pages f) : Pairwise (fun i j => Disjoint (f i) (f j)) := by
  intro i j hij
  exact (hd hij).mono (page_subset_support (hf i)) (page_subset_support (hf j))

omit [Fintype I] in
/-- Nonempty pages in different books cannot become the same chosen page. -/
theorem choice_injective {pages : I → Finset (Finset E)}
    (hd : DisjointSupports pages)
    (hne : ∀ i T, T ∈ pages i → T.Nonempty) {f : I → Finset E}
    (hf : ChoosesPages pages f) : Function.Injective f := by
  intro i j hij
  by_contra hneij
  have hdis := choices_pairwise_disjoint hd hf hneij
  obtain ⟨e, he⟩ := hne i (f i) (hf i)
  exact Finset.disjoint_left.mp hdis he (hij ▸ he)

theorem card_choice {pages : I → Finset (Finset E)}
    (hd : DisjointSupports pages)
    (hne : ∀ i T, T ∈ pages i → T.Nonempty) {f : I → Finset E}
    (hf : ChoosesPages pages f) : (choice f).card = Fintype.card I := by
  rw [choice, Finset.card_image_of_injective _ (choice_injective hd hne hf)]
  exact Finset.card_univ

/-- Every page choice is a packing when all pages belong to the family and
the supports of distinct books are disjoint. -/
theorem choice_isPacking {F : Finset (Finset E)}
    {pages : I → Finset (Finset E)}
    (hF : ∀ i, pages i ⊆ F) (hd : DisjointSupports pages)
    {f : I → Finset E} (hf : ChoosesPages pages f) :
    IsPacking F (choice f) := by
  refine ⟨?_, ?_⟩
  · intro T hT
    obtain ⟨i, rfl⟩ := mem_choice.mp hT
    exact hF i (hf i)
  · intro T hT U hU hTU
    obtain ⟨i, rfl⟩ := mem_choice.mp hT
    obtain ⟨j, rfl⟩ := mem_choice.mp hU
    apply choices_pairwise_disjoint hd hf
    intro hij
    exact hTU (congrArg f hij)

/-- A known upper bound on every packing makes all full page choices maximum. -/
theorem choice_isMaximumPacking {F : Finset (Finset E)}
    {pages : I → Finset (Finset E)}
    (hF : ∀ i, pages i ⊆ F) (hd : DisjointSupports pages)
    (hne : ∀ i T, T ∈ pages i → T.Nonempty)
    (hbound : ∀ P, IsPacking F P → P.card ≤ Fintype.card I)
    {f : I → Finset E} (hf : ChoosesPages pages f) :
    IsMaximumPacking F (choice f) := by
  refine ⟨choice_isPacking hF hd hf, ?_⟩
  intro P hP
  rw [card_choice hd hne hf]
  exact hbound P hP

/-- Every page choice meets each member of the family. -/
def EveryChoiceMeets (F : Finset (Finset E))
    (pages : I → Finset (Finset E)) : Prop :=
  ∀ f, ChoosesPages pages f → ∀ T ∈ F, ∃ i, ¬ Disjoint T (f i)

/-- Maximum page choices give the required maximality when family members
are nonempty. -/
theorem everyChoiceMeets_of_maximum {F : Finset (Finset E)}
    {pages : I → Finset (Finset E)}
    (hne : ∀ T ∈ F, T.Nonempty)
    (hmax : ∀ f, ChoosesPages pages f → IsMaximumPacking F (choice f)) :
    EveryChoiceMeets F pages := by
  intro f hf T hT
  obtain ⟨e, he⟩ := (hmax f hf).meets_support hT (hne T hT)
  obtain ⟨U, hU, heU⟩ := mem_support.mp (Finset.mem_inter.mp he).2
  obtain ⟨i, rfl⟩ := mem_choice.mp hU
  refine ⟨i, ?_⟩
  intro hdis
  exact Finset.disjoint_left.mp hdis (Finset.mem_inter.mp he).1 heU

/-- If every full page choice meets a family member, one book has all its
pages meeting that member. -/
theorem exists_book_all_pages_meet {F : Finset (Finset E)}
    {pages : I → Finset (Finset E)} (hchoice : EveryChoiceMeets F pages)
    {T : Finset E} (hT : T ∈ F) :
    ∃ i, ∀ U ∈ pages i, ¬ Disjoint T U := by
  classical
  by_contra hnone
  push Not at hnone
  choose f hf hdis using hnone
  obtain ⟨i, hi⟩ := hchoice f hf T hT
  exact hi (hdis i)

theorem exists_book_all_pages_meet_of_maximum {F : Finset (Finset E)}
    {pages : I → Finset (Finset E)}
    (hne : ∀ T ∈ F, T.Nonempty)
    (hmax : ∀ f, ChoosesPages pages f → IsMaximumPacking F (choice f))
    {T : Finset E} (hT : T ∈ F) :
    ∃ i, ∀ U ∈ pages i, ¬ Disjoint T U :=
  exists_book_all_pages_meet (everyChoiceMeets_of_maximum hne hmax) hT

end Books
end TuzaBound
end

section
-- TuzaBound.Books.Cover
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
Books with one to three pages and their covers: Lemma 2.2.

A two-page cover includes the opposite vertex pair. Restricting the cover to the
graph's edges preserves coverage and can only reduce its size.
-/


namespace TuzaBound

open Finset
open scoped BigOperators

variable {V : Type*}

/-- Books with one, two, or three distinct pages and their actual vertices. -/
inductive Book (V : Type*) where
  | single (u v x : V) (vertices : [u, v, x].Nodup)
  | double (u v x y : V) (vertices : [u, v, x, y].Nodup)
  | triple (u v x y z : V) (vertices : [u, v, x, y, z].Nodup)

namespace Book

def spine : Book V → Sym2 V
  | .single u v _ _ => s(u, v)
  | .double u v _ _ _ => s(u, v)
  | .triple u v _ _ _ _ => s(u, v)

/-- Only a two-page book has an opposite edge relevant to its cover. -/
def opposite : Book V → Option (Sym2 V)
  | .single .. => none
  | .double _ _ x y _ => some s(x, y)
  | .triple .. => none

def pageCount : Book V → ℕ
  | .single .. => 1
  | .double .. => 2
  | .triple .. => 3

variable [DecidableEq V]

def pages : Book V → Finset (Finset (Sym2 V))
  | .single u v x _ => {triangleEdges u v x}
  | .double u v x y _ => {triangleEdges u v x, triangleEdges u v y}
  | .triple u v x y z _ =>
      {triangleEdges u v x, triangleEdges u v y, triangleEdges u v z}

def cover : Book V → Finset (Sym2 V)
  | .single u v x _ => triangleEdges u v x
  | .double u v x y _ => {s(u, v), s(x, y)}
  | .triple u v _ _ _ _ => {s(u, v)}

omit [DecidableEq V] in
@[simp] theorem opposite_double (u v x y : V) (h : [u, v, x, y].Nodup) :
    (Book.double u v x y h).opposite = some s(x, y) := rfl

@[simp] theorem cover_double (u v x y : V) (h : [u, v, x, y].Nodup) :
    (Book.double u v x y h).cover = {s(u, v), s(x, y)} := rfl

theorem pages_ne {u v x y : V} (h : [u, v, x, y].Nodup) :
    triangleEdges u v x ≠ triangleEdges u v y := by
  have hd : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
    simpa [List.nodup_cons, and_assoc] using h
  intro heq
  have hx : s(u, x) ∈ triangleEdges u v y := heq ▸ (by simp)
  simp only [mem_triangleEdges, Sym2.eq_iff] at hx
  aesop

theorem pages_nonempty (b : Book V) : b.pages.Nonempty := by
  cases b <;> simp [pages]

theorem pages_card (b : Book V) : b.pages.card = b.pageCount := by
  cases b with
  | single u v x h => simp [pages, pageCount]
  | double u v x y h => simp [pages, pageCount, pages_ne h]
  | triple u v x y z h =>
    have hxy : [u, v, x, y].Nodup := by simp_all [List.nodup_cons]
    have hxz : [u, v, x, z].Nodup := by simp_all [List.nodup_cons]
    have hyz : [u, v, y, z].Nodup := by simp_all [List.nodup_cons]
    simp [pages, pageCount, pages_ne hxy, pages_ne hxz, pages_ne hyz]

theorem pages_card_le_three (b : Book V) : b.pages.card ≤ 3 := by
  rw [pages_card]
  cases b <;> simp [pageCount]

theorem page_isTriangle (b : Book V) {T : Finset (Sym2 V)} (hT : T ∈ b.pages) :
    IsTriangle T := by
  cases b with
  | single u v x h =>
    simp only [pages, mem_singleton] at hT
    subst T
    apply isTriangle_triangleEdges <;> simp_all [List.nodup_cons]
  | double u v x y h =>
    simp only [pages, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl <;>
      apply isTriangle_triangleEdges <;> simp_all [List.nodup_cons]
  | triple u v x y z h =>
    simp only [pages, mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;>
      apply isTriangle_triangleEdges <;> simp_all [List.nodup_cons]

theorem spine_mem_page (b : Book V) {T : Finset (Sym2 V)} (hT : T ∈ b.pages) :
    b.spine ∈ T := by
  cases b <;> simp_all [pages, spine] <;> aesop

theorem cover_card_add_pages_card_le_four (b : Book V) :
    b.cover.card + b.pages.card ≤ 4 := by
  rw [pages_card]
  cases b with
  | single u v x h =>
    have huv : u ≠ v := by simp_all [List.nodup_cons]
    have hux : u ≠ x := by simp_all [List.nodup_cons]
    have hvx : v ≠ x := by simp_all [List.nodup_cons]
    simp [cover, pageCount, triangleEdges_card huv hux hvx]
  | double u v x y h =>
    have hc : ({s(u, v), s(x, y)} : Finset (Sym2 V)).card ≤ 2 := card_le_two
    simp only [cover, pageCount]
    omega
  | triple u v x y z h => simp [cover, pageCount]

/-- Meeting every page of an actual book forces a triangle to meet its cover. -/
theorem meets_cover (b : Book V) {T : Finset (Sym2 V)} (hT : IsTriangle T)
    (hmeet : ∀ U ∈ b.pages, (T ∩ U).Nonempty) : (T ∩ b.cover).Nonempty := by
  cases b with
  | single u v x h => exact hmeet (triangleEdges u v x) (by simp [pages])
  | double u v x y h =>
    by_cases he : s(u, v) ∈ T
    · exact ⟨s(u, v), mem_inter.mpr ⟨he, by simp [cover]⟩⟩
    · have hop := two_page_opposite_mem hT h he
        (hmeet (triangleEdges u v x) (by simp [pages]))
        (hmeet (triangleEdges u v y) (by simp [pages]))
      exact ⟨s(x, y), mem_inter.mpr ⟨hop, by simp [cover]⟩⟩
  | triple u v x y z h =>
    have he := three_page_spine hT h
      (hmeet (triangleEdges u v x) (by simp [pages]))
      (hmeet (triangleEdges u v y) (by simp [pages]))
      (hmeet (triangleEdges u v z) (by simp [pages]))
    exact ⟨s(u, v), mem_inter.mpr ⟨he, by simp [cover]⟩⟩

theorem meets_cover_of_not_disjoint (b : Book V) {T : Finset (Sym2 V)}
    (hT : IsTriangle T) (hmeet : ∀ U ∈ b.pages, ¬ Disjoint T U) :
    (T ∩ b.cover).Nonempty := by
  apply b.meets_cover hT
  intro U hU
  obtain ⟨e, heT, heU⟩ := not_disjoint_iff.mp (hmeet U hU)
  exact ⟨e, mem_inter.mpr ⟨heT, heU⟩⟩

/-- Every nonempty family of at most three actual triangles with a common edge
has one of the three book representations above, with that precise spine. -/
theorem exists_representation (S : Finset (Finset (Sym2 V))) (e : Sym2 V)
    (hne : S.Nonempty) (hcard : S.card ≤ 3)
    (htri : ∀ T ∈ S, IsTriangle T) (hspine : ∀ T ∈ S, e ∈ T) :
    ∃ b : Book V, b.pages = S ∧ b.spine = e := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) :=
    Sym2.inductionOn e (fun u v => ⟨u, v, rfl⟩)
  have huv : u ≠ v := by
    obtain ⟨T, hT⟩ := hne
    exact (htri T hT).ne_of_mem (hspine T hT)
  have hr (T : Finset (Sym2 V)) (hT : T ∈ S) :
      ∃ x, u ≠ x ∧ v ≠ x ∧ T = triangleEdges u v x :=
    (htri T hT).exists_third_of_mem (hspine T hT)
  have hcpos : 0 < S.card := card_pos.mpr hne
  have hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with hc | hc | hc
  · obtain ⟨T, rfl⟩ := card_eq_one.mp hc
    obtain ⟨x, hux, hvx, rfl⟩ := hr T (by simp)
    have hv : [u, v, x].Nodup := by simp [List.nodup_cons, huv, hux, hvx]
    exact ⟨.single u v x hv, rfl, rfl⟩
  · obtain ⟨T, U, hTU, rfl⟩ := card_eq_two.mp hc
    obtain ⟨x, hux, hvx, rfl⟩ := hr T (by simp)
    obtain ⟨y, huy, hvy, rfl⟩ := hr U (by simp)
    have hxy : x ≠ y := by rintro rfl; exact hTU rfl
    have hv : [u, v, x, y].Nodup := by
      simp [List.nodup_cons, huv, hux, huy, hvx, hvy, hxy]
    exact ⟨.double u v x y hv, rfl, rfl⟩
  · obtain ⟨T, U, W, hTU, hTW, hUW, rfl⟩ := card_eq_three.mp hc
    obtain ⟨x, hux, hvx, rfl⟩ := hr T (by simp)
    obtain ⟨y, huy, hvy, rfl⟩ := hr U (by simp)
    obtain ⟨z, huz, hvz, rfl⟩ := hr W (by simp)
    have hxy : x ≠ y := by rintro rfl; exact hTU rfl
    have hxz : x ≠ z := by rintro rfl; exact hTW rfl
    have hyz : y ≠ z := by rintro rfl; exact hUW rfl
    have hv : [u, v, x, y, z].Nodup := by
      simp [List.nodup_cons, huv, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz]
    exact ⟨.triple u v x y z hv, rfl, rfl⟩

theorem pages_card_of_opposite {b : Book V} {e : Sym2 V}
    (hop : b.opposite = some e) : b.pages.card = 2 := by
  rw [b.pages_card]
  cases b <;> simp_all [Book.opposite, Book.pageCount]

end Book

variable [DecidableEq V] {I : Type*} [Fintype I]

/-- The union of the actual per-book covers, counting repeated edges only once. -/
def bookFamilyCover (books : I → Book V) : Finset (Sym2 V) :=
  univ.biUnion (fun i => (books i).cover)

theorem bookFamilyCover_covers (books : I → Book V)
    (F : Finset (Finset (Sym2 V))) (htri : ∀ T ∈ F, IsTriangle T)
    (hmeet : ∀ T ∈ F, ∃ i, ∀ U ∈ (books i).pages, ¬ Disjoint T U) :
    IsCover F (bookFamilyCover books) := by
  intro T hT
  obtain ⟨i, hi⟩ := hmeet T hT
  obtain ⟨e, he⟩ := (books i).meets_cover_of_not_disjoint (htri T hT) hi
  exact ⟨e, mem_inter.mpr ⟨(mem_inter.mp he).1,
    mem_biUnion.mpr ⟨i, mem_univ _, (mem_inter.mp he).2⟩⟩⟩

theorem bookFamilyCover_card (books : I → Book V) :
    (bookFamilyCover books).card + (∑ i, (books i).pages.card) ≤
      4 * Fintype.card I := by
  have hu : (bookFamilyCover books).card ≤ ∑ i, (books i).cover.card :=
    card_biUnion_le
  have hs : (∑ i, (books i).cover.card) + (∑ i, (books i).pages.card) ≤
      4 * Fintype.card I := by
    rw [← sum_add_distrib]
    calc
      (∑ i, ((books i).cover.card + (books i).pages.card)) ≤ ∑ _i : I, 4 :=
        sum_le_sum (fun i _ => (books i).cover_card_add_pages_card_le_four)
      _ = 4 * Fintype.card I := by simp [Nat.mul_comm]
  omega

/-- Represent each page family as a book and combine the book covers. -/
theorem exists_cover_of_small_common_spine_books
    (F : Finset (Finset (Sym2 V))) (pages : I → Finset (Finset (Sym2 V)))
    (hne : ∀ i, (pages i).Nonempty) (hcard : ∀ i, (pages i).card ≤ 3)
    (hpages : ∀ i T, T ∈ pages i → IsTriangle T)
    (hspine : ∀ i, ∃ e, ∀ T ∈ pages i, e ∈ T)
    (htri : ∀ T ∈ F, IsTriangle T) (hchoice : Books.EveryChoiceMeets F pages) :
    ∃ C : Finset (Sym2 V), IsCover F C ∧
      C.card + (∑ i, (pages i).card) ≤ 4 * Fintype.card I := by
  classical
  choose spine hs using hspine
  have hb (i : I) : ∃ b : Book V, b.pages = pages i ∧ b.spine = spine i :=
    Book.exists_representation (pages i) (spine i) (hne i) (hcard i) (hpages i) (hs i)
  choose books hbpages hbspine using hb
  refine ⟨bookFamilyCover books, ?_, ?_⟩
  · apply bookFamilyCover_covers books F htri
    intro T hT
    obtain ⟨i, hi⟩ := Books.exists_book_all_pages_meet hchoice hT
    exact ⟨i, by simpa only [hbpages i] using hi⟩
  · simpa only [hbpages] using bookFamilyCover_card books

end TuzaBound
end

section
-- TuzaBound.Construction.FirstCover
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
The first book cover uses a maximum packing and a packing of type-1 triangles.
A two-for-one exchange shows that distinct type-1 pages have distinct parents.
-/


namespace TuzaBound
namespace FirstCover

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Finset (Sym2 V)} {P Q : Finset (Finset (Sym2 V))}

def children (P Q : Finset (Finset (Sym2 V))) (p : Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) := Q.filter (fun q => q ∩ support P ⊆ p)

def pages (P Q : Finset (Finset (Sym2 V))) (p : {T // T ∈ P}) :
    Finset (Finset (Sym2 V)) := insert p.val (children P Q p.val)

omit [Fintype V] in
@[simp] theorem mem_children {p q : Finset (Sym2 V)} :
    q ∈ children P Q p ↔ q ∈ Q ∧ q ∩ support P ⊆ p := by
  simp [children]

omit [Fintype V] in
@[simp] theorem mem_pages {p : {T // T ∈ P}} {T : Finset (Sym2 V)} :
    T ∈ pages P Q p ↔ T = p.val ∨ (T ∈ Q ∧ T ∩ support P ⊆ p.val) := by
  simp [pages]

theorem old_inter_nonempty (hQ : IsPacking (typeFamily A (support P) 1) Q)
    {q : Finset (Sym2 V)} (hq : q ∈ Q) : (q ∩ support P).Nonempty := by
  apply card_pos.mp
  rw [(mem_typeFamily.mp (hQ.1 hq)).2]
  decide

theorem exists_parent (hQ : IsPacking (typeFamily A (support P) 1) Q)
    (q : {T // T ∈ Q}) : ∃ p : {T // T ∈ P}, q.val ∩ support P ⊆ p.val := by
  obtain ⟨e, heq⟩ := card_eq_one.mp (mem_typeFamily.mp (hQ.1 q.property)).2
  have he : e ∈ q.val ∩ support P := by rw [heq]; simp
  obtain ⟨p, hp, hep⟩ := mem_support.mp (mem_inter.mp he).2
  refine ⟨⟨p, hp⟩, ?_⟩
  rw [heq]
  exact singleton_subset_iff.mpr hep

noncomputable def parent (hQ : IsPacking (typeFamily A (support P) 1) Q)
    (q : {T // T ∈ Q}) : {T // T ∈ P} := Classical.choose (exists_parent hQ q)

theorem parent_spec (hQ : IsPacking (typeFamily A (support P) 1) Q)
    (q : {T // T ∈ Q}) : q.val ∩ support P ⊆ (parent hQ q).val :=
  Classical.choose_spec (exists_parent hQ q)

theorem owner_unique (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) {q : Finset (Sym2 V)}
    (hq : q ∈ Q) (p p' : {T // T ∈ P})
    (hp : q ∩ support P ⊆ p.val) (hp' : q ∩ support P ⊆ p'.val) : p = p' := by
  by_contra hne
  have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
  obtain ⟨e, he⟩ := old_inter_nonempty hQ hq
  exact disjoint_left.mp (hP.2 p.property p'.property hval) (hp he) (hp' he)

theorem parent_unique (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) (q : {T // T ∈ Q})
    (p : {T // T ∈ P}) (hp : q.val ∩ support P ⊆ p.val) : p = parent hQ q :=
  owner_unique hP hQ q.property p (parent hQ q) hp (parent_spec hQ q)

theorem parent_injective (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    Function.Injective (parent hQ) := by
  intro q q' heq
  by_contra hne
  have hval : q.val ≠ q'.val := fun h => hne (Subtype.ext h)
  have hqt := (mem_typeFamily.mp (hQ.1 q.property)).1
  have hq't := (mem_typeFamily.mp (hQ.1 q'.property)).1
  have havoid : Disjoint q.val (support (P.erase (parent hQ q).val)) := by
    apply hP.1.disjoint_support_erase (parent hQ q).property
    intro e heq heP
    exact parent_spec hQ q (mem_inter.mpr ⟨heq, heP⟩)
  have havoid' : Disjoint q'.val (support (P.erase (parent hQ q).val)) := by
    apply hP.1.disjoint_support_erase (parent hQ q).property
    intro e heq' heP
    have h := parent_spec hQ q' (mem_inter.mpr ⟨heq', heP⟩)
    simpa only [← heq] using h
  exact hP.no_two_for_one (parent hQ q).property hqt hq't
    (trianglesOn_nonempty hqt) (trianglesOn_nonempty hq't)
    (hQ.2 q.property q'.property hval) havoid havoid'

theorem child_not_parent (hQ : IsPacking (typeFamily A (support P) 1) Q)
    {q : Finset (Sym2 V)} (hq : q ∈ Q) : q ∉ P := by
  intro hp
  have heq : q ∩ support P = q := by
    apply inter_eq_left.mpr
    intro e he
    exact mem_support.mpr ⟨q, hp, he⟩
  have hc := (mem_typeFamily.mp (hQ.1 hq)).2
  have ht := trianglesOn_card (mem_typeFamily.mp (hQ.1 hq)).1
  rw [heq] at hc
  omega

theorem children_card_le_one (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) (p : {T // T ∈ P}) :
    (children P Q p.val).card ≤ 1 := by
  apply card_le_one.mpr
  intro q hq q' hq'
  obtain ⟨hqQ, hqp⟩ := mem_children.mp hq
  obtain ⟨hq'Q, hq'p⟩ := mem_children.mp hq'
  have h₁ := parent_unique hP.1 hQ ⟨q, hqQ⟩ p hqp
  have h₂ := parent_unique hP.1 hQ ⟨q', hq'Q⟩ p hq'p
  exact congrArg Subtype.val (parent_injective hP hQ (h₁.symm.trans h₂))

theorem parent_not_child (hQ : IsPacking (typeFamily A (support P) 1) Q)
    (p : {T // T ∈ P}) : p.val ∉ children P Q p.val := by
  intro hp
  exact child_not_parent hQ (mem_children.mp hp).1 p.property

omit [Fintype V] in
theorem pages_nonempty (P Q : Finset (Finset (Sym2 V))) (p : {T // T ∈ P}) :
    (pages P Q p).Nonempty := ⟨p.val, mem_insert_self _ _⟩

theorem pages_subset_family (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) (p : {T // T ∈ P}) :
    pages P Q p ⊆ trianglesOn A := by
  intro T hT
  rcases mem_pages.mp hT with rfl | ⟨hTQ, _⟩
  · exact hP.1 p.property
  · exact (mem_typeFamily.mp (hQ.1 hTQ)).1

theorem pages_card_le_two (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) (p : {T // T ∈ P}) :
    (pages P Q p).card ≤ 2 := by
  have hle := children_card_le_one hP hQ p
  rw [pages, card_insert_of_notMem (parent_not_child hQ p)]
  omega

theorem book_inter_parent_subset (_hQ : IsPacking (typeFamily A (support P) 1) Q)
    (p : {T // T ∈ P}) : support (pages P Q p) ∩ support P ⊆ p.val := by
  intro e he
  obtain ⟨heb, heP⟩ := mem_inter.mp he
  obtain ⟨T, hT, heT⟩ := mem_support.mp heb
  rcases mem_pages.mp hT with rfl | ⟨_, hsub⟩
  · exact heT
  · exact hsub (mem_inter.mpr ⟨heT, heP⟩)

theorem supports_disjoint (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    Books.DisjointSupports (pages P Q) := by
  intro p p' hne
  have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
  have hd := hP.1.2 p.property p'.property hval
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  obtain ⟨U, hU, heU⟩ := mem_support.mp he'
  rcases mem_pages.mp hT with rfl | ⟨hTQ, hsubT⟩
  · have hep' := book_inter_parent_subset hQ p'
      (mem_inter.mpr ⟨he', mem_support.mpr ⟨p.val, p.property, heT⟩⟩)
    exact disjoint_left.mp hd heT hep'
  · rcases mem_pages.mp hU with rfl | ⟨hUQ, hsubU⟩
    · have hep := book_inter_parent_subset hQ p
        (mem_inter.mpr ⟨he, mem_support.mpr ⟨p'.val, p'.property, heU⟩⟩)
      exact disjoint_left.mp hd hep heU
    · have hTU : T ≠ U := by
        intro hEq
        subst U
        exact hne (owner_unique hP.1 hQ hTQ p p' hsubT hsubU)
      exact disjoint_left.mp (hQ.2 hTQ hUQ hTU) heT heU

theorem choices_maximum (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q)
    {f : {T // T ∈ P} → Finset (Sym2 V)} (hf : Books.ChoosesPages (pages P Q) f) :
    IsMaximumPacking (trianglesOn A) (Books.choice f) := by
  apply Books.choice_isMaximumPacking (pages_subset_family hP.1 hQ)
    (supports_disjoint hP hQ)
    (fun p T hT => trianglesOn_nonempty (pages_subset_family hP.1 hQ p hT)) ?_ hf
  intro K hK
  simpa using hP.2 K hK

theorem everyChoiceMeets (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    Books.EveryChoiceMeets (trianglesOn A) (pages P Q) :=
  Books.everyChoiceMeets_of_maximum (fun _ hT => trianglesOn_nonempty hT)
    (fun _ hf => choices_maximum hP hQ hf)

theorem children_pairwise_disjoint (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    Pairwise (fun p p' : {T // T ∈ P} =>
      Disjoint (children P Q p.val) (children P Q p'.val)) := by
  intro p p' hne
  apply disjoint_left.mpr
  intro q hq hq'
  obtain ⟨hqQ, hsub⟩ := mem_children.mp hq
  obtain ⟨_, hsub'⟩ := mem_children.mp hq'
  exact hne (owner_unique hP hQ hqQ p p' hsub hsub')

theorem children_biUnion (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    univ.biUnion (fun p : {T // T ∈ P} => children P Q p.val) = Q := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hq
    exact (mem_children.mp hp).1
  · intro hq
    exact mem_biUnion.mpr ⟨parent hQ ⟨q, hq⟩, mem_univ _,
      mem_children.mpr ⟨hq, parent_spec hQ ⟨q, hq⟩⟩⟩

theorem sum_children_card (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    (∑ p : {T // T ∈ P}, (children P Q p.val).card) = Q.card := by
  conv_rhs => rw [← children_biUnion hQ]
  symm
  apply card_biUnion
  intro p _ p' _ hne
  exact children_pairwise_disjoint hP hQ hne

theorem sum_pages_card (hP : IsPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    (∑ p : {T // T ∈ P}, (pages P Q p).card) = P.card + Q.card := by
  have hc : ∀ p : {T // T ∈ P}, (pages P Q p).card = (children P Q p.val).card + 1 := by
    intro p
    exact card_insert_of_notMem (parent_not_child hQ p)
  calc
    (∑ p : {T // T ∈ P}, (pages P Q p).card) =
        ∑ p : {T // T ∈ P}, ((children P Q p.val).card + 1) := sum_congr rfl (fun p _ => hc p)
    _ = P.card + Q.card := by rw [sum_add_distrib, sum_children_card hP hQ]; simp [Nat.add_comm]

theorem pages_common_edge (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) (p : {T // T ∈ P}) :
    ∃ e, ∀ T ∈ pages P Q p, e ∈ T := by
  by_cases hn : (children P Q p.val).Nonempty
  · obtain ⟨q, hq⟩ := hn
    obtain ⟨hqQ, hsubq⟩ := mem_children.mp hq
    obtain ⟨e, he⟩ := old_inter_nonempty hQ hqQ
    refine ⟨e, ?_⟩
    intro T hT
    rcases mem_pages.mp hT with rfl | ⟨hTQ, hsubT⟩
    · exact hsubq he
    · have hTchild := mem_children.mpr ⟨hTQ, hsubT⟩
      have hTq : T = q := card_le_one.mp (children_card_le_one hP hQ p) T hTchild q hq
      subst T
      exact (mem_inter.mp he).1
  · have hempty := not_nonempty_iff_eq_empty.mp hn
    obtain ⟨e, he⟩ := trianglesOn_nonempty (hP.1.1 p.property)
    refine ⟨e, ?_⟩
    intro T hT
    have ht : T = p.val := by simpa [pages, hempty] using hT
    subst T
    exact he

/-- The first cover saves one edge for every packed type-1 triangle. -/
theorem exists_first_cover (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    ∃ C : Finset (Sym2 V), IsCover (trianglesOn A) C ∧ C.card + Q.card ≤ 3 * P.card := by
  obtain ⟨C, hC, hbound⟩ := exists_cover_of_small_common_spine_books
    (trianglesOn A) (pages P Q) (pages_nonempty P Q)
    (fun p => (pages_card_le_two hP hQ p).trans (by decide))
    (fun p T hT => (mem_trianglesOn.mp (pages_subset_family hP.1 hQ p hT)).1)
    (pages_common_edge hP hQ) (fun T hT => (mem_trianglesOn.mp hT).1)
    (everyChoiceMeets hP hQ)
  rw [sum_pages_card hP.1 hQ] at hbound
  simp only [Fintype.card_coe] at hbound
  exact ⟨C, hC, by omega⟩

theorem transversalNumber_add_typeOne_packing_le (hP : IsMaximumPacking (trianglesOn A) P)
    (hQ : IsPacking (typeFamily A (support P) 1) Q) :
    transversalNumber (trianglesOn A) + Q.card ≤ 3 * P.card := by
  obtain ⟨C, hC, hbound⟩ := exists_first_cover hP hQ
  have ht := hC.number_le
  omega

end FirstCover
end TuzaBound
end

section
-- TuzaBound.Construction.Setup
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Haxell's packing construction and the complete residual colored family. -/


namespace TuzaBound

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three packing choices made before constructing the residual family.
`initial`, `first`, and `rest` are the paper's P, A, and P', respectively. -/
structure Construction (edges : Finset (Sym2 V)) where
  initial : Finset (Finset (Sym2 V))
  initial_maximum : IsMaximumPacking (trianglesOn edges) initial
  first : Finset (Finset (Sym2 V))
  first_maximum : IsMaximumPacking (typeFamily edges (support initial) 1) first
  rest : Finset (Finset (Sym2 V))
  rest_lexMaximum : IsLexMaximumPacking (trianglesOn (edges \ support first))
    (typeFamily (edges \ support first) (support initial) 2) rest

theorem exists_construction (edges : Finset (Sym2 V)) : Nonempty (Construction edges) := by
  obtain ⟨P, hP⟩ := exists_maximumPacking (trianglesOn edges)
  obtain ⟨A, hA⟩ := exists_maximumPacking (typeFamily edges (support P) 1)
  obtain ⟨P', hP'⟩ := exists_lexMaximumPacking (trianglesOn (edges \ support A))
    (typeFamily (edges \ support A) (support P) 2)
  exact ⟨⟨P, hP, A, hA, P', hP'⟩⟩

namespace Construction

variable {edges : Finset (Sym2 V)} (c : Construction edges)

def old : Finset (Sym2 V) := support c.initial
def remainingEdges : Finset (Sym2 V) := edges \ support c.first
def oldRemaining : Finset (Sym2 V) := c.old \ support c.first
noncomputable def typeTwo : Finset (Finset (Sym2 V)) :=
  c.rest ∩ typeFamily c.remainingEdges c.old 2
def newEdges : Finset (Sym2 V) := support c.rest \ c.old

theorem first_packing : IsPacking (trianglesOn edges) c.first :=
  c.first_maximum.1.mono_family (typeFamily_subset _ _ _)

theorem rest_packing : IsPacking (trianglesOn c.remainingEdges) c.rest :=
  c.rest_lexMaximum.1

theorem old_subset_edges : c.old ⊆ edges := by
  intro e he
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  exact (mem_trianglesOn.mp (c.initial_maximum.1.1 hT)).2 heT

theorem rest_support_subset : support c.rest ⊆ c.remainingEdges := by
  intro e he
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  exact (mem_trianglesOn.mp (c.rest_packing.1 hT)).2 heT

theorem oldRemaining_subset_remaining : c.oldRemaining ⊆ c.remainingEdges := by
  intro e he
  exact mem_sdiff.mpr ⟨c.old_subset_edges (mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩

theorem remaining_old_ge_two {T : Finset (Sym2 V)} (hT : T ∈ trianglesOn c.remainingEdges) :
    2 ≤ (T ∩ c.old).card :=
  old_card_ge_two_after_typeOne c.initial_maximum c.first_maximum hT

theorem remaining_new_le_one {T : Finset (Sym2 V)} (hT : T ∈ trianglesOn c.remainingEdges) :
    (T \ c.old).card ≤ 1 := by
  have hold := c.remaining_old_ge_two hT
  have hcard := trianglesOn_card hT
  have hp := card_sdiff_add_card_inter T c.old
  omega

theorem typeTwo_maximum :
    IsMaximumPacking (typeFamily c.remainingEdges c.old 2) c.typeTwo :=
  c.rest_lexMaximum.typePart_maximum (typeFamily_subset _ _ _)

theorem typeTwo_subset_rest : c.typeTwo ⊆ c.rest := inter_subset_left

theorem newEdges_subset_remaining : c.newEdges ⊆ c.remainingEdges :=
  sdiff_subset.trans c.rest_support_subset

theorem newEdges_disjoint_old : Disjoint c.newEdges c.old := sdiff_disjoint

theorem newEdges_eq_red_typeTwo :
    c.newEdges = redEdges (c.remainingEdges \ c.old) c.typeTwo := by
  ext e
  constructor
  · intro he
    obtain ⟨heP, heO⟩ := mem_sdiff.mp he
    obtain ⟨T, hT, heT⟩ := mem_support.mp heP
    have hactual := c.rest_packing.1 hT
    have htype := new_edge_forces_typeTwo hactual (c.remaining_old_ge_two hactual)
      (mem_sdiff.mpr ⟨heT, heO⟩)
    exact mem_redEdges.mpr ⟨mem_support.mpr ⟨T, mem_inter.mpr ⟨hT, htype⟩, heT⟩,
      mem_sdiff.mpr ⟨c.newEdges_subset_remaining he, heO⟩⟩
  · intro he
    obtain ⟨heB, heR⟩ := mem_redEdges.mp he
    exact mem_sdiff.mpr ⟨support_mono c.typeTwo_subset_rest heB, (mem_sdiff.mp heR).2⟩

theorem card_newEdges : c.newEdges.card = c.typeTwo.card := by
  rw [c.newEdges_eq_red_typeTwo]
  exact c.typeTwo_maximum.1.card_redEdges (typeTwo_colored _ _)

theorem first_rest_card_le : c.first.card + c.rest.card ≤ c.initial.card := by
  have h := deleted_packing_card_add_le c.first_packing c.rest_packing
  rwa [← c.initial_maximum.card_eq] at h

theorem oldRemaining_card : c.oldRemaining.card + c.first.card = 3 * c.initial.card :=
  remaining_old_card c.initial_maximum.1 c.first_maximum.1

theorem rest_covers : IsCover (trianglesOn c.remainingEdges) (support c.rest) :=
  c.rest_lexMaximum.support_covers (fun _ hT => trianglesOn_nonempty hT)

/-- The paper's complete residual family S. -/
noncomputable def specialFamily : Finset (Finset (Sym2 V)) :=
  oneRedTriangles (c.newEdges ∪ (c.oldRemaining \ support c.rest)) c.newEdges

theorem specialFamily_colored : ColoredFamily c.specialFamily c.newEdges :=
  oneRedTriangles_colored _ _

theorem special_edges_subset :
    c.newEdges ∪ (c.oldRemaining \ support c.rest) ⊆ c.remainingEdges :=
  union_subset c.newEdges_subset_remaining
    (sdiff_subset.trans c.oldRemaining_subset_remaining)

theorem specialFamily_subset_triangles : c.specialFamily ⊆ trianglesOn c.remainingEdges := by
  intro T hT
  obtain ⟨ht, hsub, _⟩ := mem_oneRedTriangles.mp hT
  exact mem_trianglesOn.mpr ⟨ht, hsub.trans c.special_edges_subset⟩

/-- Selecting the old edges of P' leaves precisely S. -/
theorem specialFamily_eq_residual :
    c.specialFamily = residual (trianglesOn c.remainingEdges) (support c.rest ∩ c.old) := by
  ext T
  constructor
  · intro hT
    refine mem_residual.mpr ⟨c.specialFamily_subset_triangles hT, disjoint_left.mpr ?_⟩
    intro e heT heSelected
    obtain ⟨heRest, heOld⟩ := mem_inter.mp heSelected
    have he := (mem_oneRedTriangles.mp hT).2.1 heT
    rcases mem_union.mp he with heNew | heBlue
    · exact (mem_sdiff.mp heNew).2 heOld
    · exact (mem_sdiff.mp heBlue).2 heRest
  · intro hT
    obtain ⟨hactual, hd⟩ := mem_residual.mp hT
    obtain ⟨e, he⟩ := c.rest_covers T hactual
    obtain ⟨heT, heRest⟩ := mem_inter.mp he
    have heNotOld : e ∉ c.old := by
      intro heOld
      exact disjoint_left.mp hd heT (mem_inter.mpr ⟨heRest, heOld⟩)
    have heNew : e ∈ c.newEdges := mem_sdiff.mpr ⟨heRest, heNotOld⟩
    have hunique := card_le_one.mp (c.remaining_new_le_one hactual)
    apply mem_oneRedTriangles.mpr
    refine ⟨(mem_trianglesOn.mp hactual).1, ?_, ?_⟩
    · intro f hf
      by_cases hfOld : f ∈ c.old
      · have hfRemain := (mem_trianglesOn.mp hactual).2 hf
        have hfRest : f ∉ support c.rest := by
          intro hfr
          exact disjoint_left.mp hd hf (mem_inter.mpr ⟨hfr, hfOld⟩)
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hfOld, (mem_sdiff.mp hfRemain).2⟩, hfRest⟩)
      · have hfe := hunique f (mem_sdiff.mpr ⟨hf, hfOld⟩)
          e (mem_sdiff.mpr ⟨heT, heNotOld⟩)
        exact mem_union_left _ (hfe.symm ▸ heNew)
    · apply card_eq_one.mpr
      refine ⟨e, ?_⟩
      ext f
      constructor
      · intro hf
        obtain ⟨hfT, hfNew⟩ := mem_inter.mp hf
        exact mem_singleton.mpr (hunique f
          (mem_sdiff.mpr ⟨hfT, (mem_sdiff.mp hfNew).2⟩)
          e (mem_sdiff.mpr ⟨heT, heNotOld⟩))
      · intro hf
        rw [mem_singleton.mp hf]
        exact mem_inter.mpr ⟨heT, heNew⟩

theorem specialFamily_subset_typeTwo :
    c.specialFamily ⊆ typeFamily c.remainingEdges c.old 2 := by
  intro T hT
  have hactual := c.specialFamily_subset_triangles hT
  have hred := (mem_oneRedTriangles.mp hT).2.2
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < (T ∩ c.newEdges).card by omega)
  obtain ⟨heT, heNew⟩ := mem_inter.mp he
  exact new_edge_forces_typeTwo hactual (c.remaining_old_ge_two hactual)
    (mem_sdiff.mpr ⟨heT, (mem_sdiff.mp heNew).2⟩)

/-- The embedding used to apply the unique-red exchange in the larger graph. -/
theorem specialFamily_subset_typeTwo_residual :
    c.specialFamily ⊆ residual (typeFamily c.remainingEdges c.old 2)
      (blueEdges (c.remainingEdges \ c.old) c.typeTwo) := by
  intro T hT
  refine mem_residual.mpr ⟨c.specialFamily_subset_typeTwo hT, ?_⟩
  have hd := (mem_residual.mp (c.specialFamily_eq_residual ▸ hT)).2
  apply hd.mono_right
  intro e he
  obtain ⟨heB, heNotRed⟩ := mem_blueEdges.mp he
  have heRest := support_mono c.typeTwo_subset_rest heB
  refine mem_inter.mpr ⟨heRest, ?_⟩
  by_contra heNotOld
  exact heNotRed (mem_sdiff.mpr ⟨c.rest_support_subset heRest, heNotOld⟩)

theorem inter_oldRemaining {T : Finset (Sym2 V)} (hT : T ⊆ c.remainingEdges) :
    T ∩ c.oldRemaining = T ∩ c.old := by
  ext e
  constructor
  · intro he
    exact mem_inter.mpr ⟨(mem_inter.mp he).1, (mem_sdiff.mp (mem_inter.mp he).2).1⟩
  · intro he
    obtain ⟨heT, heOld⟩ := mem_inter.mp he
    exact mem_inter.mpr ⟨heT, mem_sdiff.mpr ⟨heOld, (mem_sdiff.mp (hT heT)).2⟩⟩

theorem typeFamily_oldRemaining (j : ℕ) :
    typeFamily c.remainingEdges c.oldRemaining j = typeFamily c.remainingEdges c.old j := by
  ext T
  simp only [mem_typeFamily]
  constructor <;> rintro ⟨hT, hc⟩
  · exact ⟨hT, (c.inter_oldRemaining (mem_trianglesOn.mp hT).2) ▸ hc⟩
  · exact ⟨hT, (c.inter_oldRemaining (mem_trianglesOn.mp hT).2).symm ▸ hc⟩

theorem remaining_sdiff_oldRemaining :
    c.remainingEdges \ c.oldRemaining = c.remainingEdges \ c.old := by
  ext e
  simp only [remainingEdges, oldRemaining, mem_sdiff]
  tauto

theorem remaining_oldRemaining_ge_two {T : Finset (Sym2 V)}
    (hT : T ∈ trianglesOn c.remainingEdges) : 2 ≤ (T ∩ c.oldRemaining).card := by
  rw [c.inter_oldRemaining (mem_trianglesOn.mp hT).2]
  exact c.remaining_old_ge_two hT

theorem old_not_diag {e : Sym2 V} (he : e ∈ c.old) : ¬ e.IsDiag := by
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  intro hd
  have hloop : s(e.diagElem hd, e.diagElem hd) ∈ T :=
    (congrArg (fun f : Sym2 V => f ∈ T) (Sym2.diag_diagElem hd)).mpr heT
  exact (mem_trianglesOn.mp (c.initial_maximum.1.1 hT)).1.not_mem_diag _ hloop

theorem newEdges_not_diag {e : Sym2 V} (he : e ∈ c.newEdges) : ¬ e.IsDiag := by
  obtain ⟨T, hT, heT⟩ := mem_support.mp (mem_sdiff.mp he).1
  intro hd
  have hloop : s(e.diagElem hd, e.diagElem hd) ∈ T :=
    (congrArg (fun f : Sym2 V => f ∈ T) (Sym2.diag_diagElem hd)).mpr heT
  exact (mem_trianglesOn.mp (c.rest_packing.1 hT)).1.not_mem_diag _ hloop

variable {c}

theorem rest_red_eq_sdiff (p : {T // T ∈ c.rest}) :
    p.val ∩ c.newEdges = p.val \ c.old := by
  ext e
  constructor
  · intro he
    exact mem_sdiff.mpr ⟨(mem_inter.mp he).1, (mem_sdiff.mp (mem_inter.mp he).2).2⟩
  · intro he
    obtain ⟨hep, heO⟩ := mem_sdiff.mp he
    exact mem_inter.mpr ⟨hep, mem_sdiff.mpr ⟨mem_support.mpr ⟨p.val, p.property, hep⟩, heO⟩⟩

theorem typeTwo_red_card (p : {T // T ∈ c.typeTwo}) :
    (p.val ∩ c.newEdges).card = 1 := by
  rw [rest_red_eq_sdiff (c := c) ⟨p.val, c.typeTwo_subset_rest p.property⟩]
  change (p.val \ c.old).card = 1
  have ho := (mem_typeFamily.mp (mem_inter.mp p.property).2).2
  have ht := trianglesOn_card (c.rest_packing.1 (c.typeTwo_subset_rest p.property))
  have hs := card_sdiff_add_card_inter p.val c.old
  omega

theorem typeTwo_red_nonempty (p : {T // T ∈ c.typeTwo}) :
    (p.val ∩ c.newEdges).Nonempty := card_pos.mp (by rw [typeTwo_red_card p]; decide)

noncomputable def typeTwoSpine (p : {T // T ∈ c.typeTwo}) : Sym2 V :=
  Classical.choose (typeTwo_red_nonempty p)

theorem typeTwoSpine_mem (p : {T // T ∈ c.typeTwo}) :
    typeTwoSpine p ∈ p.val ∩ c.newEdges :=
  Classical.choose_spec (typeTwo_red_nonempty p)

end Construction

end TuzaBound
end

section
-- TuzaBound.Books.Layered
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
Two-layer books obtained by pairing a maximum packing with a residual packing.
-/


namespace TuzaBound
namespace Layered

open Finset

variable {E : Type*} [DecidableEq E]

noncomputable def pairedParents (R : Finset E) (P Q : Finset (Finset E)) :
    Finset (Finset E) := by
  classical
  exact P.filter (fun p => ∃ q ∈ Q, p ∩ R = q ∩ R)

def children (R : Finset E) (Q : Finset (Finset E)) (p : Finset E) :
    Finset (Finset E) := Q.filter (fun q => q ∩ R = p ∩ R)

def twoLayerPages (R : Finset E) (P Q : Finset (Finset E))
    (p : {T // T ∈ P}) : Finset (Finset E) := insert p.val (children R Q p.val)

@[simp] theorem mem_pairedParents {R : Finset E} {P Q : Finset (Finset E)}
    {p : Finset E} :
    p ∈ pairedParents R P Q ↔ p ∈ P ∧ ∃ q ∈ Q, p ∩ R = q ∩ R := by
  classical
  simp [pairedParents]

@[simp] theorem mem_children {R : Finset E} {Q : Finset (Finset E)}
    {p q : Finset E} : q ∈ children R Q p ↔ q ∈ Q ∧ q ∩ R = p ∩ R := by
  simp [children]

@[simp] theorem mem_twoLayerPages {R : Finset E} {P Q : Finset (Finset E)}
    {p : {T // T ∈ P}} {T : Finset E} :
    T ∈ twoLayerPages R P Q p ↔ T = p.val ∨ (T ∈ Q ∧ T ∩ R = p.val ∩ R) := by
  simp [twoLayerPages]

theorem pairedParents_subset (R : Finset E) (P Q : Finset (Finset E)) :
    pairedParents R P Q ⊆ P := by
  intro p hp
  exact (mem_pairedParents.mp hp).1

variable {F P Q : Finset (Finset E)} {R : Finset E}

theorem exists_parent (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (q : {T // T ∈ Q}) :
    ∃ p : {T // T ∈ P}, p.val ∩ R = q.val ∩ R := by
  have hq := hQ.1 q.property
  have hqF := (mem_residual.mp hq).1
  have hn : (q.val ∩ R).Nonempty := card_pos.mp (by rw [(hF q.val hqF).2]; decide)
  obtain ⟨e, he⟩ := hn
  have heP := residual_red_subset_parent_red hF hP hq he
  obtain ⟨p, hp, hep⟩ := mem_support.mp (mem_redEdges.mp heP).1
  refine ⟨⟨p, hp⟩, ?_⟩
  have hpone := hF.red_eq_singleton (hP.1.1 hp) hep (mem_inter.mp he).2
  have hqone := hF.red_eq_singleton hqF (mem_inter.mp he).1 (mem_inter.mp he).2
  exact hpone.trans hqone.symm

noncomputable def parent (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (q : {T // T ∈ Q}) :
    {T // T ∈ P} := Classical.choose (exists_parent hF hP hQ q)

theorem parent_spec (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (q : {T // T ∈ Q}) :
    (parent hF hP hQ q).val ∩ R = q.val ∩ R :=
  Classical.choose_spec (exists_parent hF hP hQ q)

theorem parent_unique (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (q : {T // T ∈ Q})
    (p : {T // T ∈ P}) (heq : p.val ∩ R = q.val ∩ R) :
    p = parent hF hP hQ q := by
  apply Subtype.ext
  exact hP.1.red_inter_injective hF p.property (parent hF hP hQ q).property
    (heq.trans (parent_spec hF hP hQ q).symm)

theorem parent_injective (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) :
    Function.Injective (parent hF hP hQ) := by
  intro q₁ q₂ heq
  apply Subtype.ext
  apply hQ.red_inter_injective hF.residual q₁.property q₂.property
  calc
    q₁.val ∩ R = (parent hF hP hQ q₁).val ∩ R := (parent_spec hF hP hQ q₁).symm
    _ = (parent hF hP hQ q₂).val ∩ R := by rw [heq]
    _ = q₂.val ∩ R := parent_spec hF hP hQ q₂

theorem pairedParents_eq_image (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) :
    pairedParents R P Q = Q.attach.image (fun q => (parent hF hP hQ q).val) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hpP, q, hq, heq⟩ := mem_pairedParents.mp hp
    have hpq := parent_unique hF hP hQ ⟨q, hq⟩ ⟨p, hpP⟩ heq
    exact mem_image.mpr ⟨⟨q, hq⟩, mem_attach _ _, (congrArg Subtype.val hpq).symm⟩
  · intro hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    exact mem_pairedParents.mpr ⟨(parent hF hP hQ q).property,
      q.val, q.property, parent_spec hF hP hQ q⟩

theorem pairedParents_card (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) :
    (pairedParents R P Q).card = Q.card := by
  classical
  rw [pairedParents_eq_image hF hP hQ]
  have hinj : Function.Injective (fun q => (parent hF hP hQ q).val) := by
    intro q₁ q₂ heq
    exact parent_injective hF hP hQ (Subtype.ext heq)
  rw [card_image_of_injective _ hinj, card_attach]

theorem residual_packing_card_le (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) : Q.card ≤ P.card := by
  rw [← pairedParents_card hF hP hQ]
  exact card_le_card (pairedParents_subset R P Q)

/-- A residual page cannot be an original parent page: its two blue edges
avoid the parent support. -/
theorem residual_member_not_parent (hF : ColoredFamily F R)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) {q : Finset E} (hq : q ∈ Q) :
    q ∉ P := by
  intro hqP
  have hqF := (mem_residual.mp (hQ.1 hq)).1
  have hn : (q \ R).Nonempty := card_pos.mp (by rw [hF.member_blue_card hqF]; decide)
  obtain ⟨e, he⟩ := hn
  obtain ⟨heq, heR⟩ := mem_sdiff.mp he
  exact disjoint_left.mp hQ.blueEdges_disjoint_parent_support
    (mem_blueEdges.mpr ⟨mem_support.mpr ⟨q, hq, heq⟩, heR⟩)
    (mem_support.mpr ⟨q, hqP, heq⟩)

theorem pages_nonempty (R : Finset E) (P Q : Finset (Finset E))
    (p : {T // T ∈ P}) : (twoLayerPages R P Q p).Nonempty := by
  exact ⟨p.val, mem_insert_self _ _⟩

theorem pages_subset_family (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P}) :
    twoLayerPages R P Q p ⊆ F := by
  intro T hT
  rcases mem_twoLayerPages.mp hT with rfl | ⟨hTQ, _⟩
  · exact hP.1.1 p.property
  · exact (mem_residual.mp (hQ.1 hTQ)).1

theorem pages_members_nonempty (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P})
    (T : Finset E) (hT : T ∈ twoLayerPages R P Q p) : T.Nonempty :=
  hF.member_nonempty (pages_subset_family hP hQ p hT)

/-- All parent-support edges of a book belong to that book's parent. -/
theorem book_inter_parent_subset (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P}) :
    support (twoLayerPages R P Q p) ∩ support P ⊆ p.val := by
  intro e he
  obtain ⟨hebook, heP⟩ := mem_inter.mp he
  obtain ⟨T, hT, heT⟩ := mem_support.mp hebook
  rcases mem_twoLayerPages.mp hT with rfl | ⟨hTQ, hred⟩
  · exact heT
  · have heTR : e ∈ T ∩ R :=
      residual_inter_support_eq_inter_red hF hP (hQ.1 hTQ) ▸
        mem_inter.mpr ⟨heT, heP⟩
    exact (mem_inter.mp (hred ▸ heTR)).1

theorem supports_disjoint (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) :
    Books.DisjointSupports (twoLayerPages R P Q) := by
  intro p p' hne
  have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
  have hdparents := hP.1.2 p.property p'.property hval
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  obtain ⟨U, hU, heU⟩ := mem_support.mp he'
  rcases mem_twoLayerPages.mp hT with rfl | ⟨hTQ, hTR⟩
  · have hep' := book_inter_parent_subset hF hP hQ p'
      (mem_inter.mpr ⟨he', mem_support.mpr ⟨p.val, p.property, heT⟩⟩)
    exact disjoint_left.mp hdparents heT hep'
  · rcases mem_twoLayerPages.mp hU with rfl | ⟨hUQ, hUR⟩
    · have hep := book_inter_parent_subset hF hP hQ p
        (mem_inter.mpr ⟨he, mem_support.mpr ⟨p'.val, p'.property, heU⟩⟩)
      exact disjoint_left.mp hdparents hep heU
    · have hTU : T ≠ U := by
        intro heq
        apply hval
        apply hP.1.red_inter_injective hF p.property p'.property
        calc
          p.val ∩ R = T ∩ R := hTR.symm
          _ = U ∩ R := by rw [heq]
          _ = p'.val ∩ R := hUR
      exact disjoint_left.mp (hQ.2 hTQ hUQ hTU) heT heU

theorem choices_maximum (hF : ColoredFamily F R) (hP : IsMaximumPacking F P)
    (hQ : IsPacking (residual F (blueEdges R P)) Q)
    {f : {T // T ∈ P} → Finset E}
    (hf : Books.ChoosesPages (twoLayerPages R P Q) f) :
    IsMaximumPacking F (Books.choice f) := by
  apply Books.choice_isMaximumPacking (pages_subset_family hP hQ)
    (supports_disjoint hF hP hQ) (pages_members_nonempty hF hP hQ) ?_ hf
  intro K hK
  simpa using hP.2 K hK

theorem children_card_le_one (hF : ColoredFamily F R)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : Finset E) :
    (children R Q p).card ≤ 1 := by
  apply card_le_one.mpr
  intro T hT U hU
  obtain ⟨hTQ, hTR⟩ := mem_children.mp hT
  obtain ⟨hUQ, hUR⟩ := mem_children.mp hU
  exact hQ.red_inter_injective hF.residual hTQ hUQ (hTR.trans hUR.symm)

theorem children_nonempty_iff_paired (p : {T // T ∈ P}) :
    (children R Q p.val).Nonempty ↔ p.val ∈ pairedParents R P Q := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hqQ, heq⟩ := mem_children.mp hq
    exact mem_pairedParents.mpr ⟨p.property, q, hqQ, heq.symm⟩
  · intro hp
    obtain ⟨_, q, hqQ, heq⟩ := mem_pairedParents.mp hp
    exact ⟨q, mem_children.mpr ⟨hqQ, heq.symm⟩⟩

theorem parent_not_child (hF : ColoredFamily F R)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P}) :
    p.val ∉ children R Q p.val := by
  intro hp
  exact residual_member_not_parent hF hQ (mem_children.mp hp).1 p.property

theorem pages_card_paired (hF : ColoredFamily F R)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P})
    (hp : p.val ∈ pairedParents R P Q) : (twoLayerPages R P Q p).card = 2 := by
  have hpos := card_pos.mpr ((children_nonempty_iff_paired p).mpr hp)
  have hle := children_card_le_one hF hQ p.val
  rw [twoLayerPages, card_insert_of_notMem (parent_not_child hF hQ p)]
  omega

theorem pages_eq_singleton_unpaired (p : {T // T ∈ P})
    (hp : p.val ∉ pairedParents R P Q) : twoLayerPages R P Q p = {p.val} := by
  have hempty : children R Q p.val = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hn
    exact hp ((children_nonempty_iff_paired p).mp hn)
  simp [twoLayerPages, hempty]

theorem pages_card_unpaired (p : {T // T ∈ P})
    (hp : p.val ∉ pairedParents R P Q) : (twoLayerPages R P Q p).card = 1 := by
  rw [pages_eq_singleton_unpaired p hp, card_singleton]

theorem pages_eq_pair (hF : ColoredFamily F R)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P})
    {q : Finset E} (hq : q ∈ Q) (heq : q ∩ R = p.val ∩ R) :
    twoLayerPages R P Q p = {p.val, q} := by
  have hchild : children R Q p.val = {q} := by
    ext T
    constructor
    · intro hT
      obtain ⟨hTQ, hTR⟩ := mem_children.mp hT
      exact mem_singleton.mpr
        (hQ.red_inter_injective hF.residual hTQ hq (hTR.trans heq.symm))
    · intro hT
      have hTq := mem_singleton.mp hT
      subst T
      exact mem_children.mpr ⟨hq, heq⟩
  rw [twoLayerPages, hchild]

/-- If an actual red edge occurs only in its parent within the entire family,
that parent has no residual page. -/
theorem unique_red_parent_unpaired (hF : ColoredFamily F R)
    (hQ : IsPacking (residual F (blueEdges R P)) Q) (p : {T // T ∈ P})
    {e : E} (hep : e ∈ p.val) (heR : e ∈ R)
    (hunique : ∀ T ∈ F, e ∈ T → T = p.val) : p.val ∉ pairedParents R P Q := by
  intro hp
  obtain ⟨_, q, hq, heq⟩ := mem_pairedParents.mp hp
  have heqR : e ∈ q ∩ R := heq ▸ mem_inter.mpr ⟨hep, heR⟩
  have hqp := hunique q (mem_residual.mp (hQ.1 hq)).1 (mem_inter.mp heqR).1
  exact residual_member_not_parent hF hQ hq (hqp ▸ p.property)

end Layered
end TuzaBound
end

section
-- TuzaBound.Construction.BookCover
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The three-page book cover: equation (5). -/


namespace TuzaBound

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)}

/-- The maximum residual packing Q and its maximum blue-edge residual packing Q1. -/
structure RefinedConstruction (c : Construction edges) where
  second : Finset (Finset (Sym2 V))
  second_maximum : IsMaximumPacking c.specialFamily second
  third : Finset (Finset (Sym2 V))
  third_maximum : IsMaximumPacking
    (residual c.specialFamily (blueEdges c.newEdges second)) third

theorem exists_refinedConstruction (c : Construction edges) :
    Nonempty (RefinedConstruction c) := by
  obtain ⟨Q, hQ⟩ := exists_maximumPacking c.specialFamily
  obtain ⟨Q1, hQ1⟩ := exists_maximumPacking
    (residual c.specialFamily (blueEdges c.newEdges Q))
  exact ⟨⟨Q, hQ, Q1, hQ1⟩⟩

namespace ThreeLayer

variable {c : Construction edges} (r : RefinedConstruction c)

theorem second_packing : IsPacking c.specialFamily r.second := r.second_maximum.1

theorem third_packing : IsPacking c.specialFamily r.third :=
  r.third_maximum.1.mono_family (filter_subset _ _)

def pages (p : {T // T ∈ c.rest}) : Finset (Finset (Sym2 V)) :=
  Layered.twoLayerPages c.newEdges c.rest (r.second ∪ r.third) p

@[simp] theorem mem_pages {p : {T // T ∈ c.rest}} {T : Finset (Sym2 V)} :
    T ∈ pages r p ↔ T = p.val ∨
      (T ∈ r.second ∪ r.third ∧ T ∩ c.newEdges = p.val ∩ c.newEdges) :=
  Layered.mem_twoLayerPages

theorem parent_mem_pages (p : {T // T ∈ c.rest}) : p.val ∈ pages r p :=
  (mem_pages r).mpr (Or.inl rfl)

theorem child_actual {T : Finset (Sym2 V)} (hT : T ∈ r.second ∪ r.third) :
    T ∈ c.specialFamily := by
  rcases mem_union.mp hT with hT | hT
  · exact r.second_maximum.1.1 hT
  · exact (third_packing r).1 hT

theorem rest_red_card_le_one (p : {T // T ∈ c.rest}) :
    (p.val ∩ c.newEdges).card ≤ 1 := by
  apply le_trans (card_le_card ?_) (c.remaining_new_le_one (c.rest_packing.1 p.property))
  intro e he
  exact mem_sdiff.mpr ⟨(mem_inter.mp he).1, (mem_sdiff.mp (mem_inter.mp he).2).2⟩

theorem rest_red_eq_singleton (p : {T // T ∈ c.rest}) {e : Sym2 V}
    (hep : e ∈ p.val) (heN : e ∈ c.newEdges) : p.val ∩ c.newEdges = {e} := by
  ext f
  constructor
  · intro hf
    exact mem_singleton.mpr
      (card_le_one.mp (rest_red_card_le_one (c := c) p) f hf e (mem_inter.mpr ⟨hep, heN⟩))
  · intro hf
    rw [mem_singleton.mp hf]
    exact mem_inter.mpr ⟨hep, heN⟩

theorem owner_unique {T : Finset (Sym2 V)} (hT : T ∈ c.specialFamily)
    (p p' : {T // T ∈ c.rest})
    (hp : T ∩ c.newEdges = p.val ∩ c.newEdges)
    (hp' : T ∩ c.newEdges = p'.val ∩ c.newEdges) : p = p' := by
  by_contra hne
  have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
  have hn : (T ∩ c.newEdges).Nonempty :=
    card_pos.mp (by rw [(c.specialFamily_colored T hT).2]; decide)
  obtain ⟨e, he⟩ := hn
  exact disjoint_left.mp (c.rest_packing.2 p.property p'.property hval)
    (mem_inter.mp (hp ▸ he)).1 (mem_inter.mp (hp' ▸ he)).1

theorem exists_parent {T : Finset (Sym2 V)} (hT : T ∈ c.specialFamily) :
    ∃ p : {T // T ∈ c.rest}, T ∩ c.newEdges = p.val ∩ c.newEdges := by
  have hn : (T ∩ c.newEdges).Nonempty :=
    card_pos.mp (by rw [(c.specialFamily_colored T hT).2]; decide)
  obtain ⟨e, heT, heN⟩ := show ∃ e, e ∈ T ∧ e ∈ c.newEdges from by
    obtain ⟨e, he⟩ := hn
    exact ⟨e, (mem_inter.mp he).1, (mem_inter.mp he).2⟩
  obtain ⟨p, hp, hep⟩ := mem_support.mp (mem_sdiff.mp heN).1
  refine ⟨⟨p, hp⟩, ?_⟩
  exact (c.specialFamily_colored.red_eq_singleton hT heT heN).trans
    (rest_red_eq_singleton (c := c) ⟨p, hp⟩ hep heN).symm

theorem special_inter_rest {T : Finset (Sym2 V)} (hT : T ∈ c.specialFamily) :
    T ∩ support c.rest = T ∩ c.newEdges := by
  have hd := (mem_residual.mp (c.specialFamily_eq_residual ▸ hT)).2
  ext e
  constructor
  · intro he
    obtain ⟨heT, heP⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨heT, mem_sdiff.mpr ⟨heP, ?_⟩⟩
    intro heO
    exact disjoint_left.mp hd heT (mem_inter.mpr ⟨heP, heO⟩)
  · intro he
    exact mem_inter.mpr ⟨(mem_inter.mp he).1, (mem_sdiff.mp (mem_inter.mp he).2).1⟩

theorem special_not_rest {T : Finset (Sym2 V)} (hT : T ∈ c.specialFamily) :
    T ∉ c.rest := by
  intro hp
  have heq : T ∩ support c.rest = T := inter_eq_left.mpr
    (fun _ he => mem_support.mpr ⟨T, hp, he⟩)
  have hc := congrArg Finset.card (special_inter_rest (c := c) hT)
  rw [heq, (c.specialFamily_colored T hT).1, (c.specialFamily_colored T hT).2] at hc
  omega

theorem children_card_le_one {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) (p : Finset (Sym2 V)) :
    (Layered.children c.newEdges K p).card ≤ 1 := by
  apply card_le_one.mpr
  intro T hT U hU
  obtain ⟨hTK, hTp⟩ := Layered.mem_children.mp hT
  obtain ⟨hUK, hUp⟩ := Layered.mem_children.mp hU
  exact hK.red_inter_injective c.specialFamily_colored hTK hUK (hTp.trans hUp.symm)

theorem second_third_disjoint : Disjoint r.second r.third := by
  apply disjoint_left.mpr
  intro T hTQ hTQ1
  exact Layered.residual_member_not_parent c.specialFamily_colored
    r.third_maximum.1 hTQ1 hTQ

theorem children_union (p : Finset (Sym2 V)) :
    Layered.children c.newEdges (r.second ∪ r.third) p =
      Layered.children c.newEdges r.second p ∪ Layered.children c.newEdges r.third p := by
  simp [Layered.children, filter_union]

theorem parent_not_child (p : {T // T ∈ c.rest}) :
    p.val ∉ Layered.children c.newEdges (r.second ∪ r.third) p.val := by
  intro hp
  exact special_not_rest (child_actual r (Layered.mem_children.mp hp).1) p.property

theorem pages_nonempty (p : {T // T ∈ c.rest}) : (pages r p).Nonempty :=
  ⟨p.val, parent_mem_pages r p⟩

theorem pages_card_le_three (p : {T // T ∈ c.rest}) : (pages r p).card ≤ 3 := by
  have hq := children_card_le_one (second_packing r) p.val
  have hq1 := children_card_le_one (third_packing r) p.val
  have hu := card_union_le (Layered.children c.newEdges r.second p.val)
    (Layered.children c.newEdges r.third p.val)
  change (insert p.val (Layered.children c.newEdges (r.second ∪ r.third) p.val)).card ≤ 3
  rw [card_insert_of_notMem (parent_not_child r p), children_union]
  omega

theorem pages_subset_family (p : {T // T ∈ c.rest}) :
    pages r p ⊆ trianglesOn c.remainingEdges := by
  intro T hT
  rcases (mem_pages r).mp hT with rfl | ⟨hTc, _⟩
  · exact c.rest_packing.1 p.property
  · exact c.specialFamily_subset_triangles (child_actual r hTc)

theorem second_third_overlap_red {T U : Finset (Sym2 V)}
    (hT : T ∈ r.second) (hU : U ∈ r.third) {e : Sym2 V}
    (heT : e ∈ T) (heU : e ∈ U) : e ∈ c.newEdges := by
  by_contra heN
  have hd := (mem_residual.mp (r.third_maximum.1.1 hU)).2
  exact disjoint_left.mp hd heU
    (mem_blueEdges.mpr ⟨mem_support.mpr ⟨T, hT, heT⟩, heN⟩)

theorem overlapping_children_red_eq {T U : Finset (Sym2 V)}
    (hT : T ∈ r.second ∪ r.third) (hU : U ∈ r.second ∪ r.third)
    {e : Sym2 V} (heT : e ∈ T) (heU : e ∈ U) :
    T ∩ c.newEdges = U ∩ c.newEdges := by
  have hTc := child_actual r hT
  have hUc := child_actual r hU
  rcases mem_union.mp hT with hT | hT <;> rcases mem_union.mp hU with hU | hU
  · by_cases h : T = U
    · rw [h]
    · exact (disjoint_left.mp (r.second_maximum.1.2 hT hU h) heT heU).elim
  · have heN := second_third_overlap_red r hT hU heT heU
    exact (c.specialFamily_colored.red_eq_singleton hTc heT heN).trans
      (c.specialFamily_colored.red_eq_singleton hUc heU heN).symm
  · have heN := second_third_overlap_red r hU hT heU heT
    exact (c.specialFamily_colored.red_eq_singleton hTc heT heN).trans
      (c.specialFamily_colored.red_eq_singleton hUc heU heN).symm
  · by_cases h : T = U
    · rw [h]
    · exact (disjoint_left.mp (r.third_maximum.1.2 hT hU h) heT heU).elim

theorem book_inter_rest_subset (p : {T // T ∈ c.rest}) :
    support (pages r p) ∩ support c.rest ⊆ p.val := by
  intro e he
  obtain ⟨heb, heP⟩ := mem_inter.mp he
  obtain ⟨T, hT, heT⟩ := mem_support.mp heb
  rcases (mem_pages r).mp hT with rfl | ⟨hTc, hTR⟩
  · exact heT
  · have heR : e ∈ T ∩ c.newEdges :=
      special_inter_rest (child_actual r hTc) ▸ mem_inter.mpr ⟨heT, heP⟩
    exact (mem_inter.mp (hTR ▸ heR)).1

theorem supports_disjoint : Books.DisjointSupports (pages r) := by
  intro p p' hne
  have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
  have hd := c.rest_packing.2 p.property p'.property hval
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  obtain ⟨U, hU, heU⟩ := mem_support.mp he'
  rcases (mem_pages r).mp hT with rfl | ⟨hTc, hTR⟩
  · have hep' := book_inter_rest_subset r p'
      (mem_inter.mpr ⟨he', mem_support.mpr ⟨p.val, p.property, heT⟩⟩)
    exact disjoint_left.mp hd heT hep'
  · rcases (mem_pages r).mp hU with rfl | ⟨hUc, hUR⟩
    · have hep := book_inter_rest_subset r p
        (mem_inter.mpr ⟨he, mem_support.mpr ⟨p'.val, p'.property, heU⟩⟩)
      exact disjoint_left.mp hd hep heU
    · exact hne (owner_unique (child_actual r hTc) p p' hTR
        ((overlapping_children_red_eq r hTc hUc heT heU).trans hUR))

theorem children_pairwise_disjoint {K : Finset (Finset (Sym2 V))}
    (hK : K ⊆ c.specialFamily) :
    Pairwise (fun p p' : {T // T ∈ c.rest} =>
      Disjoint (Layered.children c.newEdges K p.val) (Layered.children c.newEdges K p'.val)) := by
  intro p p' hne
  apply disjoint_left.mpr
  intro T hT hT'
  obtain ⟨hTK, hTp⟩ := Layered.mem_children.mp hT
  exact hne (owner_unique (hK hTK) p p' hTp (Layered.mem_children.mp hT').2)

theorem children_biUnion {K : Finset (Finset (Sym2 V))} (hK : K ⊆ c.specialFamily) :
    univ.biUnion (fun p : {T // T ∈ c.rest} => Layered.children c.newEdges K p.val) = K := by
  ext T
  constructor
  · intro hT
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hT
    exact (Layered.mem_children.mp hp).1
  · intro hT
    obtain ⟨p, hp⟩ := exists_parent (hK hT)
    exact mem_biUnion.mpr ⟨p, mem_univ _, Layered.mem_children.mpr ⟨hT, hp⟩⟩

theorem sum_children_card {K : Finset (Finset (Sym2 V))} (hK : K ⊆ c.specialFamily) :
    (∑ p : {T // T ∈ c.rest}, (Layered.children c.newEdges K p.val).card) = K.card := by
  conv_rhs => rw [← children_biUnion hK]
  symm
  apply card_biUnion
  intro p _ p' _ hne
  exact children_pairwise_disjoint hK hne

theorem sum_pages_card : (∑ p : {T // T ∈ c.rest}, (pages r p).card) =
    c.rest.card + r.second.card + r.third.card := by
  have hc (p : {T // T ∈ c.rest}) : (pages r p).card =
      (Layered.children c.newEdges (r.second ∪ r.third) p.val).card + 1 :=
    card_insert_of_notMem (parent_not_child r p)
  have hsub : r.second ∪ r.third ⊆ c.specialFamily := fun _ hT => child_actual r hT
  calc
    (∑ p : {T // T ∈ c.rest}, (pages r p).card) =
        ∑ p : {T // T ∈ c.rest},
          ((Layered.children c.newEdges (r.second ∪ r.third) p.val).card + 1) :=
      sum_congr rfl (fun p _ => hc p)
    _ = c.rest.card + r.second.card + r.third.card := by
      rw [sum_add_distrib, sum_children_card hsub, card_union_of_disjoint (second_third_disjoint r)]
      simp [Nat.add_comm, Nat.add_left_comm]

theorem parent_typeTwo_iff_red_nonempty (p : {T // T ∈ c.rest}) :
    p.val ∈ c.typeTwo ↔ (p.val ∩ c.newEdges).Nonempty := by
  constructor
  · intro hp
    exact Construction.typeTwo_red_nonempty (c := c) ⟨p.val, hp⟩
  · rintro ⟨e, he⟩
    have hactual := c.rest_packing.1 p.property
    refine mem_inter.mpr ⟨p.property, ?_⟩
    exact new_edge_forces_typeTwo hactual (c.remaining_old_ge_two hactual)
      (mem_sdiff.mpr ⟨(mem_inter.mp he).1, (mem_sdiff.mp (mem_inter.mp he).2).2⟩)

theorem page_typeTwo_iff_parent (p : {T // T ∈ c.rest}) {T : Finset (Sym2 V)}
    (hT : T ∈ pages r p) :
    T ∈ typeFamily c.remainingEdges c.old 2 ↔ p.val ∈ c.typeTwo := by
  rcases (mem_pages r).mp hT with rfl | ⟨hTc, hTR⟩
  · exact ⟨fun h => mem_inter.mpr ⟨p.property, h⟩, fun h => (mem_inter.mp h).2⟩
  · have hc := child_actual r hTc
    have hp : p.val ∈ c.typeTwo := by
      apply (parent_typeTwo_iff_red_nonempty p).mpr
      rw [← hTR]
      exact card_pos.mp (by rw [(c.specialFamily_colored T hc).2]; decide)
    exact ⟨fun _ => hp, fun _ => c.specialFamily_subset_typeTwo hc⟩

theorem pages_common_edge (p : {T // T ∈ c.rest}) :
    ∃ e, ∀ T ∈ pages r p, e ∈ T := by
  by_cases hn : (p.val ∩ c.newEdges).Nonempty
  · obtain ⟨e, he⟩ := hn
    refine ⟨e, ?_⟩
    intro T hT
    rcases (mem_pages r).mp hT with rfl | ⟨_, hTR⟩
    · exact (mem_inter.mp he).1
    · exact (mem_inter.mp (hTR.symm ▸ he)).1
  · obtain ⟨e, he⟩ := trianglesOn_nonempty (c.rest_packing.1 p.property)
    refine ⟨e, ?_⟩
    intro T hT
    rcases (mem_pages r).mp hT with rfl | ⟨hTc, hTR⟩
    · exact he
    · have hred : (T ∩ c.newEdges).Nonempty :=
        card_pos.mp (by rw [(c.specialFamily_colored T (child_actual r hTc)).2]; decide)
      exact (hn (hTR ▸ hred)).elim

theorem choices_packing {f : {T // T ∈ c.rest} → Finset (Sym2 V)}
    (hf : Books.ChoosesPages (pages r) f) :
    IsPacking (trianglesOn c.remainingEdges) (Books.choice f) :=
  Books.choice_isPacking (pages_subset_family r) (supports_disjoint r) hf

theorem choices_card {f : {T // T ∈ c.rest} → Finset (Sym2 V)}
    (hf : Books.ChoosesPages (pages r) f) : (Books.choice f).card = c.rest.card := by
  simpa using Books.card_choice (supports_disjoint r)
    (fun p T hT => trianglesOn_nonempty (pages_subset_family r p hT)) hf

/-- A full choice preserves exactly the original set of type-two parent slots. -/
theorem choices_typeTwo_card {f : {T // T ∈ c.rest} → Finset (Sym2 V)}
    (hf : Books.ChoosesPages (pages r) f) :
    (Books.choice f ∩ typeFamily c.remainingEdges c.old 2).card = c.typeTwo.card := by
  classical
  have heq : Books.choice f ∩ typeFamily c.remainingEdges c.old 2 =
      univ.image (fun p : {T // T ∈ c.typeTwo} =>
        f ⟨p.val, c.typeTwo_subset_rest p.property⟩) := by
    ext T
    constructor
    · intro hT
      obtain ⟨hTf, hTtype⟩ := mem_inter.mp hT
      obtain ⟨p, rfl⟩ := Books.mem_choice.mp hTf
      have hp := (page_typeTwo_iff_parent r p (hf p)).mp hTtype
      exact mem_image.mpr ⟨⟨p.val, hp⟩, mem_univ _, rfl⟩
    · intro hT
      obtain ⟨p, _, rfl⟩ := mem_image.mp hT
      exact mem_inter.mpr
        ⟨Books.mem_choice.mpr ⟨⟨p.val, c.typeTwo_subset_rest p.property⟩, rfl⟩,
          (page_typeTwo_iff_parent r ⟨p.val, c.typeTwo_subset_rest p.property⟩
            (hf ⟨p.val, c.typeTwo_subset_rest p.property⟩)).mpr p.property⟩
  have hfInj := Books.choice_injective (supports_disjoint r)
    (fun p T hT => trianglesOn_nonempty (pages_subset_family r p hT)) hf
  have hgInj : Function.Injective (fun p : {T // T ∈ c.typeTwo} =>
      f ⟨p.val, c.typeTwo_subset_rest p.property⟩) := by
    intro p p' h
    exact Subtype.ext (congrArg (fun q : {T // T ∈ c.rest} => q.val) (hfInj h))
  rw [heq, card_image_of_injective _ hgInj]
  simp

/-- Full choices preserve both counts in the lexicographic maximum. -/
theorem choices_lexMaximum {f : {T // T ∈ c.rest} → Finset (Sym2 V)}
    (hf : Books.ChoosesPages (pages r) f) :
    IsLexMaximumPacking (trianglesOn c.remainingEdges)
      (typeFamily c.remainingEdges c.old 2) (Books.choice f) := by
  apply c.rest_lexMaximum.of_same_counts (choices_packing r hf)
  · exact choices_typeTwo_card r hf
  · exact choices_card r hf

theorem everyChoiceMeets :
    Books.EveryChoiceMeets (trianglesOn c.remainingEdges) (pages r) := by
  intro f hf T hT
  obtain ⟨e, he⟩ := (choices_lexMaximum r hf).meets_support hT (trianglesOn_nonempty hT)
  obtain ⟨U, hU, heU⟩ := mem_support.mp (mem_inter.mp he).2
  obtain ⟨p, rfl⟩ := Books.mem_choice.mp hU
  refine ⟨p, ?_⟩
  intro hd
  exact disjoint_left.mp hd (mem_inter.mp he).1 heU

/-- The actual third cover of the remaining graph, with all three layers paid. -/
theorem exists_third_cover :
    ∃ C : Finset (Sym2 V), IsCover (trianglesOn c.remainingEdges) C ∧
      C.card + r.second.card + r.third.card ≤ 3 * c.rest.card := by
  obtain ⟨C, hC, hcard⟩ := exists_cover_of_small_common_spine_books
    (trianglesOn c.remainingEdges) (pages r) (pages_nonempty r) (pages_card_le_three r)
    (fun p T hT => (mem_trianglesOn.mp (pages_subset_family r p hT)).1)
    (pages_common_edge r) (fun _ hT => (mem_trianglesOn.mp hT).1) (everyChoiceMeets r)
  rw [sum_pages_card r] at hcard
  simp only [Fintype.card_coe] at hcard
  exact ⟨C, hC, by omega⟩

end ThreeLayer

namespace Construction

variable {c : Construction edges}

/-- The book cover of G' together with the deleted first packing covers G. -/
theorem exists_full_book_cover (c : Construction edges) (r : RefinedConstruction c) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      C.card + r.second.card + r.third.card ≤ 3 * c.initial.card := by
  obtain ⟨D, hD, hc⟩ := ThreeLayer.exists_third_cover r
  have hres : IsCover (residual (trianglesOn edges) (support c.first)) D := by
    rw [← trianglesOn_sdiff]
    exact hD
  refine ⟨support c.first ∪ D, cover_union_residual hres, ?_⟩
  have hsize := c.first_packing.card_support_uniform
    (fun _ hT => trianglesOn_card (c.first_packing.1 hT))
  have hu := card_union_le (support c.first) D
  have hp := c.first_rest_card_le
  omega

theorem full_book_cover (c : Construction edges) (r : RefinedConstruction c) :
    transversalNumber (trianglesOn edges) + r.second.card + r.third.card ≤
      3 * c.initial.card := by
  obtain ⟨C, hC, hc⟩ := c.exists_full_book_cover r
  have ht := hC.number_le
  omega

end Construction
end TuzaBound
end

section
-- TuzaBound.Colored.Exchange
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The two-for-one exchange: Lemma 2.1. -/


namespace TuzaBound

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem red_edges_eq {T R : Finset (Sym2 V)}
    (hcard : (T ∩ R).card = 1) {e f : Sym2 V}
    (he : e ∈ T) (heR : e ∈ R) (hf : f ∈ T) (hfR : f ∈ R) : e = f := by
  exact Finset.card_le_one.mp (Nat.le_of_eq hcard)
    e (mem_inter.mpr ⟨he, heR⟩) f (mem_inter.mpr ⟨hf, hfR⟩)

/-- The two-for-one exchange in Lemma 2.1 of the manuscript. -/
theorem unique_residual_triangle {A R : Finset (Sym2 V)}
    {P : Finset (Finset (Sym2 V))} {u v x y : V}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hparent : triangleEdges u v x ∈ P)
    (hpage : triangleEdges u v y ∈
      residual (oneRedTriangles A R) (blueEdges R P))
    (hspine : s(u, v) ∈ R)
    (hoppA : s(x, y) ∈ A) (hoppR : s(x, y) ∈ R)
    (hoppNew : s(x, y) ∉ redEdges R P) :
    ∀ T ∈ residual (oneRedTriangles A R) (blueEdges R P),
      s(u, v) ∈ T → T = triangleEdges u v y := by
  classical
  obtain ⟨hX, hXA, hXR⟩ := mem_oneRedTriangles.mp (hP.1.1 hparent)
  obtain ⟨hpageF, hpageDisj⟩ := mem_residual.mp hpage
  obtain ⟨hY, hYA, hYR⟩ := mem_oneRedTriangles.mp hpageF
  have huv : u ≠ v := hX.ne_of_mem (by simp)
  have hux : u ≠ x := hX.ne_of_mem (by simp)
  have hvx : v ≠ x := hX.ne_of_mem (by simp)
  have huy : u ≠ y := hY.ne_of_mem (by simp)
  have hvy : v ≠ y := hY.ne_of_mem (by simp)

  have huxNotRed : s(u, x) ∉ R := by
    intro hred
    have heq := red_edges_eq hXR (by simp) hred (by simp) hspine
    exact hvx (Sym2.congr_right.mp heq).symm
  have huyNotRed : s(u, y) ∉ R := by
    intro hred
    have heq := red_edges_eq hYR (by simp) hred (by simp) hspine
    exact hvy (Sym2.congr_right.mp heq).symm
  have huxBlue : s(u, x) ∈ blueEdges R P := by
    exact mem_sdiff.mpr ⟨mem_support.mpr ⟨triangleEdges u v x, hparent, by simp⟩,
      huxNotRed⟩
  have hxy : x ≠ y := by
    intro h
    exact disjoint_left.mp hpageDisj (by simp [h]) huxBlue
  have huyOutside : s(u, y) ∉ support P := by
    intro hs
    exact disjoint_left.mp hpageDisj (by simp)
      (mem_sdiff.mpr ⟨hs, huyNotRed⟩)
  have hxyOutside : s(x, y) ∉ support P := by
    intro hs
    exact hoppNew (mem_inter.mpr ⟨hs, hoppR⟩)

  intro T hT huvT
  have hTreal := (mem_oneRedTriangles.mp (mem_residual.mp hT).1).1
  obtain ⟨z, huz, hvz, rfl⟩ := hTreal.exists_third_of_mem huvT
  by_contra hne
  obtain ⟨hTF, hTDisj⟩ := mem_residual.mp hT
  obtain ⟨hZ, hZA, hZR⟩ := mem_oneRedTriangles.mp hTF
  have hxz : x ≠ z := by
    intro h
    exact disjoint_left.mp hTDisj (by simp [h]) huxBlue
  have hyz : y ≠ z := by
    intro h
    apply hne
    subst z
    rfl

  have hnew : triangleEdges u x y ∈ oneRedTriangles A R := by
    apply mem_oneRedTriangles.mpr
    refine ⟨isTriangle_triangleEdges hux huy hxy, ?_, ?_⟩
    · intro e he
      rcases mem_triangleEdges.mp he with rfl | rfl | rfl
      · exact hXA (by simp)
      · exact hYA (by simp)
      · exact hoppA
    · have hinter : triangleEdges u x y ∩ R = {s(x, y)} := by
        ext e
        simp only [mem_inter, mem_triangleEdges, mem_singleton]
        constructor
        · rintro ⟨he, hr⟩
          rcases he with rfl | rfl | rfl
          · exact (huxNotRed hr).elim
          · exact (huyNotRed hr).elim
          · rfl
        · rintro rfl
          exact ⟨Or.inr (Or.inr rfl), hoppR⟩
      simp [hinter]

  have hvertices : [u, x, y, v, z].Nodup := by
    simp [List.nodup_cons, hux, huy, huv, huz, hxy, hvx.symm, hxz,
      hvy.symm, hyz, hvz]
  have hnewDisj : Disjoint (triangleEdges u x y) (triangleEdges u v z) :=
    triangleEdges_disjoint_of_five_distinct hvertices
  have hnewRest : Disjoint (triangleEdges u x y)
      (support (P.erase (triangleEdges u v x))) := by
    apply hP.1.disjoint_support_erase hparent
    intro e he hs
    rcases mem_triangleEdges.mp he with rfl | rfl | rfl
    · simp
    · exact (huyOutside hs).elim
    · exact (hxyOutside hs).elim
  have hotherRest : Disjoint (triangleEdges u v z)
      (support (P.erase (triangleEdges u v x))) := by
    apply hP.1.disjoint_support_erase hparent
    intro e he hs
    have hr : e ∈ R := by
      by_contra hr
      exact disjoint_left.mp hTDisj he (mem_sdiff.mpr ⟨hs, hr⟩)
    have heq := red_edges_eq hZR he hr (by simp) hspine
    rw [heq]
    simp
  exact hP.no_two_for_one hparent hnew hTF
    ⟨s(u, x), by simp⟩ ⟨s(u, v), by simp⟩ hnewDisj hnewRest hotherRest

end TuzaBound
end

section
-- TuzaBound.Basic.Arithmetic
/-
Copyright (c) 2026 Sichen Wang, Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, which also
reproduces the MIT license of the portions by Sichen Wang.
Adapted and extended from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The arithmetic combining the colored and full-graph covers. -/


namespace TuzaBound

/-- Arithmetic in the first colored-cover comparison, with denominators cleared. -/
theorem colored_bound_arithmetic {t p a r u : ℕ}
    (hfirst : t + 2 * a + u ≤ 3 * p + r)
    (hsecond : t + r ≤ 2 * p + 3 * a) (hra : r ≤ a) :
    3 * t + 2 * u ≤ 8 * p := by
  omega

/-- Arithmetic after applying the first colored estimate to the residual family. -/
theorem colored_refined_arithmetic {t p a r u : ℕ}
    (hfirst : t + 2 * a + u ≤ 3 * p + r)
    (hresidual : 3 * t + 2 * r ≤ 6 * p + 8 * a) :
    4 * t + u ≤ 9 * p + 6 * a := by
  omega

/-- Sichen Wang's equations (3)--(6), combined with weights 20, 8, 19, and 12. -/
theorem four_bounds_arithmetic {t n a b c d h : ℕ}
    (hfirst : t + a ≤ 3 * n)
    (hcut : 8 * t + 8 * c ≤ 12 * n + 20 * a + 12 * b + 3 * h)
    (hbooks : t + c + d ≤ 3 * n)
    (hcolored : 4 * t + 4 * b + h ≤ 12 * n + 9 * c + 6 * d) :
    59 * t + d ≤ 165 * n := by
  omega

/-- Equations (3), (4'), (5), (6a), and (6c), combined with rational weights
`(85, 34, 80, 12, 39)` (cleared to integer weights `(170, 17, 160, 24, 26)`),
yielding `500 * t + 7 * h + 28 * h1 ≤ 1398 * n` and hence `250 * t ≤ 699 * n`. -/
theorem five_bounds_arithmetic {t n a b c d h h1 : ℕ}
    (hfirst : t + a ≤ 3 * n)
    (hcut : 4 * t + 4 * c ≤ 6 * n + 10 * a + 6 * b + h)
    (hbooks : t + c + d ≤ 3 * n)
    (hcolA : t + b + 2 * d + h ≤ 3 * n + 3 * c + h1)
    (hcolC : 3 * t + 3 * b + 2 * h1 ≤ 9 * n + 6 * c + 8 * d) :
    500 * t + 7 * h + 28 * h1 ≤ 1398 * n := by
  omega

theorem five_bounds_arithmetic_250_699 {t n a b c d h h1 : ℕ}
    (hfirst : t + a ≤ 3 * n)
    (hcut : 4 * t + 4 * c ≤ 6 * n + 10 * a + 6 * b + h)
    (hbooks : t + c + d ≤ 3 * n)
    (hcolA : t + b + 2 * d + h ≤ 3 * n + 3 * c + h1)
    (hcolC : 3 * t + 3 * b + 2 * h1 ≤ 9 * n + 6 * c + 8 * d) :
    250 * t ≤ 699 * n := by
  have h500 := five_bounds_arithmetic hfirst hcut hbooks hcolA hcolC
  omega

/-- Equations (3), unrelaxed (4''), (5), opposite-elimination (5''), and elementary
non-recursive colored covers (6a) (with `h_hat + h0 = h`) and (6b), combined with
integer weights `(10, 1, 8, 1, 2, 4)` (corresponding to `(10, 4, 8, 1, 2, 4)` on the
fractional forms), yielding `29 * t + 2 * h1 ≤ 81 * n`. -/
theorem six_bounds_arithmetic_29_81 {t n a b c d h h_hat h0 h1 : ℕ}
    (hh : h_hat + h0 = h)
    (hb3 : t + a ≤ 3 * n)
    (hb4pp : 4 * t + 4 * c ≤ 6 * n + 10 * a + 6 * b + h_hat)
    (hb5 : t + c + d ≤ 3 * n)
    (hb5pp : t + 2 * c ≤ 3 * n + h_hat + 2 * h0)
    (hb6a : t + b + 2 * d + h ≤ 3 * n + 3 * c + h1)
    (hb6b : t + b + h1 ≤ 3 * n + 2 * c + 3 * d) :
    29 * t + 2 * h1 ≤ 81 * n := by
  omega

theorem six_bounds_arithmetic_29_81_simple {t n a b c d h h_hat h0 h1 : ℕ}
    (hh : h_hat + h0 = h)
    (hb3 : t + a ≤ 3 * n)
    (hb4pp : 4 * t + 4 * c ≤ 6 * n + 10 * a + 6 * b + h_hat)
    (hb5 : t + c + d ≤ 3 * n)
    (hb5pp : t + 2 * c ≤ 3 * n + h_hat + 2 * h0)
    (hb6a : t + b + 2 * d + h ≤ 3 * n + 3 * c + h1)
    (hb6b : t + b + h1 ≤ 3 * n + 2 * c + 3 * d) :
    29 * t ≤ 81 * n := by
  have h29 := six_bounds_arithmetic_29_81 hh hb3 hb4pp hb5 hb5pp hb6a hb6b
  omega

end TuzaBound
end

section
-- TuzaBound.Colored.Covers
/-
Copyright (c) 2026 Sichen Wang, Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, which also
reproduces the MIT license of the portions by Sichen Wang.
Adapted and extended from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The colored covering bounds: Lemma 2.3 and its unmerged components. -/


namespace TuzaBound

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem paired_geometry {A R : Finset (Sym2 V)}
    {P Q : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (q : {T // T ∈ Q}) :
    ∃ u v x y,
      (Layered.parent (oneRedTriangles_colored A R) hP hQ q).val = triangleEdges u v x ∧
      q.val = triangleEdges u v y ∧ s(u, v) ∈ R ∧ [u, v, x, y].Nodup := by
  classical
  let hF := oneRedTriangles_colored A R
  let p := Layered.parent hF hP hQ q
  have hpF := hP.1.1 p.property
  have hqF := (mem_residual.mp (hQ.1 q.property)).1
  have hn : (p.val ∩ R).Nonempty := card_pos.mp (by rw [(hF p.val hpF).2]; decide)
  obtain ⟨e, he⟩ := hn
  obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
  have heq : s(u, v) ∈ q.val ∩ R := Layered.parent_spec hF hP hQ q ▸ he
  have hpReal := (mem_oneRedTriangles.mp hpF).1
  have hqReal := (mem_oneRedTriangles.mp hqF).1
  have huv := hpReal.ne_of_mem (mem_inter.mp he).1
  obtain ⟨x, hux, hvx, hpx⟩ := hpReal.exists_third_of_mem (mem_inter.mp he).1
  obtain ⟨y, huy, hvy, hqy⟩ := hqReal.exists_third_of_mem (mem_inter.mp heq).1
  have hxy : x ≠ y := by
    intro h
    have hpq : p.val = q.val := by rw [hpx, hqy, h]
    exact Layered.residual_member_not_parent hF hQ q.property (hpq ▸ p.property)
  refine ⟨u, v, x, y, hpx, hqy, (mem_inter.mp he).2, ?_⟩
  simp [List.nodup_cons, huv, hux, huy, hvx, hvy, hxy]

/-- A fixed opposite edge handles every triangle that misses the chosen red spines.
If it is needed, the associated residual page has a private red edge. -/
theorem paired_extra {A R : Finset (Sym2 V)}
    {P Q : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (q : {T // T ∈ Q}) :
    ∃ e : Sym2 V, ∀ T ∈ oneRedTriangles A R,
      ¬ Disjoint T (Layered.parent (oneRedTriangles_colored A R) hP hQ q).val →
      ¬ Disjoint T q.val → Disjoint T (redEdges R P) →
      e ∈ T ∧ ∀ W ∈ residual (oneRedTriangles A R) (blueEdges R P),
        W ∩ R = q.val ∩ R → W = q.val := by
  classical
  let hF := oneRedTriangles_colored A R
  let p := Layered.parent hF hP hQ q
  obtain ⟨u, v, x, y, hp, hq, hred, hvertices⟩ := paired_geometry hP hQ q
  refine ⟨s(x, y), ?_⟩
  intro T hT hTp hTq hdR
  have hparent : triangleEdges u v x ∈ P := hp ▸ p.property
  have hpage : triangleEdges u v y ∈
      residual (oneRedTriangles A R) (blueEdges R P) := hq ▸ hQ.1 q.property
  have hspineP : s(u, v) ∈ redEdges R P :=
    mem_redEdges.mpr ⟨mem_support.mpr ⟨triangleEdges u v x, hparent, by simp⟩, hred⟩
  have havoid : s(u, v) ∉ T := fun h => disjoint_left.mp hdR h hspineP
  obtain ⟨ep, hep, hepp⟩ := not_disjoint_iff.mp hTp
  obtain ⟨eq, heq, heqq⟩ := not_disjoint_iff.mp hTq
  have hx : (T ∩ triangleEdges u v x).Nonempty :=
    ⟨ep, mem_inter.mpr ⟨hep, hp ▸ hepp⟩⟩
  have hy : (T ∩ triangleEdges u v y).Nonempty :=
    ⟨eq, mem_inter.mpr ⟨heq, hq ▸ heqq⟩⟩
  have hreal := (mem_oneRedTriangles.mp hT).1
  have hopp := two_page_opposite_mem hreal hvertices havoid hx hy
  have hoppA := (mem_oneRedTriangles.mp hT).2.1 hopp
  have hoppNew : s(x, y) ∉ redEdges R P := fun h => disjoint_left.mp hdR hopp h
  have hoppR : s(x, y) ∈ R := by
    obtain ⟨f, hf⟩ := card_pos.mp (by rw [(hF T hT).2]; decide)
    obtain ⟨hfT, hfR⟩ := mem_inter.mp hf
    have hparentRed : ∀ e ∈ triangleEdges u v x, e ∈ R → e ∈ redEdges R P := by
      intro e he heR
      exact mem_redEdges.mpr ⟨mem_support.mpr ⟨_, hparent, he⟩, heR⟩
    have hchildRed : ∀ e ∈ triangleEdges u v y, e ∈ R → e ∈ redEdges R P := by
      intro e he heR
      exact residual_red_subset_parent_red hF hP hpage (mem_inter.mpr ⟨he, heR⟩)
    rcases two_page_triangle hreal hvertices havoid hx hy with h | h <;>
      rw [h] at hfT <;> rcases mem_triangleEdges.mp hfT with rfl | rfl | rfl
    · exact (disjoint_left.mp hdR (by simp [h])
        (hparentRed _ (by simp) hfR)).elim
    · exact (disjoint_left.mp hdR (by simp [h])
        (hchildRed _ (by simp) hfR)).elim
    · exact hfR
    · exact (disjoint_left.mp hdR (by simp [h])
        (hparentRed _ (by simp) hfR)).elim
    · exact (disjoint_left.mp hdR (by simp [h])
        (hchildRed _ (by simp) hfR)).elim
    · exact hfR
  refine ⟨hopp, ?_⟩
  intro W hW hWR
  have huvQ : s(u, v) ∈ q.val ∩ R := mem_inter.mpr ⟨by simp [hq], hred⟩
  have huvW : s(u, v) ∈ W := (mem_inter.mp (hWR.symm ▸ huvQ)).1
  exact (unique_residual_triangle hP hparent hpage hred hoppA hoppR hoppNew W hW huvW).trans hq.symm

theorem exists_first_cover_base {A R : Finset (Sym2 V)}
    {P Q J : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (hJQ : J ⊆ Q)
    (hJ : ∀ q ∈ Q,
      (∀ W ∈ residual (oneRedTriangles A R) (blueEdges R P),
        W ∩ R = q ∩ R → W = q) → q ∈ J) :
    ∃ C, IsCover (oneRedTriangles A R) C ∧
      support (P \ Layered.pairedParents R P Q) ⊆ C ∧ redEdges R P ⊆ C ∧
      C.card + 2 * Q.card ≤ 3 * P.card + J.card := by
  classical
  let hF := oneRedTriangles_colored A R
  choose opposite hopposite using
    (fun q : {T // T ∈ Q} => paired_extra hP hQ q)
  let W := P \ Layered.pairedParents R P Q
  let extras := J.attach.image (fun q => opposite ⟨q.val, hJQ q.property⟩)
  let base := blueEdges R W ∪ redEdges R P
  let C := base ∪ extras
  have hredC : redEdges R P ⊆ C := by
    intro e he
    exact mem_union_left _ (mem_union_right _ he)
  have hsingleC : support W ⊆ C := by
    intro e he
    apply mem_union_left
    by_cases hr : e ∈ R
    · exact mem_union_right _ (mem_redEdges.mpr
        ⟨support_mono sdiff_subset he, hr⟩)
    · exact mem_union_left _ (mem_blueEdges.mpr ⟨he, hr⟩)
  have hcover : IsCover (oneRedTriangles A R) C := by
    intro T hT
    by_contra hn
    have hd : Disjoint T C := disjoint_left.mpr (fun e heT heC =>
      hn ⟨e, mem_inter.mpr ⟨heT, heC⟩⟩)
    obtain ⟨p, hp⟩ := Books.exists_book_all_pages_meet_of_maximum
      (pages := Layered.twoLayerPages R P Q)
      (fun _ hS => hF.member_nonempty hS)
      (fun _ hf => Layered.choices_maximum hF hP hQ hf) hT
    have hTp := hp p.val (Layered.mem_twoLayerPages.mpr (Or.inl rfl))
    by_cases hpaired : p.val ∈ Layered.pairedParents R P Q
    · obtain ⟨_, q, hqQ, hpq⟩ := Layered.mem_pairedParents.mp hpaired
      have hchosen := Layered.parent_unique hF hP hQ ⟨q, hqQ⟩ p hpq
      have hTq := hp q (Layered.mem_twoLayerPages.mpr (Or.inr ⟨hqQ, hpq.symm⟩))
      have hTp' : ¬ Disjoint T (Layered.parent hF hP hQ ⟨q, hqQ⟩).val := by
        rw [← hchosen]
        exact hTp
      obtain ⟨heT, hprivate⟩ := hopposite ⟨q, hqQ⟩ T hT hTp' hTq (hd.mono_right hredC)
      have hqJ := hJ q hqQ hprivate
      have heExtra : opposite ⟨q, hqQ⟩ ∈ extras :=
        mem_image.mpr ⟨⟨q, hqJ⟩, mem_attach _ _, rfl⟩
      exact disjoint_left.mp hd heT (mem_union_right _ heExtra)
    · obtain ⟨e, heT, hep⟩ := not_disjoint_iff.mp hTp
      have heW : e ∈ support W :=
        mem_support.mpr ⟨p.val, mem_sdiff.mpr ⟨p.property, hpaired⟩, hep⟩
      exact disjoint_left.mp hd heT (hsingleC heW)
  have hWpacking := hP.1.subfamily (sdiff_subset : W ⊆ P)
  have hblue : (blueEdges R W).card = 2 * W.card := hWpacking.card_blueEdges hF
  have hred : (redEdges R P).card = P.card := hP.1.card_redEdges hF
  have hWcard : W.card + Q.card = P.card := by
    have h := card_sdiff_add_card_eq_card (Layered.pairedParents_subset R P Q)
    rw [Layered.pairedParents_card hF hP hQ] at h
    exact h
  have hextras : extras.card ≤ J.card := by
    calc
      extras.card ≤ J.attach.card := card_image_le
      _ = J.card := card_attach
  have hcard : C.card ≤ (blueEdges R W).card + (redEdges R P).card + J.card := by
    calc
      C.card ≤ base.card + extras.card := card_union_le _ _
      _ ≤ (blueEdges R W).card + (redEdges R P).card + J.card :=
        Nat.add_le_add (card_union_le _ _) hextras
  refine ⟨C, hcover, hsingleC, hredC, ?_⟩
  omega

/-- The first cover includes one opposite edge for each private residual page. -/
theorem exists_first_colored_cover {A R : Finset (Sym2 V)}
    {P Q U : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (hU : U ⊆ privateRedPages (oneRedTriangles A R) R P) :
    ∃ C, IsCover (oneRedTriangles A R) C ∧
      C.card + 2 * Q.card + U.card ≤ 3 * P.card +
        (privateRedPages (residual (oneRedTriangles A R) (blueEdges R P)) R Q).card := by
  classical
  let hF := oneRedTriangles_colored A R
  let J := privateRedPages (residual (oneRedTriangles A R) (blueEdges R P)) R Q
  have hJQ : J ⊆ Q := privateRedPages_subset _ _ _
  have hJ : ∀ q ∈ Q,
      (∀ W ∈ residual (oneRedTriangles A R) (blueEdges R P),
        W ∩ R = q ∩ R → W = q) → q ∈ J := by
    intro q hq hp
    exact mem_privateRedPages.mpr ⟨hq, hp⟩
  obtain ⟨C, hC, hsingle, hred, hcard⟩ := exists_first_cover_base hP hQ hJQ hJ
  have hUP : U ⊆ P := hU.trans (privateRedPages_subset _ _ _)
  have hUunpaired : U ⊆ P \ Layered.pairedParents R P Q := by
    intro p hp
    obtain ⟨hpP, hprivate⟩ := mem_privateRedPages.mp (hU hp)
    refine mem_sdiff.mpr ⟨hpP, ?_⟩
    intro hpaired
    obtain ⟨_, q, hq, hpq⟩ := Layered.mem_pairedParents.mp hpaired
    have hqp := hprivate q (mem_residual.mp (hQ.1 hq)).1 hpq.symm
    exact Layered.residual_member_not_parent hF hQ hq (hqp.symm ▸ hpP)
  have hblueU : blueEdges R U ⊆ C :=
    (blueEdges_subset_support _ _).trans ((support_mono hUunpaired).trans hsingle)
  have hredU : redEdges R U ⊆ C := by
    intro e he
    obtain ⟨heU, heR⟩ := mem_redEdges.mp he
    exact hred (mem_redEdges.mpr ⟨support_mono hUP heU, heR⟩)
  have hremoved := hC.sdiff_privateRed hF hP.1 hU hblueU
  have hsize := card_sdiff_privateRed hF hP.1 hU hredU
  refine ⟨C \ redEdges R U, hremoved, ?_⟩
  change (C \ redEdges R U).card + 2 * Q.card + U.card ≤ 3 * P.card + J.card
  omega

theorem first_colored_cover {A R : Finset (Sym2 V)}
    {P Q U : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (hU : U ⊆ privateRedPages (oneRedTriangles A R) R P) :
    transversalNumber (oneRedTriangles A R) + 2 * Q.card + U.card ≤ 3 * P.card +
      (privateRedPages (residual (oneRedTriangles A R) (blueEdges R P)) R Q).card := by
  obtain ⟨C, hC, hc⟩ := exists_first_colored_cover hP hQ hU
  exact (Nat.add_le_add_right (Nat.add_le_add_right hC.number_le _) _).trans hc

/-- The first colored bound: equation (1). -/
theorem colored_bound {A R : Finset (Sym2 V)}
    {P Q U : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsMaximumPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (hU : U ⊆ privateRedPages (oneRedTriangles A R) R P) :
    3 * transversalNumber (oneRedTriangles A R) + 2 * U.card ≤ 8 * P.card := by
  have hfirst := first_colored_cover hP hQ.1 hU
  have hsecond := second_colored_cover (oneRedTriangles_colored A R) hP.1 hQ
  have hr := card_le_card
    (privateRedPages_subset (residual (oneRedTriangles A R) (blueEdges R P)) R Q)
  exact colored_bound_arithmetic hfirst hsecond hr

/-- The recursive colored cover obtained by taking the parent blue edges `B(P)`
together with equation (1) applied to the residual colored family after deleting `B(P)`. -/
theorem recursive_colored_cover {A R : Finset (Sym2 V)}
    {P Q : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsMaximumPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q) :
    3 * transversalNumber (oneRedTriangles A R) +
      2 * (privateRedPages (residual (oneRedTriangles A R) (blueEdges R P)) R Q).card
      ≤ 6 * P.card + 8 * Q.card := by
  have hQ' : IsMaximumPacking (oneRedTriangles (A \ blueEdges R P) R) Q := by
    rw [oneRedTriangles_sdiff]
    exact hQ
  have hlocal :
      3 * transversalNumber (residual (oneRedTriangles A R) (blueEdges R P)) +
        2 * (privateRedPages (residual (oneRedTriangles A R) (blueEdges R P)) R Q).card
      ≤ 8 * Q.card := by
    rw [← oneRedTriangles_sdiff A R (blueEdges R P)]
    exact colored_bound hQ' (maximumPacking_spec _) (Subset.refl _)
  have hdelete := transversalNumber_le_add_residual (oneRedTriangles A R) (blueEdges R P)
    (fun _ hT => (oneRedTriangles_colored A R).member_nonempty hT)
  have hblue : (blueEdges R P).card = 2 * P.card :=
    hP.1.card_blueEdges (oneRedTriangles_colored A R)
  omega

/-- Apply the first bound to the family left after deleting the parent blue edges. -/
theorem colored_refined {A R : Finset (Sym2 V)}
    {P Q U : Finset (Finset (Sym2 V))}
    (hP : IsMaximumPacking (oneRedTriangles A R) P)
    (hQ : IsMaximumPacking (residual (oneRedTriangles A R) (blueEdges R P)) Q)
    (hU : U ⊆ privateRedPages (oneRedTriangles A R) R P) :
    4 * transversalNumber (oneRedTriangles A R) + U.card ≤
      9 * P.card + 6 * Q.card := by
  have hfirst := first_colored_cover hP hQ.1 hU
  have hresidual := recursive_colored_cover hP hQ
  exact colored_refined_arithmetic hfirst hresidual

end TuzaBound
end

section
-- TuzaBound.Construction.ColoredCover
/-
Copyright (c) 2026 Sichen Wang, Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, which also
reproduces the MIT license of the portions by Sichen Wang.
Adapted and extended from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
The colored covers of the full graph:
- Sichen Wang's merged equation (6) (`fourth_cover`);
- **Lemma 1.2 (`unmerged_colored_covers`)**: keeping equations `(6a)` and `(6c)` unmerged
  simultaneously on the same `(c : Construction edges)` and `(r : RefinedConstruction c)`.
-/


namespace TuzaBound
namespace Construction

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)}

/-- Any cover `D` of `c.specialFamily` extends via `E(A) ∪ B(P')` to a cover `C` of `G`
satisfying `C.card + b ≤ 3n + D.card`. -/
theorem exists_lifted_special_cover (c : Construction edges) {D : Finset (Sym2 V)}
    (hD : IsCover c.specialFamily D) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      C.card + c.typeTwo.card ≤ 3 * c.initial.card + D.card := by
  have hDres :
      IsCover (residual (trianglesOn c.remainingEdges) (support c.rest ∩ c.old)) D := by
    rw [← c.specialFamily_eq_residual]
    exact hD
  have hremaining := cover_union_residual hDres
  have hremainingRes : IsCover (residual (trianglesOn edges) (support c.first))
      ((support c.rest ∩ c.old) ∪ D) := by
    rw [← trianglesOn_sdiff edges (support c.first)]
    exact hremaining
  let C := support c.first ∪ ((support c.rest ∩ c.old) ∪ D)
  have hC : IsCover (trianglesOn edges) C := cover_union_residual hremainingRes
  have hCcard : C.card ≤ (support c.first).card + (support c.rest ∩ c.old).card + D.card := by
    calc
      C.card ≤ (support c.first).card + ((support c.rest ∩ c.old) ∪ D).card :=
        card_union_le _ _
      _ ≤ (support c.first).card + ((support c.rest ∩ c.old).card + D.card) :=
        Nat.add_le_add_left (card_union_le _ _) _
      _ = (support c.first).card + (support c.rest ∩ c.old).card + D.card := by omega
  have hfirst : (support c.first).card = 3 * c.first.card :=
    c.first_packing.card_support_uniform (fun _ hT => trianglesOn_card (c.first_packing.1 hT))
  have hrest : (support c.rest).card = 3 * c.rest.card :=
    c.rest_packing.card_support_uniform (fun _ hT => trianglesOn_card (c.rest_packing.1 hT))
  have hnew : (support c.rest \ c.old).card = c.typeTwo.card := c.card_newEdges
  have hsplit := card_sdiff_add_card_inter (support c.rest) c.old
  have hpack := c.first_rest_card_le
  exact ⟨C, hC, by omega⟩

theorem transversalNumber_le_add_specialFamily (c : Construction edges) :
    transversalNumber (trianglesOn edges) + c.typeTwo.card ≤
      3 * c.initial.card + transversalNumber c.specialFamily := by
  obtain ⟨D, hD, hDcard⟩ := exists_minimumCover c.specialFamily
    (fun _ hT => c.specialFamily_colored.member_nonempty hT)
  obtain ⟨C, hC, hCcard⟩ := c.exists_lifted_special_cover hD
  have hbound := hC.number_le
  omega

/-- Explicit cover witness for equation `(6a)`: `|C| + b + 2d + h ≤ 3n + 3c + h_1`. -/
theorem exists_unmerged_cover_6a (c : Construction edges) (r : RefinedConstruction c) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      C.card + c.typeTwo.card + 2 * r.third.card +
        (privateRedPages c.specialFamily c.newEdges r.second).card ≤
      3 * c.initial.card + 3 * r.second.card +
        (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
          c.newEdges r.third).card := by
  obtain ⟨D, hD, hDcard⟩ := exists_first_colored_cover r.second_maximum r.third_maximum.1
    (Subset.refl _)
  change D.card + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
    3 * r.second.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card at hDcard
  obtain ⟨C, hC, hCcard⟩ := c.exists_lifted_special_cover hD
  exact ⟨C, hC, by omega⟩

/-- Explicit cover witness for equation `(6c)`: `3 * |C| + 3b + 2h_1 ≤ 9n + 6c + 8d`. -/
theorem exists_unmerged_cover_6c (c : Construction edges) (r : RefinedConstruction c) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      3 * C.card + 3 * c.typeTwo.card +
        2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
          c.newEdges r.third).card ≤
      9 * c.initial.card + 6 * r.second.card + 8 * r.third.card := by
  obtain ⟨D, hD, hDcard⟩ := exists_minimumCover c.specialFamily
    (fun _ hT => c.specialFamily_colored.member_nonempty hT)
  have hrec : 3 * transversalNumber c.specialFamily +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤ 6 * r.second.card + 8 * r.third.card :=
    recursive_colored_cover r.second_maximum r.third_maximum
  obtain ⟨C, hC, hCcard⟩ := c.exists_lifted_special_cover hD
  exact ⟨C, hC, by omega⟩

/-- Equation `(6a)` on `(c, r)`: `τ(G) + b + 2d + h ≤ 3n + 3c + h_1`. -/
theorem unmerged_cover_6a (c : Construction edges) (r : RefinedConstruction c) :
    transversalNumber (trianglesOn edges) + c.typeTwo.card + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
    3 * c.initial.card + 3 * r.second.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card := by
  have hfirst : transversalNumber c.specialFamily + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
    3 * r.second.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card :=
    first_colored_cover r.second_maximum r.third_maximum.1 (Subset.refl _)
  have hlift := c.transversalNumber_le_add_specialFamily
  omega

/-- Equation `(6c)` on `(c, r)`: `3 * τ(G) + 3b + 2h_1 ≤ 9n + 6c + 8d`. -/
theorem unmerged_cover_6c (c : Construction edges) (r : RefinedConstruction c) :
    3 * transversalNumber (trianglesOn edges) + 3 * c.typeTwo.card +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
    9 * c.initial.card + 6 * r.second.card + 8 * r.third.card := by
  have hrec : 3 * transversalNumber c.specialFamily +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤ 6 * r.second.card + 8 * r.third.card :=
    recursive_colored_cover r.second_maximum r.third_maximum
  have hlift := c.transversalNumber_le_add_specialFamily
  omega

/-- **Lemma 1.2 (`unmerged_colored_covers`)**: simultaneous validity of the two unmerged
Lemma 2.3 bounds `(6a)` and `(6c)` on the same `(c : Construction edges)` and
`(r : RefinedConstruction c)`. -/
theorem unmerged_colored_covers (c : Construction edges) (r : RefinedConstruction c) :
    (transversalNumber (trianglesOn edges) + c.typeTwo.card + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
    3 * c.initial.card + 3 * r.second.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card) ∧
    (3 * transversalNumber (trianglesOn edges) + 3 * c.typeTwo.card +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
    9 * c.initial.card + 6 * r.second.card + 8 * r.third.card) :=
  ⟨c.unmerged_cover_6a r, c.unmerged_cover_6c r⟩

/-- Explicit cover witness for elementary non-recursive equation `(6b)`:
`|C| + b + h_1 ≤ 3n + 2c + 3d`. -/
theorem exists_unmerged_cover_6b (c : Construction edges) (r : RefinedConstruction c) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      C.card + c.typeTwo.card +
        (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
          c.newEdges r.third).card ≤
      3 * c.initial.card + 2 * r.second.card + 3 * r.third.card := by
  obtain ⟨D, hD, hDcard⟩ := exists_minimumCover c.specialFamily
    (fun _ hT => c.specialFamily_colored.member_nonempty hT)
  have hsec : transversalNumber c.specialFamily +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤ 2 * r.second.card + 3 * r.third.card :=
    second_colored_cover c.specialFamily_colored r.second_maximum.1 r.third_maximum
  obtain ⟨C, hC, hCcard⟩ := c.exists_lifted_special_cover hD
  exact ⟨C, hC, by omega⟩

/-- Elementary non-recursive equation `(6b)` on `(c, r)`:
`τ(G) + b + h_1 ≤ 3n + 2c + 3d`. -/
theorem unmerged_cover_6b (c : Construction edges) (r : RefinedConstruction c) :
    transversalNumber (trianglesOn edges) + c.typeTwo.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
    3 * c.initial.card + 2 * r.second.card + 3 * r.third.card := by
  have hsec : transversalNumber c.specialFamily +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤ 2 * r.second.card + 3 * r.third.card :=
    second_colored_cover c.specialFamily_colored r.second_maximum.1 r.third_maximum
  have hlift := c.transversalNumber_le_add_specialFamily
  omega

/-- Simultaneous validity of the two elementary non-recursive Lemma 2.3 bounds
`(6a)` and `(6b)` on `(c, r)`. -/
theorem elementary_colored_covers (c : Construction edges) (r : RefinedConstruction c) :
    (transversalNumber (trianglesOn edges) + c.typeTwo.card + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
    3 * c.initial.card + 3 * r.second.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card) ∧
    (transversalNumber (trianglesOn edges) + c.typeTwo.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
    3 * c.initial.card + 2 * r.second.card + 3 * r.third.card) :=
  ⟨c.unmerged_cover_6a r, c.unmerged_cover_6b r⟩

/-- Sichen Wang's merged fourth cover (`1/4 * (6a) + 3/4 * (6c)`). -/
theorem exists_fourth_cover (c : Construction edges)
    {Q Q1 : Finset (Finset (Sym2 V))}
    (hQ : IsMaximumPacking c.specialFamily Q)
    (hQ1 : IsMaximumPacking (residual c.specialFamily (blueEdges c.newEdges Q)) Q1) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      4 * C.card + 4 * c.typeTwo.card + (privateRedPages c.specialFamily c.newEdges Q).card
      ≤ 12 * c.initial.card + 9 * Q.card + 6 * Q1.card := by
  classical
  have hcolored :
      4 * transversalNumber c.specialFamily + (privateRedPages c.specialFamily c.newEdges Q).card
      ≤ 9 * Q.card + 6 * Q1.card :=
    colored_refined hQ hQ1 (Subset.refl _)
  obtain ⟨D, hD, hDcard⟩ := exists_minimumCover c.specialFamily
    (fun _ hT => c.specialFamily_colored.member_nonempty hT)
  obtain ⟨C, hC, hCcard⟩ := c.exists_lifted_special_cover hD
  exact ⟨C, hC, by omega⟩

theorem fourth_cover (c : Construction edges)
    {Q Q1 : Finset (Finset (Sym2 V))}
    (hQ : IsMaximumPacking c.specialFamily Q)
    (hQ1 : IsMaximumPacking (residual c.specialFamily (blueEdges c.newEdges Q)) Q1) :
    4 * transversalNumber (trianglesOn edges) + 4 * c.typeTwo.card +
      (privateRedPages c.specialFamily c.newEdges Q).card
      ≤ 12 * c.initial.card + 9 * Q.card + 6 * Q1.card := by
  obtain ⟨C, hC, hcard⟩ := c.exists_fourth_cover hQ hQ1
  have hbound := hC.number_le
  omega

end Construction
end TuzaBound
end

section
-- TuzaBound.Probability.Average
/-
Copyright (c) 2026 Sichen Wang, Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, which also
reproduces the MIT license of the portions by Sichen Wang.
Adapted and extended from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Finite rational averages and uniformly chosen Boolean vertex colorings. -/


namespace TuzaBound

open scoped BigOperators

variable {Ω : Type*} {Ω' : Type*} {I : Type*} {V : Type*}

/-- The uniform average on a finite type, with values in the rationals. -/
def finiteAverage [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ ω, f ω) / Fintype.card Ω

/-- The uniform average over all Boolean vertex colorings. -/
def bitAverage [Fintype V] [DecidableEq V] (f : (V → Bool) → ℚ) : ℚ :=
  finiteAverage f

theorem finiteAverage_equiv [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (f : Ω' → ℚ) :
    finiteAverage (fun ω => f (e ω)) = finiteAverage f := by
  unfold finiteAverage
  rw [e.sum_comp, Fintype.card_congr e]

theorem finiteAverage_const [Fintype Ω] [Nonempty Ω] (c : ℚ) :
    finiteAverage (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [finiteAverage, hn]

theorem finiteAverage_add [Fintype Ω] (f g : Ω → ℚ) :
    finiteAverage (fun ω => f ω + g ω) = finiteAverage f + finiteAverage g := by
  simp only [finiteAverage, Finset.sum_add_distrib, add_div]

theorem finiteAverage_finset_sum [Fintype Ω] (s : Finset I) (f : I → Ω → ℚ) :
    finiteAverage (fun ω => ∑ i ∈ s, f i ω) =
      ∑ i ∈ s, finiteAverage (f i) := by
  unfold finiteAverage
  rw [Finset.sum_comm, Finset.sum_div]

theorem finiteAverage_sum [Fintype Ω] [Fintype I] (f : I → Ω → ℚ) :
    finiteAverage (fun ω => ∑ i, f i ω) = ∑ i, finiteAverage (f i) := by
  exact finiteAverage_finset_sum Finset.univ f

theorem finiteAverage_mono [Fintype Ω] (f g : Ω → ℚ)
    (h : ∀ ω, f ω ≤ g ω) : finiteAverage f ≤ finiteAverage g := by
  unfold finiteAverage
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω)
    (by positivity)

/-- Some outcome costs no more than its uniform finite average. -/
theorem exists_le_finiteAverage [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ) :
    ∃ ω, f ω ≤ finiteAverage f := by
  classical
  obtain ⟨ω, _, hω⟩ :=
    Finset.exists_min_image (Finset.univ : Finset Ω) f Finset.univ_nonempty
  refine ⟨ω, ?_⟩
  have hn : (0 : ℚ) < Fintype.card Ω := by
    exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hn).2
  calc
    f ω * (Fintype.card Ω : ℚ) = ∑ _ : Ω, f ω := by simp [mul_comm]
    _ ≤ ∑ a : Ω, f a := Finset.sum_le_sum fun a ha => hω a ha

/-- Finite-sum accounting: pointwise charges and individual average bounds
produce one outcome obeying the sum of the budgets. -/
theorem exists_le_sum_of_average_le [Fintype Ω] [Nonempty Ω]
    (s : Finset I) (cost : Ω → ℚ) (base : ℚ)
    (charge : I → Ω → ℚ) (budget : I → ℚ)
    (hcost : ∀ ω, cost ω ≤ base + ∑ i ∈ s, charge i ω)
    (hcharge : ∀ i ∈ s, finiteAverage (charge i) ≤ budget i) :
    ∃ ω, cost ω ≤ base + ∑ i ∈ s, budget i := by
  obtain ⟨ω, hω⟩ := exists_le_finiteAverage cost
  refine ⟨ω, hω.trans ?_⟩
  calc
    finiteAverage cost ≤
        finiteAverage (fun ω => base + ∑ i ∈ s, charge i ω) :=
      finiteAverage_mono _ _ hcost
    _ = base + ∑ i ∈ s, finiteAverage (charge i) := by
      rw [finiteAverage_add, finiteAverage_const, finiteAverage_finset_sum]
    _ ≤ base + ∑ i ∈ s, budget i :=
      add_le_add_right (Finset.sum_le_sum hcharge) base

theorem finiteAverage_prod_fst [Fintype Ω] [Fintype Ω']
    [Nonempty Ω] [Nonempty Ω'] (f : Ω → ℚ) :
    finiteAverage (fun p : Ω × Ω' => f p.1) = finiteAverage f := by
  have ha : (Fintype.card Ω : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card Ω' : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold finiteAverage
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  rw [← Finset.mul_sum]
  field_simp

/-- Uniform Boolean colorings restrict uniformly to any injective family of vertices. -/
theorem bitAverage_restrict [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (v : I → V) (hv : Function.Injective v) (f : (I → Bool) → ℚ) :
    bitAverage (fun χ : V → Bool => f (χ ∘ v)) = bitAverage f := by
  let _ : DecidablePred (fun a : V => a ∈ Set.range v) :=
    fun _ => Classical.propDecidable _
  let e : (V → Bool) ≃
      (I → Bool) × ({a : V // a ∉ Set.range v} → Bool) :=
    (Equiv.piEquivPiSubtypeProd (fun a => a ∈ Set.range v) (fun _ => Bool)).trans
      (Equiv.prodCongr
        (Equiv.arrowCongr (Equiv.ofInjective v hv).symm (Equiv.refl Bool))
        (Equiv.refl _))
  have he (χ : V → Bool) : (e χ).1 = χ ∘ v := by
    rfl
  change finiteAverage (fun χ : V → Bool => f (χ ∘ v)) = finiteAverage f
  calc
    finiteAverage (fun χ : V → Bool => f (χ ∘ v)) =
        finiteAverage (fun χ : V → Bool => f (e χ).1) := by
      simp only [he]
    _ = finiteAverage (fun p :
        (I → Bool) × ({a : V // a ∉ Set.range v} → Bool) => f p.1) :=
      finiteAverage_equiv e (fun p => f p.1)
    _ = finiteAverage f := finiteAverage_prod_fst f

/-- Event that every vertex in `U` receives the fixed Boolean color `b`. -/
def allConstColor (U : Finset V) (b : Bool) (χ : V → Bool) : Prop :=
  ∀ w ∈ U, χ w = b

instance [DecidableEq V] (U : Finset V) (b : Bool) : DecidablePred (allConstColor U b) :=
  fun _ => inferInstanceAs (Decidable (∀ w ∈ U, _ = _))

/-- On a uniform Boolean coloring, `U` is monochromatic of color `b` with probability `(1/2)^|U|`. -/
theorem allConstColor_average [Fintype V] [DecidableEq V] (U : Finset V) (b : Bool) :
    bitAverage (fun χ => if allConstColor U b χ then (1 : ℚ) else 0) =
      (1 / 2 : ℚ) ^ U.card := by
  let g : ({w // w ∈ U} → Bool) → ℚ :=
    fun ψ => if ψ = (fun _ => b) then 1 else 0
  have hcomp :
      (fun χ : V → Bool => if allConstColor U b χ then (1 : ℚ) else 0) =
      (fun χ : V → Bool => g (χ ∘ Subtype.val)) := by
    funext χ
    have hiff : allConstColor U b χ ↔ (χ ∘ Subtype.val) = (fun _ : {w // w ∈ U} => b) := by
      constructor
      · intro h
        funext w
        exact h w.val w.property
      · intro h w hw
        exact congrFun h ⟨w, hw⟩
    simp only [g, hiff]
  rw [hcomp, bitAverage_restrict Subtype.val Subtype.val_injective g]
  unfold bitAverage finiteAverage g
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  push_cast
  rw [one_div, ← inv_pow, one_div]

/-- An edge is noncrossing when its endpoints have the same Boolean color. -/
def sameColor (u v : V) (χ : V → Bool) : Prop := χ u = χ v

/-- Event that `u` and `v` share a Boolean color while at least one `z ∈ S` differs. -/
def spineEvent (u v : V) (S : Finset V) (χ : V → Bool) : Prop :=
  χ u = χ v ∧ ∃ z ∈ S, χ z ≠ χ u

/-- The event allowing an opposite edge of a two-page book to be added. -/
def bookEvent (u v x y : V) (χ : V → Bool) : Prop :=
  χ x = χ y ∧ (χ u ≠ χ x ∨ χ v ≠ χ x)

instance (u v : V) : DecidablePred (sameColor u v) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

instance [DecidableEq V] (u v : V) (S : Finset V) : DecidablePred (spineEvent u v S) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ ∃ z ∈ S, _))

instance (u v x y : V) : DecidablePred (bookEvent u v x y) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- Two distinct vertices agree in exactly half of all Boolean colorings. -/
theorem sameColor_average [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    bitAverage (fun χ => if sameColor u v χ then (1 : ℚ) else 0) = 1 / 2 := by
  have hpoint :
      (fun χ : V → Bool => if sameColor u v χ then (1 : ℚ) else 0) =
      (fun χ : V → Bool =>
        (if allConstColor ({u, v} : Finset V) true χ then (1 : ℚ) else 0) +
        (if allConstColor ({u, v} : Finset V) false χ then (1 : ℚ) else 0)) := by
    funext χ
    have ht : allConstColor ({u, v} : Finset V) true χ ↔ χ u = true ∧ χ v = true := by
      simp [allConstColor]
    have hf : allConstColor ({u, v} : Finset V) false χ ↔ χ u = false ∧ χ v = false := by
      simp [allConstColor]
    rw [if_congr ht rfl rfl, if_congr hf rfl rfl]
    rcases Bool.dichotomy (χ u) with h₁ | h₁ <;>
      rcases Bool.dichotomy (χ v) with h₂ | h₂ <;>
      simp [sameColor, h₁, h₂]
  rw [hpoint]
  change finiteAverage _ = 1 / 2
  rw [finiteAverage_add]
  change bitAverage _ + bitAverage _ = 1 / 2
  rw [allConstColor_average, allConstColor_average, Finset.card_pair huv]
  norm_num

/-- Exact marginal probability `1/2 - (1/2)^(|S| + 1)` of `spineEvent u v S`
when `u ≠ v` and `u, v ∉ S`. -/
theorem spineEvent_average [Fintype V] [DecidableEq V] (u v : V) (S : Finset V)
    (huv : u ≠ v) (huS : u ∉ S) (hvS : v ∉ S) :
    bitAverage (fun χ => if spineEvent u v S χ then (1 : ℚ) else 0) =
      1 / 2 - (1 / 2 : ℚ) ^ (S.card + 1) := by
  let U : Finset V := insert u (insert v S)
  have huIns : u ∉ insert v S := by simp [huv, huS]
  have hUcard : U.card = S.card + 2 := by
    rw [Finset.card_insert_of_notMem huIns, Finset.card_insert_of_notMem hvS]
  have hpoint :
      (fun χ : V → Bool =>
        (if spineEvent u v S χ then (1 : ℚ) else 0) +
        ((if allConstColor U true χ then (1 : ℚ) else 0) +
         (if allConstColor U false χ then (1 : ℚ) else 0))) =
      (fun χ : V → Bool => if sameColor u v χ then (1 : ℚ) else 0) := by
    funext χ
    have huU : u ∈ U := Finset.mem_insert_self u _
    have hvU : v ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self v S)
    by_cases hsc : χ u = χ v
    · by_cases hex : ∃ z ∈ S, χ z ≠ χ u
      · have hsp : spineEvent u v S χ := ⟨hsc, hex⟩
        obtain ⟨z, hzS, hz⟩ := hex
        have hzU : z ∈ U :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzS)
        have hnt : ¬ allConstColor U true χ := by
          intro hall
          exact hz ((hall z hzU).trans (hall u huU).symm)
        have hnf : ¬ allConstColor U false χ := by
          intro hall
          exact hz ((hall z hzU).trans (hall u huU).symm)
        simp [sameColor, hsc, hsp, hnt, hnf]
      · have hnsp : ¬ spineEvent u v S χ := fun h => hex h.2
        push Not at hex
        cases hu : χ u
        · have hf : allConstColor U false χ := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hu
            · rcases Finset.mem_insert.mp hw with rfl | hwS
              · exact hsc.symm.trans hu
              · exact (hex w hwS).trans hu
          have hnt : ¬ allConstColor U true χ := by
            intro hall
            have := hall u huU
            rw [hu] at this
            exact Bool.false_ne_true this
          simp [sameColor, hsc, hnsp, hf, hnt]
        · have ht : allConstColor U true χ := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hu
            · rcases Finset.mem_insert.mp hw with rfl | hwS
              · exact hsc.symm.trans hu
              · exact (hex w hwS).trans hu
          have hnf : ¬ allConstColor U false χ := by
            intro hall
            have := hall u huU
            rw [hu] at this
            cases this
          simp [sameColor, hsc, hnsp, ht, hnf]
    · have hnsp : ¬ spineEvent u v S χ := fun h => hsc h.1
      have hnt : ¬ allConstColor U true χ :=
        fun hall => hsc ((hall u huU).trans (hall v hvU).symm)
      have hnf : ¬ allConstColor U false χ :=
        fun hall => hsc ((hall u huU).trans (hall v hvU).symm)
      simp [sameColor, hsc, hnsp, hnt, hnf]
  have havg := congrArg bitAverage hpoint
  unfold bitAverage at havg
  rw [finiteAverage_add, finiteAverage_add] at havg
  change bitAverage _ + (bitAverage _ + bitAverage _) = bitAverage _ at havg
  rw [allConstColor_average, allConstColor_average, sameColor_average u v huv, hUcard] at havg
  have hpow : (1 / 2 : ℚ) ^ (S.card + 2) + (1 / 2 : ℚ) ^ (S.card + 2) =
      (1 / 2 : ℚ) ^ (S.card + 1) := by ring
  linarith

/-- The book event occurs in six of the sixteen local Boolean colorings (`3 / 8`). -/
theorem bookEvent_average [Fintype V] [DecidableEq V] (u v x y : V)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    bitAverage (fun χ => if bookEvent u v x y χ then (1 : ℚ) else 0) = 3 / 8 := by
  have heq : (fun χ : V → Bool => if bookEvent u v x y χ then (1 : ℚ) else 0) =
      (fun χ : V → Bool => if spineEvent x y ({u, v} : Finset V) χ then (1 : ℚ) else 0) := by
    funext χ
    apply if_congr _ rfl rfl
    simp [bookEvent, spineEvent]
  have hxnot : x ∉ ({u, v} : Finset V) := by simp [hux.symm, hvx.symm]
  have hynot : y ∉ ({u, v} : Finset V) := by simp [huy.symm, hvy.symm]
  rw [heq, spineEvent_average x y ({u, v} : Finset V) hxy hxnot hynot,
    Finset.card_pair huv]
  norm_num

theorem bookEvent_average_of_injective [Fintype V] [DecidableEq V] (u v x y : V)
    (h : Function.Injective (![u, v, x, y] : Fin 4 → V)) :
    bitAverage (fun χ => if bookEvent u v x y χ then (1 : ℚ) else 0) = 3 / 8 := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  exact bookEvent_average u v x y
    (fun he => h01 (h (by simpa using he)))
    (fun he => h02 (h (by simpa using he)))
    (fun he => h03 (h (by simpa using he)))
    (fun he => h12 (h (by simpa using he)))
    (fun he => h13 (h (by simpa using he)))
    (fun he => h23 (h (by simpa using he)))

end TuzaBound
end

section
-- TuzaBound.Probability.Cut
/-
Copyright (c) 2026 Sichen Wang, Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, which also
reproduces the MIT license of the portions by Sichen Wang.
Adapted and extended from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
The random-cut cover selects W, noncrossing old edges, and each uncovered
triangle's new edges. When each triangle has at least two old edges, every
added edge is noncrossing.
-/


namespace TuzaBound

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An unoriented edge is noncrossing when its two colors agree. -/
def noncrossingEdge (χ : V → Bool) (e : Sym2 V) : Prop :=
  (Sym2.map χ e).IsDiag

instance (χ : V → Bool) : DecidablePred (noncrossingEdge χ) :=
  fun e => inferInstanceAs (Decidable (Sym2.map χ e).IsDiag)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem noncrossingEdge_pair (χ : V → Bool) (u v : V) :
    noncrossingEdge χ s(u, v) ↔ χ u = χ v := by
  simp [noncrossingEdge]

/-- The old edges selected before any uncovered triangles are considered. -/
def selectedOld (W O : Finset (Sym2 V)) (χ : V → Bool) : Finset (Sym2 V) :=
  W ∪ O.filter (noncrossingEdge χ)

/-- Add every non-old edge of every triangle that the selected old edges miss.
Using a union counts a repeated edge only once. -/
noncomputable def cutAddedEdges (A W O : Finset (Sym2 V)) (χ : V → Bool) :
    Finset (Sym2 V) :=
  (residual (trianglesOn A) (selectedOld W O χ)).biUnion (fun T => T \ O)

noncomputable def cutCover (A W O : Finset (Sym2 V)) (χ : V → Bool) :
    Finset (Sym2 V) := selectedOld W O χ ∪ cutAddedEdges A W O χ

@[simp] theorem mem_cutAddedEdges {A W O : Finset (Sym2 V)} {χ : V → Bool}
    {e : Sym2 V} :
    e ∈ cutAddedEdges A W O χ ↔
      ∃ T ∈ residual (trianglesOn A) (selectedOld W O χ), e ∈ T \ O := by
  classical
  simp [cutAddedEdges]

omit [Fintype V] in
/-- Every triangle has a noncrossing edge under a Boolean vertex coloring. -/
theorem IsTriangle.exists_noncrossing {T : Finset (Sym2 V)} (hT : IsTriangle T)
    (χ : V → Bool) : ∃ e ∈ T, noncrossingEdge χ e := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hT
  have h : χ u = χ v ∨ χ u = χ w ∨ χ v = χ w := by
    cases χ u <;> cases χ v <;> cases χ w <;> decide
  rcases h with h | h | h
  · exact ⟨s(u, v), by simp, (noncrossingEdge_pair χ u v).mpr h⟩
  · exact ⟨s(u, w), by simp, (noncrossingEdge_pair χ u w).mpr h⟩
  · exact ⟨s(v, w), by simp, (noncrossingEdge_pair χ v w).mpr h⟩

omit [Fintype V] in
theorem selectedOld_subset_old {W O : Finset (Sym2 V)} (hW : W ⊆ O)
    (χ : V → Bool) : selectedOld W O χ ⊆ O := by
  exact union_subset hW (filter_subset _ _)

/-- A noncrossing edge of an uncovered triangle cannot be old. -/
theorem residual_noncrossing_not_old {A W O T : Finset (Sym2 V)} {χ : V → Bool}
    (hT : T ∈ residual (trianglesOn A) (selectedOld W O χ))
    {e : Sym2 V} (he : e ∈ T) (hNC : noncrossingEdge χ e) : e ∉ O := by
  intro heO
  exact disjoint_left.mp (mem_residual.mp hT).2 he
    (mem_union_right _ (mem_filter.mpr ⟨heO, hNC⟩))

theorem residual_new_edges_nonempty {A W O T : Finset (Sym2 V)} {χ : V → Bool}
    (hT : T ∈ residual (trianglesOn A) (selectedOld W O χ)) :
    (T \ O).Nonempty := by
  have htri := (mem_trianglesOn.mp (mem_residual.mp hT).1).1
  obtain ⟨e, he, hNC⟩ := htri.exists_noncrossing χ
  exact ⟨e, mem_sdiff.mpr ⟨he, residual_noncrossing_not_old hT he hNC⟩⟩

/-- The selected old edges and the uncovered triangles' new edges cover every triangle. -/
theorem cutCover_covers (A W O : Finset (Sym2 V)) (χ : V → Bool) :
    IsCover (trianglesOn A) (cutCover A W O χ) := by
  apply cover_union_residual
  intro T hT
  obtain ⟨e, he⟩ := residual_new_edges_nonempty hT
  exact ⟨e, mem_inter.mpr ⟨(mem_sdiff.mp he).1,
    mem_cutAddedEdges.mpr ⟨T, hT, he⟩⟩⟩

theorem cutAddedEdges_subset {A W O : Finset (Sym2 V)} (χ : V → Bool) :
    cutAddedEdges A W O χ ⊆ A \ O := by
  intro e he
  obtain ⟨T, hT, heT⟩ := mem_cutAddedEdges.mp he
  obtain ⟨heT, heO⟩ := mem_sdiff.mp heT
  exact mem_sdiff.mpr
    ⟨(mem_trianglesOn.mp (mem_residual.mp hT).1).2 heT, heO⟩

theorem cutCover_subset {A W O : Finset (Sym2 V)}
    (hW : W ⊆ O) (hO : O ⊆ A) (χ : V → Bool) :
    cutCover A W O χ ⊆ A := by
  exact union_subset ((selectedOld_subset_old hW χ).trans hO)
    ((cutAddedEdges_subset χ).trans sdiff_subset)

/-- There is only one possible new edge in a triangle with at least two old
edges, so every added edge equals its noncrossing edge. -/
theorem cutAddedEdges_noncrossing {A W O : Finset (Sym2 V)}
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card) (χ : V → Bool)
    {e : Sym2 V} (he : e ∈ cutAddedEdges A W O χ) : noncrossingEdge χ e := by
  obtain ⟨T, hT, heT⟩ := mem_cutAddedEdges.mp he
  have ht := (mem_residual.mp hT).1
  have htri := (mem_trianglesOn.mp ht).1
  obtain ⟨f, hf, hNC⟩ := htri.exists_noncrossing χ
  have hfnew : f ∈ T \ O :=
    mem_sdiff.mpr ⟨hf, residual_noncrossing_not_old hT hf hNC⟩
  have hcard : (T \ O).card ≤ 1 := by
    have hs := card_sdiff_add_card_inter T O
    have htcard := trianglesOn_card ht
    have ho := hOld T ht
    omega
  have hef : e = f := (card_le_one.mp hcard) e heT f hfnew
  exact hef ▸ hNC

theorem cutAddedEdges_inter_subset_noncrossing {A W O : Finset (Sym2 V)}
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card)
    (N : Finset (Sym2 V)) (χ : V → Bool) :
    cutAddedEdges A W O χ ∩ N ⊆ N.filter (noncrossingEdge χ) := by
  intro e he
  obtain ⟨heAdd, heN⟩ := mem_inter.mp he
  exact mem_filter.mpr ⟨heN, cutAddedEdges_noncrossing hOld χ heAdd⟩

/-- Every actual nonloop edge is noncrossing in exactly half of all cuts. -/
theorem noncrossingEdge_average (e : Sym2 V) (he : ¬ e.IsDiag) :
    bitAverage (fun χ => if noncrossingEdge χ e then (1 : ℚ) else 0) = 1 / 2 := by
  revert he
  refine Sym2.inductionOn e ?_
  intro u v he
  have huv : u ≠ v := fun h => he (Sym2.mk_isDiag_iff.mpr h)
  calc
    bitAverage (fun χ => if noncrossingEdge χ s(u, v) then (1 : ℚ) else 0) =
        bitAverage (fun χ => if sameColor u v χ then (1 : ℚ) else 0) := by
      congr 1
    _ = 1 / 2 := sameColor_average u v huv

/-- The expected number of noncrossing edges is half the number of edges. -/
theorem noncrossingEdges_average (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    bitAverage (fun χ => ((E.filter (noncrossingEdge χ)).card : ℚ)) =
      (E.card : ℚ) / 2 := by
  calc
    bitAverage (fun χ => ((E.filter (noncrossingEdge χ)).card : ℚ)) =
        ∑ e ∈ E, bitAverage (fun χ => if noncrossingEdge χ e then (1 : ℚ) else 0) := by
      unfold bitAverage
      simp_rw [natCast_card_filter]
      exact finiteAverage_finset_sum E _
    _ = ∑ _e ∈ E, (1 / 2 : ℚ) := by
      apply sum_congr rfl
      intro e he
      exact noncrossingEdge_average e (hE e he)
    _ = (E.card : ℚ) / 2 := by simp [div_eq_mul_inv]

omit [Fintype V] in
theorem selectedOld_eq_union_sdiff (W O : Finset (Sym2 V)) (χ : V → Bool) :
    selectedOld W O χ = W ∪ (O \ W).filter (noncrossingEdge χ) := by
  ext e
  simp only [selectedOld, mem_union, mem_filter, mem_sdiff]
  tauto

omit [Fintype V] in
theorem selectedOld_card (W O : Finset (Sym2 V)) (χ : V → Bool) :
    (selectedOld W O χ).card = W.card + ((O \ W).filter (noncrossingEdge χ)).card := by
  rw [selectedOld_eq_union_sdiff, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro e heW heF
  exact (mem_sdiff.mp (mem_filter.mp heF).1).2 heW

/-- The expected cost of the selected old edges. -/
theorem selectedOld_average {W O : Finset (Sym2 V)} (hW : W ⊆ O)
    (hO : ∀ e ∈ O, ¬ e.IsDiag) :
    bitAverage (fun χ => ((selectedOld W O χ).card : ℚ)) =
      (W.card : ℚ) + ((O.card : ℚ) - W.card) / 2 := by
  calc
    bitAverage (fun χ => ((selectedOld W O χ).card : ℚ)) =
        (W.card : ℚ) + bitAverage
          (fun χ => (((O \ W).filter (noncrossingEdge χ)).card : ℚ)) := by
      simp_rw [selectedOld_card, Nat.cast_add]
      exact (finiteAverage_add _ _).trans
        (by rw [finiteAverage_const]; rfl)
    _ = (W.card : ℚ) + ((O \ W).card : ℚ) / 2 := by
      rw [noncrossingEdges_average (O \ W)
        (fun e he => hO e (mem_sdiff.mp he).1)]
    _ = (W.card : ℚ) + ((O.card : ℚ) - W.card) / 2 := by
      rw [card_sdiff_of_subset hW, Nat.cast_sub (card_le_card hW)]

theorem selectedOld_average_le {W O : Finset (Sym2 V)} (hW : W ⊆ O)
    (hO : ∀ e ∈ O, ¬ e.IsDiag) :
    bitAverage (fun χ => ((selectedOld W O χ).card : ℚ)) ≤
      (W.card : ℚ) + ((O.card : ℚ) - W.card) / 2 :=
  (selectedOld_average hW hO).le

/-- The nonloop hypothesis is automatic for a set of actual simple-graph edges. -/
theorem noncrossingGraphEdges_average (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : E ⊆ graphEdges G) :
    bitAverage (fun χ => ((E.filter (noncrossingEdge χ)).card : ℚ)) =
      (E.card : ℚ) / 2 :=
  noncrossingEdges_average E
    (fun _ he => G.not_isDiag_of_mem_edgeSet (mem_graphEdges.mp (hE he)))

/-- Pointwise bound on `cutCover` splitting added edges into `∩ N` and `\ N`. -/
theorem cutCover_card_split_le (A W O N : Finset (Sym2 V)) (χ : V → Bool) :
    (cutCover A W O χ).card ≤
      (selectedOld W O χ).card + (cutAddedEdges A W O χ ∩ N).card +
        (cutAddedEdges A W O χ \ N).card := by
  have hs := card_inter_add_card_sdiff (cutAddedEdges A W O χ) N
  have hu := card_union_le (selectedOld W O χ) (cutAddedEdges A W O χ)
  change (selectedOld W O χ ∪ cutAddedEdges A W O χ).card ≤ _
  omega

/-- The pointwise cover cost, separating added edges inside and outside `N`. -/
theorem cutCover_card_le {A W O : Finset (Sym2 V)}
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card)
    (N : Finset (Sym2 V)) (χ : V → Bool) :
    (cutCover A W O χ).card ≤ W.card +
      ((O \ W).filter (noncrossingEdge χ)).card +
      (N.filter (noncrossingEdge χ)).card + (cutAddedEdges A W O χ \ N).card := by
  have hi := card_le_card (cutAddedEdges_inter_subset_noncrossing (W := W) hOld N χ)
  have hs := cutCover_card_split_le A W O N χ
  rw [selectedOld_card] at hs
  omega

/-- The same pointwise inequality in the indicator form consumed by finite
average linearity. -/
theorem cutCover_charge_le {A W O : Finset (Sym2 V)}
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card)
    (N : Finset (Sym2 V)) (χ : V → Bool) :
    ((cutCover A W O χ).card : ℚ) ≤ (W.card : ℚ) +
      (∑ e ∈ O \ W, if noncrossingEdge χ e then (1 : ℚ) else 0) +
      (∑ e ∈ N, if noncrossingEdge χ e then (1 : ℚ) else 0) +
      ((cutAddedEdges A W O χ \ N).card : ℚ) := by
  simp only [sum_boole]
  exact_mod_cast cutCover_card_le hOld N χ

end TuzaBound
end

section
-- TuzaBound.Probability.Books
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The expected cost of adding opposite edges to a random-cut cover. -/


namespace TuzaBound

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {I : Type*} [Fintype I]

namespace Book

/-- Only a two-page book can contribute an opposite edge to a cut cover. -/
def cutEvent (b : Book V) (χ : V → Bool) : Prop :=
  match b with
  | .double u v x y _ => bookEvent u v x y χ
  | _ => False

instance (b : Book V) : DecidablePred b.cutEvent := by
  intro χ
  cases b <;> unfold cutEvent <;> infer_instance

theorem cutEvent_average (b : Book V) :
    bitAverage (fun χ => if b.cutEvent χ then (1 : ℚ) else 0) ≤ 3 / 8 := by
  cases b with
  | single u v x h => norm_num [cutEvent, bitAverage, finiteAverage_const]
  | double u v x y h =>
    apply le_of_eq
    apply bookEvent_average <;> simp_all [List.nodup_cons]
  | triple u v x y z h => norm_num [cutEvent, bitAverage, finiteAverage_const]

end Book

/-- Books whose opposite edge is an actual new edge outside the packing. -/
noncomputable def oppositeBooks (A O N : Finset (Sym2 V)) (books : I → Book V) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ e, (books i).opposite = some e ∧ e ∈ A \ O ∧ e ∉ N)

omit [Fintype V] in
@[simp] theorem mem_oppositeBooks {A O N : Finset (Sym2 V)} {books : I → Book V} {i : I} :
    i ∈ oppositeBooks A O N books ↔
      ∃ e, (books i).opposite = some e ∧ e ∈ A \ O ∧ e ∉ N := by
  classical
  simp [oppositeBooks]

/-- Every added edge outside N comes from a two-page book whose local
cut event occurs. The witness is derived from the actual uncovered triangle. -/
theorem cutAddedEdges_book_witness {A W O N : Finset (Sym2 V)} (books : I → Book V)
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card)
    (hNO : Disjoint N O)
    (hspine : ∀ i, (books i).spine ∈ N)
    (hblue : ∀ i U, U ∈ (books i).pages → U \ {(books i).spine} ⊆ O)
    (hsingle : ∀ i, (books i).pages.card = 1 →
      ∀ U ∈ (books i).pages, U ∩ O ⊆ W)
    (hchoice : Books.EveryChoiceMeets (typeFamily A O 2) (fun i => (books i).pages))
    (χ : V → Bool) {e : Sym2 V} (he : e ∈ cutAddedEdges A W O χ \ N) :
    ∃ i ∈ oppositeBooks A O N books, (books i).opposite = some e ∧ (books i).cutEvent χ := by
  obtain ⟨heAdd, heN⟩ := mem_sdiff.mp he
  obtain ⟨T, hT, heNew⟩ := mem_cutAddedEdges.mp heAdd
  have hactual := (mem_residual.mp hT).1
  have htri := (mem_trianglesOn.mp hactual).1
  have htype := new_edge_forces_typeTwo hactual (hOld T hactual) heNew
  have hnewCard : (T \ O).card ≤ 1 := by
    have hc := trianglesOn_card hactual
    have ho := hOld T hactual
    have hp := card_sdiff_add_card_inter T O
    omega
  have hdisN : Disjoint T N := by
    apply disjoint_left.mpr
    intro f hfT hfN
    have hfO : f ∉ O := fun hf => disjoint_left.mp hNO hfN hf
    have hfe := card_le_one.mp hnewCard f (mem_sdiff.mpr ⟨hfT, hfO⟩) e heNew
    exact heN (hfe ▸ hfN)
  obtain ⟨i, hi⟩ := Books.exists_book_all_pages_meet hchoice htype
  have hnotspine : (books i).spine ∉ T :=
    fun hm => disjoint_left.mp hdisN hm (hspine i)
  have hmeet : ∀ U ∈ (books i).pages, (T ∩ U).Nonempty := by
    intro U hU
    obtain ⟨f, hfT, hfU⟩ := not_disjoint_iff.mp (hi U hU)
    exact ⟨f, mem_inter.mpr ⟨hfT, hfU⟩⟩
  have hmemberOld : ∀ f ∈ T, ∀ U ∈ (books i).pages, f ∈ U → f ∈ O := by
    intro f hfT U hU hfU
    apply hblue i U hU
    exact mem_sdiff.mpr ⟨hfU, fun hf => hnotspine (mem_singleton.mp hf ▸ hfT)⟩
  have heNC := cutAddedEdges_noncrossing hOld χ heAdd
  have heA : e ∈ A \ O := cutAddedEdges_subset χ heAdd
  generalize hb : books i = b at hnotspine hmeet hmemberOld
  cases b with
  | single u v x hv =>
    obtain ⟨f, hf⟩ := hmeet (triangleEdges u v x) (by simp [Book.pages])
    obtain ⟨hfT, hfU⟩ := mem_inter.mp hf
    have hfOld := hmemberOld f hfT (triangleEdges u v x) (by simp [Book.pages]) hfU
    have hfW := hsingle i (by simp [hb, Book.pages]) (triangleEdges u v x)
      (by simp [hb, Book.pages]) (mem_inter.mpr ⟨hfU, hfOld⟩)
    exact False.elim (disjoint_left.mp (mem_residual.mp hT).2 hfT (mem_union_left _ hfW))
  | triple u v x y z hv =>
    have hs := three_page_spine htri hv
      (hmeet (triangleEdges u v x) (by simp [Book.pages]))
      (hmeet (triangleEdges u v y) (by simp [Book.pages]))
      (hmeet (triangleEdges u v z) (by simp [Book.pages]))
    exact False.elim (hnotspine hs)
  | double u v x y hv =>
    have hn : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
      simpa [List.nodup_cons, and_assoc] using hv
    obtain ⟨huv, hux, huy, hvx, hvy, hxy⟩ := hn
    have hshape := two_page_triangle htri hv hnotspine
      (hmeet (triangleEdges u v x) (by simp [Book.pages]))
      (hmeet (triangleEdges u v y) (by simp [Book.pages]))
    have huxOld : s(u, x) ∈ O := hblue i (triangleEdges u v x)
      (by simp [hb, Book.pages]) (by simp [hb, Book.spine, hvx.symm, huv])
    have hvxOld : s(v, x) ∈ O := hblue i (triangleEdges u v x)
      (by simp [hb, Book.pages]) (by simp [hb, Book.spine, hux.symm, huv.symm])
    have huyOld : s(u, y) ∈ O := hblue i (triangleEdges u v y)
      (by simp [hb, Book.pages]) (by simp [hb, Book.spine, hvy.symm, huv])
    have hvyOld : s(v, y) ∈ O := hblue i (triangleEdges u v y)
      (by simp [hb, Book.pages]) (by simp [hb, Book.spine, huy.symm, huv.symm])
    have hexy : e = s(x, y) := by
      obtain ⟨heT, heO⟩ := mem_sdiff.mp heNew
      rcases hshape with hshape | hshape <;> rw [hshape] at heT <;>
        simp only [mem_triangleEdges] at heT
      · rcases heT with rfl | rfl | heT
        · exact False.elim (heO huxOld)
        · exact False.elim (heO huyOld)
        · exact heT
      · rcases heT with rfl | rfl | heT
        · exact False.elim (heO hvxOld)
        · exact False.elim (heO hvyOld)
        · exact heT
    have hop : (books i).opposite = some e := by simp [hb, hexy]
    refine ⟨i, mem_oppositeBooks.mpr ⟨e, hop, heA, heN⟩, hop, ?_⟩
    rw [hb]
    change χ x = χ y ∧ (χ u ≠ χ x ∨ χ v ≠ χ x)
    refine ⟨(noncrossingEdge_pair χ x y).mp (hexy ▸ heNC), ?_⟩
    rcases hshape with hshape | hshape
    · left
      intro hh
      exact residual_noncrossing_not_old hT
        (by simp [hshape] : s(u, x) ∈ T)
        ((noncrossingEdge_pair χ u x).mpr hh) huxOld
    · right
      intro hh
      exact residual_noncrossing_not_old hT
        (by simp [hshape] : s(v, x) ∈ T)
        ((noncrossingEdge_pair χ v x).mpr hh) hvxOld

omit [Fintype V] [Fintype I] in
/-- Each book contributes at most one opposite edge, so the union has at most
as many edges as there are books whose cut events occur. -/
theorem card_le_book_events (books : I → Book V) (J : Finset I)
    (D : Finset (Sym2 V)) (χ : V → Bool)
    (hw : ∀ e ∈ D, ∃ i ∈ J, (books i).opposite = some e ∧ (books i).cutEvent χ) :
    D.card ≤ (J.filter (fun i => (books i).cutEvent χ)).card := by
  classical
  let K := J.filter (fun i => (books i).cutEvent χ)
  have hsub : D ⊆ K.biUnion (fun i => (books i).opposite.toFinset) := by
    intro e he
    obtain ⟨i, hi, hop, hev⟩ := hw e he
    apply mem_biUnion.mpr
    exact ⟨i, mem_filter.mpr ⟨hi, hev⟩, by simp [hop]⟩
  calc
    D.card ≤ (K.biUnion (fun i => (books i).opposite.toFinset)).card := card_le_card hsub
    _ ≤ ∑ i ∈ K, (books i).opposite.toFinset.card := card_biUnion_le
    _ ≤ ∑ _i ∈ K, 1 := by
      apply sum_le_sum
      intro i _
      cases (books i).opposite <;> simp
    _ = K.card := by simp

omit [Fintype I] in
theorem book_events_average_le (books : I → Book V) (J : Finset I) :
    bitAverage (fun χ => ((J.filter (fun i => (books i).cutEvent χ)).card : ℚ))
      ≤ 3 * (J.card : ℚ) / 8 := by
  classical
  calc
    bitAverage (fun χ => ((J.filter (fun i => (books i).cutEvent χ)).card : ℚ)) =
        ∑ i ∈ J, bitAverage (fun χ => if (books i).cutEvent χ then (1 : ℚ) else 0) := by
      unfold bitAverage
      simp_rw [natCast_card_filter]
      exact finiteAverage_finset_sum J _
    _ ≤ ∑ _i ∈ J, (3 / 8 : ℚ) :=
      sum_le_sum (fun i _ => (books i).cutEvent_average)
    _ = 3 * (J.card : ℚ) / 8 := by simp; ring

/-- Sichen Wang's random-cover bound (`+3/8 h`) obtained by averaging, with denominators cleared. -/
theorem random_book_cover {A W O N : Finset (Sym2 V)} (books : I → Book V)
    (hOld : ∀ T ∈ trianglesOn A, 2 ≤ (T ∩ O).card)
    (hNO : Disjoint N O) (hW : W ⊆ O)
    (hOdiag : ∀ e ∈ O, ¬ e.IsDiag) (hNdiag : ∀ e ∈ N, ¬ e.IsDiag)
    (hspine : ∀ i, (books i).spine ∈ N)
    (hblue : ∀ i U, U ∈ (books i).pages → U \ {(books i).spine} ⊆ O)
    (hsingle : ∀ i, (books i).pages.card = 1 →
      ∀ U ∈ (books i).pages, U ∩ O ⊆ W)
    (hchoice : Books.EveryChoiceMeets (typeFamily A O 2) (fun i => (books i).pages)) :
    8 * transversalNumber (trianglesOn A) ≤
      4 * O.card + 4 * W.card + 4 * N.card + 3 * (oppositeBooks A O N books).card := by
  classical
  let J := oppositeBooks A O N books
  have hout (χ : V → Bool) : (cutAddedEdges A W O χ \ N).card ≤
      (J.filter (fun i => (books i).cutEvent χ)).card :=
    card_le_book_events books J _ χ (fun _ he =>
      cutAddedEdges_book_witness books hOld hNO hspine hblue hsingle hchoice χ he)
  have hpoint (χ : V → Bool) : ((cutCover A W O χ).card : ℚ) ≤
      ((selectedOld W O χ).card : ℚ) + ((N.filter (noncrossingEdge χ)).card : ℚ) +
        ((J.filter (fun i => (books i).cutEvent χ)).card : ℚ) := by
    have hc := cutCover_card_le (W := W) hOld N χ
    rw [← selectedOld_card] at hc
    exact_mod_cast hc.trans (Nat.add_le_add_left (hout χ) _)
  have havg := finiteAverage_mono _ _ hpoint
  rw [finiteAverage_add, finiteAverage_add] at havg
  change bitAverage _ ≤ bitAverage _ + bitAverage _ + bitAverage _ at havg
  rw [selectedOld_average hW hOdiag, noncrossingEdges_average N hNdiag] at havg
  have hevent := book_events_average_le books J
  obtain ⟨χ, hχ⟩ := exists_le_finiteAverage
    (fun χ : V → Bool => ((cutCover A W O χ).card : ℚ))
  have hcover : (transversalNumber (trianglesOn A) : ℚ) ≤ (cutCover A W O χ).card := by
    exact_mod_cast (cutCover_covers A W O χ).number_le
  have hfinal : (8 : ℚ) * transversalNumber (trianglesOn A) ≤
      4 * O.card + 4 * W.card + 4 * N.card + 3 * J.card := by
    change _ ≤ bitAverage _ at hχ
    linarith
  exact_mod_cast hfinal

end TuzaBound
end

section
-- TuzaBound.Construction.OppositeEdges
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! Opposite edges outside the packing's new edges give private red pages. -/


namespace TuzaBound
namespace OppositeEdges

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)} (c : Construction edges)

/-- The full type-2 family supplies the ambient graph needed for the exchange. -/
theorem pair_unique_in_special {u v x y : V}
    (hparent : triangleEdges u v x ∈ c.typeTwo)
    (hpage : triangleEdges u v y ∈ c.specialFamily)
    (hspine : s(u, v) ∈ c.newEdges)
    (hopposite : s(x, y) ∈ c.remainingEdges \ c.old)
    (houtside : s(x, y) ∉ c.newEdges) :
    ∀ T ∈ c.specialFamily, s(u, v) ∈ T → T = triangleEdges u v y := by
  have hmax : IsMaximumPacking
      (oneRedTriangles c.remainingEdges (c.remainingEdges \ c.old)) c.typeTwo := by
    rw [← typeTwo_eq_oneRed]
    exact c.typeTwo_maximum
  have hres : triangleEdges u v y ∈
      residual (oneRedTriangles c.remainingEdges (c.remainingEdges \ c.old))
        (blueEdges (c.remainingEdges \ c.old) c.typeTwo) := by
    rw [← typeTwo_eq_oneRed]
    exact c.specialFamily_subset_typeTwo_residual hpage
  have hred : s(u, v) ∈ c.remainingEdges \ c.old :=
    mem_sdiff.mpr ⟨c.newEdges_subset_remaining hspine, (mem_sdiff.mp hspine).2⟩
  have hnot : s(x, y) ∉ redEdges (c.remainingEdges \ c.old) c.typeTwo := by
    rwa [← c.newEdges_eq_red_typeTwo]
  have hu := unique_residual_triangle hmax hparent hres hred
    (mem_sdiff.mp hopposite).1 hopposite hnot
  intro T hT he
  apply hu T ?_ he
  rw [← typeTwo_eq_oneRed]
  exact c.specialFamily_subset_typeTwo_residual hT

theorem pair_mem_privateRed {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) {u v x y : V}
    (hparent : triangleEdges u v x ∈ c.typeTwo)
    (hpage : triangleEdges u v y ∈ Q)
    (hspine : s(u, v) ∈ c.newEdges)
    (hopposite : s(x, y) ∈ c.remainingEdges \ c.old)
    (houtside : s(x, y) ∉ c.newEdges) :
    triangleEdges u v y ∈ privateRedPages c.specialFamily c.newEdges Q := by
  refine mem_privateRedPages.mpr ⟨hpage, ?_⟩
  intro T hT heq
  apply pair_unique_in_special c hparent (hQ.1 hpage) hspine hopposite houtside T hT
  have he : s(u, v) ∈ triangleEdges u v y ∩ c.newEdges :=
    mem_inter.mpr ⟨by simp, hspine⟩
  exact (mem_inter.mp (heq.symm ▸ he)).1

theorem special_member_not_typeTwo {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) {q : Finset (Sym2 V)} (hq : q ∈ Q) :
    q ∉ c.typeTwo := by
  exact Layered.residual_member_not_parent (typeTwo_colored c.remainingEdges c.old)
    (hQ.mono_family c.specialFamily_subset_typeTwo_residual) hq

theorem book_child_private {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) (b : Book V) {p q : Finset (Sym2 V)}
    (hp : p ∈ c.typeTwo) (hpb : p ∈ b.pages) (hq : q ∈ Q) (hqb : q ∈ b.pages)
    (hspine : b.spine ∈ c.newEdges) {e : Sym2 V} (hop : b.opposite = some e)
    (he : e ∈ c.remainingEdges \ c.old) (heout : e ∉ c.newEdges) :
    q ∈ privateRedPages c.specialFamily c.newEdges Q := by
  have hne : q ≠ p := by
    intro heq
    exact special_member_not_typeTwo c hQ hq (heq ▸ hp)
  cases b with
  | single u v x hv => simp [Book.opposite] at hop
  | triple u v x y z hv => simp [Book.opposite] at hop
  | double u v x y hv =>
    have heq : s(x, y) = e := Option.some.inj hop
    subst e
    change s(u, v) ∈ c.newEdges at hspine
    simp only [Book.pages, mem_insert, mem_singleton] at hpb hqb
    rcases hpb with rfl | rfl
    · rcases hqb with hsame | rfl
      · exact (hne hsame).elim
      · exact pair_mem_privateRed c hQ hp hq hspine he heout
    · rcases hqb with rfl | hsame
      · exact pair_mem_privateRed c hQ hp hq hspine
          (Sym2.eq_swap ▸ he) (Sym2.eq_swap ▸ heout)
      · exact (hne hsame).elim

/-- Disjoint book supports give distinct private pages. -/
theorem count_books_le_privateRed {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)
    (books : I → Book V) (B : Finset I)
    (hparent : ∀ i, ∃ p ∈ c.typeTwo, p ∈ (books i).pages)
    (hspine : ∀ i, (books i).spine ∈ c.newEdges)
    (hbad : ∀ i ∈ B, ∃ e, (books i).opposite = some e ∧
      e ∈ c.remainingEdges \ c.old ∧ e ∉ c.newEdges)
    (hchild : ∀ i ∈ B, ∃ q ∈ Q, q ∈ (books i).pages)
    (hdis : Books.DisjointSupports (fun i => (books i).pages)) :
    B.card ≤ (privateRedPages c.specialFamily c.newEdges Q).card := by
  classical
  have hs : ∀ i : {j // j ∈ B}, ∃ q,
      q ∈ privateRedPages c.specialFamily c.newEdges Q ∧ q ∈ (books i.val).pages := by
    intro i
    obtain ⟨p, hp, hpb⟩ := hparent i.val
    obtain ⟨q, hq, hqb⟩ := hchild i.val i.property
    obtain ⟨e, hop, he, heout⟩ := hbad i.val i.property
    exact ⟨q, book_child_private c hQ (books i.val) hp hpb hq hqb
      (hspine i.val) hop he heout, hqb⟩
  choose f hfprivate hfpage using hs
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have hfiQ := (mem_privateRedPages.mp (hfprivate i)).1
    obtain ⟨e, he⟩ := c.specialFamily_colored.member_nonempty (hQ.1 hfiQ)
    exact disjoint_left.mp (hdis hij)
      (mem_support.mpr ⟨f i, hfpage i, he⟩)
      (mem_support.mpr ⟨f j, hfpage j, heq ▸ he⟩)
  have hsub : univ.image f ⊆ privateRedPages c.specialFamily c.newEdges Q := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact hfprivate i
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hinj] at hcard
  simpa using hcard

theorem random_books_card_le_privateRed {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)
    (books : I → Book V)
    (hparent : ∀ i, ∃ p ∈ c.typeTwo, p ∈ (books i).pages)
    (hspine : ∀ i, (books i).spine ∈ c.newEdges)
    (hchild : ∀ i ∈ oppositeBooks c.remainingEdges c.oldRemaining c.newEdges books,
      ∃ q ∈ Q, q ∈ (books i).pages)
    (hdis : Books.DisjointSupports (fun i => (books i).pages)) :
    (oppositeBooks c.remainingEdges c.oldRemaining c.newEdges books).card ≤
      (privateRedPages c.specialFamily c.newEdges Q).card := by
  apply count_books_le_privateRed c hQ books
    (oppositeBooks c.remainingEdges c.oldRemaining c.newEdges books) hparent hspine ?_ hchild hdis
  intro i hi
  obtain ⟨e, hop, he, heout⟩ := mem_oppositeBooks.mp hi
  exact ⟨e, hop, c.remaining_sdiff_oldRemaining ▸ he, heout⟩

end OppositeEdges
end TuzaBound
end

section
-- TuzaBound.Construction.RandomCover
/-
Copyright (c) 2026 Sichen Wang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Adapted from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-! The two-layer random cover: equation (4). -/


namespace TuzaBound
namespace TwoLayer

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)} (c : Construction edges)
variable {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)

include hQ in
theorem residual_packing :
    IsPacking (residual (typeFamily c.remainingEdges c.old 2)
      (blueEdges (c.remainingEdges \ c.old) c.typeTwo)) Q :=
  hQ.mono_family c.specialFamily_subset_typeTwo_residual

/-- The cut uses only the type-two packing and its second pages. -/
noncomputable def pages (Q : Finset (Finset (Sym2 V))) (p : {T // T ∈ c.typeTwo}) :=
  Layered.twoLayerPages (c.remainingEdges \ c.old) c.typeTwo Q p

include hQ in
theorem pages_subset (p : {T // T ∈ c.typeTwo}) :
    pages c Q p ⊆ typeFamily c.remainingEdges c.old 2 :=
  Layered.pages_subset_family c.typeTwo_maximum (residual_packing c hQ) p

include hQ in
theorem pages_card_le_two (p : {T // T ∈ c.typeTwo}) :
    (pages c Q p).card ≤ 2 := by
  have hc := Layered.children_card_le_one (typeTwo_colored c.remainingEdges c.old)
    (residual_packing c hQ) p.val
  have hi := card_insert_le p.val (Layered.children (c.remainingEdges \ c.old) Q p.val)
  change (insert p.val (Layered.children (c.remainingEdges \ c.old) Q p.val)).card ≤ 2
  omega

theorem pages_common_spine (p : {T // T ∈ c.typeTwo}) :
    ∀ T ∈ pages c Q p, Construction.typeTwoSpine p ∈ T := by
  intro T hT
  have hs := Construction.typeTwoSpine_mem p
  rcases Layered.mem_twoLayerPages.mp hT with rfl | ⟨_, hred⟩
  · exact (mem_inter.mp hs).1
  · have hsR : Construction.typeTwoSpine p ∈ p.val ∩ (c.remainingEdges \ c.old) :=
      mem_inter.mpr ⟨(mem_inter.mp hs).1,
        mem_sdiff.mpr ⟨c.newEdges_subset_remaining (mem_inter.mp hs).2,
          (mem_sdiff.mp (mem_inter.mp hs).2).2⟩⟩
    exact (mem_inter.mp (hred.symm ▸ hsR)).1

include hQ in
theorem exists_book (p : {T // T ∈ c.typeTwo}) :
    ∃ b : Book V, b.pages = pages c Q p ∧ b.spine = Construction.typeTwoSpine p :=
  Book.exists_representation (pages c Q p) (Construction.typeTwoSpine p)
    (Layered.pages_nonempty _ _ _ p) ((pages_card_le_two c hQ p).trans (by decide))
    (fun _ hT => (mem_trianglesOn.mp
      (typeFamily_subset _ _ _ (pages_subset c hQ p hT))).1)
    (pages_common_spine c p)

noncomputable def book (p : {T // T ∈ c.typeTwo}) : Book V :=
  Classical.choose (exists_book c hQ p)

theorem book_pages (p : {T // T ∈ c.typeTwo}) :
    (book c hQ p).pages = pages c Q p :=
  (Classical.choose_spec (exists_book c hQ p)).1

theorem book_spine (p : {T // T ∈ c.typeTwo}) :
    (book c hQ p).spine = Construction.typeTwoSpine p :=
  (Classical.choose_spec (exists_book c hQ p)).2

theorem book_spine_mem (p : {T // T ∈ c.typeTwo}) :
    (book c hQ p).spine ∈ c.newEdges := by
  rw [book_spine]
  exact (mem_inter.mp (Construction.typeTwoSpine_mem p)).2

theorem book_parent_mem (p : {T // T ∈ c.typeTwo}) : p.val ∈ (book c hQ p).pages := by
  rw [book_pages]
  exact Layered.mem_twoLayerPages.mpr (Or.inl rfl)

theorem books_disjoint : Books.DisjointSupports (fun p => (book c hQ p).pages) := by
  simpa only [book_pages, pages] using
    Layered.supports_disjoint (typeTwo_colored c.remainingEdges c.old)
      c.typeTwo_maximum (residual_packing c hQ)

theorem books_everyChoiceMeets :
    Books.EveryChoiceMeets (typeFamily c.remainingEdges c.old 2)
      (fun p => (book c hQ p).pages) := by
  simp only [book_pages, pages]
  exact Books.everyChoiceMeets_of_maximum
    (fun _ hT => trianglesOn_nonempty (typeFamily_subset _ _ _ hT))
    (fun _ hf => Layered.choices_maximum (typeTwo_colored c.remainingEdges c.old)
      c.typeTwo_maximum (residual_packing c hQ) hf)

theorem book_blue_old (p : {T // T ∈ c.typeTwo})
    {U : Finset (Sym2 V)} (hU : U ∈ (book c hQ p).pages) :
    U \ {(book c hQ p).spine} ⊆ c.oldRemaining := by
  rw [book_pages] at hU
  have hactual := typeFamily_subset _ _ _ (pages_subset c hQ p hU)
  have hs := pages_common_spine c p U hU
  have hsN := (mem_inter.mp (Construction.typeTwoSpine_mem p)).2
  intro e he
  obtain ⟨heU, heSpine⟩ := mem_sdiff.mp he
  have heRemain := (mem_trianglesOn.mp hactual).2 heU
  have heOld : e ∈ c.old := by
    by_contra hn
    have heq := card_le_one.mp (c.remaining_new_le_one hactual)
      e (mem_sdiff.mpr ⟨heU, hn⟩) (Construction.typeTwoSpine p)
      (mem_sdiff.mpr ⟨hs, (mem_sdiff.mp hsN).2⟩)
    exact heSpine (mem_singleton.mpr (heq.trans (book_spine c hQ p).symm))
  exact mem_sdiff.mpr ⟨heOld, (mem_sdiff.mp heRemain).2⟩

/-- The old edges in the one-page books form the fixed part of the cover. -/
noncomputable def fixedOld (Q : Finset (Finset (Sym2 V))) : Finset (Sym2 V) :=
  blueEdges (c.remainingEdges \ c.old)
    (c.typeTwo \ Layered.pairedParents (c.remainingEdges \ c.old) c.typeTwo Q)

include hQ in
theorem fixedOld_card : (fixedOld c Q).card + 2 * Q.card = 2 * c.typeTwo.card := by
  classical
  let R := c.remainingEdges \ c.old
  let P := Layered.pairedParents R c.typeTwo Q
  have hpaired : P.card = Q.card :=
    Layered.pairedParents_card (typeTwo_colored c.remainingEdges c.old)
      c.typeTwo_maximum (residual_packing c hQ)
  have hsub : P ⊆ c.typeTwo := Layered.pairedParents_subset R c.typeTwo Q
  have hblue : (fixedOld c Q).card = 2 * (c.typeTwo \ P).card :=
    (c.typeTwo_maximum.1.subfamily sdiff_subset).card_blueEdges
      (typeTwo_colored c.remainingEdges c.old)
  have hsplit := card_sdiff_add_card_eq_card hsub
  omega

theorem fixedOld_subset : fixedOld c Q ⊆ c.oldRemaining := by
  intro e he
  obtain ⟨heP, heR⟩ := mem_blueEdges.mp he
  obtain ⟨p, hp, hep⟩ := mem_support.mp heP
  have hpB := (mem_sdiff.mp hp).1
  have heRemain := c.rest_support_subset
    (mem_support.mpr ⟨p, c.typeTwo_subset_rest hpB, hep⟩)
  have heOld : e ∈ c.old := by
    by_contra hn
    exact heR (mem_sdiff.mpr ⟨heRemain, hn⟩)
  exact mem_sdiff.mpr ⟨heOld, (mem_sdiff.mp heRemain).2⟩

theorem book_single_fixedOld (p : {T // T ∈ c.typeTwo})
    (hc : (book c hQ p).pages.card = 1) :
    ∀ U ∈ (book c hQ p).pages, U ∩ c.oldRemaining ⊆ fixedOld c Q := by
  have hnot : p.val ∉ Layered.pairedParents
      (c.remainingEdges \ c.old) c.typeTwo Q := by
    intro hp
    have htwo := Layered.pages_card_paired (typeTwo_colored c.remainingEdges c.old)
      (residual_packing c hQ) p hp
    rw [book_pages] at hc
    change (pages c Q p).card = 2 at htwo
    omega
  intro U hU e he
  have hUp := card_le_one.mp (show (book c hQ p).pages.card ≤ 1 by omega)
    U hU p.val (book_parent_mem c hQ p)
  obtain ⟨heU, heOld⟩ := mem_inter.mp he
  apply mem_blueEdges.mpr
  refine ⟨mem_support.mpr ⟨p.val, mem_sdiff.mpr ⟨p.property, hnot⟩, hUp ▸ heU⟩, ?_⟩
  intro heR
  exact (mem_sdiff.mp heR).2 (mem_sdiff.mp heOld).1

theorem book_child_of_opposite (p : {T // T ∈ c.typeTwo}) {e : Sym2 V}
    (hop : (book c hQ p).opposite = some e) :
    ∃ q ∈ Q, q ∈ (book c hQ p).pages := by
  have hpaired : p.val ∈ Layered.pairedParents
      (c.remainingEdges \ c.old) c.typeTwo Q := by
    by_contra hn
    have hone := Layered.pages_card_unpaired p hn
    have htwo := Book.pages_card_of_opposite hop
    rw [book_pages] at htwo
    change (pages c Q p).card = 1 at hone
    omega
  obtain ⟨_, q, hq, hred⟩ := Layered.mem_pairedParents.mp hpaired
  refine ⟨q, hq, ?_⟩
  rw [book_pages]
  exact Layered.mem_twoLayerPages.mpr (Or.inr ⟨hq, hred.symm⟩)

theorem oppositeBooks_card_le_privateRed :
    (oppositeBooks c.remainingEdges c.oldRemaining c.newEdges (book c hQ)).card ≤
      (privateRedPages c.specialFamily c.newEdges Q).card := by
  apply OppositeEdges.random_books_card_le_privateRed c hQ (book c hQ)
    (fun p => ⟨p.val, p.property, book_parent_mem c hQ p⟩)
    (book_spine_mem c hQ) ?_ (books_disjoint c hQ)
  intro p hp
  obtain ⟨e, hop, _, _⟩ := mem_oppositeBooks.mp hp
  exact book_child_of_opposite c hQ p hop

include hQ in
/-- Sichen Wang's random-cover estimate (`+3/8 h`) for G' using the second-page packing Q. -/
theorem remaining_random_cover :
    8 * transversalNumber (trianglesOn c.remainingEdges) + 8 * Q.card
      ≤ 4 * c.oldRemaining.card + 12 * c.typeTwo.card
        + 3 * (privateRedPages c.specialFamily c.newEdges Q).card := by
  have hNO : Disjoint c.newEdges c.oldRemaining :=
    c.newEdges_disjoint_old.mono_right sdiff_subset
  have hchoice : Books.EveryChoiceMeets
      (typeFamily c.remainingEdges c.oldRemaining 2) (fun p => (book c hQ p).pages) := by
    rw [c.typeFamily_oldRemaining]
    exact books_everyChoiceMeets c hQ
  have hcut := random_book_cover (book c hQ)
    (fun _ hT => c.remaining_oldRemaining_ge_two hT) hNO (fixedOld_subset c)
    (fun _ he => c.old_not_diag (mem_sdiff.mp he).1)
    (fun _ he => c.newEdges_not_diag he) (book_spine_mem c hQ)
    (fun p _ hU => book_blue_old c hQ p hU) (book_single_fixedOld c hQ) hchoice
  have hW := fixedOld_card c hQ
  have hN := c.card_newEdges
  have hprivate := oppositeBooks_card_le_privateRed c hQ
  omega

include hQ in
/-- Sichen Wang's random-cover inequality (4) (`+3/8 h`) in G. -/
theorem random_cover :
    8 * transversalNumber (trianglesOn edges) + 8 * Q.card
      ≤ 12 * c.initial.card + 20 * c.first.card + 12 * c.typeTwo.card
        + 3 * (privateRedPages c.specialFamily c.newEdges Q).card := by
  have hdelete := transversalNumber_le_add_residual
    (trianglesOn edges) (support c.first) (fun _ hT => trianglesOn_nonempty hT)
  rw [← trianglesOn_sdiff] at hdelete
  have hfirst : (support c.first).card = 3 * c.first.card :=
    c.first_packing.card_support_uniform (fun _ hT => trianglesOn_card (c.first_packing.1 hT))
  have hremaining := remaining_random_cover c hQ
  have hOld := c.oldRemaining_card
  change transversalNumber (trianglesOn edges) ≤
    (support c.first).card + transversalNumber (trianglesOn c.remainingEdges) at hdelete
  omega

end TwoLayer
end TuzaBound
end

section
-- TuzaBound.Probability.Arborescence
/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Helper-arborescence combinatorics for Lemma 1.1 (`TuzaBound`).
-/

/-!
# Partial-Functional Digraph Basins and Arborescence Secant Sums

For any partial function `next : I → Option I` on a finite index type `I` (encoding a directed
graph of maximum out-degree `≤ 1`) and any set `roots : Finset I` of sinks (`next r = none`),
this module proves:
1. Uniqueness of both sink and path length (`reachIn_sink_unique`), producing an injective
   directed chain `idx : Fin (k + 1) → I` from `r` up to `v` (`exists_chain_from_sink`).
2. Pairwise vertex-disjointness of the ancestor basins `basin next r` across `r ∈ roots`
   (`basin_disjoint`), with `1 ≤ (basin next r).card` (`one_le_card_basin`).
3. Exact arborescence in-degree sum `(∑ v ∈ basin next r, (childrenOf next v).card) + 1 =
   (basin next r).card` (`sum_childrenOf_card`).
4. Convex secant inequality `(1 / 8 : ℚ) - (3 / 32 : ℚ) * k ≤ (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ k`
   (`fourth_pow_secant`) and global expectation saving `∑ i : I, prob i ≤ |I|/2 - |roots|/8`
   (`global_prob_sum_le`).
-/


namespace TuzaBound
namespace Arborescence

open Finset
open scoped BigOperators

variable {I : Type*}

/-- `k`-step forward walk along a partial function `next : I → Option I`. -/
def reachIn (next : I → Option I) : ℕ → I → Option I
  | 0, x => some x
  | k + 1, x => (next x).bind (reachIn next k)

/-- If a vertex `x` reaches sinks `r₁, r₂` (`next r = none`) in `k₁` and `k₂` steps,
then both the step counts and the sinks coincide. -/
theorem reachIn_sink_unique {next : I → Option I} {k₁ k₂ : ℕ} {x r₁ r₂ : I}
    (h₁ : reachIn next k₁ x = some r₁) (h₂ : reachIn next k₂ x = some r₂)
    (hs₁ : next r₁ = none) (hs₂ : next r₂ = none) :
    k₁ = k₂ ∧ r₁ = r₂ := by
  induction k₁ generalizing k₂ x with
  | zero =>
    simp only [reachIn, Option.some.injEq] at h₁
    subst h₁
    cases k₂ with
    | zero =>
      simp only [reachIn, Option.some.injEq] at h₂
      exact ⟨rfl, h₂⟩
    | succ m₂ =>
      simp [reachIn, hs₁] at h₂
  | succ m₁ ih =>
    cases hnx : next x with
    | none => simp [reachIn, hnx] at h₁
    | some y =>
      simp only [reachIn, hnx, Option.bind_some] at h₁
      cases k₂ with
      | zero =>
        simp only [reachIn, Option.some.injEq] at h₂
        subst h₂
        simp [hs₂] at hnx
      | succ m₂ =>
        simp only [reachIn, hnx, Option.bind_some] at h₂
        obtain ⟨hm, hr⟩ := ih h₁ h₂
        exact ⟨congrArg Nat.succ hm, hr⟩

/-- Every vertex reaching a sink `r` (`next r = none`) in `k` steps is connected to `r`
by an injective chain `idx : Fin (k + 1) → I` starting at `idx 0 = r` and ending at
`idx (Fin.last k) = v`, with `next (idx t.succ) = some (idx t.castSucc)`. -/
theorem exists_chain_from_sink {next : I → Option I} {k : ℕ} {v r : I}
    (h : reachIn next k v = some r) (hr : next r = none) :
    ∃ idx : Fin (k + 1) → I,
      idx 0 = r ∧
      idx (Fin.last k) = v ∧
      Function.Injective idx ∧
      (∀ s : Fin (k + 1), reachIn next s.val (idx s) = some r) ∧
      (∀ t : Fin k, next (idx t.succ) = some (idx t.castSucc)) := by
  induction k generalizing v with
  | zero =>
    simp only [reachIn, Option.some.injEq] at h
    subst h
    refine ⟨fun _ => v, rfl, rfl, ?_, ?_, ?_⟩
    · intro a b _
      exact Fin.ext (by omega)
    · intro s
      have hs : s.val = 0 := by omega
      rw [hs]
      rfl
    · intro t
      exact Fin.elim0 t
  | succ k ih =>
    cases hnv : next v with
    | none => simp [reachIn, hnv] at h
    | some u =>
      have hu : reachIn next k u = some r := by
        simpa [reachIn, hnv] using h
      obtain ⟨idx₀, h0, hlast, _, hreach₀, hstep₀⟩ := ih hu
      let idx : Fin (k + 2) → I :=
        fun s => if hs : s.val < k + 1 then idx₀ ⟨s.val, hs⟩ else v
      have hcast (s₀ : Fin (k + 1)) : idx s₀.castSucc = idx₀ s₀ := by
        dsimp [idx]
        split_ifs with hs
        · rfl
        · exact (hs s₀.isLt).elim
      have hidxLast : idx (Fin.last (k + 1)) = v := by
        simp [idx]
      have hidx0 : idx 0 = r := by
        have h0eq : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
        rw [h0eq, hcast, h0]
      have hreach : ∀ s : Fin (k + 2), reachIn next s.val (idx s) = some r := by
        intro s
        refine Fin.lastCases ?_ ?_ s
        · simpa [hidxLast] using h
        · intro s₀
          simpa [hcast] using hreach₀ s₀
      have hinj : Function.Injective idx := by
        intro s₁ s₂ heq
        have h₁ := hreach s₁
        have h₂ := heq ▸ hreach s₂
        exact Fin.ext (reachIn_sink_unique h₁ h₂ hr hr).1
      have hstep : ∀ t : Fin (k + 1), next (idx t.succ) = some (idx t.castSucc) := by
        intro t
        refine Fin.lastCases ?_ ?_ t
        · have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [hsucc, hidxLast, hcast, hlast, hnv]
        · intro t₀
          have hsucc : t₀.castSucc.succ = t₀.succ.castSucc := by
            ext
            rfl
          rw [hsucc, hcast, hcast]
          exact hstep₀ t₀
      exact ⟨idx, hidx0, hidxLast, hinj, hreach, hstep⟩

section Finite

variable [Fintype I] [DecidableEq I]

/-- Ancestor basin of `r` under `next`. -/
noncomputable def basin (next : I → Option I) (r : I) : Finset I := by
  classical
  exact univ.filter (fun v => ∃ k, reachIn next k v = some r)

/-- Direct predecessors (children in the in-arborescence) of `v` under `next`. -/
def childrenOf (next : I → Option I) (v : I) : Finset I :=
  univ.filter (fun j => next j = some v)

omit [DecidableEq I] in
@[simp] theorem mem_basin {next : I → Option I} {r v : I} :
    v ∈ basin next r ↔ ∃ k, reachIn next k v = some r := by
  classical
  simp [basin]

@[simp] theorem mem_childrenOf {next : I → Option I} {v j : I} :
    j ∈ childrenOf next v ↔ next j = some v := by
  simp [childrenOf]

omit [DecidableEq I] in
theorem self_mem_basin (next : I → Option I) (r : I) : r ∈ basin next r :=
  mem_basin.mpr ⟨0, rfl⟩

omit [DecidableEq I] in
theorem one_le_card_basin (next : I → Option I) (r : I) :
    1 ≤ (basin next r).card :=
  card_pos.mpr ⟨r, self_mem_basin next r⟩

omit [DecidableEq I] in
theorem basin_disjoint {next : I → Option I} {r₁ r₂ : I}
    (hs₁ : next r₁ = none) (hs₂ : next r₂ = none) (hne : r₁ ≠ r₂) :
    Disjoint (basin next r₁) (basin next r₂) := by
  apply disjoint_left.mpr
  intro v hv₁ hv₂
  obtain ⟨k₁, hk₁⟩ := mem_basin.mp hv₁
  obtain ⟨k₂, hk₂⟩ := mem_basin.mp hv₂
  exact hne (reachIn_sink_unique hk₁ hk₂ hs₁ hs₂).2

theorem childrenOf_pairwise_disjoint (next : I → Option I) :
    Pairwise (fun v₁ v₂ : I => Disjoint (childrenOf next v₁) (childrenOf next v₂)) := by
  intro v₁ v₂ hne
  apply disjoint_left.mpr
  intro j hj₁ hj₂
  have h₁ := mem_childrenOf.mp hj₁
  have h₂ := mem_childrenOf.mp hj₂
  exact hne (Option.some.inj (h₁.symm.trans h₂))

/-- Every non-root member of `basin next r` is a child of a unique member of `basin next r`,
and conversely every child of a member of `basin next r` lies in `(basin next r).erase r`. -/
theorem biUnion_childrenOf_eq_erase {next : I → Option I} {r : I}
    (hr : next r = none) :
    (basin next r).biUnion (childrenOf next) = (basin next r).erase r := by
  ext j
  constructor
  · intro hj
    obtain ⟨v, hv, hjv⟩ := mem_biUnion.mp hj
    obtain ⟨k, hk⟩ := mem_basin.mp hv
    have hnj : next j = some v := mem_childrenOf.mp hjv
    have hjne : j ≠ r := by
      rintro rfl
      simp [hr] at hnj
    exact mem_erase.mpr ⟨hjne, mem_basin.mpr ⟨k + 1, by simp [reachIn, hnj, hk]⟩⟩
  · intro hj
    obtain ⟨hjne, hjB⟩ := mem_erase.mp hj
    obtain ⟨k, hk⟩ := mem_basin.mp hjB
    cases k with
    | zero =>
      simp only [reachIn, Option.some.injEq] at hk
      exact (hjne hk).elim
    | succ m =>
      cases hnj : next j with
      | none => simp [reachIn, hnj] at hk
      | some v =>
        simp only [reachIn, hnj, Option.bind_some] at hk
        exact mem_biUnion.mpr ⟨v, mem_basin.mpr ⟨m, hk⟩, mem_childrenOf.mpr hnj⟩

/-- In-arborescence degree sum: `∑_{v ∈ T_r} indeg(v) + 1 = |T_r|`. -/
theorem sum_childrenOf_card {next : I → Option I} {r : I}
    (hr : next r = none) :
    (∑ v ∈ basin next r, (childrenOf next v).card) + 1 = (basin next r).card := by
  have hbi : ((basin next r).biUnion (childrenOf next)).card =
      ∑ v ∈ basin next r, (childrenOf next v).card :=
    card_biUnion (fun _ _ _ _ hne => childrenOf_pairwise_disjoint next hne)
  rw [← hbi, biUnion_childrenOf_eq_erase hr]
  exact card_erase_add_one (self_mem_basin next r)

/-- Convex secant bound: `(1/8) * (1/4)^k ≥ 1/8 - (3/32) * k` for every `k : ℕ`,
with equality at `k = 0` and `k = 1`. -/
theorem fourth_pow_secant (k : ℕ) :
    (1 / 8 : ℚ) - (3 / 32 : ℚ) * k ≤ (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ k := by
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | m + 2 =>
    have hpos : (0 : ℚ) ≤ (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ (m + 2) := by positivity
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    push_cast
    linarith

/-- Summing `prob v ≤ 1/2 - (1/8) * 4^(-indeg v)` over an arborescence `basin next r`
saves at least `1/8` (`(3/32) + (1/32)*|T_r| ≥ 1/8`). -/
theorem basin_prob_sum_le {next : I → Option I} {r : I} (hr : next r = none)
    (prob : I → ℚ)
    (hprob : ∀ v ∈ basin next r,
      prob v ≤ 1 / 2 - (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ (childrenOf next v).card) :
    ∑ v ∈ basin next r, prob v ≤ (1 / 2 : ℚ) * (basin next r).card - 1 / 8 := by
  have hlin : ∀ v ∈ basin next r,
      prob v ≤ 1 / 2 - ((1 / 8 : ℚ) - (3 / 32 : ℚ) * (childrenOf next v).card) := by
    intro v hv
    have h₁ := hprob v hv
    have h₂ := fourth_pow_secant (childrenOf next v).card
    linarith
  have hsum := sum_le_sum hlin
  have hdeg : (∑ v ∈ basin next r, ((childrenOf next v).card : ℚ)) + 1 =
      ((basin next r).card : ℚ) := by
    exact_mod_cast sum_childrenOf_card hr
  have hone : (1 : ℚ) ≤ (basin next r).card := by
    exact_mod_cast one_le_card_basin next r
  have hrhs :
      (∑ v ∈ basin next r,
        ((1 / 2 : ℚ) - ((1 / 8 : ℚ) - (3 / 32 : ℚ) * (childrenOf next v).card))) =
      (3 / 8 : ℚ) * (basin next r).card +
        (3 / 32 : ℚ) * (∑ v ∈ basin next r, ((childrenOf next v).card : ℚ)) := by
    simp only [sub_sub_eq_add_sub, sum_sub_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← mul_sum]
    ring
  linarith

/-- Global arborescence expectation bound: summing `prob i` across all `i : I` yields
at most `|I| / 2 - |roots| / 8`. -/
theorem global_prob_sum_le {next : I → Option I} {roots : Finset I}
    (hroots : ∀ r ∈ roots, next r = none)
    (prob : I → ℚ)
    (hhalf : ∀ i : I, prob i ≤ 1 / 2)
    (hbasin : ∀ r ∈ roots, ∀ v ∈ basin next r,
      prob v ≤ 1 / 2 - (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ (childrenOf next v).card) :
    ∑ i : I, prob i ≤ (1 / 2 : ℚ) * Fintype.card I - (1 / 8 : ℚ) * roots.card := by
  classical
  let B := roots.biUnion (basin next)
  have hdisj : (roots : Set I).PairwiseDisjoint (basin next) := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact basin_disjoint (hroots r₁ hr₁) (hroots r₂ hr₂) hne
  have hpart : (univ : Finset I) = B ∪ (univ \ B) := by
    ext i
    by_cases hi : i ∈ B <;> simp [hi]
  have hdBU : Disjoint B (univ \ B) := disjoint_sdiff_self_right
  have hcardU : (Fintype.card I : ℚ) = (B.card : ℚ) + ((univ \ B).card : ℚ) := by
    have hc : (univ : Finset I).card = B.card + (univ \ B).card := by
      conv_lhs => rw [hpart]
      exact card_union_of_disjoint hdBU
    exact_mod_cast hc
  have hBcard : (B.card : ℚ) = ∑ r ∈ roots, ((basin next r).card : ℚ) := by
    have hc : B.card = ∑ r ∈ roots, (basin next r).card := card_biUnion hdisj
    exact_mod_cast hc
  have hsumU : ∑ i : I, prob i = (∑ i ∈ B, prob i) + ∑ i ∈ univ \ B, prob i := by
    conv_lhs => rw [hpart]
    exact sum_union hdBU
  have hsumB : ∑ i ∈ B, prob i = ∑ r ∈ roots, ∑ v ∈ basin next r, prob v :=
    sum_biUnion hdisj
  have hboundB : ∑ r ∈ roots, ∑ v ∈ basin next r, prob v ≤
      ∑ r ∈ roots, ((1 / 2 : ℚ) * (basin next r).card - 1 / 8) :=
    sum_le_sum (fun r hr => basin_prob_sum_le (hroots r hr) prob (hbasin r hr))
  have hrhsB : (∑ r ∈ roots, ((1 / 2 : ℚ) * (basin next r).card - 1 / 8)) =
      (1 / 2 : ℚ) * B.card - (1 / 8 : ℚ) * roots.card := by
    rw [sum_sub_distrib, ← mul_sum, ← hBcard]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hboundRest : ∑ i ∈ univ \ B, prob i ≤ (1 / 2 : ℚ) * (univ \ B).card := by
    calc
      ∑ i ∈ univ \ B, prob i ≤ ∑ _i ∈ univ \ B, (1 / 2 : ℚ) :=
        sum_le_sum (fun i _ => hhalf i)
      _ = (1 / 2 : ℚ) * (univ \ B).card := by simp [mul_comm]
  linarith

end Finite

end Arborescence
end TuzaBound
end

section
-- TuzaBound.Construction.HelperArborescence
/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Helper-Arborescence Coupling Lemma (Lemma 1.1) for `TuzaBound`.
-/

/-!
# Lemma 1.1: Helper-Arborescence Coupling (`+3/8 h` → `+1/4 h`)

Improves Sichen Wang's random-bipartition cover bound from `+ (3/8) h` to `+ (1/4) h`:

```
4 * transversalNumber (trianglesOn edges) + 4 * Q.card ≤
  6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
    (privateRedPages c.specialFamily c.newEdges Q).card
```

## Proof Structure

1. **Helper functional digraph (`helperNext`)**: On `I := {T // T ∈ c.typeTwo}`, place a directed
   arc `j → i` (`helperNext c hQ j = some i`) iff `(book c hQ j).opposite = some (book c hQ i).spine`.
   Injectivity of book spines (`spine_injective`) gives out-degree `≤ 1`, and every sink
   `r₀ ∈ oppositeBooks` (`B_out`, `x_i y_i ∉ N`) has out-degree `0` (`helperNext_eq_none_of_roots`).
2. **All-depth `2^r` binary-toggle exchange (`basin_third_vertex_child`)**: For any vertex `v`
   reaching a sink `r₀ ∈ B_out` in `k` steps along directed child-to-parent arcs `v → … → r₀`,
   `Arborescence.exists_chain_from_sink` yields an injective sequence `idx : Fin (k + 1) → I`
   indexed in reverse order from the sink out to `v` (`idx 0 = r₀`, `idx (Fin.last k) = v`,
   with each directed arc pointing toward the sink: `helperNext c hQ (idx t.succ) = some (idx t.castSucc)`,
   i.e., `idx t.succ → idx t.castSucc`). Along this reverse-indexed chain, every book
   `books (idx s)` is a two-page `.double` book providing a disjoint blue-spoke candidate pair
   `Book.cand (books (idx s)) false` and `Book.cand (books (idx s)) true` in `F_2`. By
   `exists_disjoint_spokes`, any uncovered-candidate triangle `Z = u_v v_v z ∈ F_2` avoiding `W`
   with `z ∉ {u_v, v_v, x_v, y_v}` avoids at least one candidate at every depth `0 ≤ s ≤ k`.
   Maximality of `B* = c.typeTwo` in `F_2` then forces `Z` to meet both pages of some external
   two-page book `j ∉ image idx`, whence `two_page_triangle` yields `j → v` and `z ∈ spine(j)`.
3. **Spine-expectation saving (`helper_arborescence_random_cover`)**: Step 2 bounds
   `|S_v| ≤ 2 + 2 * indeg(v)` for every `v ∈ basin r₀`, giving
   `Pr[e_v ∈ D_red] ≤ 1/2 - (1/8) * 4^(-indeg v)`. Combining with `Arborescence.global_prob_sum_le`
   (`(1/8)*4^(-k) ≥ 1/8 - (3/32)*k` and `∑ indeg = |T_i| - 1`) saves `(1/8) |B_out|` on `D_red ∩ N`,
   reducing `(3/8) |B_out|` to `(1/4) |B_out| ≤ (1/4) h`.
-/


namespace TuzaBound

open Finset
open scoped BigOperators

namespace Book

/-- Candidate `F_2` triangles `(x, y, u)` (`ε = false`) and `(x, y, v)` (`ε = true`)
associated to a two-page book `.double u v x y hv`. -/
def cand {V : Type*} [DecidableEq V] (b : Book V) (ε : Bool) : Finset (Sym2 V) :=
  match b with
  | .double u v x y _ => if ε then triangleEdges x y v else triangleEdges x y u
  | _ => ∅

theorem exists_double_of_opposite {V : Type*} {b : Book V} {e : Sym2 V}
    (hop : b.opposite = some e) :
    ∃ u v x y : V, ∃ hv : [u, v, x, y].Nodup,
      b = Book.double u v x y hv ∧ b.spine = s(u, v) ∧ e = s(x, y) := by
  cases b with
  | single u v x hv => simp [Book.opposite] at hop
  | triple u v x y z hv => simp [Book.opposite] at hop
  | double u v x y hv =>
    exact ⟨u, v, x, y, hv, rfl, rfl, (Option.some.inj hop).symm⟩

end Book

namespace HelperArborescence

section Geometry

variable {V : Type*} [DecidableEq V]

/-- The two spoke sets `{s(u_s, x_s), s(u_s, y_s)}` and `{s(v_s, x_s), s(v_s, y_s)}`
of a 4-vertex two-page book are disjoint. -/
theorem spokes_disjoint {us vs xs ys : V} (hv : [us, vs, xs, ys].Nodup) :
    Disjoint ({s(us, xs), s(us, ys)} : Finset (Sym2 V))
      ({s(vs, xs), s(vs, ys)} : Finset (Sym2 V)) := by
  have hnd : us ≠ vs ∧ us ≠ xs ∧ us ≠ ys ∧ vs ≠ xs ∧ vs ≠ ys ∧ xs ≠ ys := by
    simpa [List.nodup_cons, and_assoc] using hv
  apply disjoint_left.mpr
  intro e he0 he1
  simp only [mem_insert, mem_singleton] at he0 he1
  rcases he0 with rfl | rfl <;> rcases he1 with h | h <;>
    simp only [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

/-- If `s(a, z) ∈ {s(us, xs), s(us, ys)}` and `s(b, z) ∈ {s(vs, xs), s(vs, ys)}`
with `[us, vs, xs, ys].Nodup`, then `s(a, b) = s(us, vs)` and `z ∈ {xs, ys}`. -/
theorem pair_spokes_forced {us vs xs ys a b z : V} (hv : [us, vs, xs, ys].Nodup)
    (h0 : s(a, z) ∈ ({s(us, xs), s(us, ys)} : Finset (Sym2 V)))
    (h1 : s(b, z) ∈ ({s(vs, xs), s(vs, ys)} : Finset (Sym2 V))) :
    s(a, b) = s(us, vs) ∧ (z = xs ∨ z = ys) := by
  have hnd : us ≠ vs ∧ us ≠ xs ∧ us ≠ ys ∧ vs ≠ xs ∧ vs ≠ ys ∧ xs ≠ ys := by
    simpa [List.nodup_cons, and_assoc] using hv
  simp only [mem_insert, mem_singleton, Sym2.eq_iff] at h0 h1
  rcases h0 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases h1 with (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) | (⟨h1a, h1b⟩ | ⟨h1a, h1b⟩) <;>
    simp_all

/-- Unless `s(uk, vk) = s(us, vs)` and `z ∈ {xs, ys}`, the spoke pair `{s(uk, z), s(vk, z)}`
is disjoint from at least one of `{s(us, xs), s(us, ys)}` or `{s(vs, xs), s(vs, ys)}`. -/
theorem exists_disjoint_spokes {us vs xs ys uk vk z : V}
    (hv : [us, vs, xs, ys].Nodup)
    (hnot : ¬ (s(uk, vk) = s(us, vs) ∧ (z = xs ∨ z = ys))) :
    Disjoint ({s(uk, z), s(vk, z)} : Finset (Sym2 V)) {s(us, xs), s(us, ys)} ∨
    Disjoint ({s(uk, z), s(vk, z)} : Finset (Sym2 V)) {s(vs, xs), s(vs, ys)} := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h0, h1⟩ := hboth
  obtain ⟨e0, he0W, he0S⟩ := not_disjoint_iff.mp h0
  obtain ⟨e1, he1W, he1S⟩ := not_disjoint_iff.mp h1
  have hne01 : e0 ≠ e1 := fun heq =>
    disjoint_left.mp (spokes_disjoint hv) he0S (heq ▸ he1S)
  simp only [mem_insert, mem_singleton] at he0W he1W
  rcases he0W with rfl | rfl <;> rcases he1W with rfl | rfl
  · exact hne01 rfl
  · exact hnot (pair_spokes_forced hv he0S he1S)
  · obtain ⟨hsp, hz⟩ := pair_spokes_forced hv he0S he1S
    exact hnot ⟨Sym2.eq_swap.trans hsp, hz⟩
  · exact hne01 rfl

end Geometry

section Coupling

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)} (c : Construction edges)
variable {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)

/-- Finite vertex set of an unoriented edge `e : Sym2 V` (at most 2 vertices). -/
def edgeVerts (e : Sym2 V) : Finset V :=
  univ.filter (fun w => w ∈ e)

@[simp] theorem mem_edgeVerts {e : Sym2 V} {w : V} :
    w ∈ edgeVerts e ↔ w ∈ e := by
  simp [edgeVerts]

theorem card_edgeVerts_le_two (e : Sym2 V) : (edgeVerts e).card ≤ 2 := by
  refine Sym2.inductionOn e (fun a b => ?_)
  have heq : edgeVerts s(a, b) = ({a, b} : Finset V) := by
    ext w
    simp [edgeVerts]
  rw [heq]
  exact card_le_two

/-- Distinct members of `c.typeTwo` have distinct spines in `TwoLayer.book`. -/
theorem spine_injective :
    Function.Injective (fun i : {T // T ∈ c.typeTwo} => (TwoLayer.book c hQ i).spine) := by
  intro i₁ i₂ heq
  dsimp at heq
  by_contra hne
  have hm₁ : (TwoLayer.book c hQ i₁).spine ∈ i₁.val :=
    Book.spine_mem_page _ (TwoLayer.book_parent_mem c hQ i₁)
  have hm₂ : (TwoLayer.book c hQ i₂).spine ∈ i₂.val :=
    Book.spine_mem_page _ (TwoLayer.book_parent_mem c hQ i₂)
  exact disjoint_left.mp (TwoLayer.books_disjoint c hQ hne)
    (mem_support.mpr ⟨i₁.val, TwoLayer.book_parent_mem c hQ i₁, hm₁⟩)
    (mem_support.mpr ⟨i₂.val, TwoLayer.book_parent_mem c hQ i₂, heq ▸ hm₂⟩)

/-- Every edge of `c.newEdges` is the spine of some book in `TwoLayer.book c hQ`. -/
theorem exists_book_with_spine {e : Sym2 V} (he : e ∈ c.newEdges) :
    ∃ i : {T // T ∈ c.typeTwo}, (TwoLayer.book c hQ i).spine = e := by
  have heR : e ∈ redEdges (c.remainingEdges \ c.old) c.typeTwo := by
    rwa [← c.newEdges_eq_red_typeTwo]
  obtain ⟨heSup, _⟩ := mem_redEdges.mp heR
  obtain ⟨p, hp, hep⟩ := mem_support.mp heSup
  let i : {T // T ∈ c.typeTwo} := ⟨p, hp⟩
  refine ⟨i, ?_⟩
  have hcard : (i.val ∩ c.newEdges).card ≤ 1 := by
    rw [Construction.typeTwo_red_card i]
  have hs : (TwoLayer.book c hQ i).spine ∈ i.val ∩ c.newEdges := by
    rw [TwoLayer.book_spine]
    exact Construction.typeTwoSpine_mem i
  exact card_le_one.mp hcard _ hs e (mem_inter.mpr ⟨hep, he⟩)

/-- Helper partial function on `{T // T ∈ c.typeTwo}`: `j → i` iff
`(book j).opposite = some (book i).spine`. -/
noncomputable def helperNext (j : {T // T ∈ c.typeTwo}) : Option {T // T ∈ c.typeTwo} := by
  classical
  exact
    if h : ∃ i : {T // T ∈ c.typeTwo},
        (TwoLayer.book c hQ j).opposite = some (TwoLayer.book c hQ i).spine
    then some (Classical.choose h)
    else none

theorem helperNext_eq_some_iff {j i : {T // T ∈ c.typeTwo}} :
    helperNext c hQ j = some i ↔
      (TwoLayer.book c hQ j).opposite = some (TwoLayer.book c hQ i).spine := by
  classical
  unfold helperNext
  constructor
  · intro h
    split_ifs at h with hex
    · simp only [Option.some.injEq] at h
      exact h ▸ Classical.choose_spec hex
  · intro hop
    have hex : ∃ k : {T // T ∈ c.typeTwo},
        (TwoLayer.book c hQ j).opposite = some (TwoLayer.book c hQ k).spine := ⟨i, hop⟩
    simp only [hex, ↓reduceDIte, Option.some.injEq]
    exact spine_injective c hQ (Option.some.inj ((Classical.choose_spec hex).symm.trans hop))

/-- Sinks `B_out`: books whose opposite edge lies in `c.remainingEdges \ c.oldRemaining`
outside `c.newEdges`. -/
noncomputable def helperRoots : Finset {T // T ∈ c.typeTwo} :=
  oppositeBooks c.remainingEdges c.oldRemaining c.newEdges (TwoLayer.book c hQ)

theorem helperNext_eq_none_of_roots {r : {T // T ∈ c.typeTwo}}
    (hr : r ∈ helperRoots c hQ) : helperNext c hQ r = none := by
  by_contra hne
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hop := (helperNext_eq_some_iff c hQ).mp hi
  obtain ⟨e, hrop, _, heN⟩ := mem_oppositeBooks.mp hr
  have heq : e = (TwoLayer.book c hQ i).spine := Option.some.inj (hrop.symm.trans hop)
  exact heN (heq ▸ TwoLayer.book_spine_mem c hQ i)

/-- Every book `i` whose opposite edge `e_opp` lies in `c.remainingEdges \ c.old` has
both `Book.cand (book i) ε` in `typeFamily c.remainingEdges c.old 2`, with old edges
contained in `support (book i).pages` and unique non-old edge `e_opp`. -/
theorem cand_properties {i : {T // T ∈ c.typeTwo}} {e_opp : Sym2 V}
    (hop : (TwoLayer.book c hQ i).opposite = some e_opp)
    (heopp : e_opp ∈ c.remainingEdges \ c.old) (ε : Bool) :
    (TwoLayer.book c hQ i).cand ε ∈ typeFamily c.remainingEdges c.old 2 ∧
    ((TwoLayer.book c hQ i).cand ε).Nonempty ∧
    (TwoLayer.book c hQ i).cand ε \ {e_opp} ⊆
      support (TwoLayer.book c hQ i).pages ∩ c.old := by
  obtain ⟨u, v, x, y, hv, hb, hsp, hexy⟩ := Book.exists_double_of_opposite hop
  have hnd : u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
    simpa [List.nodup_cons, and_assoc] using hv
  rcases hnd with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  have hpx : triangleEdges u v x ∈ (TwoLayer.book c hQ i).pages := by simp [hb, Book.pages]
  have hpy : triangleEdges u v y ∈ (TwoLayer.book c hQ i).pages := by simp [hb, Book.pages]
  have huxO : s(u, x) ∈ c.oldRemaining :=
    TwoLayer.book_blue_old c hQ i hpx (by simp [hsp, hvx.symm, huv])
  have hvxO : s(v, x) ∈ c.oldRemaining :=
    TwoLayer.book_blue_old c hQ i hpx (by simp [hsp, hux.symm, huv.symm])
  have huyO : s(u, y) ∈ c.oldRemaining :=
    TwoLayer.book_blue_old c hQ i hpy (by simp [hsp, hvy.symm, huv])
  have hvyO : s(v, y) ∈ c.oldRemaining :=
    TwoLayer.book_blue_old c hQ i hpy (by simp [hsp, huy.symm, huv.symm])
  have huxSup : s(u, x) ∈ support (TwoLayer.book c hQ i).pages :=
    mem_support.mpr ⟨triangleEdges u v x, hpx, by simp⟩
  have hvxSup : s(v, x) ∈ support (TwoLayer.book c hQ i).pages :=
    mem_support.mpr ⟨triangleEdges u v x, hpx, by simp⟩
  have huySup : s(u, y) ∈ support (TwoLayer.book c hQ i).pages :=
    mem_support.mpr ⟨triangleEdges u v y, hpy, by simp⟩
  have hvySup : s(v, y) ∈ support (TwoLayer.book c hQ i).pages :=
    mem_support.mpr ⟨triangleEdges u v y, hpy, by simp⟩
  obtain ⟨heoppRem, heoppNotOld⟩ := mem_sdiff.mp heopp
  subst e_opp
  cases ε
  · -- ε = false: triangleEdges x y u
    have hcand : (TwoLayer.book c hQ i).cand false = triangleEdges x y u := by
      simp [hb, Book.cand]
    rw [hcand]
    have htri : IsTriangle (triangleEdges x y u) :=
      isTriangle_triangleEdges hxy hux.symm huy.symm
    have hsubRem : triangleEdges x y u ⊆ c.remainingEdges := by
      intro e he
      rcases mem_triangleEdges.mp he with rfl | rfl | rfl
      · exact heoppRem
      · exact c.oldRemaining_subset_remaining (Sym2.eq_swap ▸ huxO)
      · exact c.oldRemaining_subset_remaining (Sym2.eq_swap ▸ huyO)
    have hinter : triangleEdges x y u ∩ c.old = {s(x, u), s(y, u)} := by
      ext e
      simp only [mem_inter, mem_triangleEdges, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, heOld⟩
        · exact (heoppNotOld heOld).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), (mem_sdiff.mp (Sym2.eq_swap ▸ huxO)).1⟩
        · exact ⟨Or.inr (Or.inr rfl), (mem_sdiff.mp (Sym2.eq_swap ▸ huyO)).1⟩
    have hpairNe : s(x, u) ≠ s(y, u) := fun h => hxy (Sym2.congr_left.mp h)
    refine ⟨mem_typeFamily.mpr ⟨mem_trianglesOn.mpr ⟨htri, hsubRem⟩, ?_⟩,
      ⟨s(x, y), by simp⟩, ?_⟩
    · rw [hinter, card_pair hpairNe]
    · intro e he
      obtain ⟨heT, heNe⟩ := mem_sdiff.mp he
      rcases mem_triangleEdges.mp heT with rfl | rfl | rfl
      · exact (heNe (mem_singleton_self _)).elim
      · exact mem_inter.mpr ⟨Sym2.eq_swap ▸ huxSup, (mem_sdiff.mp (Sym2.eq_swap ▸ huxO)).1⟩
      · exact mem_inter.mpr ⟨Sym2.eq_swap ▸ huySup, (mem_sdiff.mp (Sym2.eq_swap ▸ huyO)).1⟩
  · -- ε = true: triangleEdges x y v
    have hcand : (TwoLayer.book c hQ i).cand true = triangleEdges x y v := by
      simp [hb, Book.cand]
    rw [hcand]
    have htri : IsTriangle (triangleEdges x y v) :=
      isTriangle_triangleEdges hxy hvx.symm hvy.symm
    have hsubRem : triangleEdges x y v ⊆ c.remainingEdges := by
      intro e he
      rcases mem_triangleEdges.mp he with rfl | rfl | rfl
      · exact heoppRem
      · exact c.oldRemaining_subset_remaining (Sym2.eq_swap ▸ hvxO)
      · exact c.oldRemaining_subset_remaining (Sym2.eq_swap ▸ hvyO)
    have hinter : triangleEdges x y v ∩ c.old = {s(x, v), s(y, v)} := by
      ext e
      simp only [mem_inter, mem_triangleEdges, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, heOld⟩
        · exact (heoppNotOld heOld).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), (mem_sdiff.mp (Sym2.eq_swap ▸ hvxO)).1⟩
        · exact ⟨Or.inr (Or.inr rfl), (mem_sdiff.mp (Sym2.eq_swap ▸ hvyO)).1⟩
    have hpairNe : s(x, v) ≠ s(y, v) := fun h => hxy (Sym2.congr_left.mp h)
    refine ⟨mem_typeFamily.mpr ⟨mem_trianglesOn.mpr ⟨htri, hsubRem⟩, ?_⟩,
      ⟨s(x, y), by simp⟩, ?_⟩
    · rw [hinter, card_pair hpairNe]
    · intro e he
      obtain ⟨heT, heNe⟩ := mem_sdiff.mp he
      rcases mem_triangleEdges.mp heT with rfl | rfl | rfl
      · exact (heNe (mem_singleton_self _)).elim
      · exact mem_inter.mpr ⟨Sym2.eq_swap ▸ hvxSup, (mem_sdiff.mp (Sym2.eq_swap ▸ hvxO)).1⟩
      · exact mem_inter.mpr ⟨Sym2.eq_swap ▸ hvySup, (mem_sdiff.mp (Sym2.eq_swap ▸ hvyO)).1⟩

/-- Every edge in `support (book j).pages` outside `c.old` equals `(book j).spine`. -/
theorem support_book_not_old_eq_spine {j : {T // T ∈ c.typeTwo}} {e : Sym2 V}
    (heSup : e ∈ support (TwoLayer.book c hQ j).pages) (heNotOld : e ∉ c.old) :
    e = (TwoLayer.book c hQ j).spine := by
  obtain ⟨U, hU, heU⟩ := mem_support.mp heSup
  by_contra hne
  have heRem := TwoLayer.book_blue_old c hQ j hU (mem_sdiff.mpr ⟨heU, mem_singleton.not.mpr hne⟩)
  exact heNotOld (mem_sdiff.mp heRem).1

/-- For a triangle `Z = triangleEdges uv_u uv_v z ∈ F_2` with red edge `s(uv_u, uv_v) ∈ N`,
both spokes `s(uv_u, z)` and `s(uv_v, z)` lie in `c.oldRemaining`. -/
theorem third_vertex_spokes_oldRemaining {u v z : V}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hspine : s(u, v) ∈ c.newEdges)
    (hZ : triangleEdges u v z ∈ typeFamily c.remainingEdges c.old 2) :
    s(u, z) ∈ c.oldRemaining ∧ s(v, z) ∈ c.oldRemaining := by
  obtain ⟨hZtri, hZoldCard⟩ := mem_typeFamily.mp hZ
  have hZsub := (mem_trianglesOn.mp hZtri).2
  have huvNotOld : s(u, v) ∉ c.old := (mem_sdiff.mp hspine).2
  have htcard : (triangleEdges u v z).card = 3 := triangleEdges_card huv huz hvz
  have hpart := card_sdiff_add_card_inter (triangleEdges u v z) c.old
  have hsdiffCard : (triangleEdges u v z \ c.old).card ≤ 1 := by omega
  have huvSdiff : s(u, v) ∈ triangleEdges u v z \ c.old :=
    mem_sdiff.mpr ⟨by simp, huvNotOld⟩
  have huzOld : s(u, z) ∈ c.old := by
    by_contra hn
    have heq := card_le_one.mp hsdiffCard _ (mem_sdiff.mpr ⟨by simp, hn⟩) _ huvSdiff
    exact hvz (Sym2.congr_right.mp heq).symm
  have hvzOld : s(v, z) ∈ c.old := by
    by_contra hn
    have heq := card_le_one.mp hsdiffCard _ (mem_sdiff.mpr ⟨by simp, hn⟩) _ huvSdiff
    exact huz (Sym2.congr_left.mp (Sym2.eq_swap.trans heq)).symm
  exact ⟨mem_sdiff.mpr ⟨huzOld, (mem_sdiff.mp (hZsub (by simp))).2⟩,
    mem_sdiff.mpr ⟨hvzOld, (mem_sdiff.mp (hZsub (by simp))).2⟩⟩

/-- **Step 2 (`basin_third_vertex_child`)**: All-depth `2^r` binary-toggle exchange invariant.
If `v` lies in the ancestor basin of `r₀ ∈ helperRoots` with `books v = .double u_v v_v x_v y_v hv_v`,
then every `z ∉ {u_v, v_v, x_v, y_v}` forming an `F_2` triangle `u_v v_v z` whose blue spokes
avoid `fixedOld` belongs to the spine of some child `j ∈ childrenOf (helperNext c hQ) v`. -/
theorem basin_third_vertex_child {r₀ v : {T // T ∈ c.typeTwo}}
    (hr₀ : r₀ ∈ helperRoots c hQ)
    (hvBasin : v ∈ Arborescence.basin (helperNext c hQ) r₀)
    {uv vv xv yv z : V} {hvv : [uv, vv, xv, yv].Nodup}
    (hbv : TwoLayer.book c hQ v = Book.double uv vv xv yv hvv)
    (huz : uv ≠ z) (hvz : vv ≠ z) (hxz : z ≠ xv) (hyz : z ≠ yv)
    (hZ : triangleEdges uv vv z ∈ typeFamily c.remainingEdges c.old 2)
    (huzW : s(uv, z) ∉ TwoLayer.fixedOld c Q)
    (hvzW : s(vv, z) ∉ TwoLayer.fixedOld c Q) :
    ∃ j ∈ Arborescence.childrenOf (helperNext c hQ) v,
      z ∈ (TwoLayer.book c hQ j).spine := by
  classical
  let books := TwoLayer.book c hQ
  let F₂ := typeFamily c.remainingEdges c.old 2
  have hsp_v : (books v).spine = s(uv, vv) := by simp [books, hbv, Book.spine]
  have huv : uv ≠ vv := fun h => (List.nodup_cons.mp hvv).1 (by simp [h])
  have hspineN : s(uv, vv) ∈ c.newEdges := hsp_v ▸ TwoLayer.book_spine_mem c hQ v
  obtain ⟨huzOldRem, hvzOldRem⟩ :=
    third_vertex_spokes_oldRemaining c huv huz hvz hspineN hZ
  have huzOld : s(uv, z) ∈ c.old := (mem_sdiff.mp huzOldRem).1
  have hvzOld : s(vv, z) ∈ c.old := (mem_sdiff.mp hvzOldRem).1
  have huvNotOld : s(uv, vv) ∉ c.old := (mem_sdiff.mp hspineN).2

  obtain ⟨k, hk⟩ := Arborescence.mem_basin.mp hvBasin
  obtain ⟨idx, hidx0, hidxLast, hidxInj, _, hidxStep⟩ :=
    Arborescence.exists_chain_from_sink hk (helperNext_eq_none_of_roots c hQ hr₀)

  obtain ⟨e₀, he₀op, he₀rem, he₀notN⟩ := mem_oppositeBooks.mp hr₀
  have he₀R : e₀ ∈ c.remainingEdges \ c.old := c.remaining_sdiff_oldRemaining ▸ he₀rem

  let oppEdge : Fin (k + 1) → Sym2 V := fun s =>
    if hs : s.val = 0 then e₀
    else (books (idx ⟨s.val - 1, by omega⟩)).spine

  have hopp_spec (s : Fin (k + 1)) :
      (books (idx s)).opposite = some (oppEdge s) ∧
      oppEdge s ∈ c.remainingEdges \ c.old ∧
      (s.val = 0 → oppEdge s ∉ c.newEdges) ∧
      (∀ t : Fin k, s = t.succ → oppEdge s = (books (idx t.castSucc)).spine) := by
    refine Fin.cases ?_ ?_ s
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [oppEdge, hidx0] using he₀op
      · simpa [oppEdge] using he₀R
      · intro _; simpa [oppEdge] using he₀notN
      · intro t ht; exact (Fin.succ_ne_zero t ht.symm).elim
    · intro t
      have hval : (t.succ).val ≠ 0 := Nat.succ_ne_zero t.val
      have hop := (helperNext_eq_some_iff c hQ).mp (hidxStep t)
      have hspT : (books (idx t.castSucc)).spine ∈ c.remainingEdges \ c.old := by
        have hN := TwoLayer.book_spine_mem c hQ (idx t.castSucc)
        exact mem_sdiff.mpr ⟨c.newEdges_subset_remaining hN, (mem_sdiff.mp hN).2⟩
      have heqOpp : oppEdge t.succ = (books (idx t.castSucc)).spine := by
        simp [oppEdge]
        rfl
      refine ⟨heqOpp ▸ hop, heqOpp ▸ hspT, fun h0 => (hval h0).elim, ?_⟩
      intro t' ht'
      cases Fin.succ_inj.mp ht'
      exact heqOpp

  have hopp_inj : Function.Injective oppEdge := by
    intro s₁ s₂
    refine Fin.cases ?_ ?_ s₁ <;> refine Fin.cases ?_ ?_ s₂
    · intro _; rfl
    · intro t₂ heq
      have h0 := (hopp_spec 0).2.2.1 rfl
      have h1 : oppEdge t₂.succ ∈ c.newEdges := by
        rw [(hopp_spec t₂.succ).2.2.2 t₂ rfl]
        exact TwoLayer.book_spine_mem c hQ _
      exact (h0 (heq ▸ h1)).elim
    · intro t₁ heq
      have h0 := (hopp_spec 0).2.2.1 rfl
      have h1 : oppEdge t₁.succ ∈ c.newEdges := by
        rw [(hopp_spec t₁.succ).2.2.2 t₁ rfl]
        exact TwoLayer.book_spine_mem c hQ _
      exact (h0 (heq.symm ▸ h1)).elim
    · intro t₁ t₂ heq
      rw [(hopp_spec t₁.succ).2.2.2 t₁ rfl, (hopp_spec t₂.succ).2.2.2 t₂ rfl] at heq
      have hcastEq := hidxInj (spine_injective c hQ heq)
      exact congrArg Fin.succ (Fin.ext (by simpa using congrArg Fin.val hcastEq))

  have hopp_ne_v (s : Fin (k + 1)) : oppEdge s ≠ s(uv, vv) := by
    refine Fin.cases ?_ ?_ s
    · intro heq
      exact (hopp_spec 0).2.2.1 rfl (heq ▸ hspineN)
    · intro t heq
      rw [(hopp_spec t.succ).2.2.2 t rfl, ← hsp_v, ← hidxLast] at heq
      have hcastEq := hidxInj (spine_injective c hQ heq)
      have hval := congrArg Fin.val hcastEq
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      exact Nat.ne_of_lt t.isLt hval

  -- Choose ε_s : Bool at each depth s so that Z is disjoint from (books (idx s)).cand ε_s
  have hex_eps (s : Fin (k + 1)) :
      ∃ ε : Bool, Disjoint (triangleEdges uv vv z) ((books (idx s)).cand ε) := by
    obtain ⟨hopS, heS, _, _⟩ := hopp_spec s
    obtain ⟨us, vs, xs, ys, hvs, hbs, hsps, hexys⟩ := Book.exists_double_of_opposite hopS
    have hnot : ¬ (s(uv, vv) = s(us, vs) ∧ (z = xs ∨ z = ys)) := by
      rintro ⟨hspEq, hzxy⟩
      have hv_eq_s : idx (Fin.last k) = idx s := by
        apply spine_injective c hQ
        change (books (idx (Fin.last k))).spine = (books (idx s)).spine
        rw [hidxLast, hsp_v, hsps, hspEq]
      have hsLast : s = Fin.last k := (hidxInj hv_eq_s).symm
      subst hsLast
      rw [hidxLast] at hbs
      have hdEq : Book.double uv vv xv yv hvv = Book.double us vs xs ys hvs :=
        hbv.symm.trans hbs
      injection hdEq with _ _ hxx hyy
      rcases hzxy with rfl | rfl
      · exact hxz hxx.symm
      · exact hyz hyy.symm
    have hspokes := exists_disjoint_spokes hvs hnot
    have hoppNotOld : s(xs, ys) ∉ c.old := hexys ▸ (mem_sdiff.mp heS).2
    have hneOpp : s(uv, vv) ≠ s(xs, ys) := fun h => hopp_ne_v s (hexys.trans h.symm)
    rcases hspokes with hd0 | hd1
    · refine ⟨false, ?_⟩
      simp only [hbs, Book.cand, Bool.false_eq_true, ↓reduceIte]
      apply disjoint_left.mpr
      intro e heZ heC
      have heC' : e = s(xs, ys) ∨ e ∈ ({s(us, xs), s(us, ys)} : Finset (Sym2 V)) := by
        rcases mem_triangleEdges.mp heC with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp [Sym2.eq_swap])
        · exact Or.inr (by simp [Sym2.eq_swap])
      rcases mem_triangleEdges.mp heZ with rfl | rfl | rfl
      · rcases heC' with heq | heSp
        · exact hneOpp heq
        · have heOld := (cand_properties c hQ hopS heS false).2.2
          have : s(uv, vv) ∈ (books (idx s)).cand false \ {oppEdge s} := by
            simp only [hbs, Book.cand, Bool.false_eq_true, ↓reduceIte, hexys,
              mem_sdiff, mem_triangleEdges, mem_singleton]
            refine ⟨?_, hneOpp⟩
            simp only [mem_insert, mem_singleton] at heSp
            rcases heSp with h | h <;> simp [h, Sym2.eq_swap]
          exact huvNotOld (mem_inter.mp (heOld this)).2
      · rcases heC' with heq | heSp
        · exact hoppNotOld (heq ▸ huzOld)
        · exact disjoint_left.mp hd0 (by simp) heSp
      · rcases heC' with heq | heSp
        · exact hoppNotOld (heq ▸ hvzOld)
        · exact disjoint_left.mp hd0 (by simp) heSp
    · refine ⟨true, ?_⟩
      simp only [hbs, Book.cand, ↓reduceIte]
      apply disjoint_left.mpr
      intro e heZ heC
      have heC' : e = s(xs, ys) ∨ e ∈ ({s(vs, xs), s(vs, ys)} : Finset (Sym2 V)) := by
        rcases mem_triangleEdges.mp heC with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp [Sym2.eq_swap])
        · exact Or.inr (by simp [Sym2.eq_swap])
      rcases mem_triangleEdges.mp heZ with rfl | rfl | rfl
      · rcases heC' with heq | heSp
        · exact hneOpp heq
        · have heOld := (cand_properties c hQ hopS heS true).2.2
          have : s(uv, vv) ∈ (books (idx s)).cand true \ {oppEdge s} := by
            simp only [hbs, Book.cand, ↓reduceIte, hexys,
              mem_sdiff, mem_triangleEdges, mem_singleton]
            refine ⟨?_, hneOpp⟩
            simp only [mem_insert, mem_singleton] at heSp
            rcases heSp with h | h <;> simp [h, Sym2.eq_swap]
          exact huvNotOld (mem_inter.mp (heOld this)).2
      · rcases heC' with heq | heSp
        · exact hoppNotOld (heq ▸ huzOld)
        · exact disjoint_left.mp hd1 (by simp) heSp
      · rcases heC' with heq | heSp
        · exact hoppNotOld (heq ▸ hvzOld)
        · exact disjoint_left.mp hd1 (by simp) heSp

  choose eps heps using hex_eps
  let candF : Fin (k + 1) → Finset (Sym2 V) := fun s => (books (idx s)).cand (eps s)

  have hcand_F2 (s : Fin (k + 1)) : candF s ∈ F₂ :=
    (cand_properties c hQ (hopp_spec s).1 (hopp_spec s).2.1 (eps s)).1
  have hcand_ne (s : Fin (k + 1)) : (candF s).Nonempty :=
    (cand_properties c hQ (hopp_spec s).1 (hopp_spec s).2.1 (eps s)).2.1

  have hcand_disj : Pairwise (fun s₁ s₂ => Disjoint (candF s₁) (candF s₂)) := by
    intro s₁ s₂ hne
    apply disjoint_left.mpr
    intro e he₁ he₂
    have hc₁ := (cand_properties c hQ (hopp_spec s₁).1 (hopp_spec s₁).2.1 (eps s₁)).2.2
    have hc₂ := (cand_properties c hQ (hopp_spec s₂).1 (hopp_spec s₂).2.1 (eps s₂)).2.2
    by_cases heOpp₁ : e = oppEdge s₁
    · subst heOpp₁
      have hnotOld₁ : oppEdge s₁ ∉ c.old := (mem_sdiff.mp (hopp_spec s₁).2.1).2
      have heOpp₂ : oppEdge s₁ = oppEdge s₂ := by
        by_contra hne2
        exact hnotOld₁ (mem_inter.mp (hc₂ (mem_sdiff.mpr ⟨he₂, mem_singleton.not.mpr hne2⟩))).2
      exact hne (hopp_inj heOpp₂)
    · have hSup₁ := hc₁ (mem_sdiff.mpr ⟨he₁, mem_singleton.not.mpr heOpp₁⟩)
      by_cases heOpp₂ : e = oppEdge s₂
      · subst heOpp₂
        exact (mem_sdiff.mp (hopp_spec s₂).2.1).2 (mem_inter.mp hSup₁).2
      · have hSup₂ := hc₂ (mem_sdiff.mpr ⟨he₂, mem_singleton.not.mpr heOpp₂⟩)
        exact disjoint_left.mp (TwoLayer.books_disjoint c hQ (fun h => hne (hidxInj h)))
          (mem_inter.mp hSup₁).1 (mem_inter.mp hSup₂).1

  let chainIdx : Finset {T // T ∈ c.typeTwo} := univ.image idx
  let extIdx : Finset {T // T ∈ c.typeTwo} := univ \ chainIdx

  have hcand_ext_disj (s : Fin (k + 1)) {j : {T // T ∈ c.typeTwo}} (hj : j ∈ extIdx) :
      Disjoint (candF s) (support (books j).pages) := by
    have hjNot : j ∉ chainIdx := (mem_sdiff.mp hj).2
    have hjNeIdx : idx s ≠ j := fun h => hjNot (mem_image.mpr ⟨s, mem_univ _, h⟩)
    have hcS := (cand_properties c hQ (hopp_spec s).1 (hopp_spec s).2.1 (eps s)).2.2
    apply disjoint_left.mpr
    intro e heC heSupJ
    by_cases heOpp : e = oppEdge s
    · subst heOpp
      have hnotOld : oppEdge s ∉ c.old := (mem_sdiff.mp (hopp_spec s).2.1).2
      have hspJ := support_book_not_old_eq_spine c hQ heSupJ hnotOld
      revert hspJ
      refine Fin.cases ?_ ?_ s
      · intro hspJ0
        exact (hopp_spec 0).2.2.1 rfl (hspJ0 ▸ TwoLayer.book_spine_mem c hQ j)
      · intro t hspJt
        rw [(hopp_spec t.succ).2.2.2 t rfl] at hspJt
        have hjEq := spine_injective c hQ hspJt.symm
        exact hjNot (mem_image.mpr ⟨t.castSucc, mem_univ _, hjEq.symm⟩)
    · have hSupS := (mem_inter.mp (hcS (mem_sdiff.mpr ⟨heC, mem_singleton.not.mpr heOpp⟩))).1
      exact disjoint_left.mp (TwoLayer.books_disjoint c hQ hjNeIdx) hSupS heSupJ

  -- Maximality of c.typeTwo in F₂ forces Z to meet all pages of some external book j ∈ extIdx
  have hex_j : ∃ j ∈ extIdx, ∀ U ∈ (books j).pages, ¬ Disjoint (triangleEdges uv vv z) U := by
    by_contra hnone
    push Not at hnone
    choose f hf_mem hf_disj using fun j : {x // x ∈ extIdx} => hnone j.val j.property
    let P_chain : Finset (Finset (Sym2 V)) := univ.image candF
    let P_ext : Finset (Finset (Sym2 V)) := univ.image f
    have hcandInj : Function.Injective candF := by
      intro s₁ s₂ heq
      by_contra hne
      obtain ⟨e, he⟩ := hcand_ne s₁
      exact disjoint_left.mp (hcand_disj hne) he (heq ▸ he)
    have hf_F2 (j : {x // x ∈ extIdx}) : f j ∈ F₂ := by
      have hm := hf_mem j
      rw [TwoLayer.book_pages] at hm
      exact TwoLayer.pages_subset c hQ j.val hm
    have hf_ne (j : {x // x ∈ extIdx}) : (f j).Nonempty :=
      trianglesOn_nonempty (typeFamily_subset _ _ _ (hf_F2 j))
    have hf_pair_disj : Pairwise (fun j₁ j₂ : {x // x ∈ extIdx} => Disjoint (f j₁) (f j₂)) := by
      intro j₁ j₂ hne
      have hvne : j₁.val ≠ j₂.val := fun h => hne (Subtype.ext h)
      exact (TwoLayer.books_disjoint c hQ hvne).mono
        (Books.page_subset_support (hf_mem j₁)) (Books.page_subset_support (hf_mem j₂))
    have hfInj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      obtain ⟨e, he⟩ := hf_ne j₁
      exact disjoint_left.mp (hf_pair_disj hne) he (heq ▸ he)
    have hpack_chain : IsPacking F₂ P_chain := by
      refine ⟨?_, ?_⟩
      · intro T hT
        obtain ⟨s, _, rfl⟩ := mem_image.mp hT
        exact hcand_F2 s
      · intro T hT U hU hne
        obtain ⟨s₁, _, rfl⟩ := mem_image.mp hT
        obtain ⟨s₂, _, rfl⟩ := mem_image.mp hU
        exact hcand_disj (fun h => hne (congrArg candF h))
    have hpack_ext : IsPacking F₂ P_ext := by
      refine ⟨?_, ?_⟩
      · intro T hT
        obtain ⟨j, _, rfl⟩ := mem_image.mp hT
        exact hf_F2 j
      · intro T hT U hU hne
        obtain ⟨j₁, _, rfl⟩ := mem_image.mp hT
        obtain ⟨j₂, _, rfl⟩ := mem_image.mp hU
        exact hf_pair_disj (fun h => hne (congrArg f h))
    have hd_chain_ext : Disjoint (support P_chain) (support P_ext) := by
      apply disjoint_left.mpr
      intro e he1 he2
      obtain ⟨T1, hT1, heT1⟩ := mem_support.mp he1
      obtain ⟨s, _, rfl⟩ := mem_image.mp hT1
      obtain ⟨T2, hT2, heT2⟩ := mem_support.mp he2
      obtain ⟨j, _, rfl⟩ := mem_image.mp hT2
      exact disjoint_left.mp (hcand_ext_disj s j.property) heT1
        (mem_support.mpr ⟨f j, hf_mem j, heT2⟩)
    have hpack_union : IsPacking F₂ (P_chain ∪ P_ext) :=
      hpack_chain.union hpack_ext hd_chain_ext
    have hd_Z : Disjoint (triangleEdges uv vv z) (support (P_chain ∪ P_ext)) := by
      apply disjoint_left.mpr
      intro e heZ heSup
      obtain ⟨T, hT, heT⟩ := mem_support.mp heSup
      rcases mem_union.mp hT with hTc | hTe
      · obtain ⟨s, _, rfl⟩ := mem_image.mp hTc
        exact disjoint_left.mp (heps s) heZ heT
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hTe
        exact disjoint_left.mp (hf_disj j) heZ heT
    have hpack_all : IsPacking F₂ (insert (triangleEdges uv vv z) (P_chain ∪ P_ext)) :=
      packing_insert hpack_union hZ hd_Z
    have hZ_notMem : triangleEdges uv vv z ∉ P_chain ∪ P_ext := by
      intro hm
      exact disjoint_left.mp hd_Z (by simp : s(uv, vv) ∈ triangleEdges uv vv z)
        (mem_support.mpr ⟨_, hm, by simp⟩)
    have hdisj_sets : Disjoint P_chain P_ext :=
      disjoint_of_support_disjoint
        (fun T hT => by obtain ⟨s, _, rfl⟩ := mem_image.mp hT; exact hcand_ne s)
        hd_chain_ext
    have hcard_chain : P_chain.card = k + 1 := by
      rw [card_image_of_injective _ hcandInj, card_univ, Fintype.card_fin]
    have hcard_chainIdx : chainIdx.card = k + 1 := by
      rw [card_image_of_injective _ hidxInj, card_univ, Fintype.card_fin]
    have hcard_ext : P_ext.card = extIdx.card := by
      rw [card_image_of_injective _ hfInj, card_univ, Fintype.card_coe]
    have hcard_split : extIdx.card + chainIdx.card = c.typeTwo.card := by
      have hs := card_sdiff_add_card_eq_card (subset_univ chainIdx)
      simpa [extIdx, Fintype.card_coe] using hs
    have hcard_all : (insert (triangleEdges uv vv z) (P_chain ∪ P_ext)).card =
        c.typeTwo.card + 1 := by
      rw [card_insert_of_notMem hZ_notMem, card_union_of_disjoint hdisj_sets,
        hcard_chain, hcard_ext]
      omega
    have hle := c.typeTwo_maximum.2 _ hpack_all
    omega

  obtain ⟨j, hjExt, hjMeet⟩ := hex_j
  have hjNotChain : j ∉ chainIdx := (mem_sdiff.mp hjExt).2
  have hjNeV : j ≠ v := fun h =>
    hjNotChain (mem_image.mpr ⟨Fin.last k, mem_univ _, hidxLast.trans h.symm⟩)
  have hsp_ne : (books j).spine ≠ s(uv, vv) := by
    rw [← hsp_v]
    exact fun h => hjNeV (spine_injective c hQ h)
  have hsp_j_notMem : (books j).spine ∉ triangleEdges uv vv z := by
    intro hm
    have hspN := TwoLayer.book_spine_mem c hQ j
    have hspNotOld : (books j).spine ∉ c.old := (mem_sdiff.mp hspN).2
    rcases mem_triangleEdges.mp hm with h | h | h
    · exact hsp_ne h
    · exact hspNotOld (h ▸ huzOld)
    · exact hspNotOld (h ▸ hvzOld)

  have hZtri : IsTriangle (triangleEdges uv vv z) :=
    isTriangle_triangleEdges huv huz hvz

  generalize hbj : books j = bj at hjMeet hsp_j_notMem
  cases bj with
  | single uj vj xj hvj =>
    exfalso
    have hc1 : (books j).pages.card = 1 := by simp [books, hbj, Book.pages]
    have hUmem : triangleEdges uj vj xj ∈ (books j).pages := by simp [books, hbj, Book.pages]
    obtain ⟨e, heZ, heU⟩ :=
      not_disjoint_iff.mp (hjMeet (triangleEdges uj vj xj) (by simp [Book.pages]))
    have heNotSp : e ≠ (TwoLayer.book c hQ j).spine := by
      intro h
      have h' : e = (Book.single uj vj xj hvj).spine := by
        simpa [books, hbj] using h
      exact hsp_j_notMem (h' ▸ heZ)
    have heOldRem := TwoLayer.book_blue_old c hQ j hUmem
      (mem_sdiff.mpr ⟨heU, mem_singleton.not.mpr heNotSp⟩)
    have heW := TwoLayer.book_single_fixedOld c hQ j hc1 _ hUmem
      (mem_inter.mpr ⟨heU, heOldRem⟩)
    rcases mem_triangleEdges.mp heZ with rfl | rfl | rfl
    · exact huvNotOld (mem_sdiff.mp heOldRem).1
    · exact huzW heW
    · exact hvzW heW
  | triple uj vj xj yj zj hvj =>
    have hc3 : (books j).pages.card = 3 := by
      have hp := (books j).pages_card
      simpa [books, hbj, Book.pageCount] using hp
    have hle2 : (books j).pages.card ≤ 2 := by
      rw [TwoLayer.book_pages]
      exact TwoLayer.pages_card_le_two c hQ j
    omega
  | double uj vj xj yj hvj =>
    have hndJ : uj ≠ vj ∧ uj ≠ xj ∧ uj ≠ yj ∧ vj ≠ xj ∧ vj ≠ yj ∧ xj ≠ yj := by
      simpa [List.nodup_cons, and_assoc] using hvj
    rcases hndJ with ⟨huvJ, huxJ, huyJ, hvxJ, hvyJ, hxyJ⟩
    have hspJ : (TwoLayer.book c hQ j).spine = s(uj, vj) := by
      simpa [books, Book.spine] using congrArg Book.spine hbj
    have hpxJ : triangleEdges uj vj xj ∈ (TwoLayer.book c hQ j).pages := by
      simp [books, hbj, Book.pages]
    have hpyJ : triangleEdges uj vj yj ∈ (TwoLayer.book c hQ j).pages := by
      simp [books, hbj, Book.pages]
    have huxJO : s(uj, xj) ∈ c.old :=
      (mem_sdiff.mp (TwoLayer.book_blue_old c hQ j hpxJ (by simp [hspJ, hvxJ.symm, huvJ]))).1
    have hvxJO : s(vj, xj) ∈ c.old :=
      (mem_sdiff.mp (TwoLayer.book_blue_old c hQ j hpxJ (by simp [hspJ, huxJ.symm, huvJ.symm]))).1
    have huyJO : s(uj, yj) ∈ c.old :=
      (mem_sdiff.mp (TwoLayer.book_blue_old c hQ j hpyJ (by simp [hspJ, hvyJ.symm, huvJ]))).1
    have hvyJO : s(vj, yj) ∈ c.old :=
      (mem_sdiff.mp (TwoLayer.book_blue_old c hQ j hpyJ (by simp [hspJ, huyJ.symm, huvJ.symm]))).1

    have hmX : (triangleEdges uv vv z ∩ triangleEdges uj vj xj).Nonempty := by
      obtain ⟨e, h1, h2⟩ :=
        not_disjoint_iff.mp (hjMeet (triangleEdges uj vj xj) (by simp [Book.pages]))
      exact ⟨e, mem_inter.mpr ⟨h1, h2⟩⟩
    have hmY : (triangleEdges uv vv z ∩ triangleEdges uj vj yj).Nonempty := by
      obtain ⟨e, h1, h2⟩ :=
        not_disjoint_iff.mp (hjMeet (triangleEdges uj vj yj) (by simp [Book.pages]))
      exact ⟨e, mem_inter.mpr ⟨h1, h2⟩⟩
    have hnotSpJ : s(uj, vj) ∉ triangleEdges uv vv z := by
      simpa [Book.spine] using hsp_j_notMem

    have hshape := two_page_triangle hZtri hvj hnotSpJ hmX hmY
    have huv_eq_xy : s(uv, vv) = s(xj, yj) := by
      have huvMem : s(uv, vv) ∈ triangleEdges uv vv z := by simp
      rcases hshape with hEq | hEq <;> rw [hEq] at huvMem <;>
        rcases mem_triangleEdges.mp huvMem with h | h | h
      · exact (huvNotOld (h ▸ huxJO)).elim
      · exact (huvNotOld (h ▸ huyJO)).elim
      · exact h
      · exact (huvNotOld (h ▸ hvxJO)).elim
      · exact (huvNotOld (h ▸ hvyJO)).elim
      · exact h

    have hop_jv : (books j).opposite = some (books v).spine := by
      simp [books, hbj, Book.opposite, hsp_v, huv_eq_xy]
    have hjChild : j ∈ Arborescence.childrenOf (helperNext c hQ) v :=
      Arborescence.mem_childrenOf.mpr ((helperNext_eq_some_iff c hQ).mpr hop_jv)

    have hzNotXY : z ∉ s(xj, yj) := by
      rw [← huv_eq_xy, Sym2.mem_iff]
      rintro (rfl | rfl)
      · exact huz rfl
      · exact hvz rfl

    have hzSpine : z ∈ (books j).spine := by
      rw [hspJ, Sym2.mem_iff]
      have huzMem : s(uv, z) ∈ triangleEdges uv vv z := by simp
      rcases hshape with hEq | hEq <;> rw [hEq] at huzMem <;>
        rcases mem_triangleEdges.mp huzMem with h | h | h
      · have hzMem : z ∈ s(uj, xj) := h ▸ Sym2.mem_mk_right uv z
        rcases Sym2.mem_iff.mp hzMem with rfl | rfl
        · exact Or.inl rfl
        · exact (hzNotXY (by simp)).elim
      · have hzMem : z ∈ s(uj, yj) := h ▸ Sym2.mem_mk_right uv z
        rcases Sym2.mem_iff.mp hzMem with rfl | rfl
        · exact Or.inl rfl
        · exact (hzNotXY (by simp)).elim
      · exact (hzNotXY (h ▸ Sym2.mem_mk_right uv z)).elim
      · have hzMem : z ∈ s(vj, xj) := h ▸ Sym2.mem_mk_right uv z
        rcases Sym2.mem_iff.mp hzMem with rfl | rfl
        · exact Or.inr rfl
        · exact (hzNotXY (by simp)).elim
      · have hzMem : z ∈ s(vj, yj) := h ▸ Sym2.mem_mk_right uv z
        rcases Sym2.mem_iff.mp hzMem with rfl | rfl
        · exact Or.inr rfl
        · exact (hzNotXY (by simp)).elim
      · exact (hzNotXY (h ▸ Sym2.mem_mk_right uv z)).elim

    exact ⟨j, hjChild, hzSpine⟩

/-- Every node `v ∈ basin r₀` (`r₀ ∈ helperRoots`) has spine addition probability at most
`1/2 - (1/8) * (1/4)^(|childrenOf v|)`. -/
theorem spine_prob_le_in_basin {r₀ v : {T // T ∈ c.typeTwo}}
    (hr₀ : r₀ ∈ helperRoots c hQ)
    (hvBasin : v ∈ Arborescence.basin (helperNext c hQ) r₀) :
    bitAverage (fun χ : V → Bool =>
      if (TwoLayer.book c hQ v).spine ∈
        cutAddedEdges c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ
      then (1 : ℚ) else 0) ≤
    1 / 2 - (1 / 8 : ℚ) *
      (1 / 4 : ℚ) ^ (Arborescence.childrenOf (helperNext c hQ) v).card := by
  classical
  obtain ⟨k, hk⟩ := Arborescence.mem_basin.mp hvBasin
  have hexOpp : ∃ e, (TwoLayer.book c hQ v).opposite = some e := by
    cases k with
    | zero =>
      simp only [Arborescence.reachIn, Option.some.injEq] at hk
      subst hk
      obtain ⟨e, hop, _, _⟩ := mem_oppositeBooks.mp hr₀
      exact ⟨e, hop⟩
    | succ m =>
      cases hnv : helperNext c hQ v with
      | none => simp [Arborescence.reachIn, hnv] at hk
      | some u =>
        exact ⟨_, (helperNext_eq_some_iff c hQ).mp hnv⟩
  obtain ⟨e_opp, hop_v⟩ := hexOpp
  obtain ⟨uv, vv, xv, yv, hvv, hbv, hsp_v, _⟩ := Book.exists_double_of_opposite hop_v
  have huv : uv ≠ vv := fun h => (List.nodup_cons.mp hvv).1 (by simp [h])

  let Sv : Finset V := univ.filter (fun z =>
    uv ≠ z ∧ vv ≠ z ∧
    triangleEdges uv vv z ∈ typeFamily c.remainingEdges c.old 2 ∧
    s(uv, z) ∉ TwoLayer.fixedOld c Q ∧
    s(vv, z) ∉ TwoLayer.fixedOld c Q)

  have huSv : uv ∉ Sv := by simp [Sv]
  have hvSv : vv ∉ Sv := by simp [Sv]

  -- Bound |Sv| ≤ 2 + 2 * indeg(v)
  let children := Arborescence.childrenOf (helperNext c hQ) v
  have hSv_sub :
      Sv ⊆ ({xv, yv} : Finset V) ∪
        children.biUnion (fun j => edgeVerts (TwoLayer.book c hQ j).spine) := by
    intro z hz
    obtain ⟨_, ⟨huz, hvz, hZ, huzW, hvzW⟩⟩ := mem_filter.mp hz
    by_cases hxy : z ∈ ({xv, yv} : Finset V)
    · exact mem_union_left _ hxy
    · simp only [mem_insert, mem_singleton, not_or] at hxy
      obtain ⟨j, hjC, hzSp⟩ := basin_third_vertex_child c hQ hr₀ hvBasin hbv
        huz hvz hxy.1 hxy.2 hZ huzW hvzW
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hjC, mem_edgeVerts.mpr hzSp⟩)

  have hSv_card : Sv.card ≤ 2 + 2 * children.card := by
    have hc1 := card_le_card hSv_sub
    have hc2 := card_union_le ({xv, yv} : Finset V)
      (children.biUnion (fun j => edgeVerts (TwoLayer.book c hQ j).spine))
    have hcxy : ({xv, yv} : Finset V).card ≤ 2 := card_le_two
    have hcbi : (children.biUnion (fun j => edgeVerts (TwoLayer.book c hQ j).spine)).card ≤
        2 * children.card := by
      calc
        (children.biUnion (fun j => edgeVerts (TwoLayer.book c hQ j).spine)).card ≤
            ∑ j ∈ children, (edgeVerts (TwoLayer.book c hQ j).spine).card := card_biUnion_le
        _ ≤ ∑ _j ∈ children, 2 := sum_le_sum (fun j _ => card_edgeVerts_le_two _)
        _ = 2 * children.card := by simp [Nat.mul_comm]
    omega

  -- Pointwise implication: spine ∈ cutAddedEdges → spineEvent uv vv Sv χ
  have hpoint (χ : V → Bool) :
      (if (TwoLayer.book c hQ v).spine ∈
        cutAddedEdges c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ
      then (1 : ℚ) else 0) ≤
      (if spineEvent uv vv Sv χ then (1 : ℚ) else 0) := by
    by_cases hAdd : (TwoLayer.book c hQ v).spine ∈
        cutAddedEdges c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ
    · have hNC := cutAddedEdges_noncrossing
        (fun _ hT => c.remaining_oldRemaining_ge_two hT) χ hAdd
      rw [hsp_v] at hAdd hNC
      have hsame : χ uv = χ vv := (noncrossingEdge_pair χ uv vv).mp hNC
      obtain ⟨Z, hZres, heZnew⟩ := mem_cutAddedEdges.mp hAdd
      obtain ⟨hZtriOn, hZdisj⟩ := mem_residual.mp hZres
      have hZtype : Z ∈ typeFamily c.remainingEdges c.old 2 := by
        rw [← c.typeFamily_oldRemaining 2]
        exact new_edge_forces_typeTwo hZtriOn (c.remaining_oldRemaining_ge_two hZtriOn) heZnew
      obtain ⟨z, huz, hvz, rfl⟩ :=
        (mem_trianglesOn.mp hZtriOn).1.exists_third_of_mem (mem_sdiff.mp heZnew).1
      have huzW : s(uv, z) ∉ TwoLayer.fixedOld c Q := fun hw =>
        disjoint_left.mp hZdisj (by simp) (mem_union_left _ hw)
      have hvzW : s(vv, z) ∉ TwoLayer.fixedOld c Q := fun hw =>
        disjoint_left.mp hZdisj (by simp) (mem_union_left _ hw)
      have hzSv : z ∈ Sv := mem_filter.mpr ⟨mem_univ z, huz, hvz, hZtype, huzW, hvzW⟩
      have hspineN : s(uv, vv) ∈ c.newEdges := hsp_v ▸ TwoLayer.book_spine_mem c hQ v
      obtain ⟨huzOldRem, _⟩ := third_vertex_spokes_oldRemaining c huv huz hvz hspineN hZtype
      have hzDiff : χ z ≠ χ uv := by
        intro heq
        have hnc_uz : noncrossingEdge χ s(uv, z) :=
          (noncrossingEdge_pair χ uv z).mpr heq.symm
        exact disjoint_left.mp hZdisj (by simp : s(uv, z) ∈ triangleEdges uv vv z)
          (mem_union_right _ (mem_filter.mpr ⟨huzOldRem, hnc_uz⟩))
      have hspEv : spineEvent uv vv Sv χ := ⟨hsame, z, hzSv, hzDiff⟩
      rw [hsp_v]
      simp [hAdd, hspEv]
    · simp [hAdd]; split_ifs <;> norm_num

  have havg_le : bitAverage (fun χ : V → Bool =>
      if (TwoLayer.book c hQ v).spine ∈
        cutAddedEdges c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ
      then (1 : ℚ) else 0) ≤
      bitAverage (fun χ : V → Bool => if spineEvent uv vv Sv χ then (1 : ℚ) else 0) :=
    finiteAverage_mono _ _ hpoint
  rw [spineEvent_average uv vv Sv huv huSv hvSv] at havg_le
  have hpow_le : (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ children.card ≤
      (1 / 2 : ℚ) ^ (Sv.card + 1) := by
    have hexp : Sv.card + 1 ≤ 2 * children.card + 3 := by omega
    have hp := pow_le_pow_of_le_one (a := (1 / 2 : ℚ)) (by norm_num) (by norm_num) hexp
    have heq : (1 / 2 : ℚ) ^ (2 * children.card + 3) =
        (1 / 8 : ℚ) * (1 / 4 : ℚ) ^ children.card := by
      rw [pow_add, pow_mul]
      ring
    linarith
  linarith

include hQ in
/-- Average-cost upper bound for the helper-arborescence random cut in `G'`, exposed so both
the standard bound and the strict constant-coloring corollary share the exact same computation. -/
theorem remaining_helper_random_cover_avg_le :
    4 * bitAverage (fun χ : V → Bool =>
      ((cutCover c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ).card : ℚ)) ≤
      2 * (c.oldRemaining.card : ℚ) + 2 * ((TwoLayer.fixedOld c Q).card : ℚ) +
        2 * (c.typeTwo.card : ℚ) + ((helperRoots c hQ).card : ℚ) := by
  classical
  let A' := c.remainingEdges
  let O' := c.oldRemaining
  let N := c.newEdges
  let W := TwoLayer.fixedOld c Q
  let books := TwoLayer.book c hQ
  let roots := helperRoots c hQ

  have hNO : Disjoint N O' := c.newEdges_disjoint_old.mono_right sdiff_subset
  have hW : W ⊆ O' := TwoLayer.fixedOld_subset c
  have hOdiag : ∀ e ∈ O', ¬ e.IsDiag := fun _ he => c.old_not_diag (mem_sdiff.mp he).1
  have hchoice : Books.EveryChoiceMeets (typeFamily A' O' 2) (fun p => (books p).pages) := by
    rw [c.typeFamily_oldRemaining]
    exact TwoLayer.books_everyChoiceMeets c hQ

  let prob : {T // T ∈ c.typeTwo} → ℚ := fun i =>
    bitAverage (fun χ : V → Bool =>
      if (books i).spine ∈ cutAddedEdges A' W O' χ then (1 : ℚ) else 0)

  have hprob_half (i : {T // T ∈ c.typeTwo}) : prob i ≤ 1 / 2 := by
    have hpt (χ : V → Bool) :
        (if (books i).spine ∈ cutAddedEdges A' W O' χ then (1 : ℚ) else 0) ≤
        (if noncrossingEdge χ (books i).spine then (1 : ℚ) else 0) := by
      by_cases hAdd : (books i).spine ∈ cutAddedEdges A' W O' χ
      · have hNC := cutAddedEdges_noncrossing
          (fun _ hT => c.remaining_oldRemaining_ge_two hT) χ hAdd
        simp [hAdd, hNC]
      · simp [hAdd]; split_ifs <;> norm_num
    calc
      prob i ≤ bitAverage (fun χ => if noncrossingEdge χ (books i).spine then (1 : ℚ) else 0) :=
        finiteAverage_mono _ _ hpt
      _ = 1 / 2 := noncrossingEdge_average _ (c.newEdges_not_diag (TwoLayer.book_spine_mem c hQ i))

  have hprob_sum : ∑ i : {T // T ∈ c.typeTwo}, prob i ≤
      (1 / 2 : ℚ) * c.typeTwo.card - (1 / 8 : ℚ) * roots.card := by
    simpa only [Fintype.card_coe] using
      Arborescence.global_prob_sum_le
        (fun r hr => helperNext_eq_none_of_roots c hQ hr)
        prob hprob_half
        (fun r hr v hv => spine_prob_le_in_basin c hQ hr hv)

  have hinN (χ : V → Bool) :
      (cutAddedEdges A' W O' χ ∩ N).card ≤
        (univ.filter (fun i : {T // T ∈ c.typeTwo} =>
          (books i).spine ∈ cutAddedEdges A' W O' χ)).card := by
    let K := univ.filter (fun i : {T // T ∈ c.typeTwo} =>
      (books i).spine ∈ cutAddedEdges A' W O' χ)
    have hsub : cutAddedEdges A' W O' χ ∩ N ⊆ K.image (fun i => (books i).spine) := by
      intro e he
      obtain ⟨heAdd, heN⟩ := mem_inter.mp he
      obtain ⟨i, rfl⟩ := exists_book_with_spine c hQ heN
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, heAdd⟩, rfl⟩
    exact (card_le_card hsub).trans card_image_le

  have houtN (χ : V → Bool) :
      (cutAddedEdges A' W O' χ \ N).card ≤
        (roots.filter (fun i => (books i).cutEvent χ)).card :=
    card_le_book_events books roots _ χ (fun _ he =>
      cutAddedEdges_book_witness books
        (fun _ hT => c.remaining_oldRemaining_ge_two hT) hNO
        (TwoLayer.book_spine_mem c hQ)
        (fun p _ hU => TwoLayer.book_blue_old c hQ p hU)
        (TwoLayer.book_single_fixedOld c hQ) hchoice χ he)

  have hpoint (χ : V → Bool) :
      ((cutCover A' W O' χ).card : ℚ) ≤
        ((selectedOld W O' χ).card : ℚ) +
        ((univ.filter (fun i : {T // T ∈ c.typeTwo} =>
          (books i).spine ∈ cutAddedEdges A' W O' χ)).card : ℚ) +
        ((roots.filter (fun i => (books i).cutEvent χ)).card : ℚ) := by
    have hsp := cutCover_card_split_le A' W O' N χ
    have h1 := hinN χ
    have h2 := houtN χ
    exact_mod_cast (show (cutCover A' W O' χ).card ≤
      (selectedOld W O' χ).card +
      (univ.filter (fun i : {T // T ∈ c.typeTwo} =>
        (books i).spine ∈ cutAddedEdges A' W O' χ)).card +
      (roots.filter (fun i => (books i).cutEvent χ)).card by omega)

  have havg := finiteAverage_mono _ _ hpoint
  rw [finiteAverage_add, finiteAverage_add] at havg
  change bitAverage _ ≤ bitAverage _ + bitAverage _ + bitAverage _ at havg
  rw [selectedOld_average hW hOdiag] at havg

  have havg_inN :
      bitAverage (fun χ : V → Bool =>
        ((univ.filter (fun i : {T // T ∈ c.typeTwo} =>
          (books i).spine ∈ cutAddedEdges A' W O' χ)).card : ℚ)) =
      ∑ i : {T // T ∈ c.typeTwo}, prob i := by
    unfold bitAverage
    simp_rw [natCast_card_filter]
    exact finiteAverage_sum _

  have hevent := book_events_average_le books roots
  change 4 * bitAverage (fun χ : V → Bool => ((cutCover A' W O' χ).card : ℚ)) ≤
    2 * (O'.card : ℚ) + 2 * (W.card : ℚ) + 2 * (c.typeTwo.card : ℚ) + (roots.card : ℚ)
  linarith

include hQ in
/-- Unrelaxed helper-arborescence random-cover estimate (`+1/4 h_hat`) in the remaining graph `G'`,
prior to relaxing `|B_out| ≤ h`. -/
theorem remaining_helper_random_cover_unrelaxed :
    4 * transversalNumber (trianglesOn c.remainingEdges) + 4 * Q.card ≤
      2 * c.oldRemaining.card + 6 * c.typeTwo.card +
        (helperRoots c hQ).card := by
  have havg := remaining_helper_random_cover_avg_le c hQ
  obtain ⟨χ, hχ⟩ := exists_le_finiteAverage
    (fun χ : V → Bool =>
      ((cutCover c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ).card : ℚ))
  have hcover : (transversalNumber (trianglesOn c.remainingEdges) : ℚ) ≤
      (cutCover c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ).card := by
    exact_mod_cast (cutCover_covers c.remainingEdges (TwoLayer.fixedOld c Q) c.oldRemaining χ).number_le
  have hfour : (4 : ℚ) * transversalNumber (trianglesOn c.remainingEdges) ≤
      2 * (c.oldRemaining.card : ℚ) + 2 * ((TwoLayer.fixedOld c Q).card : ℚ) +
        2 * (c.typeTwo.card : ℚ) + ((helperRoots c hQ).card : ℚ) := by
    change _ ≤ bitAverage _ at hχ
    linarith
  have hfour_nat : 4 * transversalNumber (trianglesOn c.remainingEdges) ≤
      2 * c.oldRemaining.card + 2 * (TwoLayer.fixedOld c Q).card +
        2 * c.typeTwo.card + (helperRoots c hQ).card := by
    exact_mod_cast hfour
  have hWcard := TwoLayer.fixedOld_card c hQ
  omega

include hQ in
/-- Helper-arborescence random-cover estimate (`+1/4 h`) in the remaining graph `G'`. -/
theorem remaining_helper_random_cover :
    4 * transversalNumber (trianglesOn c.remainingEdges) + 4 * Q.card ≤
      2 * c.oldRemaining.card + 6 * c.typeTwo.card +
        (privateRedPages c.specialFamily c.newEdges Q).card := by
  have hunrel := remaining_helper_random_cover_unrelaxed c hQ
  have hpriv : (helperRoots c hQ).card ≤ (privateRedPages c.specialFamily c.newEdges Q).card :=
    TwoLayer.oppositeBooks_card_le_privateRed c hQ
  omega

/-- **Unrelaxed Lemma 1.1 (`helper_arborescence_random_cover_unrelaxed`)**: bound `(4'')`
prior to relaxing `|B_out| ≤ h`:
`4 * τ(G) + 4 * |Q| ≤ 6 * n + 10 * a + 6 * b + |B_out|`. -/
theorem helper_arborescence_random_cover_unrelaxed :
    4 * transversalNumber (trianglesOn edges) + 4 * Q.card ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (helperRoots c hQ).card := by
  have hdelete := transversalNumber_le_add_residual
    (trianglesOn edges) (support c.first) (fun _ hT => trianglesOn_nonempty hT)
  rw [← trianglesOn_sdiff] at hdelete
  have hfirst : (support c.first).card = 3 * c.first.card :=
    c.first_packing.card_support_uniform (fun _ hT => trianglesOn_card (c.first_packing.1 hT))
  have hremaining := remaining_helper_random_cover_unrelaxed c hQ
  have hOld := c.oldRemaining_card
  change transversalNumber (trianglesOn edges) ≤
    (support c.first).card + transversalNumber (trianglesOn c.remainingEdges) at hdelete
  omega

include hQ in
/-- **Lemma 1.1 (`helper_arborescence_random_cover`)**: Helper-Arborescence Coupling bound `(4')`:
`4 * τ(G) + 4 * |Q| ≤ 6 * n + 10 * a + 6 * b + h`. -/
theorem helper_arborescence_random_cover :
    4 * transversalNumber (trianglesOn edges) + 4 * Q.card ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (privateRedPages c.specialFamily c.newEdges Q).card := by
  have hunrel := helper_arborescence_random_cover_unrelaxed c hQ
  have hpriv : (helperRoots c hQ).card ≤ (privateRedPages c.specialFamily c.newEdges Q).card :=
    TwoLayer.oppositeBooks_card_le_privateRed c hQ
  omega

end Coupling

end HelperArborescence

namespace Construction

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)} (c : Construction edges)

/-- **Unrelaxed Lemma 1.1 (`helper_arborescence_random_cover_unrelaxed`)** (`(4'')`) on `(c, r)`:
`4 * transversalNumber (trianglesOn edges) + 4 * r.second.card ≤
  6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
    (HelperArborescence.helperRoots c r.second_maximum.1).card`. -/
theorem helper_arborescence_random_cover_unrelaxed (r : RefinedConstruction c) :
    4 * transversalNumber (trianglesOn edges) + 4 * r.second.card ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (HelperArborescence.helperRoots c r.second_maximum.1).card :=
  HelperArborescence.helper_arborescence_random_cover_unrelaxed c r.second_maximum.1

/-- **Lemma 1.1 (`helper_arborescence_random_cover`)** specialized to `(r : RefinedConstruction c)`:
`4 * transversalNumber (trianglesOn edges) + 4 * r.second.card ≤
  6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
    (privateRedPages c.specialFamily c.newEdges r.second).card`. -/
theorem helper_arborescence_random_cover (r : RefinedConstruction c) :
    4 * transversalNumber (trianglesOn edges) + 4 * r.second.card ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (privateRedPages c.specialFamily c.newEdges r.second).card :=
  HelperArborescence.helper_arborescence_random_cover c r.second_maximum.1

end Construction

end TuzaBound
end

section
-- TuzaBound.Construction.OppositeElimination
/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Complete opposite-edge elimination in C^(5) (Theorem 1.1, inequality (5'')) for `TuzaBound`.
-/

/-!
# Theorem 1.1: Complete Opposite-Edge Elimination in `C^(5)` (`(5'')`)

Under lexicographic maximality (`max b`, then `max m`) of `P' = c.rest` in `G'`, zero non-private
two-page books `i ∈ I_np` can carry an uncovered opposite edge `w_i x_i` into `O' \ B(P')`, into
any non-private book `k ∈ I_np \ {i}`, or into any sink book `k ∈ B_out`. Partitioning the `h`
private pages `I_priv` of `Q = r.second` into `B_out` (size `h_hat`) and `I_{priv,0} = I_priv \ B_out`
(size `h_0`, `h_hat + h_0 = h`), the deterministic edge set

`C_core := E(A) ∪ E(P' \ {T_i : i ∈ I_np ⊔ B_out}) ∪ R({T_i : i ∈ I_np ⊔ B_out}) ∪ {w_k x_k : k ∈ B_out}`

meets every triangle of `G` and satisfies inequality `(5'')`:

`τ(G) + 2 * c ≤ 3 * n + h_hat + 2 * h_0`.
-/


namespace TuzaBound

open Finset
open scoped BigOperators

section LexExchanges

variable {E : Type*} [DecidableEq E]

omit [DecidableEq E] in
theorem nonempty_ne_of_disjoint {A B : Finset E} (hA : A.Nonempty) (hd : Disjoint A B) :
    A ≠ B := by
  rintro rfl
  obtain ⟨e, he⟩ := hA
  exact disjoint_left.mp hd he he

theorem notMem_of_disjoint_support {P : Finset (Finset E)} {A : Finset E}
    (hA : A.Nonempty) (hd : Disjoint A (support P)) : A ∉ P := by
  intro hmem
  obtain ⟨e, he⟩ := hA
  exact disjoint_left.mp hd he (mem_support.mpr ⟨A, hmem, he⟩)

/-- **1-for-2 Lexicographic Exchange Obstruction**: In a lexicographically maximum packing `P`
(maximizing `|P ∩ S|` then `|P|`), one cannot replace a single `p ∈ P ∩ S` by a disjoint pair
`{Z, U}` with `Z ∈ S` and `U ∈ F`. -/
theorem IsLexMaximumPacking.no_one_to_two {F S P : Finset (Finset E)}
    (hP : IsLexMaximumPacking F S P) (hSF : S ⊆ F)
    {p Z U : Finset E} (hp : p ∈ P ∩ S) (hZ : Z ∈ S) (hU : U ∈ F)
    (hZne : Z.Nonempty) (hUne : U.Nonempty)
    (hdUZ : Disjoint U Z)
    (hdZp : Disjoint Z (support (P.erase p)))
    (hdUp : Disjoint U (support (P.erase p))) : False := by
  let P₀ := P.erase p
  have hpP : p ∈ P := (mem_inter.mp hp).1
  have hP₀ : IsPacking F P₀ := hP.1.subfamily (erase_subset p P)
  have hZnotP₀ : Z ∉ P₀ := notMem_of_disjoint_support hZne hdZp
  have hP₁ : IsPacking F (insert Z P₀) := packing_insert hP₀ (hSF hZ) hdZp
  have hdUP₁ : Disjoint U (support (insert Z P₀)) := by
    rw [support_insert]
    exact disjoint_union_right.mpr ⟨hdUZ, hdUp⟩
  have hUnotP₁ : U ∉ insert Z P₀ := notMem_of_disjoint_support hUne hdUP₁
  let Q := insert U (insert Z P₀)
  have hQ : IsPacking F Q := packing_insert hP₁ hU hdUP₁
  have hcardP₀ : P₀.card + 1 = P.card := card_erase_add_one hpP
  have hcardQ : Q.card = P.card + 1 := by
    change (insert U (insert Z P₀)).card = P.card + 1
    rw [card_insert_of_notMem hUnotP₁, card_insert_of_notMem hZnotP₀]
    omega
  have hsubS : insert Z ((P ∩ S).erase p) ⊆ Q ∩ S := by
    intro X hX
    rcases mem_insert.mp hX with rfl | hX'
    · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hZ⟩
    · obtain ⟨hXne, hXPS⟩ := mem_erase.mp hX'
      obtain ⟨hXP, hXS⟩ := mem_inter.mp hXPS
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hXne, hXP⟩)), hXS⟩
  have hZnotPS : Z ∉ (P ∩ S).erase p := by
    intro hmem
    obtain ⟨hZne_p, hZPS⟩ := mem_erase.mp hmem
    exact hZnotP₀ (mem_erase.mpr ⟨hZne_p, (mem_inter.mp hZPS).1⟩)
  have hScard_ge : (P ∩ S).card ≤ (Q ∩ S).card := by
    have hc := card_le_card hsubS
    rw [card_insert_of_notMem hZnotPS, card_erase_add_one hp] at hc
    exact hc
  obtain ⟨hSle, hQle⟩ := hP.2 Q hQ
  have hSeq : (Q ∩ S).card = (P ∩ S).card := Nat.le_antisymm hSle hScard_ge
  have hle := hQle hSeq
  omega

/-- **2-for-3 Lexicographic Exchange Obstruction**: In a lexicographically maximum packing `P`
(maximizing `|P ∩ S|` then `|P|`), one cannot replace two distinct `p₁, p₂ ∈ P ∩ S` by three
pairwise disjoint nonempty sets `{Z₁, Z₂, U}` with `Z₁, Z₂ ∈ S` and `U ∈ F`. -/
theorem IsLexMaximumPacking.no_two_to_three {F S P : Finset (Finset E)}
    (hP : IsLexMaximumPacking F S P) (hSF : S ⊆ F)
    {p₁ p₂ Z₁ Z₂ U : Finset E}
    (hp₁ : p₁ ∈ P ∩ S) (hp₂ : p₂ ∈ P ∩ S) (hne12 : p₁ ≠ p₂)
    (hZ₁ : Z₁ ∈ S) (hZ₂ : Z₂ ∈ S) (hU : U ∈ F)
    (hZ₁ne : Z₁.Nonempty) (hZ₂ne : Z₂.Nonempty) (hUne : U.Nonempty)
    (hdZ : Disjoint Z₁ Z₂) (hdUZ₁ : Disjoint U Z₁) (hdUZ₂ : Disjoint U Z₂)
    (hdZ₁p : Disjoint Z₁ (support ((P.erase p₁).erase p₂)))
    (hdZ₂p : Disjoint Z₂ (support ((P.erase p₁).erase p₂)))
    (hdUp : Disjoint U (support ((P.erase p₁).erase p₂))) : False := by
  let P₀ := (P.erase p₁).erase p₂
  have hp₁P : p₁ ∈ P := (mem_inter.mp hp₁).1
  have hp₂P : p₂ ∈ P := (mem_inter.mp hp₂).1
  have hp₂P1 : p₂ ∈ P.erase p₁ := mem_erase.mpr ⟨hne12.symm, hp₂P⟩
  have hP₀ : IsPacking F P₀ := hP.1.subfamily ((erase_subset p₂ _).trans (erase_subset p₁ P))
  have hZ₁notP₀ : Z₁ ∉ P₀ := notMem_of_disjoint_support hZ₁ne hdZ₁p
  have hP₁ : IsPacking F (insert Z₁ P₀) := packing_insert hP₀ (hSF hZ₁) hdZ₁p
  have hdZ₂P₁ : Disjoint Z₂ (support (insert Z₁ P₀)) := by
    rw [support_insert]
    exact disjoint_union_right.mpr ⟨hdZ.symm, hdZ₂p⟩
  have hZ₂notP₁ : Z₂ ∉ insert Z₁ P₀ := notMem_of_disjoint_support hZ₂ne hdZ₂P₁
  have hP₂ : IsPacking F (insert Z₂ (insert Z₁ P₀)) := packing_insert hP₁ (hSF hZ₂) hdZ₂P₁
  have hdUP₂ : Disjoint U (support (insert Z₂ (insert Z₁ P₀))) := by
    rw [support_insert, support_insert]
    exact disjoint_union_right.mpr ⟨hdUZ₂, disjoint_union_right.mpr ⟨hdUZ₁, hdUp⟩⟩
  have hUnotP₂ : U ∉ insert Z₂ (insert Z₁ P₀) := notMem_of_disjoint_support hUne hdUP₂
  let Q := insert U (insert Z₂ (insert Z₁ P₀))
  have hQ : IsPacking F Q := packing_insert hP₂ hU hdUP₂
  have hcardP1 : (P.erase p₁).card + 1 = P.card := card_erase_add_one hp₁P
  have hcardP₀ : P₀.card + 1 = (P.erase p₁).card := card_erase_add_one hp₂P1
  have hcardQ : Q.card = P.card + 1 := by
    change (insert U (insert Z₂ (insert Z₁ P₀))).card = P.card + 1
    rw [card_insert_of_notMem hUnotP₂, card_insert_of_notMem hZ₂notP₁,
      card_insert_of_notMem hZ₁notP₀]
    omega
  let S₀ := ((P ∩ S).erase p₁).erase p₂
  have hp₂PS1 : p₂ ∈ (P ∩ S).erase p₁ := mem_erase.mpr ⟨hne12.symm, hp₂⟩
  have hS₀card1 : ((P ∩ S).erase p₁).card + 1 = (P ∩ S).card := card_erase_add_one hp₁
  have hS₀card0 : S₀.card + 1 = ((P ∩ S).erase p₁).card := card_erase_add_one hp₂PS1
  have hS₀sub : S₀ ⊆ P₀ := by
    intro X hX
    obtain ⟨hne2, hX1⟩ := mem_erase.mp hX
    obtain ⟨hne1, hXPS⟩ := mem_erase.mp hX1
    exact mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, (mem_inter.mp hXPS).1⟩⟩
  have hZ₁notS₀ : Z₁ ∉ S₀ := fun h => hZ₁notP₀ (hS₀sub h)
  have hZ₂notS₁ : Z₂ ∉ insert Z₁ S₀ := by
    intro h
    rcases mem_insert.mp h with rfl | hS
    · exact nonempty_ne_of_disjoint hZ₁ne hdZ rfl
    · exact hZ₂notP₁ (mem_insert_of_mem (hS₀sub hS))
  have hsubS : insert Z₂ (insert Z₁ S₀) ⊆ Q ∩ S := by
    intro X hX
    rcases mem_insert.mp hX with rfl | hX1
    · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hZ₂⟩
    · rcases mem_insert.mp hX1 with rfl | hX0
      · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)), hZ₁⟩
      · have hXS : X ∈ S := (mem_inter.mp (mem_erase.mp (mem_erase.mp hX0).2).2).2
        exact mem_inter.mpr
          ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (hS₀sub hX0))), hXS⟩
  have hScard_ge : (P ∩ S).card ≤ (Q ∩ S).card := by
    have hc := card_le_card hsubS
    rw [card_insert_of_notMem hZ₂notS₁, card_insert_of_notMem hZ₁notS₀] at hc
    omega
  obtain ⟨hSle, hQle⟩ := hP.2 Q hQ
  have hSeq : (Q ∩ S).card = (P ∩ S).card := Nat.le_antisymm hSle hScard_ge
  have hle := hQle hSeq
  omega

end LexExchanges

namespace OppositeElimination

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)} (c : Construction edges)

section Partition

variable {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)

/-- Private pages `I_priv` of `Q` in `c.specialFamily` (size `h`). -/
noncomputable def privPages (Q : Finset (Finset (Sym2 V))) : Finset (Finset (Sym2 V)) :=
  privateRedPages c.specialFamily c.newEdges Q

/-- Child pages in `Q` belonging to sink books `B_out = helperRoots c hQ` (size `h_hat`). -/
noncomputable def rootPages : Finset (Finset (Sym2 V)) := by
  classical
  exact Q.filter (fun q => ∃ k ∈ HelperArborescence.helperRoots c hQ,
    q ∈ (TwoLayer.book c hQ k).pages)

/-- Remaining private pages `I_{priv,0} := I_priv \ rootPages` (size `h_0 = h - h_hat`). -/
noncomputable def privZeroPages : Finset (Finset (Sym2 V)) :=
  privPages c Q \ rootPages c hQ

/-- Active second pages `K := Q \ I_{priv,0} = I_np ⊔ rootPages` (size `c - h_0`). -/
noncomputable def activePages : Finset (Finset (Sym2 V)) :=
  Q \ privZeroPages c hQ

@[simp] theorem mem_rootPages {q : Finset (Sym2 V)} :
    q ∈ rootPages c hQ ↔ q ∈ Q ∧
      ∃ k ∈ HelperArborescence.helperRoots c hQ, q ∈ (TwoLayer.book c hQ k).pages := by
  classical
  simp [rootPages]

/-- Every `B_out` child page in `Q` has a private red spine in `c.specialFamily`
(Wang's Lemma 2.1, `OppositeEdges.book_child_private`). -/
theorem rootPages_subset_privPages : rootPages c hQ ⊆ privPages c Q := by
  intro q hq
  obtain ⟨hqQ, k, hk, hqk⟩ := (mem_rootPages c hQ).mp hq
  obtain ⟨e, hop, he, heout⟩ := mem_oppositeBooks.mp hk
  exact OppositeEdges.book_child_private c hQ (TwoLayer.book c hQ k)
    k.property (TwoLayer.book_parent_mem c hQ k) hqQ hqk
    (TwoLayer.book_spine_mem c hQ k) hop (c.remaining_sdiff_oldRemaining ▸ he) heout

/-- Exact bijection between `B_out` (`helperRoots c hQ`) and `rootPages c hQ`. -/
theorem rootPages_card_eq :
    (rootPages c hQ).card = (HelperArborescence.helperRoots c hQ).card := by
  classical
  let roots := HelperArborescence.helperRoots c hQ
  have hex : ∀ k : {j // j ∈ roots},
      ∃ q, q ∈ rootPages c hQ ∧ q ∈ (TwoLayer.book c hQ k.val).pages := by
    intro k
    obtain ⟨e, hop, _, _⟩ := mem_oppositeBooks.mp k.property
    obtain ⟨q, hqQ, hqk⟩ := TwoLayer.book_child_of_opposite c hQ k.val hop
    exact ⟨q, (mem_rootPages c hQ).mpr ⟨hqQ, k.val, k.property, hqk⟩, hqk⟩
  choose f hfRoot hfPage using hex
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    have hval : k₁.val ≠ k₂.val := fun h => hne (Subtype.ext h)
    have hqQ : f k₁ ∈ Q := ((mem_rootPages c hQ).mp (hfRoot k₁)).1
    obtain ⟨e, he⟩ := c.specialFamily_colored.member_nonempty (hQ.1 hqQ)
    exact disjoint_left.mp (TwoLayer.books_disjoint c hQ hval)
      (mem_support.mpr ⟨f k₁, hfPage k₁, he⟩)
      (mem_support.mpr ⟨f k₂, hfPage k₂, heq ▸ he⟩)
  have himg : univ.image f = rootPages c hQ := by
    ext q
    constructor
    · intro hq
      obtain ⟨k, _, rfl⟩ := mem_image.mp hq
      exact hfRoot k
    · intro hq
      obtain ⟨hqQ, k, hk, hqk⟩ := (mem_rootPages c hQ).mp hq
      refine mem_image.mpr ⟨⟨k, hk⟩, mem_univ _, ?_⟩
      have hfkQ : f ⟨k, hk⟩ ∈ Q := ((mem_rootPages c hQ).mp (hfRoot ⟨k, hk⟩)).1
      have hfkP := hfPage ⟨k, hk⟩
      rw [TwoLayer.book_pages] at hqk hfkP
      rcases Layered.mem_twoLayerPages.mp hqk with rfl | ⟨_, hred1⟩
      · exact (OppositeEdges.special_member_not_typeTwo c hQ hqQ k.property).elim
      · rcases Layered.mem_twoLayerPages.mp hfkP with heqP | ⟨_, hred2⟩
        · exact (OppositeEdges.special_member_not_typeTwo c hQ hfkQ (heqP ▸ k.property)).elim
        · exact (TwoLayer.residual_packing c hQ).red_inter_injective
            (typeTwo_colored c.remainingEdges c.old).residual hfkQ hqQ (hred2.trans hred1.symm)
  rw [← himg, card_image_of_injective _ hinj]
  simp [roots]

theorem privZeroPages_subset_Q : privZeroPages c hQ ⊆ Q :=
  sdiff_subset.trans (privateRedPages_subset _ _ _)

/-- Exact partition `h_hat + h_0 = h` (`|helperRoots| + |privZeroPages| = |privPages|`). -/
theorem helperRoots_add_privZeroPages_card :
    (HelperArborescence.helperRoots c hQ).card + (privZeroPages c hQ).card =
      (privPages c Q).card := by
  have hs := card_sdiff_add_card_eq_card (rootPages_subset_privPages c hQ)
  rw [rootPages_card_eq c hQ] at hs
  change (privZeroPages c hQ).card + (HelperArborescence.helperRoots c hQ).card =
    (privPages c Q).card at hs
  omega

/-- Exact partition `|activePages| + h_0 = |Q|`. -/
theorem activePages_add_privZeroPages_card :
    (activePages c hQ).card + (privZeroPages c hQ).card = Q.card :=
  card_sdiff_add_card_eq_card (privZeroPages_subset_Q c hQ)

theorem activePages_subset_Q : activePages c hQ ⊆ Q := sdiff_subset

theorem activePages_packing : IsPacking c.specialFamily (activePages c hQ) :=
  hQ.subfamily sdiff_subset

theorem mem_activePages_iff {q : Finset (Sym2 V)} :
    q ∈ activePages c hQ ↔ q ∈ Q ∧ (q ∉ privPages c Q ∨ q ∈ rootPages c hQ) := by
  simp only [activePages, privZeroPages, mem_sdiff]
  tauto

end Partition

section CoreBooks

/-- Two-layer books on `c.rest` formed by attaching active second pages `K ⊆ c.specialFamily`. -/
def corePages (K : Finset (Finset (Sym2 V))) (p : {T // T ∈ c.rest}) :
    Finset (Finset (Sym2 V)) :=
  Layered.twoLayerPages c.newEdges c.rest K p

/-- Parents in `c.rest` that are paired with a child in `K`. -/
noncomputable def pairedRest (K : Finset (Finset (Sym2 V))) : Finset (Finset (Sym2 V)) := by
  classical
  exact c.rest.filter (fun p => ∃ q ∈ K, q ∩ c.newEdges = p ∩ c.newEdges)

@[simp] theorem mem_pairedRest {K : Finset (Finset (Sym2 V))} {p : Finset (Sym2 V)} :
    p ∈ pairedRest c K ↔ p ∈ c.rest ∧ ∃ q ∈ K, q ∩ c.newEdges = p ∩ c.newEdges := by
  classical
  simp [pairedRest]

theorem pairedRest_subset_rest (K : Finset (Finset (Sym2 V))) :
    pairedRest c K ⊆ c.rest := filter_subset _ _

theorem pairedRest_subset_typeTwo {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) :
    pairedRest c K ⊆ c.typeTwo := by
  intro p hp
  obtain ⟨hpR, q, hqK, hred⟩ := (mem_pairedRest c).mp hp
  apply (ThreeLayer.parent_typeTwo_iff_red_nonempty ⟨p, hpR⟩).mpr
  rw [← hred]
  exact card_pos.mp (by rw [(c.specialFamily_colored q (hK.1 hqK)).2]; decide)

theorem corePages_subset_family {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) (p : {T // T ∈ c.rest}) :
    corePages c K p ⊆ trianglesOn c.remainingEdges := by
  intro T hT
  rcases Layered.mem_twoLayerPages.mp hT with rfl | ⟨hTK, _⟩
  · exact c.rest_packing.1 p.property
  · exact c.specialFamily_subset_triangles (hK.1 hTK)

theorem coreBook_inter_rest_subset {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) (p : {T // T ∈ c.rest}) :
    support (corePages c K p) ∩ support c.rest ⊆ p.val := by
  intro e he
  obtain ⟨heb, heP⟩ := mem_inter.mp he
  obtain ⟨T, hT, heT⟩ := mem_support.mp heb
  rcases Layered.mem_twoLayerPages.mp hT with rfl | ⟨hTK, hTR⟩
  · exact heT
  · have heR : e ∈ T ∩ c.newEdges :=
      ThreeLayer.special_inter_rest (hK.1 hTK) ▸ mem_inter.mpr ⟨heT, heP⟩
    exact (mem_inter.mp (hTR ▸ heR)).1

theorem coreSupports_disjoint {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) :
    Books.DisjointSupports (corePages c K) := by
  intro p p' hne
  have hval : p.val ≠ p'.val := fun h => hne (Subtype.ext h)
  have hd := c.rest_packing.2 p.property p'.property hval
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨T, hT, heT⟩ := mem_support.mp he
  obtain ⟨U, hU, heU⟩ := mem_support.mp he'
  rcases Layered.mem_twoLayerPages.mp hT with rfl | ⟨hTK, hTR⟩
  · have hep' := coreBook_inter_rest_subset c hK p'
      (mem_inter.mpr ⟨he', mem_support.mpr ⟨p.val, p.property, heT⟩⟩)
    exact disjoint_left.mp hd heT hep'
  · rcases Layered.mem_twoLayerPages.mp hU with rfl | ⟨hUK, hUR⟩
    · have hep := coreBook_inter_rest_subset c hK p
        (mem_inter.mpr ⟨he, mem_support.mpr ⟨p'.val, p'.property, heU⟩⟩)
      exact disjoint_left.mp hd hep heU
    · by_cases hTU : T = U
      · subst hTU
        exact hne (ThreeLayer.owner_unique (hK.1 hTK) p p' hTR hUR)
      · exact disjoint_left.mp (hK.2 hTK hUK hTU) heT heU

theorem corePage_typeTwo_iff_parent {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) (p : {T // T ∈ c.rest})
    {T : Finset (Sym2 V)} (hT : T ∈ corePages c K p) :
    T ∈ typeFamily c.remainingEdges c.old 2 ↔ p.val ∈ c.typeTwo := by
  rcases Layered.mem_twoLayerPages.mp hT with rfl | ⟨hTK, hTR⟩
  · exact ⟨fun h => mem_inter.mpr ⟨p.property, h⟩, fun h => (mem_inter.mp h).2⟩
  · have hc := hK.1 hTK
    have hp : p.val ∈ c.typeTwo := by
      apply (ThreeLayer.parent_typeTwo_iff_red_nonempty p).mpr
      rw [← hTR]
      exact card_pos.mp (by rw [(c.specialFamily_colored T hc).2]; decide)
    exact ⟨fun _ => hp, fun _ => c.specialFamily_subset_typeTwo hc⟩

theorem coreChoices_lexMaximum {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K)
    {f : {T // T ∈ c.rest} → Finset (Sym2 V)}
    (hf : Books.ChoosesPages (corePages c K) f) :
    IsLexMaximumPacking (trianglesOn c.remainingEdges)
      (typeFamily c.remainingEdges c.old 2) (Books.choice f) := by
  classical
  have hpack := Books.choice_isPacking (corePages_subset_family c hK)
    (coreSupports_disjoint c hK) hf
  have hcard : (Books.choice f).card = c.rest.card := by
    simpa using Books.card_choice (coreSupports_disjoint c hK)
      (fun p T hT => trianglesOn_nonempty (corePages_subset_family c hK p hT)) hf
  have heq : Books.choice f ∩ typeFamily c.remainingEdges c.old 2 =
      univ.image (fun p : {T // T ∈ c.typeTwo} =>
        f ⟨p.val, c.typeTwo_subset_rest p.property⟩) := by
    ext T
    constructor
    · intro hT
      obtain ⟨hTf, hTtype⟩ := mem_inter.mp hT
      obtain ⟨p, rfl⟩ := Books.mem_choice.mp hTf
      have hp := (corePage_typeTwo_iff_parent c hK p (hf p)).mp hTtype
      exact mem_image.mpr ⟨⟨p.val, hp⟩, mem_univ _, rfl⟩
    · intro hT
      obtain ⟨p, _, rfl⟩ := mem_image.mp hT
      exact mem_inter.mpr
        ⟨Books.mem_choice.mpr ⟨⟨p.val, c.typeTwo_subset_rest p.property⟩, rfl⟩,
          (corePage_typeTwo_iff_parent c hK ⟨p.val, c.typeTwo_subset_rest p.property⟩
            (hf ⟨p.val, c.typeTwo_subset_rest p.property⟩)).mpr p.property⟩
  have hfInj := Books.choice_injective (coreSupports_disjoint c hK)
    (fun p T hT => trianglesOn_nonempty (corePages_subset_family c hK p hT)) hf
  have hgInj : Function.Injective (fun p : {T // T ∈ c.typeTwo} =>
      f ⟨p.val, c.typeTwo_subset_rest p.property⟩) := by
    intro p p' h
    exact Subtype.ext (congrArg (fun q : {T // T ∈ c.rest} => q.val) (hfInj h))
  have htype : (Books.choice f ∩ typeFamily c.remainingEdges c.old 2).card = c.typeTwo.card := by
    rw [heq, card_image_of_injective _ hgInj]
    simp
  exact c.rest_lexMaximum.of_same_counts hpack htype hcard

theorem coreEveryChoiceMeets {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) :
    Books.EveryChoiceMeets (trianglesOn c.remainingEdges) (corePages c K) := by
  intro f hf T hT
  obtain ⟨e, he⟩ := (coreChoices_lexMaximum c hK hf).meets_support hT (trianglesOn_nonempty hT)
  obtain ⟨U, hU, heU⟩ := mem_support.mp (mem_inter.mp he).2
  obtain ⟨p, rfl⟩ := Books.mem_choice.mp hU
  refine ⟨p, ?_⟩
  intro hd
  exact disjoint_left.mp hd (mem_inter.mp he).1 heU

theorem pairedRest_card {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) :
    (pairedRest c K).card = K.card := by
  classical
  have hex : ∀ q : {T // T ∈ K}, ∃ p : {T // T ∈ c.rest},
      q.val ∩ c.newEdges = p.val ∩ c.newEdges :=
    fun q => ThreeLayer.exists_parent (hK.1 q.property)
  choose par hpar using hex
  have hinj : Function.Injective (fun q : {T // T ∈ K} => (par q).val) := by
    intro q₁ q₂ heq
    have hpeq : par q₁ = par q₂ := Subtype.ext heq
    apply Subtype.ext
    apply hK.red_inter_injective c.specialFamily_colored q₁.property q₂.property
    exact (hpar q₁).trans (hpeq ▸ (hpar q₂).symm)
  have himg : univ.image (fun q : {T // T ∈ K} => (par q).val) = pairedRest c K := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact (mem_pairedRest c).mpr ⟨(par q).property, q.val, q.property, hpar q⟩
    · intro hp
      obtain ⟨hpR, q, hqK, hred⟩ := (mem_pairedRest c).mp hp
      have hpeq := ThreeLayer.owner_unique (hK.1 hqK) (par ⟨q, hqK⟩) ⟨p, hpR⟩ (hpar ⟨q, hqK⟩) hred
      exact mem_image.mpr ⟨⟨q, hqK⟩, mem_univ _, congrArg Subtype.val hpeq⟩
  rw [← himg, card_image_of_injective _ hinj]
  simp

/-- Base cover `C_0 := E(P' \ pairedRest K) ∪ R(pairedRest K)` in `G'`. -/
noncomputable def coreBase (K : Finset (Finset (Sym2 V))) : Finset (Sym2 V) :=
  support (c.rest \ pairedRest c K) ∪ redEdges c.newEdges (pairedRest c K)

theorem newEdges_subset_coreBase (K : Finset (Finset (Sym2 V))) :
    c.newEdges ⊆ coreBase c K := by
  intro e he
  obtain ⟨heSup, _⟩ := mem_sdiff.mp he
  obtain ⟨p, hpR, hep⟩ := mem_support.mp heSup
  by_cases hpPair : p ∈ pairedRest c K
  · exact mem_union_right _ (mem_redEdges.mpr ⟨mem_support.mpr ⟨p, hpPair, hep⟩, he⟩)
  · exact mem_union_left _ (mem_support.mpr ⟨p, mem_sdiff.mpr ⟨hpR, hpPair⟩, hep⟩)

theorem coreBase_card_le {K : Finset (Finset (Sym2 V))}
    (hK : IsPacking c.specialFamily K) :
    (coreBase c K).card + 2 * K.card ≤ 3 * c.rest.card := by
  have hsubRest : pairedRest c K ⊆ c.rest := pairedRest_subset_rest c K
  have hsubB : pairedRest c K ⊆ c.typeTwo := pairedRest_subset_typeTwo c hK
  have hcardP : (pairedRest c K).card = K.card := pairedRest_card c hK
  have hunpPack : IsPacking (trianglesOn c.remainingEdges) (c.rest \ pairedRest c K) :=
    c.rest_packing.subfamily sdiff_subset
  have hunpSup : (support (c.rest \ pairedRest c K)).card =
      3 * (c.rest \ pairedRest c K).card :=
    hunpPack.card_support_uniform (fun _ hT => trianglesOn_card (hunpPack.1 hT))
  have hpairPack : IsPacking (typeFamily c.remainingEdges c.old 2) (pairedRest c K) :=
    c.typeTwo_maximum.1.subfamily hsubB
  have hredEq : redEdges c.newEdges (pairedRest c K) =
      redEdges (c.remainingEdges \ c.old) (pairedRest c K) := by
    ext e
    simp only [mem_redEdges]
    constructor
    · rintro ⟨heSup, heNew⟩
      exact ⟨heSup, mem_sdiff.mpr ⟨c.newEdges_subset_remaining heNew, (mem_sdiff.mp heNew).2⟩⟩
    · rintro ⟨heSup, heRemOld⟩
      exact ⟨heSup, mem_sdiff.mpr ⟨support_mono hsubRest heSup, (mem_sdiff.mp heRemOld).2⟩⟩
  have hredCard : (redEdges c.newEdges (pairedRest c K)).card = (pairedRest c K).card := by
    rw [hredEq]
    exact hpairPack.card_redEdges (typeTwo_colored c.remainingEdges c.old)
  have hsplit := card_sdiff_add_card_eq_card hsubRest
  have hunion := card_union_le (support (c.rest \ pairedRest c K))
    (redEdges c.newEdges (pairedRest c K))
  change (support (c.rest \ pairedRest c K) ∪ redEdges c.newEdges (pairedRest c K)).card +
    2 * K.card ≤ 3 * c.rest.card
  omega

/-- Opposite edges `{w_k x_k : k ∈ B_out}` added for sink books `B_out = helperRoots c hQ`. -/
noncomputable def oppOutEdges {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) : Finset (Sym2 V) :=
  (HelperArborescence.helperRoots c hQ).biUnion
    (fun k => ((TwoLayer.book c hQ k).opposite).toFinset)

theorem oppOutEdges_card_le {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) :
    (oppOutEdges c hQ).card ≤ (HelperArborescence.helperRoots c hQ).card := by
  calc
    (oppOutEdges c hQ).card ≤
        ∑ k ∈ HelperArborescence.helperRoots c hQ,
          (((TwoLayer.book c hQ k).opposite).toFinset).card := card_biUnion_le
    _ ≤ ∑ _k ∈ HelperArborescence.helperRoots c hQ, 1 := by
      apply sum_le_sum
      intro k _
      cases (TwoLayer.book c hQ k).opposite <;> simp
    _ = (HelperArborescence.helperRoots c hQ).card := by simp

/-- Remaining-graph core cover `D_core := C_0(K) ∪ oppOutEdges`. -/
noncomputable def remainingCoreCover {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) : Finset (Sym2 V) :=
  coreBase c (activePages c hQ) ∪ oppOutEdges c hQ

theorem remainingCoreCover_card_le {Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking c.specialFamily Q) :
    (remainingCoreCover c hQ).card + 2 * Q.card ≤
      3 * c.rest.card + (HelperArborescence.helperRoots c hQ).card +
        2 * (privZeroPages c hQ).card := by
  have hbase := coreBase_card_le c (activePages_packing c hQ)
  have hopp := oppOutEdges_card_le c hQ
  have hact := activePages_add_privZeroPages_card c hQ
  have hunion := card_union_le (coreBase c (activePages c hQ)) (oppOutEdges c hQ)
  change (coreBase c (activePages c hQ) ∪ oppOutEdges c hQ).card + 2 * Q.card ≤ _
  omega

end CoreBooks

section GeometryHelpers

variable {Q : Finset (Finset (Sym2 V))} (hQ : IsPacking c.specialFamily Q)

omit [Fintype V] in
theorem triangleEdges_swap_first (a b w : V) :
    triangleEdges b a w = triangleEdges a b w := by
  ext e
  simp only [mem_triangleEdges, Sym2.eq_swap]
  tauto

/-- For `Z = triangleEdges u v z ∈ c.specialFamily` with `s(u, v) ∈ c.newEdges` and
`p ∈ c.rest` containing `s(u, v)`, the two blue edges `s(u, z), s(v, z)` lie in
`c.oldRemaining \ support c.rest` and `Z` is disjoint from `support (c.rest.erase p)`. -/
theorem special_triangle_blue_and_disjoint {u v z : V} {p : Finset (Sym2 V)}
    (hZ : triangleEdges u v z ∈ c.specialFamily)
    (hpR : p ∈ c.rest) (hep : s(u, v) ∈ p) (huvN : s(u, v) ∈ c.newEdges)
    (huz : u ≠ z) (hvz : v ≠ z) :
    s(u, z) ∈ c.oldRemaining \ support c.rest ∧
    s(v, z) ∈ c.oldRemaining \ support c.rest ∧
    Disjoint (triangleEdges u v z) (support (c.rest.erase p)) := by
  have hredEq : triangleEdges u v z ∩ c.newEdges = {s(u, v)} :=
    c.specialFamily_colored.red_eq_singleton hZ (by simp) huvN
  have hblueMem {a : V} (ha : s(a, z) ∈ triangleEdges u v z)
      (hne : s(a, z) ≠ s(u, v)) : s(a, z) ∈ c.oldRemaining \ support c.rest := by
    have hmem := (mem_oneRedTriangles.mp hZ).2.1 ha
    rcases mem_union.mp hmem with hN | hB
    · have heq : s(a, z) = s(u, v) :=
        mem_singleton.mp (hredEq ▸ mem_inter.mpr ⟨ha, hN⟩)
      exact (hne heq).elim
    · exact hB
  have huzNe : s(u, z) ≠ s(u, v) := by
    intro h
    have hvz' : z = v := Sym2.congr_right.mp h
    exact hvz hvz'.symm
  have hvzNe : s(v, z) ≠ s(u, v) := by
    intro h
    rw [Sym2.eq_swap] at h
    have huz' : z = u := Sym2.congr_left.mp h
    exact huz huz'.symm
  have huzB := hblueMem (by simp) huzNe
  have hvzB := hblueMem (by simp) hvzNe
  refine ⟨huzB, hvzB, disjoint_left.mpr ?_⟩
  intro e heZ heSup
  obtain ⟨p', hp'E, hep'⟩ := mem_support.mp heSup
  obtain ⟨hp'ne, hp'R⟩ := mem_erase.mp hp'E
  rcases mem_triangleEdges.mp heZ with rfl | rfl | rfl
  · exact disjoint_left.mp (c.rest_packing.2 hpR hp'R hp'ne.symm) hep hep'
  · exact (mem_sdiff.mp huzB).2 (mem_support.mpr ⟨p', hp'R, hep'⟩)
  · exact (mem_sdiff.mp hvzB).2 (mem_support.mpr ⟨p', hp'R, hep'⟩)

/-- Canonical geometry of a paired two-page book `(p, q)` with `p ∈ c.rest`, `q ∈ Q`, and
`q ∩ c.newEdges = p ∩ c.newEdges`: extracts `i : {T // T ∈ c.typeTwo}` (`i.val = p`) and
4 distinct vertices `[u, v, w, x].Nodup` with `p = triangleEdges u v w`, `q = triangleEdges u v x`,
`(TwoLayer.book c hQ i).spine = s(u, v) ∈ c.newEdges`, `(TwoLayer.book c hQ i).pages = {p, q}`,
and `(TwoLayer.book c hQ i).opposite = some s(w, x)`. -/
theorem paired_book_geometry {p q : Finset (Sym2 V)}
    (hpR : p ∈ c.rest) (hqQ : q ∈ Q) (hred : q ∩ c.newEdges = p ∩ c.newEdges) :
    ∃ (i : {T // T ∈ c.typeTwo}) (u v w x : V),
      i.val = p ∧ [u, v, w, x].Nodup ∧
      p = triangleEdges u v w ∧ q = triangleEdges u v x ∧
      (TwoLayer.book c hQ i).spine = s(u, v) ∧ s(u, v) ∈ c.newEdges ∧
      (TwoLayer.book c hQ i).pages = {p, q} ∧
      (TwoLayer.book c hQ i).opposite = some s(w, x) := by
  have hqS : q ∈ c.specialFamily := hQ.1 hqQ
  have hpB : p ∈ c.typeTwo := by
    apply (ThreeLayer.parent_typeTwo_iff_red_nonempty ⟨p, hpR⟩).mpr
    rw [← hred]
    exact card_pos.mp (by rw [(c.specialFamily_colored q hqS).2]; decide)
  let i : {T // T ∈ c.typeTwo} := ⟨p, hpB⟩
  let sp := (TwoLayer.book c hQ i).spine
  obtain ⟨u, v, hspUV⟩ : ∃ u v, sp = s(u, v) :=
    Sym2.inductionOn sp (fun u v => ⟨u, v, rfl⟩)
  have hspMemP : s(u, v) ∈ p ∩ c.newEdges := by
    rw [← hspUV]
    change (TwoLayer.book c hQ i).spine ∈ p ∩ c.newEdges
    rw [TwoLayer.book_spine]
    exact Construction.typeTwoSpine_mem i
  have hspMemQ : s(u, v) ∈ q ∩ c.newEdges := hred.symm ▸ hspMemP
  have hpTri : IsTriangle p := (mem_trianglesOn.mp (c.rest_packing.1 hpR)).1
  have hqTri : IsTriangle q := (mem_oneRedTriangles.mp hqS).1
  have huv : u ≠ v := hpTri.ne_of_mem (mem_inter.mp hspMemP).1
  obtain ⟨w, huw, hvw, hpw⟩ := hpTri.exists_third_of_mem (mem_inter.mp hspMemP).1
  obtain ⟨x, hux, hvx, hqx⟩ := hqTri.exists_third_of_mem (mem_inter.mp hspMemQ).1
  have hpNeQ : p ≠ q := fun heq => ThreeLayer.special_not_rest hqS (heq ▸ hpR)
  have hwx : w ≠ x := by
    rintro rfl
    exact hpNeQ (hpw.trans hqx.symm)
  have hnodup : [u, v, w, x].Nodup := by
    simp [List.nodup_cons, huv, huw, hux, hvw, hvx, hwx]
  have hredRem : q ∩ (c.remainingEdges \ c.old) = p ∩ (c.remainingEdges \ c.old) := by
    have hqEq : q ∩ (c.remainingEdges \ c.old) = q ∩ c.newEdges := by
      ext e
      constructor
      · intro he
        obtain ⟨heq, heRO⟩ := mem_inter.mp he
        obtain ⟨_, heNotOld⟩ := mem_sdiff.mp heRO
        refine mem_inter.mpr ⟨heq, ?_⟩
        rcases mem_union.mp ((mem_oneRedTriangles.mp hqS).2.1 heq) with hN | hB
        · exact hN
        · exact (heNotOld (mem_sdiff.mp (mem_sdiff.mp hB).1).1).elim
      · intro he
        obtain ⟨heq, heN⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨heq,
          mem_sdiff.mpr ⟨c.newEdges_subset_remaining heN, (mem_sdiff.mp heN).2⟩⟩
    have hpEq : p ∩ (c.remainingEdges \ c.old) = p ∩ c.newEdges := by
      ext e
      constructor
      · intro he
        obtain ⟨hep, heRO⟩ := mem_inter.mp he
        obtain ⟨_, heNotOld⟩ := mem_sdiff.mp heRO
        exact mem_inter.mpr ⟨hep,
          mem_sdiff.mpr ⟨mem_support.mpr ⟨p, hpR, hep⟩, heNotOld⟩⟩
      · intro he
        obtain ⟨hep, heN⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨hep, mem_sdiff.mpr
          ⟨(mem_trianglesOn.mp (c.rest_packing.1 hpR)).2 hep, (mem_sdiff.mp heN).2⟩⟩
    rw [hqEq, hpEq, hred]
  have hpages : (TwoLayer.book c hQ i).pages = {p, q} := by
    rw [TwoLayer.book_pages]
    exact Layered.pages_eq_pair (typeTwo_colored c.remainingEdges c.old)
      (TwoLayer.residual_packing c hQ) i hqQ hredRem
  have hopp : (TwoLayer.book c hQ i).opposite = some s(w, x) := by
    have hcard2 : (TwoLayer.book c hQ i).pages.card = 2 := by
      rw [hpages, card_pair hpNeQ]
    have hspEq : (TwoLayer.book c hQ i).spine = s(u, v) := hspUV
    cases hb : TwoLayer.book c hQ i with
    | single a b y hv =>
      rw [hb] at hcard2
      simp [Book.pages] at hcard2
    | triple a b y₁ y₂ y₃ hv =>
      rw [hb, Book.pages_card] at hcard2
      simp [Book.pageCount] at hcard2
    | double a b y₁ y₂ hv =>
      rw [hb] at hpages hspEq
      dsimp [Book.spine] at hspEq
      dsimp [Book.pages] at hpages
      have htriSwap : ∀ z, triangleEdges a b z = triangleEdges u v z := by
        intro z
        rcases Sym2.eq_iff.mp hspEq with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [ha, hb']
        · rw [ha, hb']
          exact triangleEdges_swap_first u v z
      rw [htriSwap y₁, htriSwap y₂, hpw, hqx] at hpages
      have hthirdEq : ∀ {z₁ z₂ : V}, u ≠ z₁ → v ≠ z₁ →
          triangleEdges u v z₁ = triangleEdges u v z₂ → z₁ = z₂ := by
        intro z₁ z₂ huz₁ hvz₁ heqT
        have hm : s(u, z₁) ∈ triangleEdges u v z₂ := heqT ▸ (by simp)
        simp only [mem_triangleEdges, Sym2.eq_iff] at hm
        rcases hm with (⟨_, hz⟩ | ⟨hu1, _⟩) | (⟨_, hz⟩ | ⟨_, hz⟩) | (⟨hu1, _⟩ | ⟨_, hz⟩)
        · exact (hvz₁ hz.symm).elim
        · exact (huv hu1).elim
        · exact hz
        · exact (huz₁ hz.symm).elim
        · exact (huv hu1).elim
        · exact (hvz₁ hz.symm).elim
      have hvy : a ≠ b ∧ a ≠ y₁ ∧ a ≠ y₂ ∧ b ≠ y₁ ∧ b ≠ y₂ ∧ y₁ ≠ y₂ := by
        simpa [List.nodup_cons, and_assoc] using hv
      have huy₁ : u ≠ y₁ ∧ v ≠ y₁ ∧ u ≠ y₂ ∧ v ≠ y₂ := by
        rcases Sym2.eq_iff.mp hspEq with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · rw [← ha, ← hb']
          exact ⟨hvy.2.1, hvy.2.2.2.1, hvy.2.2.1, hvy.2.2.2.2.1⟩
        · rw [← hb', ← ha]
          exact ⟨hvy.2.2.2.1, hvy.2.1, hvy.2.2.2.2.1, hvy.2.2.1⟩
      have hy₁Mem : triangleEdges u v y₁ ∈
          ({triangleEdges u v w, triangleEdges u v x} : Finset (Finset (Sym2 V))) :=
        hpages ▸ (by simp)
      have hy₂Mem : triangleEdges u v y₂ ∈
          ({triangleEdges u v w, triangleEdges u v x} : Finset (Finset (Sym2 V))) :=
        hpages ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hy₁Mem hy₂Mem
      simp only [Book.opposite, Option.some.injEq]
      rcases hy₁Mem with h1w | h1x <;> rcases hy₂Mem with h2w | h2x
      · have := (hthirdEq huy₁.1 huy₁.2.1 h1w).trans (hthirdEq huy₁.2.2.1 huy₁.2.2.2 h2w).symm
        exact (hvy.2.2.2.2.2 this).elim
      · rw [hthirdEq huy₁.1 huy₁.2.1 h1w, hthirdEq huy₁.2.2.1 huy₁.2.2.2 h2x]
      · rw [hthirdEq huy₁.1 huy₁.2.1 h1x, hthirdEq huy₁.2.2.1 huy₁.2.2.2 h2w, Sym2.eq_swap]
      · have := (hthirdEq huy₁.1 huy₁.2.1 h1x).trans (hthirdEq huy₁.2.2.1 huy₁.2.2.2 h2x).symm
        exact (hvy.2.2.2.2.2 this).elim
  exact ⟨i, u, v, w, x, rfl, hnodup, hpw, hqx, hspUV, (mem_inter.mp hspMemP).2, hpages, hopp⟩

/-- Every non-private page `q = triangleEdges u v x ∈ Q \ privPages c Q` paired with
`p = triangleEdges u v w ∈ c.rest` admits a second page `Z = triangleEdges u v z ∈ c.specialFamily`
on 5 distinct vertices `[u, v, w, x, z].Nodup`. -/
theorem nonprivate_third_vertex {u v w x : V}
    (hnodup : [u, v, w, x].Nodup)
    (hpR : triangleEdges u v w ∈ c.rest)
    (hqQ : triangleEdges u v x ∈ Q)
    (hspN : s(u, v) ∈ c.newEdges)
    (hnp : triangleEdges u v x ∉ privPages c Q) :
    ∃ z : V, [u, v, w, x, z].Nodup ∧
      triangleEdges u v z ∈ c.specialFamily ∧
      triangleEdges u v z ≠ triangleEdges u v x := by
  have hex : ∃ Z ∈ c.specialFamily,
      Z ∩ c.newEdges = triangleEdges u v x ∩ c.newEdges ∧ Z ≠ triangleEdges u v x := by
    by_contra hall
    push Not at hall
    exact hnp (mem_privateRedPages.mpr ⟨hqQ, hall⟩)
  obtain ⟨Z, hZS, hZred, hZneQ⟩ := hex
  have huvQ : s(u, v) ∈ triangleEdges u v x ∩ c.newEdges := mem_inter.mpr ⟨by simp, hspN⟩
  have huvZ : s(u, v) ∈ Z := (mem_inter.mp (hZred.symm ▸ huvQ)).1
  have hZtri : IsTriangle Z := (mem_oneRedTriangles.mp hZS).1
  obtain ⟨z, huz, hvz, rfl⟩ := hZtri.exists_third_of_mem huvZ
  have hzx : x ≠ z := by
    rintro rfl
    exact hZneQ rfl
  have hzw : w ≠ z := by
    rintro rfl
    exact ThreeLayer.special_not_rest hZS hpR
  have hnd4 : u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x ∧ w ≠ x := by
    simpa [List.nodup_cons, and_assoc] using hnodup
  refine ⟨z, ?_, hZS, hZneQ⟩
  simp [List.nodup_cons, hnd4.1, hnd4.2.1, hnd4.2.2.1, huz,
    hnd4.2.2.2.1, hnd4.2.2.2.2.1, hvz, hnd4.2.2.2.2.2, hzw, hzx]

include hQ in
/-- When `s(w, x) ∈ c.oldRemaining`, both `triangleEdges α w x` (`α ∈ {u, v}`) belong to
`trianglesOn c.remainingEdges` with all three edges in `c.oldRemaining`. -/
theorem blue_candidate_in_remaining {u v w x α : V}
    (hnodup : [u, v, w, x].Nodup)
    (hpR : triangleEdges u v w ∈ c.rest)
    (hqQ : triangleEdges u v x ∈ Q)
    (hspN : s(u, v) ∈ c.newEdges)
    (hfOld : s(w, x) ∈ c.oldRemaining)
    (hα : α = u ∨ α = v) :
    triangleEdges α w x ∈ trianglesOn c.remainingEdges ∧
    triangleEdges α w x ⊆ c.oldRemaining ∧
    (triangleEdges α w x).Nonempty := by
  have hnd : u ≠ v ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x ∧ w ≠ x := by
    simpa [List.nodup_cons, and_assoc] using hnodup
  have hαw : α ≠ w := by rcases hα with rfl | rfl; exacts [hnd.2.1, hnd.2.2.2.1]
  have hαx : α ≠ x := by rcases hα with rfl | rfl; exacts [hnd.2.2.1, hnd.2.2.2.2.1]
  have htri : IsTriangle (triangleEdges α w x) := isTriangle_triangleEdges hαw hαx hnd.2.2.2.2.2
  have hqB := special_triangle_blue_and_disjoint c (hQ.1 hqQ) hpR (by simp) hspN
    hnd.2.2.1 hnd.2.2.2.2.1
  have hαxOld : s(α, x) ∈ c.oldRemaining := by
    rcases hα with rfl | rfl
    · exact (mem_sdiff.mp hqB.1).1
    · exact (mem_sdiff.mp hqB.2.1).1
  have hpTri : triangleEdges u v w ∈ trianglesOn c.remainingEdges := c.rest_packing.1 hpR
  have hαwMem : s(α, w) ∈ triangleEdges u v w := by rcases hα with rfl | rfl <;> simp
  have hαwNe : s(α, w) ≠ s(u, v) := by
    intro heq
    rcases hα with rfl | rfl
    · exact hnd.2.2.2.1 (Sym2.congr_right.mp heq).symm
    · rw [Sym2.eq_swap] at heq
      exact hnd.2.1 (Sym2.congr_left.mp heq).symm
  have hαwOld : s(α, w) ∈ c.oldRemaining := by
    have hαwRem : s(α, w) ∈ c.remainingEdges := (mem_trianglesOn.mp hpTri).2 hαwMem
    have hαwInOld : s(α, w) ∈ c.old := by
      by_contra hnOld
      have hcard1 := c.remaining_new_le_one hpTri
      have heq := card_le_one.mp hcard1 s(α, w) (mem_sdiff.mpr ⟨hαwMem, hnOld⟩)
        s(u, v) (mem_sdiff.mpr ⟨by simp, (mem_sdiff.mp hspN).2⟩)
      exact hαwNe heq
    exact mem_sdiff.mpr ⟨hαwInOld, (mem_sdiff.mp hαwRem).2⟩
  have hsubOld : triangleEdges α w x ⊆ c.oldRemaining := by
    intro e he
    rcases mem_triangleEdges.mp he with rfl | rfl | rfl
    · exact hαwOld
    · exact hαxOld
    · exact hfOld
  exact ⟨mem_trianglesOn.mpr ⟨htri, hsubOld.trans c.oldRemaining_subset_remaining⟩,
    hsubOld, ⟨s(w, x), by simp⟩⟩

include hQ in
/-- Step 3 Obstruction (`k ∈ I_np \ {i}`): Zero non-private 2-cycles, chains, or `Q_1`-stars. -/
theorem step3_nonprivate_obstruction
    {ui vi wi xi zi uk vk wk xk zk : V}
    (hvi5 : [ui, vi, wi, xi, zi].Nodup)
    (hvk5 : [uk, vk, wk, xk, zk].Nodup)
    (hTi : triangleEdges ui vi wi ∈ c.typeTwo)
    (hQi : triangleEdges ui vi xi ∈ Q)
    (hZi : triangleEdges ui vi zi ∈ c.specialFamily)
    (he_i : s(ui, vi) ∈ c.newEdges)
    (hTk : triangleEdges uk vk wk ∈ c.typeTwo)
    (hQk : triangleEdges uk vk xk ∈ Q)
    (hZk : triangleEdges uk vk zk ∈ c.specialFamily)
    (he_k : s(uk, vk) ∈ c.newEdges)
    (hneT : triangleEdges ui vi wi ≠ triangleEdges uk vk wk)
    (hf_eq : s(wi, xi) = s(uk, wk)) : False := by
  let Ti := triangleEdges ui vi wi
  let Qi := triangleEdges ui vi xi
  let Zi := triangleEdges ui vi zi
  let Tk := triangleEdges uk vk wk
  let Qk := triangleEdges uk vk xk
  let Zk := triangleEdges uk vk zk
  let P₀ := (c.rest.erase Ti).erase Tk
  have hTiR : Ti ∈ c.rest := c.typeTwo_subset_rest hTi
  have hTkR : Tk ∈ c.rest := c.typeTwo_subset_rest hTk
  have hneSp : s(ui, vi) ≠ s(uk, vk) := by
    intro hspEq
    have hm1 : s(ui, vi) ∈ Ti := by simp [Ti]
    have hm2 : s(ui, vi) ∈ Tk := by rw [hspEq]; simp [Tk]
    exact disjoint_left.mp (c.rest_packing.2 hTiR hTkR hneT) hm1 hm2
  have hneQ : Qi ≠ Qk := by
    intro heq
    have h1 : Qi ∩ c.newEdges = {s(ui, vi)} :=
      c.specialFamily_colored.red_eq_singleton (hQ.1 hQi) (by simp [Qi]) he_i
    have h2 : Qk ∩ c.newEdges = {s(uk, vk)} :=
      c.specialFamily_colored.red_eq_singleton (hQ.1 hQk) (by simp [Qk]) he_k
    have hspEq : s(ui, vi) = s(uk, vk) :=
      singleton_injective (h1.symm.trans ((congrArg (· ∩ c.newEdges) heq).trans h2))
    exact hneSp hspEq
  have hndI5 : ui ≠ vi ∧ ui ≠ wi ∧ ui ≠ xi ∧ ui ≠ zi ∧ vi ≠ wi ∧ vi ≠ xi ∧ vi ≠ zi ∧
      wi ≠ xi ∧ wi ≠ zi ∧ xi ≠ zi := by simpa [List.nodup_cons, and_assoc] using hvi5
  have hndK5 : uk ≠ vk ∧ uk ≠ wk ∧ uk ≠ xk ∧ uk ≠ zk ∧ vk ≠ wk ∧ vk ≠ xk ∧ vk ≠ zk ∧
      wk ≠ xk ∧ wk ≠ zk ∧ xk ≠ zk := by simpa [List.nodup_cons, and_assoc] using hvk5
  have hvi4 : [ui, vi, wi, xi].Nodup := by
    simp [List.nodup_cons, hndI5.1, hndI5.2.1, hndI5.2.2.1, hndI5.2.2.2.2.1,
      hndI5.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.2.1]
  have hvk4 : [uk, vk, wk, xk].Nodup := by
    simp [List.nodup_cons, hndK5.1, hndK5.2.1, hndK5.2.2.1, hndK5.2.2.2.2.1,
      hndK5.2.2.2.2.2.1, hndK5.2.2.2.2.2.2.2.1]
  have hfOld : s(wi, xi) ∈ c.oldRemaining := by
    rw [hf_eq]
    have hTkTri : Tk ∈ trianglesOn c.remainingEdges := c.rest_packing.1 hTkR
    have hneSpK : s(uk, wk) ≠ s(uk, vk) := fun h => hndK5.2.2.2.2.1 (Sym2.congr_right.mp h).symm
    have hRem : s(uk, wk) ∈ c.remainingEdges := (mem_trianglesOn.mp hTkTri).2 (by simp [Tk])
    have hInOld : s(uk, wk) ∈ c.old := by
      by_contra hnOld
      have heq := card_le_one.mp (c.remaining_new_le_one hTkTri)
        s(uk, wk) (mem_sdiff.mpr ⟨by simp [Tk], hnOld⟩)
        s(uk, vk) (mem_sdiff.mpr ⟨by simp [Tk], (mem_sdiff.mp he_k).2⟩)
      exact hneSpK heq
    exact mem_sdiff.mpr ⟨hInOld, (mem_sdiff.mp hRem).2⟩

  have hZiD := special_triangle_blue_and_disjoint c hZi hTiR (by simp [Ti]) he_i
    hndI5.2.2.2.1 hndI5.2.2.2.2.2.2.1
  have hQiD := special_triangle_blue_and_disjoint c (hQ.1 hQi) hTiR (by simp [Ti]) he_i
    hndI5.2.2.1 hndI5.2.2.2.2.2.1
  have hQkD := special_triangle_blue_and_disjoint c (hQ.1 hQk) hTkR (by simp [Tk]) he_k
    hndK5.2.2.1 hndK5.2.2.2.2.2.1
  have hZkD := special_triangle_blue_and_disjoint c hZk hTkR (by simp [Tk]) he_k
    hndK5.2.2.2.1 hndK5.2.2.2.2.2.2.1

  have hZiP₀ : Disjoint Zi (support P₀) :=
    hZiD.2.2.mono_right (support_mono (erase_subset Tk _))
  have hQkP₀ : Disjoint Qk (support P₀) := by
    have heraseSwap : P₀ ⊆ c.rest.erase Tk := by
      intro X hX
      obtain ⟨hneK, hXi⟩ := mem_erase.mp hX
      exact mem_erase.mpr ⟨hneK, (mem_erase.mp hXi).2⟩
    exact hQkD.2.2.mono_right (support_mono heraseSwap)
  have hZkP₀ : Disjoint Zk (support P₀) := by
    have heraseSwap : P₀ ⊆ c.rest.erase Tk := by
      intro X hX
      obtain ⟨hneK, hXi⟩ := mem_erase.mp hX
      exact mem_erase.mpr ⟨hneK, (mem_erase.mp hXi).2⟩
    exact hZkD.2.2.mono_right (support_mono heraseSwap)

  have hUP₀ : ∀ α, (α = ui ∨ α = vi) → Disjoint (triangleEdges α wi xi) (support P₀) := by
    intro α hα
    apply disjoint_left.mpr
    intro e heU heSup
    obtain ⟨X, hXP₀, heX⟩ := mem_support.mp heSup
    obtain ⟨hXneK, hX1⟩ := mem_erase.mp hXP₀
    obtain ⟨hXneI, hXR⟩ := mem_erase.mp hX1
    rcases mem_triangleEdges.mp heU with rfl | rfl | rfl
    · have hmTi : s(α, wi) ∈ Ti := by rcases hα with rfl | rfl <;> simp [Ti]
      exact disjoint_left.mp (c.rest_packing.2 hTiR hXR hXneI.symm) hmTi heX
    · have hmQi : s(α, xi) ∉ support c.rest := by
        rcases hα with rfl | rfl
        · exact (mem_sdiff.mp hQiD.1).2
        · exact (mem_sdiff.mp hQiD.2.1).2
      exact hmQi (mem_support.mpr ⟨X, hXR, heX⟩)
    · rw [hf_eq] at heX
      exact disjoint_left.mp (c.rest_packing.2 hTkR hXR hXneK.symm) (by simp [Tk]) heX

  have hdUZi_u : Disjoint (triangleEdges ui wi xi) Zi := by
    have h5' : [ui, wi, xi, vi, zi].Nodup := by
      have h : ui ≠ vi ∧ ui ≠ wi ∧ ui ≠ xi ∧ ui ≠ zi ∧ vi ≠ wi ∧ vi ≠ xi ∧ vi ≠ zi ∧
          wi ≠ xi ∧ wi ≠ zi ∧ xi ≠ zi := by simpa [List.nodup_cons, and_assoc] using hvi5
      simp [List.nodup_cons, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.symm,
        h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2]
    exact triangleEdges_disjoint_of_five_distinct h5'

  have hdUZi_v : Disjoint (triangleEdges vi wi xi) Zi := by
    have h5' : [vi, wi, xi, ui, zi].Nodup := by
      simp [List.nodup_cons, hndI5.1.symm, hndI5.2.1.symm, hndI5.2.2.1.symm, hndI5.2.2.2.1,
        hndI5.2.2.2.2.1, hndI5.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.2.1,
        hndI5.2.2.2.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.2.2.2]
    have hd := triangleEdges_disjoint_of_five_distinct h5'
    change Disjoint (triangleEdges vi wi xi) (triangleEdges ui vi zi)
    rwa [triangleEdges_swap_first ui vi zi] at hd

  have hUu := blue_candidate_in_remaining c hQ hvi4 hTiR hQi he_i hfOld (Or.inl rfl)
  have hUv := blue_candidate_in_remaining c hQ hvi4 hTiR hQi he_i hfOld (Or.inr rfl)

  -- Step 3a: ¬ Disjoint Zi Qk via 2-for-3 exchange on (Ti, Tk, Zi, Qk, U_i^(u))
  have hdUuQk : Disjoint (triangleEdges ui wi xi) Qk := by
    apply disjoint_left.mpr
    intro e heU heQk
    rcases mem_triangleEdges.mp heQk with rfl | rfl | rfl
    · exact (mem_sdiff.mp he_k).2 (mem_sdiff.mp (hUu.2.1 heU)).1
    · rcases mem_triangleEdges.mp heU with heq | heq | heq
      · have hm : s(uk, xk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
        exact (mem_sdiff.mp hQkD.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
      · have hm1 : s(uk, xk) ∈ Qi := by rw [heq]; dsimp [Qi]; simp
        have hm2 : s(uk, xk) ∈ Qk := by dsimp [Qk]; simp
        exact disjoint_left.mp (hQ.2 hQi hQk hneQ) hm1 hm2
      · have hm : s(uk, xk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
        exact (mem_sdiff.mp hQkD.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
    · rcases mem_triangleEdges.mp heU with heq | heq | heq
      · have hm : s(vk, xk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
        exact (mem_sdiff.mp hQkD.2.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
      · have hm1 : s(vk, xk) ∈ Qi := by rw [heq]; dsimp [Qi]; simp
        have hm2 : s(vk, xk) ∈ Qk := by dsimp [Qk]; simp
        exact disjoint_left.mp (hQ.2 hQi hQk hneQ) hm1 hm2
      · have hm : s(vk, xk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
        exact (mem_sdiff.mp hQkD.2.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)

  have hnotDisZiQk : ¬ Disjoint Zi Qk := by
    intro hdZiQk
    exact c.rest_lexMaximum.no_two_to_three (typeFamily_subset _ _ _)
      hTi hTk hneT
      (c.specialFamily_subset_typeTwo hZi) (c.specialFamily_subset_typeTwo (hQ.1 hQk)) hUu.1
      ⟨s(ui, vi), by simp⟩ ⟨s(uk, vk), by simp⟩ hUu.2.2
      hdZiQk hdUZi_u hdUuQk hZiP₀ hQkP₀ (hUP₀ ui (Or.inl rfl))

  -- Step 3b: Choose α ∈ {ui, vi} with Disjoint (U_i^(α)) Zk, forcing ¬ Disjoint Zi Zk
  have hexAlpha : s(ui, xi) ∉ ({s(uk, zk), s(vk, zk)} : Finset (Sym2 V)) ∨
      s(vi, xi) ∉ ({s(uk, zk), s(vk, zk)} : Finset (Sym2 V)) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hmU, hmV⟩ := hboth
    have huiNeVi : ui ≠ vi := hndI5.1
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hmU hmV
    rcases hmU with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rcases hmV with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp_all [Sym2.eq_swap]

  have hnotDisZiZk : ¬ Disjoint Zi Zk := by
    intro hdZiZk
    rcases hexAlpha with hnotU | hnotV
    · have hdUuZk : Disjoint (triangleEdges ui wi xi) Zk := by
        apply disjoint_left.mpr
        intro e heU heZk
        rcases mem_triangleEdges.mp heZk with rfl | rfl | rfl
        · exact (mem_sdiff.mp he_k).2 (mem_sdiff.mp (hUu.2.1 heU)).1
        · rcases mem_triangleEdges.mp heU with heq | heq | heq
          · have hm : s(uk, zk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
            exact (mem_sdiff.mp hZkD.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
          · exact hnotU (by simp [heq])
          · have hm : s(uk, zk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
            exact (mem_sdiff.mp hZkD.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
        · rcases mem_triangleEdges.mp heU with heq | heq | heq
          · have hm : s(vk, zk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
            exact (mem_sdiff.mp hZkD.2.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
          · exact hnotU (by simp [heq])
          · have hm : s(vk, zk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
            exact (mem_sdiff.mp hZkD.2.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
      exact c.rest_lexMaximum.no_two_to_three (typeFamily_subset _ _ _)
        hTi hTk hneT
        (c.specialFamily_subset_typeTwo hZi) (c.specialFamily_subset_typeTwo hZk) hUu.1
        ⟨s(ui, vi), by simp⟩ ⟨s(uk, vk), by simp⟩ hUu.2.2
        hdZiZk hdUZi_u hdUuZk hZiP₀ hZkP₀ (hUP₀ ui (Or.inl rfl))
    · have hdUvZk : Disjoint (triangleEdges vi wi xi) Zk := by
        apply disjoint_left.mpr
        intro e heU heZk
        rcases mem_triangleEdges.mp heZk with rfl | rfl | rfl
        · exact (mem_sdiff.mp he_k).2 (mem_sdiff.mp (hUv.2.1 heU)).1
        · rcases mem_triangleEdges.mp heU with heq | heq | heq
          · have hm : s(uk, zk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
            exact (mem_sdiff.mp hZkD.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
          · exact hnotV (by simp [heq])
          · have hm : s(uk, zk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
            exact (mem_sdiff.mp hZkD.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
        · rcases mem_triangleEdges.mp heU with heq | heq | heq
          · have hm : s(vk, zk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
            exact (mem_sdiff.mp hZkD.2.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
          · exact hnotV (by simp [heq])
          · have hm : s(vk, zk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
            exact (mem_sdiff.mp hZkD.2.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
      exact c.rest_lexMaximum.no_two_to_three (typeFamily_subset _ _ _)
        hTi hTk hneT
        (c.specialFamily_subset_typeTwo hZi) (c.specialFamily_subset_typeTwo hZk) hUv.1
        ⟨s(ui, vi), by simp⟩ ⟨s(uk, vk), by simp⟩ hUv.2.2
        hdZiZk hdUZi_v hdUvZk hZiP₀ hZkP₀ (hUP₀ vi (Or.inr rfl))

  -- Extract blue edge g₁ ∈ Zi ∩ Qk and g₂ ∈ Zi ∩ Zk
  obtain ⟨g₁, hg₁Zi, hg₁Qk⟩ := not_disjoint_iff.mp hnotDisZiQk
  obtain ⟨g₂, hg₂Zi, hg₂Zk⟩ := not_disjoint_iff.mp hnotDisZiZk
  have hg₁Blue : g₁ ∈ ({s(ui, zi), s(vi, zi)} : Finset (Sym2 V)) ∧
      g₁ ∈ ({s(uk, xk), s(vk, xk)} : Finset (Sym2 V)) := by
    rcases mem_triangleEdges.mp hg₁Zi with rfl | rfl | rfl <;>
      rcases mem_triangleEdges.mp hg₁Qk with hqk | hqk | hqk
    · exact (hneSp hqk).elim
    · exact ((mem_sdiff.mp he_i).2 (mem_sdiff.mp (mem_sdiff.mp (hqk ▸ hQkD.1)).1).1).elim
    · exact ((mem_sdiff.mp he_i).2 (mem_sdiff.mp (mem_sdiff.mp (hqk ▸ hQkD.2.1)).1).1).elim
    · exact ((mem_sdiff.mp he_k).2 (mem_sdiff.mp (mem_sdiff.mp (hqk ▸ hZiD.1)).1).1).elim
    · exact ⟨by simp, by simp [hqk]⟩
    · exact ⟨by simp, by simp [hqk]⟩
    · exact ((mem_sdiff.mp he_k).2 (mem_sdiff.mp (mem_sdiff.mp (hqk ▸ hZiD.2.1)).1).1).elim
    · exact ⟨by simp, by simp [hqk]⟩
    · exact ⟨by simp, by simp [hqk]⟩

  have hg₂Blue : g₂ ∈ ({s(ui, zi), s(vi, zi)} : Finset (Sym2 V)) ∧
      g₂ ∈ ({s(uk, zk), s(vk, zk)} : Finset (Sym2 V)) := by
    rcases mem_triangleEdges.mp hg₂Zi with rfl | rfl | rfl <;>
      rcases mem_triangleEdges.mp hg₂Zk with hzk | hzk | hzk
    · exact (hneSp hzk).elim
    · exact ((mem_sdiff.mp he_i).2 (mem_sdiff.mp (mem_sdiff.mp (hzk ▸ hZkD.1)).1).1).elim
    · exact ((mem_sdiff.mp he_i).2 (mem_sdiff.mp (mem_sdiff.mp (hzk ▸ hZkD.2.1)).1).1).elim
    · exact ((mem_sdiff.mp he_k).2 (mem_sdiff.mp (mem_sdiff.mp (hzk ▸ hZiD.1)).1).1).elim
    · exact ⟨by simp, by simp [hzk]⟩
    · exact ⟨by simp, by simp [hzk]⟩
    · exact ((mem_sdiff.mp he_k).2 (mem_sdiff.mp (mem_sdiff.mp (hzk ▸ hZiD.2.1)).1).1).elim
    · exact ⟨by simp, by simp [hzk]⟩
    · exact ⟨by simp, by simp [hzk]⟩

  -- Endpoint deduction: xk ∈ {ui, vi}
  have hndKAll : uk ≠ vk ∧ uk ≠ wk ∧ uk ≠ xk ∧ uk ≠ zk ∧ vk ≠ wk ∧ vk ≠ xk ∧ vk ≠ zk ∧
      wk ≠ xk ∧ wk ≠ zk ∧ xk ≠ zk := by simpa [List.nodup_cons, and_assoc] using hvk5
  have hzi_ne_xk : zi ≠ xk := by
    rintro rfl
    rcases mem_insert.mp hg₂Blue.1 with hg₂Eq | hg₂Eq
    · rw [hg₂Eq] at hg₂Blue
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hg₂Blue
      rcases hg₂Blue.2 with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> simp_all
    · rw [mem_singleton.mp hg₂Eq] at hg₂Blue
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hg₂Blue
      rcases hg₂Blue.2 with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> simp_all

  have hxk_in : xk = ui ∨ xk = vi := by
    rcases mem_insert.mp hg₁Blue.1 with hg₁Eq | hg₁Eq
    · have hm := hg₁Eq ▸ hg₁Blue.2
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨_, h⟩ | ⟨rfl, _⟩) | (⟨_, h⟩ | ⟨rfl, _⟩)
      · exact (hzi_ne_xk h).elim
      · exact Or.inl rfl
      · exact (hzi_ne_xk h).elim
      · exact Or.inl rfl
    · have hm := (mem_singleton.mp hg₁Eq) ▸ hg₁Blue.2
      simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨_, h⟩ | ⟨rfl, _⟩) | (⟨_, h⟩ | ⟨rfl, _⟩)
      · exact (hzi_ne_xk h).elim
      · exact Or.inr rfl
      · exact (hzi_ne_xk h).elim
      · exact Or.inr rfl

  -- Combine xk ∈ {ui, vi} with s(wi, xi) = s(uk, wk)
  rcases Sym2.eq_iff.mp hf_eq with ⟨hwi, hxi⟩ | ⟨hwi, hxi⟩
  · -- wi = uk: s(uk, xk) ∈ Ti ⊆ support c.rest, contradicting Qk ∈ c.specialFamily
    have hmTi : s(uk, xk) ∈ Ti := by
      rw [← hwi]
      rcases hxk_in with rfl | rfl <;> simp [Ti, Sym2.eq_swap]
    exact (mem_sdiff.mp hQkD.1).2 (mem_support.mpr ⟨Ti, hTiR, hmTi⟩)
  · -- xi = uk: s(uk, xk) ∈ Qi ∩ Qk, contradicting Disjoint Qi Qk
    have hmQi : s(uk, xk) ∈ Qi := by
      rw [← hxi]
      rcases hxk_in with rfl | rfl <;> dsimp [Qi] <;> simp [Sym2.eq_swap]
    have hmQk : s(uk, xk) ∈ Qk := by dsimp [Qk]; simp
    exact disjoint_left.mp (hQ.2 hQi hQk hneQ) hmQi hmQk

include hQ in
/-- Step 4 Obstruction (`k ∈ B_out`): Zero non-private opposite edges into `B_out` books. -/
theorem step4_bout_obstruction
    {ui vi wi xi zi uk vk wk xk : V}
    (hvi5 : [ui, vi, wi, xi, zi].Nodup)
    (hvk4 : [uk, vk, wk, xk].Nodup)
    (hTi : triangleEdges ui vi wi ∈ c.typeTwo)
    (hQi : triangleEdges ui vi xi ∈ Q)
    (hZi : triangleEdges ui vi zi ∈ c.specialFamily)
    (he_i : s(ui, vi) ∈ c.newEdges)
    (hTk : triangleEdges uk vk wk ∈ c.typeTwo)
    (hQk : triangleEdges uk vk xk ∈ Q)
    (he_k : s(uk, vk) ∈ c.newEdges)
    (hfkRed : s(wk, xk) ∈ c.remainingEdges \ c.old)
    (hfkOut : s(wk, xk) ∉ c.newEdges)
    (hneT : triangleEdges ui vi wi ≠ triangleEdges uk vk wk)
    (hf_eq : s(wi, xi) = s(uk, wk)) : False := by
  let Ti := triangleEdges ui vi wi
  let Qi := triangleEdges ui vi xi
  let Zi := triangleEdges ui vi zi
  let Tk := triangleEdges uk vk wk
  let Qk := triangleEdges uk vk xk
  let Ck := triangleEdges vk wk xk
  let P₀ := (c.rest.erase Ti).erase Tk
  have hTiR : Ti ∈ c.rest := c.typeTwo_subset_rest hTi
  have hTkR : Tk ∈ c.rest := c.typeTwo_subset_rest hTk
  have hneQ : Qi ≠ Qk := by
    intro heq
    have h1 : Qi ∩ c.newEdges = {s(ui, vi)} :=
      c.specialFamily_colored.red_eq_singleton (hQ.1 hQi) (by simp [Qi]) he_i
    have h2 : Qk ∩ c.newEdges = {s(uk, vk)} :=
      c.specialFamily_colored.red_eq_singleton (hQ.1 hQk) (by simp [Qk]) he_k
    have hspEq : s(ui, vi) = s(uk, vk) :=
      singleton_injective (h1.symm.trans ((congrArg (· ∩ c.newEdges) heq).trans h2))
    have hm1 : s(ui, vi) ∈ Ti := by simp [Ti]
    have hm2 : s(ui, vi) ∈ Tk := by rw [hspEq]; simp [Tk]
    exact disjoint_left.mp (c.rest_packing.2 hTiR hTkR hneT) hm1 hm2
  have hndI5 : ui ≠ vi ∧ ui ≠ wi ∧ ui ≠ xi ∧ ui ≠ zi ∧ vi ≠ wi ∧ vi ≠ xi ∧ vi ≠ zi ∧
      wi ≠ xi ∧ wi ≠ zi ∧ xi ≠ zi := by simpa [List.nodup_cons, and_assoc] using hvi5
  have hvi4 : [ui, vi, wi, xi].Nodup := by
    simp [List.nodup_cons, hndI5.1, hndI5.2.1, hndI5.2.2.1, hndI5.2.2.2.2.1,
      hndI5.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.2.1]
  have hndK : uk ≠ vk ∧ uk ≠ wk ∧ uk ≠ xk ∧ vk ≠ wk ∧ vk ≠ xk ∧ wk ≠ xk := by
    simpa [List.nodup_cons, and_assoc] using hvk4

  have hZiD := special_triangle_blue_and_disjoint c hZi hTiR (by simp [Ti]) he_i
    hndI5.2.2.2.1 hndI5.2.2.2.2.2.2.1
  have hQiD := special_triangle_blue_and_disjoint c (hQ.1 hQi) hTiR (by simp [Ti]) he_i
    hndI5.2.2.1 hndI5.2.2.2.2.2.1
  have hQkD := special_triangle_blue_and_disjoint c (hQ.1 hQk) hTkR (by simp [Tk]) he_k
    hndK.2.2.1 hndK.2.2.2.2.1

  have hTkTri : Tk ∈ trianglesOn c.remainingEdges := c.rest_packing.1 hTkR
  have hukwkOld : s(uk, wk) ∈ c.oldRemaining := by
    have hneSpK : s(uk, wk) ≠ s(uk, vk) := fun h => hndK.2.2.2.1 (Sym2.congr_right.mp h).symm
    have hRem : s(uk, wk) ∈ c.remainingEdges := (mem_trianglesOn.mp hTkTri).2 (by simp [Tk])
    have hInOld : s(uk, wk) ∈ c.old := by
      by_contra hnOld
      have heq := card_le_one.mp (c.remaining_new_le_one hTkTri)
        s(uk, wk) (mem_sdiff.mpr ⟨by simp [Tk], hnOld⟩)
        s(uk, vk) (mem_sdiff.mpr ⟨by simp [Tk], (mem_sdiff.mp he_k).2⟩)
      exact hneSpK heq
    exact mem_sdiff.mpr ⟨hInOld, (mem_sdiff.mp hRem).2⟩
  have hvkwkOld : s(vk, wk) ∈ c.oldRemaining := by
    have hneSpK : s(vk, wk) ≠ s(uk, vk) := by
      intro h
      rw [Sym2.eq_swap] at h
      exact hndK.2.1 (Sym2.congr_left.mp h).symm
    have hRem : s(vk, wk) ∈ c.remainingEdges := (mem_trianglesOn.mp hTkTri).2 (by simp [Tk])
    have hInOld : s(vk, wk) ∈ c.old := by
      by_contra hnOld
      have heq := card_le_one.mp (c.remaining_new_le_one hTkTri)
        s(vk, wk) (mem_sdiff.mpr ⟨by simp [Tk], hnOld⟩)
        s(uk, vk) (mem_sdiff.mpr ⟨by simp [Tk], (mem_sdiff.mp he_k).2⟩)
      exact hneSpK heq
    exact mem_sdiff.mpr ⟨hInOld, (mem_sdiff.mp hRem).2⟩
  have hfOld : s(wi, xi) ∈ c.oldRemaining := hf_eq.symm ▸ hukwkOld

  -- Ck = triangleEdges vk wk xk ∈ typeFamily c.remainingEdges c.old 2
  have hCkType2 : Ck ∈ typeFamily c.remainingEdges c.old 2 := by
    have htriCk : IsTriangle Ck := isTriangle_triangleEdges hndK.2.2.2.1 hndK.2.2.2.2.1 hndK.2.2.2.2.2
    have hsubCk : Ck ⊆ c.remainingEdges := by
      intro e he
      rcases mem_triangleEdges.mp he with rfl | rfl | rfl
      · exact c.oldRemaining_subset_remaining hvkwkOld
      · exact c.oldRemaining_subset_remaining (mem_sdiff.mp hQkD.2.1).1
      · exact (mem_sdiff.mp hfkRed).1
    have hinterCk : Ck ∩ c.old = {s(vk, wk), s(vk, xk)} := by
      ext e
      simp only [Ck, mem_inter, mem_triangleEdges, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, heO⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact ((mem_sdiff.mp hfkRed).2 heO).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, (mem_sdiff.mp hvkwkOld).1⟩
        · exact ⟨Or.inr (Or.inl rfl), (mem_sdiff.mp (mem_sdiff.mp hQkD.2.1).1).1⟩
    have hpairNe : s(vk, wk) ≠ s(vk, xk) := fun h => hndK.2.2.2.2.2 (Sym2.congr_right.mp h)
    refine mem_typeFamily.mpr ⟨mem_trianglesOn.mpr ⟨htriCk, hsubCk⟩, ?_⟩
    rw [hinterCk, card_pair hpairNe]

  have hZiP₀ : Disjoint Zi (support P₀) :=
    hZiD.2.2.mono_right (support_mono (erase_subset Tk _))

  have hCkP₀ : Disjoint Ck (support P₀) := by
    apply disjoint_left.mpr
    intro e heCk heSup
    obtain ⟨X, hXP₀, heX⟩ := mem_support.mp heSup
    obtain ⟨hXneK, hX1⟩ := mem_erase.mp hXP₀
    obtain ⟨_, hXR⟩ := mem_erase.mp hX1
    rcases mem_triangleEdges.mp heCk with rfl | rfl | rfl
    · exact disjoint_left.mp (c.rest_packing.2 hTkR hXR hXneK.symm) (by simp [Tk]) heX
    · exact (mem_sdiff.mp hQkD.2.1).2 (mem_support.mpr ⟨X, hXR, heX⟩)
    · exact hfkOut (mem_sdiff.mpr ⟨mem_support.mpr ⟨X, hXR, heX⟩, (mem_sdiff.mp hfkRed).2⟩)

  have hUu := blue_candidate_in_remaining c hQ hvi4 hTiR hQi he_i hfOld (Or.inl rfl)
  have hUuP₀ : Disjoint (triangleEdges ui wi xi) (support P₀) := by
    apply disjoint_left.mpr
    intro e heU heSup
    obtain ⟨X, hXP₀, heX⟩ := mem_support.mp heSup
    obtain ⟨hXneK, hX1⟩ := mem_erase.mp hXP₀
    obtain ⟨hXneI, hXR⟩ := mem_erase.mp hX1
    rcases mem_triangleEdges.mp heU with rfl | rfl | rfl
    · exact disjoint_left.mp (c.rest_packing.2 hTiR hXR hXneI.symm) (by simp [Ti]) heX
    · exact (mem_sdiff.mp hQiD.1).2 (mem_support.mpr ⟨X, hXR, heX⟩)
    · rw [hf_eq] at heX
      exact disjoint_left.mp (c.rest_packing.2 hTkR hXR hXneK.symm) (by simp [Tk]) heX

  have hdUZi_u : Disjoint (triangleEdges ui wi xi) Zi := by
    have h5' : [ui, wi, xi, vi, zi].Nodup := by
      have h : ui ≠ vi ∧ ui ≠ wi ∧ ui ≠ xi ∧ ui ≠ zi ∧ vi ≠ wi ∧ vi ≠ xi ∧ vi ≠ zi ∧
          wi ≠ xi ∧ wi ≠ zi ∧ xi ≠ zi := by simpa [List.nodup_cons, and_assoc] using hvi5
      simp [List.nodup_cons, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.symm,
        h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2]
    exact triangleEdges_disjoint_of_five_distinct h5'

  have hdUuCk : Disjoint (triangleEdges ui wi xi) Ck := by
    apply disjoint_left.mpr
    intro e heU heCk
    rcases mem_triangleEdges.mp heCk with rfl | rfl | rfl
    · rcases mem_triangleEdges.mp heU with heq | heq | heq
      · have hm1 : s(vk, wk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
        have hm2 : s(vk, wk) ∈ Tk := by dsimp [Tk]; simp
        exact disjoint_left.mp (c.rest_packing.2 hTiR hTkR hneT) hm1 hm2
      · have hm : s(ui, xi) ∈ Tk := by rw [← heq]; dsimp [Tk]; simp
        exact (mem_sdiff.mp hQiD.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
      · have h1 : s(uk, wk) = s(vk, wk) := hf_eq.symm.trans heq.symm
        exact hndK.1 (Sym2.congr_left.mp h1)
    · rcases mem_triangleEdges.mp heU with heq | heq | heq
      · have hm : s(vk, xk) ∈ Ti := by rw [heq]; dsimp [Ti]; simp
        exact (mem_sdiff.mp hQkD.2.1).2 (mem_support.mpr ⟨Ti, hTiR, hm⟩)
      · have hm1 : s(vk, xk) ∈ Qi := by rw [heq]; dsimp [Qi]; simp
        have hm2 : s(vk, xk) ∈ Qk := by dsimp [Qk]; simp
        exact disjoint_left.mp (hQ.2 hQi hQk hneQ) hm1 hm2
      · have hm : s(vk, xk) ∈ Tk := by rw [heq, hf_eq]; dsimp [Tk]; simp
        exact (mem_sdiff.mp hQkD.2.1).2 (mem_support.mpr ⟨Tk, hTkR, hm⟩)
    · exact (mem_sdiff.mp hfkRed).2 (mem_sdiff.mp (hUu.2.1 heU)).1

  have hnotDisZiCk : ¬ Disjoint Zi Ck := by
    intro hdZiCk
    exact c.rest_lexMaximum.no_two_to_three (typeFamily_subset _ _ _)
      hTi hTk hneT
      (c.specialFamily_subset_typeTwo hZi) hCkType2 hUu.1
      ⟨s(ui, vi), by simp⟩ ⟨s(vk, wk), by dsimp [Ck]; simp⟩ hUu.2.2
      hdZiCk hdUZi_u hdUuCk hZiP₀ hCkP₀ hUuP₀

  obtain ⟨g, hgZi, hgCk⟩ := not_disjoint_iff.mp hnotDisZiCk
  have hgForced : ∃ αi : V, (αi = ui ∨ αi = vi) ∧ s(vk, xk) = s(αi, zi) := by
    rcases mem_triangleEdges.mp hgZi with rfl | rfl | rfl <;>
      rcases mem_triangleEdges.mp hgCk with hck | hck | hck
    · exact ((mem_sdiff.mp he_i).2 (mem_sdiff.mp (hck ▸ hvkwkOld)).1).elim
    · exact ((mem_sdiff.mp he_i).2 (mem_sdiff.mp (mem_sdiff.mp (hck ▸ hQkD.2.1)).1).1).elim
    · exact (hfkOut (hck ▸ he_i)).elim
    · exact ((mem_sdiff.mp hZiD.1).2 (mem_support.mpr ⟨Tk, hTkR, hck ▸ (by simp [Tk])⟩)).elim
    · exact ⟨ui, Or.inl rfl, hck.symm⟩
    · exact ((mem_sdiff.mp hfkRed).2 (mem_sdiff.mp (mem_sdiff.mp (hck ▸ hZiD.1)).1).1).elim
    · exact ((mem_sdiff.mp hZiD.2.1).2 (mem_support.mpr ⟨Tk, hTkR, hck ▸ (by simp [Tk])⟩)).elim
    · exact ⟨vi, Or.inr rfl, hck.symm⟩
    · exact ((mem_sdiff.mp hfkRed).2 (mem_sdiff.mp (mem_sdiff.mp (hck ▸ hZiD.2.1)).1).1).elim

  obtain ⟨αi, hαi, hvxk_eq⟩ := hgForced
  have hαiQiNotRest : s(αi, xi) ∉ support c.rest ∧ s(αi, xi) ∈ c.old ∧ s(αi, xi) ∈ Qi := by
    rcases hαi with rfl | rfl
    · exact ⟨(mem_sdiff.mp hQiD.1).2, (mem_sdiff.mp (mem_sdiff.mp hQiD.1).1).1, by simp [Qi]⟩
    · exact ⟨(mem_sdiff.mp hQiD.2.1).2, (mem_sdiff.mp (mem_sdiff.mp hQiD.2.1).1).1, by simp [Qi]⟩
  have hαiTiRest : s(αi, wi) ∈ support c.rest := by
    refine mem_support.mpr ⟨Ti, hTiR, ?_⟩
    rcases hαi with rfl | rfl <;> simp [Ti]

  -- Check all 4 endpoint orientations of s(wi, xi) = s(uk, wk) and s(vk, xk) = s(αi, zi)
  rcases Sym2.eq_iff.mp hf_eq with ⟨hwi, hxi⟩ | ⟨hwi, hxi⟩ <;>
    rcases Sym2.eq_iff.mp hvxk_eq with ⟨hvk, hxk⟩ | ⟨hvk, hxk⟩
  · -- (uk, wk) = (wi, xi), (vk, xk) = (αi, zi) => s(vk, wk) = s(αi, xi) ∈ Tk ∩ (O' \ support P')
    have hmTk : s(αi, xi) ∈ Tk := by rw [← hvk, hxi]; dsimp [Tk]; simp
    exact hαiQiNotRest.1 (mem_support.mpr ⟨Tk, hTkR, hmTk⟩)
  · -- (uk, wk) = (wi, xi), (vk, xk) = (zi, αi) => s(uk, xk) = s(wi, αi) ∈ Qk ∩ Ti
    have hmRest : s(uk, xk) ∈ support c.rest := by
      rw [← hwi, hxk, Sym2.eq_swap]; exact hαiTiRest
    exact (mem_sdiff.mp hQkD.1).2 hmRest
  · -- (uk, wk) = (xi, wi), (vk, xk) = (αi, zi) => s(uk, vk) = s(xi, αi) ∈ N ∩ c.old
    have hmOld : s(uk, vk) ∈ c.old := by
      rw [← hxi, hvk, Sym2.eq_swap]; exact hαiQiNotRest.2.1
    exact (mem_sdiff.mp he_k).2 hmOld
  · -- (uk, wk) = (xi, wi), (vk, xk) = (zi, αi) => s(uk, xk) = s(xi, αi) ∈ Qk ∩ Qi
    have hmQi : s(uk, xk) ∈ Qi := by
      rw [← hxi, hxk, Sym2.eq_swap]; exact hαiQiNotRest.2.2
    have hmQk : s(uk, xk) ∈ Qk := by dsimp [Qk]; simp
    exact disjoint_left.mp (hQ.2 hQi hQk hneQ) hmQi hmQk

/-- **Core Coverage Theorem**: `remainingCoreCover c hQ` covers every triangle of `c.remainingEdges`. -/
theorem remainingCoreCover_covers :
    IsCover (trianglesOn c.remainingEdges) (remainingCoreCover c hQ) := by
  let K := activePages c hQ
  have hK : IsPacking c.specialFamily K := activePages_packing c hQ
  intro T hT
  by_contra hnot
  have hdD : Disjoint T (remainingCoreCover c hQ) :=
    disjoint_left.mpr (fun e heT heD => hnot ⟨e, mem_inter.mpr ⟨heT, heD⟩⟩)
  have hdBase : Disjoint T (coreBase c K) := hdD.mono_right subset_union_left
  have hdOpp : Disjoint T (oppOutEdges c hQ) := hdD.mono_right subset_union_right
  have hdNew : Disjoint T c.newEdges := hdBase.mono_right (newEdges_subset_coreBase c K)

  -- T meets every page of some book p in corePages c K
  obtain ⟨p, hpMeet⟩ := Books.exists_book_all_pages_meet (coreEveryChoiceMeets c hK) hT
  have hTp : ¬ Disjoint T p.val := hpMeet p.val (Layered.mem_twoLayerPages.mpr (Or.inl rfl))
  have hpPair : p.val ∈ pairedRest c K := by
    by_contra hunp
    obtain ⟨e, heT, hep⟩ := not_disjoint_iff.mp hTp
    exact disjoint_left.mp hdBase heT
      (mem_union_left _ (mem_support.mpr ⟨p.val, mem_sdiff.mpr ⟨p.property, hunp⟩, hep⟩))
  obtain ⟨_, Qi, hQiK, hQiRed⟩ := (mem_pairedRest c).mp hpPair
  have hQiQ : Qi ∈ Q := activePages_subset_Q c hQ hQiK
  have hTQi : ¬ Disjoint T Qi :=
    hpMeet Qi (Layered.mem_twoLayerPages.mpr (Or.inr ⟨hQiK, hQiRed⟩))

  -- Extract canonical geometry of book i = (Ti, Qi)
  obtain ⟨i, ui, vi, wi, xi, hiVal, hvi4, hpEq, hqEq, hsp_i, he_i, hpages_i, hopp_i⟩ :=
    paired_book_geometry c hQ p.property hQiQ hQiRed
  have hTi_typeTwo : triangleEdges ui vi wi ∈ c.typeTwo := by
    rw [← hpEq, ← hiVal]; exact i.property
  have hQi_in_Q : triangleEdges ui vi xi ∈ Q := by
    rw [← hqEq]; exact hQiQ
  have hspNotT : s(ui, vi) ∉ T := fun hm => disjoint_left.mp hdNew hm he_i
  have hxNonempty : (T ∩ triangleEdges ui vi wi).Nonempty := by
    obtain ⟨e, heT, hep⟩ := not_disjoint_iff.mp hTp
    exact ⟨e, mem_inter.mpr ⟨heT, hpEq ▸ hep⟩⟩
  have hyNonempty : (T ∩ triangleEdges ui vi xi).Nonempty := by
    obtain ⟨e, heT, heq⟩ := not_disjoint_iff.mp hTQi
    exact ⟨e, mem_inter.mpr ⟨heT, hqEq ▸ heq⟩⟩
  have hTtri : IsTriangle T := (mem_trianglesOn.mp hT).1
  have hfiMemT : s(wi, xi) ∈ T :=
    two_page_opposite_mem hTtri hvi4 hspNotT hxNonempty hyNonempty
  have hfiRem : s(wi, xi) ∈ c.remainingEdges := (mem_trianglesOn.mp hT).2 hfiMemT
  have hfiNotD : s(wi, xi) ∉ remainingCoreCover c hQ :=
    fun hm => disjoint_left.mp hdD hfiMemT hm
  have hfiNotNew : s(wi, xi) ∉ c.newEdges :=
    fun hm => disjoint_left.mp hdNew hfiMemT hm

  -- Step 1: Qi ∉ rootPages, so Qi ∉ privPages and f_i = s(wi, xi) ∈ c.oldRemaining
  have hQiNotRoot : Qi ∉ rootPages c hQ := by
    intro hroot
    obtain ⟨_, k, hkRoot, hQi_in_k⟩ := (mem_rootPages c hQ).mp hroot
    have hik : i = k := by
      by_contra hne
      obtain ⟨e, he⟩ := c.specialFamily_colored.member_nonempty (hQ.1 hQiQ)
      have hQi_in_i : Qi ∈ (TwoLayer.book c hQ i).pages := by
        rw [hpages_i]; simp
      exact disjoint_left.mp (TwoLayer.books_disjoint c hQ hne)
        (mem_support.mpr ⟨Qi, hQi_in_i, he⟩)
        (mem_support.mpr ⟨Qi, hQi_in_k, he⟩)
    subst hik
    have hfiOpp : s(wi, xi) ∈ oppOutEdges c hQ :=
      mem_biUnion.mpr ⟨i, hkRoot, by simp [hopp_i]⟩
    exact disjoint_left.mp hdOpp hfiMemT hfiOpp

  have hQiNotPriv : triangleEdges ui vi xi ∉ privPages c Q := by
    rw [← hqEq]
    rcases (mem_activePages_iff c hQ).mp hQiK with ⟨_, hnp | hr⟩
    · exact hnp
    · exact (hQiNotRoot hr).elim

  have hfiOld : s(wi, xi) ∈ c.oldRemaining := by
    have hinOld : s(wi, xi) ∈ c.old := by
      by_contra hnOld
      exact hQiNotPriv (OppositeEdges.pair_mem_privateRed c hQ hTi_typeTwo hQi_in_Q
        he_i (mem_sdiff.mpr ⟨hfiRem, hnOld⟩) hfiNotNew)
    exact mem_sdiff.mpr ⟨hinOld, (mem_sdiff.mp hfiRem).2⟩

  have hTi_in_rest : triangleEdges ui vi wi ∈ c.rest := by
    rw [← hpEq]; exact p.property
  obtain ⟨zi, hvi5, hZiS, _⟩ := nonprivate_third_vertex c hvi4
    hTi_in_rest hQi_in_Q he_i hQiNotPriv

  -- Step 2: f_i = s(wi, xi) ∈ support c.rest (via 1-for-2 exchange), hence lies in some Tk ∈ pairedRest K
  have hfiInRest : s(wi, xi) ∈ support c.rest := by
    by_contra hnotRest
    let Ti := triangleEdges ui vi wi
    have hTiR : Ti ∈ c.rest := hTi_in_rest
    have hndI5 : ui ≠ vi ∧ ui ≠ wi ∧ ui ≠ xi ∧ ui ≠ zi ∧ vi ≠ wi ∧ vi ≠ xi ∧ vi ≠ zi ∧
        wi ≠ xi ∧ wi ≠ zi ∧ xi ≠ zi := by simpa [List.nodup_cons, and_assoc] using hvi5
    have hZiD := special_triangle_blue_and_disjoint c hZiS hTiR (by simp [Ti]) he_i
      hndI5.2.2.2.1 hndI5.2.2.2.2.2.2.1
    have hQiD := special_triangle_blue_and_disjoint c (hQ.1 hQi_in_Q) hTiR (by simp [Ti]) he_i
      hndI5.2.2.1 hndI5.2.2.2.2.2.1
    have hUu := blue_candidate_in_remaining c hQ hvi4 hTiR hQi_in_Q he_i hfiOld (Or.inl rfl)
    have hdUZi : Disjoint (triangleEdges ui wi xi) (triangleEdges ui vi zi) := by
      have h5' : [ui, wi, xi, vi, zi].Nodup := by
        simp [List.nodup_cons, hndI5.1, hndI5.2.1, hndI5.2.2.1, hndI5.2.2.2.1,
          hndI5.2.2.2.2.1.symm, hndI5.2.2.2.2.2.1.symm, hndI5.2.2.2.2.2.2.1,
          hndI5.2.2.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.2.2.1, hndI5.2.2.2.2.2.2.2.2.2]
      exact triangleEdges_disjoint_of_five_distinct h5'
    have hdUuErase : Disjoint (triangleEdges ui wi xi) (support (c.rest.erase Ti)) := by
      apply disjoint_left.mpr
      intro e heU heSup
      obtain ⟨X, hXE, heX⟩ := mem_support.mp heSup
      obtain ⟨hXne, hXR⟩ := mem_erase.mp hXE
      rcases mem_triangleEdges.mp heU with rfl | rfl | rfl
      · exact disjoint_left.mp (c.rest_packing.2 hTiR hXR hXne.symm) (by simp [Ti]) heX
      · exact (mem_sdiff.mp hQiD.1).2 (mem_support.mpr ⟨X, hXR, heX⟩)
      · exact hnotRest (mem_support.mpr ⟨X, hXR, heX⟩)
    exact c.rest_lexMaximum.no_one_to_two (typeFamily_subset _ _ _)
      hTi_typeTwo (c.specialFamily_subset_typeTwo hZiS) hUu.1
      ⟨s(ui, vi), by simp⟩ hUu.2.2 hdUZi hZiD.2.2 hdUuErase

  obtain ⟨pk, hpkR, hfiPk⟩ := mem_support.mp hfiInRest
  have hpkPair : pk ∈ pairedRest c K := by
    by_contra hunp
    exact disjoint_left.mp hdBase hfiMemT
      (mem_union_left _ (mem_support.mpr ⟨pk, mem_sdiff.mpr ⟨hpkR, hunp⟩, hfiPk⟩))
  have hpkNeTi : triangleEdges ui vi wi ≠ pk := by
    rintro rfl
    have hnd : ui ≠ wi ∧ ui ≠ xi ∧ vi ≠ wi ∧ vi ≠ xi ∧ wi ≠ xi := by
      have h : ui ≠ vi ∧ ui ≠ wi ∧ ui ≠ xi ∧ vi ≠ wi ∧ vi ≠ xi ∧ wi ≠ xi := by
        simpa [List.nodup_cons, and_assoc] using hvi4
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    simp only [mem_triangleEdges, Sym2.eq_iff] at hfiPk
    rcases hfiPk with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp_all

  obtain ⟨_, Qk, hQkK, hQkRed⟩ := (mem_pairedRest c).mp hpkPair
  have hQkQ : Qk ∈ Q := activePages_subset_Q c hQ hQkK
  obtain ⟨k, ak, bk, wk, xk, hkVal, hvk4_raw, hpkEq, hqkEq, hsp_k, he_k, hpages_k, hopp_k⟩ :=
    paired_book_geometry c hQ hpkR hQkQ hQkRed

  -- Orient (ak, bk) as (uk, vk) so that s(wi, xi) = s(uk, wk)
  have hfiSpoke : s(wi, xi) = s(ak, wk) ∨ s(wi, xi) = s(bk, wk) := by
    rw [hpkEq] at hfiPk
    rcases mem_triangleEdges.mp hfiPk with heq | heq | heq
    · exact ((mem_sdiff.mp he_k).2 (heq ▸ (mem_sdiff.mp hfiOld).1)).elim
    · exact Or.inl heq
    · exact Or.inr heq

  have horiented : ∃ uk vk : V,
      [uk, vk, wk, xk].Nodup ∧
      pk = triangleEdges uk vk wk ∧ Qk = triangleEdges uk vk xk ∧
      s(uk, vk) ∈ c.newEdges ∧ s(wi, xi) = s(uk, wk) := by
    rcases hfiSpoke with hA | hB
    · exact ⟨ak, bk, hvk4_raw, hpkEq, hqkEq, he_k, hA⟩
    · have hswap4 : [bk, ak, wk, xk].Nodup := by
        have h : ak ≠ bk ∧ ak ≠ wk ∧ ak ≠ xk ∧ bk ≠ wk ∧ bk ≠ xk ∧ wk ≠ xk := by
          simpa [List.nodup_cons, and_assoc] using hvk4_raw
        simp [List.nodup_cons, h.1.symm, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2]
      exact ⟨bk, ak, hswap4,
        hpkEq.trans (triangleEdges_swap_first ak bk wk).symm,
        hqkEq.trans (triangleEdges_swap_first ak bk xk).symm,
        Sym2.eq_swap ▸ he_k, hB⟩

  obtain ⟨uk, vk, hvk4, hpkUK, hqkUK, he_uk, hf_eq⟩ := horiented
  have hTk_typeTwo : triangleEdges uk vk wk ∈ c.typeTwo := by
    rw [← hpkUK, ← hkVal]; exact k.property
  have hTk_in_rest : triangleEdges uk vk wk ∈ c.rest := by
    rw [← hpkUK]; exact hpkR
  have hQk_in_Q : triangleEdges uk vk xk ∈ Q := by
    rw [← hqkUK]; exact hQkQ
  have hneTiTk : triangleEdges ui vi wi ≠ triangleEdges uk vk wk := by
    rw [← hpkUK]; exact hpkNeTi

  -- Dispatch to Step 3 (Qk ∉ privPages) or Step 4 (Qk ∈ rootPages)
  rcases (mem_activePages_iff c hQ).mp hQkK with ⟨_, hQkNP | hQkRoot⟩
  · -- Step 3: Qk ∉ privPages
    have hQkNP' : triangleEdges uk vk xk ∉ privPages c Q := by
      rw [← hqkUK]; exact hQkNP
    obtain ⟨zk, hvk5, hZkS, _⟩ := nonprivate_third_vertex c hvk4
      hTk_in_rest hQk_in_Q he_uk hQkNP'
    exact step3_nonprivate_obstruction c hQ hvi5 hvk5 hTi_typeTwo hQi_in_Q hZiS he_i
      hTk_typeTwo hQk_in_Q hZkS he_uk hneTiTk hf_eq
  · -- Step 4: Qk ∈ rootPages => k ∈ helperRoots
    obtain ⟨_, k', hk'Root, hQk_in_k'⟩ := (mem_rootPages c hQ).mp hQkRoot
    have hkk' : k = k' := by
      by_contra hne
      obtain ⟨e, he⟩ := c.specialFamily_colored.member_nonempty (hQ.1 hQkQ)
      have hQk_in_k : Qk ∈ (TwoLayer.book c hQ k).pages := by
        rw [hpages_k]; simp
      exact disjoint_left.mp (TwoLayer.books_disjoint c hQ hne)
        (mem_support.mpr ⟨Qk, hQk_in_k, he⟩)
        (mem_support.mpr ⟨Qk, hQk_in_k', he⟩)
    subst hkk'
    obtain ⟨e_opp, hop_k', he_opp_rem, he_opp_out⟩ := mem_oppositeBooks.mp hk'Root
    have hop_eq : s(wk, xk) = e_opp := Option.some.inj (hopp_k.symm.trans hop_k')
    subst hop_eq
    have hfkRed : s(wk, xk) ∈ c.remainingEdges \ c.old :=
      c.remaining_sdiff_oldRemaining ▸ he_opp_rem
    exact step4_bout_obstruction c hQ hvi5 hvk4 hTi_typeTwo hQi_in_Q hZiS he_i
      hTk_typeTwo hQk_in_Q he_uk hfkRed he_opp_out hneTiTk hf_eq

end GeometryHelpers

end OppositeElimination

namespace Construction

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {edges : Finset (Sym2 V)} (c : Construction edges)

/-- Exact partition `h_hat + h_0 = h` on `(c, r)`:
`|helperRoots| + |privZeroPages| = |privateRedPages|`. -/
theorem helperRoots_add_privZeroPages_card (r : RefinedConstruction c) :
    (HelperArborescence.helperRoots c r.second_maximum.1).card +
      (OppositeElimination.privZeroPages c r.second_maximum.1).card =
    (privateRedPages c.specialFamily c.newEdges r.second).card :=
  OppositeElimination.helperRoots_add_privZeroPages_card c r.second_maximum.1

/-- **Theorem 1.1 (`exists_opposite_elimination_cover`)**: Explicit transversal `C_core` of `G`
eliminating all non-private opposite edges (`(5'')`):
`|C_core| + 2 * c ≤ 3 * n + h_hat + 2 * h_0`. -/
theorem exists_opposite_elimination_cover (r : RefinedConstruction c) :
    ∃ C, IsCover (trianglesOn edges) C ∧
      C.card + 2 * r.second.card ≤
        3 * c.initial.card +
          (HelperArborescence.helperRoots c r.second_maximum.1).card +
          2 * (OppositeElimination.privZeroPages c r.second_maximum.1).card := by
  let D := OppositeElimination.remainingCoreCover c r.second_maximum.1
  have hD : IsCover (trianglesOn c.remainingEdges) D :=
    OppositeElimination.remainingCoreCover_covers c r.second_maximum.1
  have hDcard : D.card + 2 * r.second.card ≤
      3 * c.rest.card + (HelperArborescence.helperRoots c r.second_maximum.1).card +
        2 * (OppositeElimination.privZeroPages c r.second_maximum.1).card :=
    OppositeElimination.remainingCoreCover_card_le c r.second_maximum.1
  have hres : IsCover (residual (trianglesOn edges) (support c.first)) D := by
    rw [← trianglesOn_sdiff]
    exact hD
  refine ⟨support c.first ∪ D, cover_union_residual hres, ?_⟩
  have hsize := c.first_packing.card_support_uniform
    (fun _ hT => trianglesOn_card (c.first_packing.1 hT))
  have hu := card_union_le (support c.first) D
  have hp := c.first_rest_card_le
  omega

/-- **Theorem 1.1 (`opposite_elimination_cover`)**: Inequality `(5'')` on `(c, r)`:
`τ(G) + 2 * c ≤ 3 * n + h_hat + 2 * h_0`. -/
theorem opposite_elimination_cover (r : RefinedConstruction c) :
    transversalNumber (trianglesOn edges) + 2 * r.second.card ≤
      3 * c.initial.card +
        (HelperArborescence.helperRoots c r.second_maximum.1).card +
        2 * (OppositeElimination.privZeroPages c r.second_maximum.1).card := by
  obtain ⟨C, hC, hc⟩ := c.exists_opposite_elimination_cover r
  have ht := hC.number_le
  omega

end Construction

end TuzaBound
end

section
-- TuzaBound.Main
/-
Copyright (c) 2026 Sichen Wang, Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, which also
reproduces the MIT license of the portions by Sichen Wang.
Adapted and extended from https://github.com/sichen-wang/tuza-lean (Lean v4.32.0 -> v4.35.0, namespace TuzaBound).
-/

/-!
# Main Theorems: `29 * τ(G) ≤ 81 * ν(G)` (`τ(G) ≤ (81 / 29) * ν(G)`) and `250 * τ(G) ≤ 699 * ν(G)`

1. **Main Theorem (`29 * tau G ≤ 81 * nu G`, `(81 / 29) * ν(G) ≈ 2.793103 * ν(G)`)**:
   Combines the six simultaneous transversal inequalities `(3)`, unrelaxed `(4'')`, `(5)`,
   opposite-elimination `(5'')`, and elementary non-recursive `(6a)` and `(6b)`
   with integer weights `(10, 4, 8, 1, 2, 4)` (`(10, 1, 8, 1, 2, 4)` after clearing `4 *` in
   `(4'')`) to prove `29 * tau G ≤ 81 * nu G` unconditionally for every finite simple graph
   `G : SimpleGraph V`.
2. **Intermediate Bound (`250 * tau G ≤ 699 * nu G`, `2.796 * ν(G)`) & Wang Corollary (`165 / 59`)**:
   Retains the full explicit 5-inequality proof `(3) + (4') + (5) + (6a) + (6c)` (`tuza_bound_nat`,
   `tuza_bound`, `exists_small_triangle_transversal`), derives it as a 1-line corollary of `81 / 29`
   (`bound_699_250_from_81_29`), recovers Sichen Wang's `59 * tau G ≤ 165 * nu G`
   (`wang_bound_from_699_250`), and certifies non-vacuity on `K_4 = (⊤ : SimpleGraph (Fin 4))`
   (`tau = 2`, `nu = 1`).
-/


namespace TuzaBound

open Finset

section ArbitraryGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Construction

variable {edges : Finset (Sym2 V)} (c : Construction edges)

/-- Equation `(3)`: `τ(G) + a ≤ 3n`. -/
theorem first_cover :
    transversalNumber (trianglesOn edges) + c.first.card ≤ 3 * c.initial.card :=
  FirstCover.transversalNumber_add_typeOne_packing_le c.initial_maximum c.first_maximum.1

/-- Sichen Wang's original four estimates (`(3)`, `(4)` with `+3/8 h`, `(5)`, and merged `(6)`). -/
theorem four_covers (r : RefinedConstruction c) :
    (transversalNumber (trianglesOn edges) + c.first.card ≤ 3 * c.initial.card) ∧
    (8 * transversalNumber (trianglesOn edges) + 8 * r.second.card ≤
      12 * c.initial.card + 20 * c.first.card + 12 * c.typeTwo.card +
        3 * (privateRedPages c.specialFamily c.newEdges r.second).card) ∧
    (transversalNumber (trianglesOn edges) + r.second.card + r.third.card ≤
      3 * c.initial.card) ∧
    (4 * transversalNumber (trianglesOn edges) + 4 * c.typeTwo.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
      12 * c.initial.card + 9 * r.second.card + 6 * r.third.card) :=
  ⟨c.first_cover, TwoLayer.random_cover c r.second_maximum.1, c.full_book_cover r,
    c.fourth_cover r.second_maximum r.third_maximum⟩

/-- The five simultaneous transversal estimates `(3)`, `(4')`, `(5)`, `(6a)`, and `(6c)`
for the same choices of `P, A, P', Q, Q_1`. -/
theorem five_covers (r : RefinedConstruction c) :
    (transversalNumber (trianglesOn edges) + c.first.card ≤ 3 * c.initial.card) ∧
    (4 * transversalNumber (trianglesOn edges) + 4 * r.second.card ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (privateRedPages c.specialFamily c.newEdges r.second).card) ∧
    (transversalNumber (trianglesOn edges) + r.second.card + r.third.card ≤
      3 * c.initial.card) ∧
    (transversalNumber (trianglesOn edges) + c.typeTwo.card + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
      3 * c.initial.card + 3 * r.second.card +
        (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
          c.newEdges r.third).card) ∧
    (3 * transversalNumber (trianglesOn edges) + 3 * c.typeTwo.card +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
      9 * c.initial.card + 6 * r.second.card + 8 * r.third.card) :=
  ⟨c.first_cover,
   c.helper_arborescence_random_cover r,
   c.full_book_cover r,
   (c.unmerged_colored_covers r).1,
   (c.unmerged_colored_covers r).2⟩

/-- Strengthened integer combination retaining the positive private-spine slacks `7 * h + 28 * h_1`. -/
theorem bound_with_private_slack (r : RefinedConstruction c) :
    500 * transversalNumber (trianglesOn edges) +
      7 * (privateRedPages c.specialFamily c.newEdges r.second).card +
      28 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
      1398 * c.initial.card := by
  obtain ⟨hfirst, hcut, hbooks, hcolA, hcolC⟩ := c.five_covers r
  exact five_bounds_arithmetic hfirst hcut hbooks hcolA hcolC

/-- Cleared-denominator `699 / 250` bound on `(c, r)`. -/
theorem bound_with_residual (r : RefinedConstruction c) :
    250 * transversalNumber (trianglesOn edges) ≤ 699 * c.initial.card := by
  obtain ⟨hfirst, hcut, hbooks, hcolA, hcolC⟩ := c.five_covers r
  exact five_bounds_arithmetic_250_699 hfirst hcut hbooks hcolA hcolC

/-- The six simultaneous elementary transversal estimates `(3)`, unrelaxed `(4'')`, `(5)`,
opposite-elimination `(5'')`, `(6a)`, and `(6b)` on `(c, r)`. -/
theorem six_covers_81_29 (r : RefinedConstruction c) :
    (transversalNumber (trianglesOn edges) + c.first.card ≤ 3 * c.initial.card) ∧
    (4 * transversalNumber (trianglesOn edges) + 4 * r.second.card ≤
      6 * c.initial.card + 10 * c.first.card + 6 * c.typeTwo.card +
        (HelperArborescence.helperRoots c r.second_maximum.1).card) ∧
    (transversalNumber (trianglesOn edges) + r.second.card + r.third.card ≤
      3 * c.initial.card) ∧
    (transversalNumber (trianglesOn edges) + 2 * r.second.card ≤
      3 * c.initial.card +
        (HelperArborescence.helperRoots c r.second_maximum.1).card +
        2 * (OppositeElimination.privZeroPages c r.second_maximum.1).card) ∧
    (transversalNumber (trianglesOn edges) + c.typeTwo.card + 2 * r.third.card +
      (privateRedPages c.specialFamily c.newEdges r.second).card ≤
      3 * c.initial.card + 3 * r.second.card +
        (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
          c.newEdges r.third).card) ∧
    (transversalNumber (trianglesOn edges) + c.typeTwo.card +
      (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
      3 * c.initial.card + 2 * r.second.card + 3 * r.third.card) :=
  ⟨c.first_cover,
   c.helper_arborescence_random_cover_unrelaxed r,
   c.full_book_cover r,
   c.opposite_elimination_cover r,
   c.unmerged_cover_6a r,
   c.unmerged_cover_6b r⟩

/-- Strengthened `81 / 29` integer combination retaining the residual private-spine slack `2 * h_1`:
`29 * τ(G) + 2 * h_1 ≤ 81 * n`. -/
theorem bound_81_29_with_slack (r : RefinedConstruction c) :
    29 * transversalNumber (trianglesOn edges) +
      2 * (privateRedPages (residual c.specialFamily (blueEdges c.newEdges r.second))
        c.newEdges r.third).card ≤
      81 * c.initial.card := by
  obtain ⟨hb3, hb4pp, hb5, hb5pp, hb6a, hb6b⟩ := c.six_covers_81_29 r
  exact six_bounds_arithmetic_29_81 (c.helperRoots_add_privZeroPages_card r)
    hb3 hb4pp hb5 hb5pp hb6a hb6b

/-- Cleared-denominator `81 / 29` bound on `(c, r)`: `29 * τ(G) ≤ 81 * n`. -/
theorem bound_81_29 (r : RefinedConstruction c) :
    29 * transversalNumber (trianglesOn edges) ≤ 81 * c.initial.card := by
  obtain ⟨hb3, hb4pp, hb5, hb5pp, hb6a, hb6b⟩ := c.six_covers_81_29 r
  exact six_bounds_arithmetic_29_81_simple (c.helperRoots_add_privZeroPages_card r)
    hb3 hb4pp hb5 hb5pp hb6a hb6b

end Construction

/-- The `81 / 29` bound for the triangle family of any finite edge set. -/
theorem triangles_bound_81_29 (edges : Finset (Sym2 V)) :
    29 * transversalNumber (trianglesOn edges) ≤ 81 * packingNumber (trianglesOn edges) := by
  obtain ⟨c⟩ := exists_construction edges
  obtain ⟨r⟩ := exists_refinedConstruction c
  have h := c.bound_81_29 r
  rw [c.initial_maximum.card_eq] at h
  exact h

/-- **Theorem 1.2 (Natural-Number Form)**: Every finite simple graph `G` satisfies
`29 * τ(G) ≤ 81 * ν(G)`. -/
theorem tuza_bound_81_29_nat (G : SimpleGraph V) : 29 * tau G ≤ 81 * nu G :=
  triangles_bound_81_29 (graphEdges G)

/-- **Theorem 1.2 (Rational Form)**: Every finite simple graph `G` satisfies
`τ(G) ≤ (81 / 29) * ν(G) ≈ 2.79310345 * ν(G)`. -/
theorem tuza_bound_81_29 (G : SimpleGraph V) : (tau G : ℚ) ≤ (81 / 29 : ℚ) * nu G := by
  have h : (29 : ℚ) * tau G ≤ 81 * nu G := by exact_mod_cast tuza_bound_81_29_nat G
  linarith

/-- **Theorem 1.2 (Explicit Transversal Witness)**: Every finite simple graph `G` has an edge subset
`C ⊆ E(G)` meeting every triangle of `G` with `29 * |C| ≤ 81 * ν(G)`. -/
theorem exists_small_triangle_transversal_81_29 (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ graphEdges G ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      29 * C.card ≤ 81 * nu G := by
  obtain ⟨C, hsub, hcover, hcard⟩ := exists_graph_minimumCover G
  exact ⟨C, hsub, (graph_cover_iff_adj G C).mp hcover, hcard.symm ▸ tuza_bound_81_29_nat G⟩

/-- **Corollary (`bound_699_250_from_81_29`)**: `250 * τ(G) ≤ 699 * ν(G)` follows
immediately from `29 * τ(G) ≤ 81 * ν(G)` since `250 * 81 = 20250 ≤ 20271 = 29 * 699`. -/
theorem bound_699_250_from_81_29 (G : SimpleGraph V) : 250 * tau G ≤ 699 * nu G := by
  have h := tuza_bound_81_29_nat G
  omega

/-- The `699 / 250` bound for the triangle family of any finite edge set. -/
theorem triangles_bound (edges : Finset (Sym2 V)) :
    250 * transversalNumber (trianglesOn edges) ≤ 699 * packingNumber (trianglesOn edges) := by
  obtain ⟨c⟩ := exists_construction edges
  obtain ⟨r⟩ := exists_refinedConstruction c
  have h := c.bound_with_residual r
  rw [c.initial_maximum.card_eq] at h
  exact h

/-- **Theorem 1 (Natural-Number Form)**: Every finite simple graph `G` satisfies
`250 * τ(G) ≤ 699 * ν(G)`. -/
theorem tuza_bound_nat (G : SimpleGraph V) : 250 * tau G ≤ 699 * nu G :=
  triangles_bound (graphEdges G)

/-- **Theorem 1 (Rational Form)**: Every finite simple graph `G` satisfies
`τ(G) ≤ (699 / 250) * ν(G) = 2.796 * ν(G)`. -/
theorem tuza_bound (G : SimpleGraph V) : (tau G : ℚ) ≤ (699 / 250 : ℚ) * nu G := by
  have h : (250 : ℚ) * tau G ≤ 699 * nu G := by exact_mod_cast tuza_bound_nat G
  linarith

/-- **Theorem 1 (Explicit Transversal Witness)**: Every finite simple graph `G` has an edge subset
`C ⊆ E(G)` meeting every triangle of `G` with `250 * |C| ≤ 699 * ν(G)`. -/
theorem exists_small_triangle_transversal (G : SimpleGraph V) :
    ∃ C : Finset (Sym2 V), C ⊆ graphEdges G ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        s(u, v) ∈ C ∨ s(u, w) ∈ C ∨ s(v, w) ∈ C) ∧
      250 * C.card ≤ 699 * nu G := by
  obtain ⟨C, hsub, hcover, hcard⟩ := exists_graph_minimumCover G
  exact ⟨C, hsub, (graph_cover_iff_adj G C).mp hcover, hcard.symm ▸ tuza_bound_nat G⟩

/-- **Corollary (`wang_bound_from_699_250`)**: Sichen Wang's `59 * τ(G) ≤ 165 * ν(G)` follows
immediately from `250 * τ(G) ≤ 699 * ν(G)` since `59 * 699 = 41241 ≤ 41250 = 165 * 250`. -/
theorem wang_bound_from_699_250 (G : SimpleGraph V) : 59 * tau G ≤ 165 * nu G := by
  have h := tuza_bound_nat G
  omega

end ArbitraryGraph

/-! ## Non-Vacuity Witnesses on `K_4 = (⊤ : SimpleGraph (Fin 4))` -/

/-- Any two triangles on `Fin 4` share at least two vertices and hence a common edge. -/
theorem complete4_triangles_not_disjoint {T₁ T₂ : Finset (Sym2 (Fin 4))}
    (h₁ : T₁ ∈ graphTriangles (⊤ : SimpleGraph (Fin 4)))
    (h₂ : T₂ ∈ graphTriangles (⊤ : SimpleGraph (Fin 4))) :
    ¬ Disjoint T₁ T₂ := by
  obtain ⟨a₁, b₁, c₁, hab₁, hac₁, hbc₁, rfl⟩ := mem_graphTriangles_iff.mp h₁
  obtain ⟨a₂, b₂, c₂, hab₂, hac₂, hbc₂, rfl⟩ := mem_graphTriangles_iff.mp h₂
  let V₁ : Finset (Fin 4) := {a₁, b₁, c₁}
  let V₂ : Finset (Fin 4) := {a₂, b₂, c₂}
  have hc₁ : V₁.card = 3 := by
    simp [V₁, hab₁.ne, hac₁.ne, hbc₁.ne]
  have hc₂ : V₂.card = 3 := by
    simp [V₂, hab₂.ne, hac₂.ne, hbc₂.ne]
  have hcu : (V₁ ∪ V₂).card ≤ 4 :=
    (card_le_univ (V₁ ∪ V₂)).trans_eq (by decide)
  have hsum := card_union_add_card_inter V₁ V₂
  have hinter : 1 < (V₁ ∩ V₂).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hinter
  obtain ⟨hu₁, hu₂⟩ := mem_inter.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_inter.mp hv
  have mem_tri {x y z : Fin 4} (hu' : u ∈ ({x, y, z} : Finset (Fin 4)))
      (hv' : v ∈ ({x, y, z} : Finset (Fin 4))) :
      s(u, v) ∈ triangleEdges x y z := by
    simp only [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      try exact (huv rfl).elim
    all_goals simp [triangleEdges, Sym2.eq_swap]
  intro hdisj
  exact disjoint_left.mp hdisj (mem_tri hu₁ hv₁) (mem_tri hu₂ hv₂)

/-- Non-vacuity check: `ν(K_4) = 1`. -/
theorem nu_complete4 : nu (⊤ : SimpleGraph (Fin 4)) = 1 := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  have hT₀ : triangleEdges (0 : Fin 4) 1 2 ∈ graphTriangles K4 :=
    mem_graphTriangles_iff.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  have hpack₁ : IsPacking (graphTriangles K4) {triangleEdges 0 1 2} :=
    ⟨singleton_subset_iff.mpr hT₀, by simp [Set.Pairwise]⟩
  have hge : 1 ≤ nu K4 := (le_nu_iff K4 1).mpr ⟨{triangleEdges 0 1 2}, hpack₁, by simp⟩
  have hle : nu K4 ≤ 1 := by
    change (maximumPacking (graphTriangles K4)).card ≤ 1
    apply card_le_one.mpr
    intro T₁ h₁ T₂ h₂
    by_contra hne
    have hspec := (maximumPacking_spec (graphTriangles K4)).1
    exact complete4_triangles_not_disjoint (hspec.1 h₁) (hspec.1 h₂) (hspec.2 h₁ h₂ hne)
  exact Nat.le_antisymm hle hge

/-- Non-vacuity check: `τ(K_4) = 2` (attaining Tuza's `τ = 2ν` upper bound at `ν = 1`). -/
theorem tau_complete4 : tau (⊤ : SimpleGraph (Fin 4)) = 2 := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  let C₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hcov2_dec : ∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w →
      (s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3)) ∨
      (s(u, w) = s(0, 1) ∨ s(u, w) = s(2, 3)) ∨
      (s(v, w) = s(0, 1) ∨ s(v, w) = s(2, 3)) := by decide
  have hC₀_cov : IsCover (graphTriangles K4) C₀ := by
    apply (graph_cover_iff_adj K4 C₀).mpr
    intro u v w huv huw hvw
    rcases hcov2_dec u v w huv.ne huw.ne hvw.ne with h | h | h
    · exact Or.inl (by simpa [C₀] using h)
    · exact Or.inr (Or.inl (by simpa [C₀] using h))
    · exact Or.inr (Or.inr (by simpa [C₀] using h))
  have hC₀_card : C₀.card ≤ 2 := by decide
  have hle : tau K4 ≤ 2 := hC₀_cov.number_le.trans hC₀_card
  obtain ⟨C, _, hC, hcard⟩ := exists_graph_minimumCover K4
  have hno1 : ∀ a b : Fin 4, ¬ (∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w →
      s(u, v) = s(a, b) ∨ s(u, w) = s(a, b) ∨ s(v, w) = s(a, b)) := by decide
  have hge : 2 ≤ tau K4 := by
    by_contra hlt
    have hc01 : C.card = 0 ∨ C.card = 1 := by omega
    rcases hc01 with hc0 | hc1
    · have hempty : C = ∅ := card_eq_zero.mp hc0
      subst hempty
      have hT₀ : triangleEdges (0 : Fin 4) 1 2 ∈ graphTriangles K4 :=
        mem_graphTriangles_iff.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
      obtain ⟨e, he⟩ := hC _ hT₀
      simp at he
    · obtain ⟨e, heSing⟩ := card_eq_one.mp hc1
      subst heSing
      revert hC
      refine Sym2.inductionOn e (fun a b hCsing => ?_)
      have hadj := (graph_cover_iff_adj K4 {s(a, b)}).mp hCsing
      apply hno1 a b
      intro u v w huv huw hvw
      have hor := hadj u v w (by simpa [K4] using huv)
        (by simpa [K4] using huw) (by simpa [K4] using hvw)
      simpa using hor
  exact Nat.le_antisymm hle hge

end TuzaBound
end

section
-- TuzaCrowdSharp
namespace SharpBounds

open scoped Classical

/-- Open-Problem Frontier Constant — Tuza Triangle Edge-Cover to Packing Ratio (tau_3 / nu_3 <= C) (`tuza-triangle-cover-ratio`):
    Universal constant C such that if every pairwise edge-disjoint triangle packing in G has size <= nu, then some edge set of size <= C * nu hits every triangle in G. -/
def TuzaTriangleCoverRatioBound (C : ℝ) : Prop :=
  ∀ (n ν : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ P : Finset (Fin n × Fin n × Fin n),
      (∀ t ∈ P, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 = true ∧ adj t.2.1 t.2.2 = true ∧ adj t.1 t.2.2 = true) →
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
        (({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin n))).card ≤ 1) →
      P.card ≤ ν) →
    ∃ E : Finset (Fin n × Fin n),
      (E.card : ℝ) ≤ C * (ν : ℝ) ∧
      ∀ a b c : Fin n, a < b → b < c →
        adj a b = true → adj b c = true → adj a c = true →
        (a, b) ∈ E ∨ (b, c) ∈ E ∨ (a, c) ∈ E

open TuzaBound

private theorem triangle_swap_first {n : ℕ} (a b c : Fin n) :
    triangleEdges a b c = triangleEdges b a c := by
  ext e
  simp only [mem_triangleEdges]
  rw [show s(b, a) = s(a, b) from Sym2.eq_swap]
  tauto

private theorem triangle_swap_last {n : ℕ} (a b c : Fin n) :
    triangleEdges a b c = triangleEdges a c b := by
  ext e
  simp only [mem_triangleEdges]
  rw [show s(c, b) = s(b, c) from Sym2.eq_swap]
  tauto

private def orderedTriangle {n : ℕ} (G : SimpleGraph (Fin n))
    (t : Fin n × Fin n × Fin n) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2

private theorem triangles_sorted {n : ℕ} (G : SimpleGraph (Fin n)) {T : Finset (Sym2 (Fin n))}
    (hT : T ∈ graphTriangles G) :
    ∃ t : Fin n × Fin n × Fin n, orderedTriangle G t ∧ T = triangleEdges t.1 t.2.1 t.2.2 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := mem_graphTriangles_iff.mp hT
  have ab := hab.ne
  have ac := hac.ne
  have bc := hbc.ne
  by_cases h₁ : a < b
  · by_cases h₂ : b < c
    · exact ⟨(a, b, c), ⟨h₁, h₂, hab, hbc, hac⟩, rfl⟩
    have hcb : c < b := lt_of_le_of_ne (le_of_not_gt h₂) bc.symm
    by_cases h₃ : a < c
    · exact ⟨(a, c, b), ⟨h₃, hcb, hac, hbc.symm, hab⟩, triangle_swap_last a b c⟩
    have hca : c < a := lt_of_le_of_ne (le_of_not_gt h₃) ac.symm
    exact ⟨(c, a, b), ⟨hca, h₁, hac.symm, hab, hbc.symm⟩,
      (triangle_swap_last a b c).trans (triangle_swap_first a c b)⟩
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt h₁) ab.symm
    by_cases h₂ : a < c
    · exact ⟨(b, a, c), ⟨hba, h₂, hab.symm, hac, hbc⟩, triangle_swap_first a b c⟩
    have hca : c < a := lt_of_le_of_ne (le_of_not_gt h₂) ac.symm
    by_cases h₃ : b < c
    · exact ⟨(b, c, a), ⟨h₃, hca, hbc, hac.symm, hab.symm⟩,
        (triangle_swap_first a b c).trans (triangle_swap_last b a c)⟩
    have hcb : c < b := lt_of_le_of_ne (le_of_not_gt h₃) bc.symm
    exact ⟨(c, b, a), ⟨hcb, hba, hbc.symm, hab.symm, hac.symm⟩,
      (triangle_swap_first a b c).trans ((triangle_swap_last b a c).trans (triangle_swap_first b c a))⟩

private def vertices {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

private theorem edge_of_common_vertices {n : ℕ} {t : Fin n × Fin n × Fin n} {a b : Fin n}
    (ha : a ∈ vertices t) (hb : b ∈ vertices t) (hne : a ≠ b) :
    s(a, b) ∈ triangleEdges t.1 t.2.1 t.2.2 := by
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | simp [triangleEdges, Sym2.eq_swap]

private theorem packing_upper {n ν : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ P : Finset (Fin n × Fin n × Fin n),
      (∀ t ∈ P, orderedTriangle G t) →
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → (vertices t₁ ∩ vertices t₂).card ≤ 1) →
      P.card ≤ ν) :
    nu G ≤ ν := by
  classical
  obtain ⟨M, hm⟩ := exists_maximumPacking (graphTriangles G)
  have hw (T : {T // T ∈ M}) :
      ∃ t : Fin n × Fin n × Fin n, orderedTriangle G t ∧
        T.val = triangleEdges t.1 t.2.1 t.2.2 := triangles_sorted G (hm.1.1 T.property)
  choose pick valid imageEdges using hw
  have inj : Function.Injective pick := by
    intro T U hTU
    apply Subtype.ext
    rw [imageEdges T, imageEdges U, hTU]
  let P := M.attach.image pick
  have size : P.card = M.card := by simp [P, Finset.card_image_of_injective _ inj]
  rw [nu, ← hm.card_eq, ← size]
  apply h P
  · intro t ht
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
    exact valid T
  · intro t ht u hu htu
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hu
    have hne : T.val ≠ U.val := fun e => htu (congrArg pick (Subtype.ext e))
    have disjoint := Finset.disjoint_left.mp (hm.1.2 T.property U.property hne)
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    obtain ⟨haT, haU⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbT, hbU⟩ := Finset.mem_inter.mp hb
    apply disjoint (a := s(a, b))
    · rw [imageEdges T]
      exact edge_of_common_vertices haT hbT hab
    · rw [imageEdges U]
      exact edge_of_common_vertices haU hbU hab

theorem target_bound : TuzaTriangleCoverRatioBound (81 / 29) := by
  classical
  intro n ν adj diag symm packing
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => adj u v = true
      symm := ⟨by intro u v h; exact (symm v u).trans h⟩
      loopless := ⟨by intro u h; simp [diag] at h⟩ }
  have packBound : nu G ≤ ν := packing_upper G packing
  obtain ⟨C, _, covers, sizeC⟩ := exists_small_triangle_transversal_81_29 G
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun e => e.1 < e.2 ∧ s(e.1, e.2) ∈ C
  have sizeE : E.card ≤ C.card := by
    refine Finset.card_le_card_of_injOn (fun e => s(e.1, e.2)) ?_ ?_
    · intro e he
      exact (Finset.mem_filter.mp he).2.2
    · rintro ⟨a, b⟩ he ⟨c, d⟩ hf h
      have hab := (Finset.mem_filter.mp he).2.1
      have hcd := (Finset.mem_filter.mp hf).2.1
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (lt_asymm hab hcd).elim
  refine ⟨E, ?_, ?_⟩
  · have hNat : 29 * E.card ≤ 81 * ν :=
      (Nat.mul_le_mul_left 29 sizeE).trans (sizeC.trans (Nat.mul_le_mul_left 81 packBound))
    have hReal : (29 : ℝ) * E.card ≤ 81 * ν := by exact_mod_cast hNat
    linarith
  · intro a b c hab hbc eab ebc eac
    have hac := lt_trans hab hbc
    rcases covers a b c eab eac ebc with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, h⟩)
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, h⟩))
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, h⟩))

end SharpBounds

#print axioms SharpBounds.target_bound
end
