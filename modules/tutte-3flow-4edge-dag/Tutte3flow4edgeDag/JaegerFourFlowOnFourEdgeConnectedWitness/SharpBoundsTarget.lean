import Tutte3flow4edgeDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
/- Tree packing is adapted from Juan Pablo Traverso Gianini, LeanPool 2622fb7de35f9736108310277c36018a83d3b1e6 (Apache-2.0). The Hall-based lift is reused from the locally verified CrowdSharp modular-hall-lift audit. -/





/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/




/-!
# Auxiliary lemmas for the Nash-Williams–Tutte theorems

General counting lemmas for forests and connected graphs, and the core exchange lemma: for any
finite graph `G` there are `k` edge-disjoint forests `F i ≤ G` and a subgraph `H ≤ G` such that
each `F i ⊓ H` has the same connected components as `H`, and every edge of `G` outside `H` is
covered by some `F i`.
-/


open Finset Fintype SimpleGraph Function

namespace NashWilliamsTutte

variable {V : Type*}

/-- Reachability transfers along a map that sends adjacent vertices to reachable ones. -/
theorem reachable_map_of_adj {W : Type*} {A : SimpleGraph V} {B : SimpleGraph W} (g : V → W)
    (h : ∀ a b, A.Adj a b → B.Reachable (g a) (g b)) {a b : V} (hab : A.Reachable a b) :
    B.Reachable (g a) (g b) := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- A predicate closed under adjacency is closed under reachability. -/
theorem reachable_closed {A : SimpleGraph V} (P : V → Prop) (h : ∀ a b, A.Adj a b → P a → P b)
    {a b : V} (hab : A.Reachable a b) (ha : P a) : P b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (h _ _ hadj ha)

/-- Disjointness of simple graphs in terms of adjacency. -/
theorem disjoint_iff_adj {A B : SimpleGraph V} :
    Disjoint A B ↔ ∀ a b, A.Adj a b → ¬ B.Adj a b := by
  rw [← disjoint_edgeSet, Set.disjoint_left]
  constructor
  · intro h a b ha hb
    exact h (show s(a, b) ∈ A.edgeSet from ha) hb
  · intro h e
    induction e using Sym2.ind with
    | _ a b => exact fun ha hb ↦ h a b ha hb

/-- The sum of the sizes of pairwise disjoint subsets of a finite set is at most its size. -/
theorem sum_ncard_le_of_pairwise_disjoint {ι α : Type*} [Fintype ι] [Finite α] (A : ι → Set α)
    (B : Set α) (hAB : ∀ i, A i ⊆ B) (hd : Pairwise (Disjoint on A)) :
    ∑ i, (A i).ncard ≤ B.ncard := by
  have h := Set.ncard_iUnion_of_finite (s := A) (fun i ↦ Set.toFinite _) hd
  rw [finsum_eq_sum_of_fintype] at h
  rw [← h]
  exact Set.ncard_le_ncard (Set.iUnion_subset hAB)

/-- A forest on a finite nonempty vertex type has at most `|V| - 1` edges, and exactly `|V| - 1`
only if it is a tree. -/
theorem IsAcyclic.ncard_edgeSet_add_one_le [Finite V] [Nonempty V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    F.edgeSet.ncard + 1 ≤ Nat.card V ∧ (Nat.card V ≤ F.edgeSet.ncard + 1 → F.IsTree) := by
  obtain ⟨T, hFT, hT⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (le_top : F ≤ ⊤) hF
  have hT' : T.IsTree := by
    rw [← maximal_isAcyclic_iff_isTree]
    exact ⟨hT.1.2, fun H hH hle ↦ hT.2 ⟨le_top, hH⟩ hle⟩
  have hcard := (isTree_iff_connected_and_card.1 hT').2
  rw [Nat.card_coe_set_eq] at hcard
  have hsub : F.edgeSet ⊆ T.edgeSet := edgeSet_mono hFT
  have hle : F.edgeSet.ncard ≤ T.edgeSet.ncard := Set.ncard_le_ncard hsub
  refine ⟨by omega, fun h ↦ ?_⟩
  have heq : F.edgeSet = T.edgeSet := Set.eq_of_subset_of_ncard_le hsub (by omega)
  rwa [edgeSet_inj.1 heq]

/-- If every vertex `v` is reachable in `K` from `f v`, then `K` has at least
`|V| - #(image f)` edges. -/
theorem card_le_ncard_edgeSet_add_card_image [Fintype V] [DecidableEq V] [Nonempty V]
    (K : SimpleGraph V) (f : V → V) (hf : ∀ v, K.Reachable v (f v)) :
    Nat.card V ≤ K.edgeSet.ncard + #(univ.image f) := by
  set r₀ := f (Classical.arbitrary V)
  have hr₀ : r₀ ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
  set St : Set (Sym2 V) := (fun r ↦ s(r₀, r)) '' ↑((univ.image f).erase r₀)
  set L := K ⊔ fromEdgeSet St
  have hreach : ∀ a, L.Reachable a r₀ := by
    intro a
    refine ((hf a).mono le_sup_left).trans ?_
    by_cases ha : f a = r₀
    · rw [ha]
    · refine Adj.reachable (Or.inr ?_)
      refine ⟨⟨f a, ?_, ?_⟩, ha⟩
      · simp [ha]
      · exact Sym2.eq_swap
  have hL : L.Connected := by
    have : Nonempty V := inferInstance
    exact Connected.mk fun a b ↦ (hreach a).trans (hreach b).symm
  have h1 := hL.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at h1
  have h2 : L.edgeSet.ncard ≤ K.edgeSet.ncard + St.ncard := by
    refine (Set.ncard_le_ncard (t := K.edgeSet ∪ St) ?_).trans (Set.ncard_union_le _ _)
    rw [edgeSet_sup, edgeSet_fromEdgeSet]
    exact Set.union_subset_union_right _ Set.sdiff_subset
  have h3 : St.ncard ≤ #(univ.image f) - 1 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset, card_erase_of_mem hr₀]
  have h4 : 1 ≤ #(univ.image f) := card_pos.2 ⟨_, hr₀⟩
  omega

/-- A connected graph has at least `m - 1` edges joining different fibres of `f`, where `m` is the
number of nonempty fibres. -/
theorem card_image_le_ncard_crossing_add_one [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.Connected) (f : V → V) :
    #(univ.image f) ≤ (T.edgeSet ∩ ((⊤ : SimpleGraph V).comap f).edgeSet).ncard + 1 := by
  set W := ↥(univ.image f)
  let g : V → W := fun a ↦ ⟨f a, mem_image_of_mem _ (mem_univ a)⟩
  let Q : SimpleGraph W := SimpleGraph.fromRel fun p q ↦ ∃ a b, T.Adj a b ∧ g a = p ∧ g b = q
  have hg : ∀ p : W, ∃ a, g a = p := by
    rintro ⟨p, hp⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hp
    exact ⟨a, rfl⟩
  have hQ : Q.Connected := by
    have : Nonempty V := hT.nonempty
    have : Nonempty W := ⟨g (Classical.arbitrary V)⟩
    refine Connected.mk fun p q ↦ ?_
    obtain ⟨a, rfl⟩ := hg p
    obtain ⟨b, rfl⟩ := hg q
    refine reachable_map_of_adj g (fun x y hxy ↦ ?_) (hT.preconnected a b)
    by_cases hxy' : g x = g y
    · rw [hxy']
    · exact Adj.reachable ((fromRel_adj _ _ _).2 ⟨hxy', Or.inl ⟨x, y, hxy, rfl, rfl⟩⟩)
  have h1 := hQ.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  have h2 : Q.edgeSet ⊆ Sym2.map g '' (T.edgeSet ∩ ((⊤ : SimpleGraph V).comap f).edgeSet) := by
    intro e he
    induction e using Sym2.ind with
    | _ p q =>
      have he' : Q.Adj p q := he
      obtain ⟨hpq, h | h⟩ := (fromRel_adj _ _ _).1 he'
      · obtain ⟨a, b, hab, rfl, rfl⟩ := h
        refine ⟨s(a, b), ⟨hab, ?_⟩, rfl⟩
        exact fun h' ↦ hpq (Subtype.ext h')
      · obtain ⟨a, b, hab, rfl, rfl⟩ := h
        refine ⟨s(a, b), ⟨hab, ?_⟩, Sym2.eq_swap⟩
        exact fun h' ↦ hpq (Subtype.ext h'.symm)
  have h3 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  omega

/-- Deleting an edge of the unique path between `u` and `v` in a forest disconnects `u` from
`v`. -/
theorem not_reachable_deleteEdges_of_mem_edges {F : SimpleGraph V} (hF : F.IsAcyclic) {u v x y : V}
    (p : F.Walk u v) (hp : p.IsPath) (he : s(x, y) ∈ p.edges) :
    ¬ (F.deleteEdges {s(x, y)}).Reachable u v := by
  classical
  rintro ⟨q⟩
  have hq : (q.bypass.mapLe (deleteEdges_le _)).IsPath := (Walk.isPath_mapLe _).2 q.bypass_isPath
  have := (hF.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, hq⟩
  simp only [Subtype.mk.injEq] at this
  rw [this, Walk.edges_mapLe_eq_edges] at he
  have := q.bypass.edges_subset_edgeSet he
  simp [edgeSet_deleteEdges] at this

section Exchange

variable (G : SimpleGraph V) {k : ℕ}

/-- `k` pairwise edge-disjoint forests in `G`. -/
def ValidForests (F : Fin k → SimpleGraph V) : Prop :=
  (∀ i, F i ≤ G ∧ (F i).IsAcyclic) ∧ Pairwise fun i j ↦ Disjoint (F i) (F j)

/-- The total number of edges of a family of graphs. -/
noncomputable def totalEdges (F : Fin k → SimpleGraph V) : ℕ := ∑ i, (F i).edgeSet.ncard

/-- `uv` is an edge of `G` not covered by the family `F`. -/
def Uncovered (F : Fin k → SimpleGraph V) (u v : V) : Prop := G.Adj u v ∧ ∀ j, ¬ (F j).Adj u v

/-- One exchange step: an uncovered edge `uv` replaces an edge `xy` of some `F i`, keeping it
acyclic. -/
def ExchangeStep (F F' : Fin k → SimpleGraph V) : Prop :=
  ∃ i u v x y, Uncovered G F u v ∧ (F i).Adj x y ∧
    ((F i).deleteEdges {s(x, y)} ⊔ edge u v).IsAcyclic ∧
    F' = update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)

variable {G}

theorem total_update (F : Fin k → SimpleGraph V) (i : Fin k) (X : SimpleGraph V) :
    totalEdges (update F i X) + (F i).edgeSet.ncard = totalEdges F + X.edgeSet.ncard := by
  simp only [totalEdges]
  rw [show (fun j ↦ (update F i X j).edgeSet.ncard) =
      update (fun j ↦ (F j).edgeSet.ncard) i X.edgeSet.ncard from
    funext fun j ↦ apply_update (fun _ (H : SimpleGraph V) ↦ H.edgeSet.ncard) F i X j]
  rw [Finset.sum_update_of_mem (mem_univ i), Finset.sdiff_singleton_eq_erase]
  have := Finset.add_sum_erase univ (fun j ↦ (F j).edgeSet.ncard) (mem_univ i)
  omega

theorem Uncovered.adj_iff {F : Fin k → SimpleGraph V} {u v : V} (h : Uncovered G F u v) {j : Fin k}
    {a b : V} (hab : s(a, b) = s(u, v)) : ¬ (F j).Adj a b := by
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2 j
  · exact fun h' ↦ h.2 j h'.symm

theorem adj_new {F : SimpleGraph V} {x y u v a b : V}
    (h : (F.deleteEdges {s(x, y)} ⊔ edge u v).Adj a b) :
    (F.Adj a b ∧ s(a, b) ≠ s(x, y)) ∨ s(a, b) = s(u, v) := by
  rcases h with h | h
  · rw [deleteEdges_adj] at h
    exact Or.inl ⟨h.1, h.2⟩
  · rw [edge_adj] at h
    right
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap

/-- Replacing `F i` by a graph `X ≤ G` whose edges are edges of `F i` or uncovered edges keeps
the family valid, provided `X` is acyclic. -/
theorem ValidForests.update {F : Fin k → SimpleGraph V} (hF : ValidForests G F)
    (i : Fin k) {X : SimpleGraph V}
    (hXG : X ≤ G) (hX : X.IsAcyclic)
    (hXadj : ∀ a b, X.Adj a b → (F i).Adj a b ∨ ∀ j, ¬ (F j).Adj a b) :
    ValidForests G (update F i X) := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · by_cases hj : j = i
    · subst hj; simpa using ⟨hXG, hX⟩
    · simpa [hj] using hF.1 j
  · have key : ∀ j, j ≠ i → Disjoint X (F j) := by
      intro j hji
      rw [disjoint_iff_adj]
      intro a b hab
      rcases hXadj a b hab with h | h
      · exact (disjoint_iff_adj.1 (hF.2 (Ne.symm hji))) a b h
      · exact h j
    by_cases h₁ : j₁ = i
    · subst h₁
      simpa [Ne.symm hj] using key j₂ (Ne.symm hj)
    · by_cases h₂ : j₂ = i
      · subst h₂
        simpa [h₁] using (key j₁ h₁).symm
      · simpa [h₁, h₂] using hF.2 hj

theorem ExchangeStep.valid {F F' : Fin k → SimpleGraph V} (hF : ValidForests G F)
    (h : ExchangeStep G F F') :
    ValidForests G F' := by
  obtain ⟨i, u, v, x, y, huv, hxy, hac, rfl⟩ := h
  refine hF.update i (sup_le ((deleteEdges_le _).trans (hF.1 i).1)
    ((edge_le_iff _).2 (Or.inr huv.1))) hac fun a b hab ↦ ?_
  rcases adj_new hab with h | h
  · exact Or.inl h.1
  · exact Or.inr fun j ↦ huv.adj_iff h

theorem ExchangeStep.total_eq [Finite V] {F F' : Fin k → SimpleGraph V} (h : ExchangeStep G F F') :
    totalEdges F' = totalEdges F := by
  obtain ⟨i, u, v, x, y, huv, hxy, hac, rfl⟩ := h
  have h1 := total_update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)
  have hne : u ≠ v := huv.1.ne
  have h2 : ((F i).deleteEdges {s(x, y)} ⊔ edge u v).edgeSet.ncard = (F i).edgeSet.ncard := by
    rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne hne,
      Set.ncard_union_eq (s := (F i).edgeSet \ {s(x, y)})
        (Set.disjoint_singleton_right.2 fun h ↦ huv.2 i h.1) (Set.toFinite _)
        (Set.toFinite _), Set.ncard_singleton]
    exact Set.ncard_sdiff_singleton_add_one (show s(x, y) ∈ (F i).edgeSet from hxy)
      (Set.toFinite _)
  omega

/-- In a family with the maximum total number of edges, the endpoints of an uncovered edge are
joined in every forest. -/
theorem reachable_of_uncovered [Finite V] {F : Fin k → SimpleGraph V} (hF : ValidForests G F)
    (hmax : ∀ F' : Fin k → SimpleGraph V, ValidForests G F' → totalEdges F' ≤ totalEdges F)
    {u v : V}
    (huv : Uncovered G F u v) (i : Fin k) :
    (F i).Reachable u v := by
  by_contra h
  have hval : ValidForests G (update F i (F i ⊔ edge u v)) := by
    refine hF.update i (sup_le (hF.1 i).1 ((edge_le_iff _).2 (Or.inr huv.1)))
      ((hF.1 i).2.sup_edge_of_not_reachable h) fun a b hab ↦ ?_
    rcases hab with hab | hab
    · exact Or.inl hab
    · right
      intro j
      apply huv.adj_iff
      rw [edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  have h1 := total_update F i (F i ⊔ edge u v)
  have h2 : (F i ⊔ edge u v).edgeSet.ncard = (F i).edgeSet.ncard + 1 := by
    rw [edgeSet_sup, edgeSet_edge_of_ne huv.1.ne,
      Set.ncard_union_eq
        (Set.disjoint_singleton_right.2 (show s(u, v) ∉ (F i).edgeSet from huv.2 i))
        (Set.toFinite _)
        (Set.toFinite _), Set.ncard_singleton]
  have h3 := hmax _ hval
  omega

theorem ExchangeStep.uncovered {F : Fin k → SimpleGraph V} (hF : ValidForests G F)
    {i : Fin k} {u v x y : V}
    (huv : Uncovered G F u v) (hxy : (F i).Adj x y) :
    Uncovered G (update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)) x y := by
  refine ⟨(hF.1 i).1 hxy, fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    simp only [update_self]
    intro h
    rcases adj_new h with h | h
    · exact h.2 rfl
    · exact huv.adj_iff h hxy
  · simp only [update_of_ne hj]
    exact disjoint_iff_adj.1 (hF.2 (Ne.symm hj)) x y hxy

end Exchange

section Core

variable {G : SimpleGraph V} {k : ℕ}

/-- The graph of all edges of `G` that are uncovered in some family obtained from `F₀` by a
sequence of exchange steps. -/
def exchangeGraph (G : SimpleGraph V) (F₀ : Fin k → SimpleGraph V) : SimpleGraph V where
  Adj a b := ∃ F, Relation.ReflTransGen (ExchangeStep G) F₀ F ∧ Uncovered G F a b
  symm := ⟨fun _ _ ⟨F, h, hu⟩ ↦ ⟨F, h, hu.1.symm, fun j h' ↦ hu.2 j h'.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hu⟩ ↦ hu.1.ne rfl⟩

theorem exchangeGraph_adj {F₀ : Fin k → SimpleGraph V} {a b : V} :
    (exchangeGraph G F₀).Adj a b ↔
      ∃ F, Relation.ReflTransGen (ExchangeStep G) F₀ F ∧ Uncovered G F a b :=
  Iff.rfl

variable [Finite V] {F₀ : Fin k → SimpleGraph V} (hF₀ : ValidForests G F₀)
  (hmax : ∀ F : Fin k → SimpleGraph V, ValidForests G F → totalEdges F ≤ totalEdges F₀)
include hF₀ hmax

omit hmax in
theorem reach_valid {F : Fin k → SimpleGraph V} (hF : Relation.ReflTransGen (ExchangeStep G) F₀ F) :
    ValidForests G F ∧ totalEdges F = totalEdges F₀ := by
  induction hF with
  | refl => exact ⟨hF₀, rfl⟩
  | tail _ hstep ih => exact ⟨hstep.valid ih.1, hstep.total_eq.trans ih.2⟩

theorem reach_uncovered_reachable {F : Fin k → SimpleGraph V}
    (hF : Relation.ReflTransGen (ExchangeStep G) F₀ F) {u v : V}
    (huv : Uncovered G F u v) (i : Fin k) :
    (F i ⊓ exchangeGraph G F₀).Reachable u v := by
  classical
  obtain ⟨hval, htot⟩ := reach_valid hF₀ hF
  have hr := reachable_of_uncovered hval (fun F' hF' ↦ htot ▸ hmax F' hF') huv i
  obtain ⟨w⟩ := hr
  set p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  refine ⟨p.transfer _ fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : (F i).Adj x y := p.edges_subset_edgeSet he
    refine ⟨hxy, exchangeGraph_adj.2
      ⟨update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v), ?_,
        ExchangeStep.uncovered hval huv hxy⟩⟩
    refine hF.tail ⟨i, u, v, x, y, huv, hxy, ?_, rfl⟩
    exact ((hval.1 i).2.anti (deleteEdges_le _)).sup_edge_of_not_reachable
      (not_reachable_deleteEdges_of_mem_edges (hval.1 i).2 p hp he)

theorem step_reachable_iff {F F' : Fin k → SimpleGraph V}
    (hF : Relation.ReflTransGen (ExchangeStep G) F₀ F) (hstep : ExchangeStep G F F')
    (j : Fin k) (a b : V) :
    (F j ⊓ exchangeGraph G F₀).Reachable a b ↔ (F' j ⊓ exchangeGraph G F₀).Reachable a b := by
  classical
  have hF' : Relation.ReflTransGen (ExchangeStep G) F₀ F' := hF.tail hstep
  have hval := (reach_valid hF₀ hF).1
  obtain ⟨i, u, v, x, y, huv, hxy, hac, rfl⟩ := hstep
  by_cases hj : j = i
  swap
  · simp only [update_of_ne hj]
  subst hj
  simp only [update_self]
  constructor
  · refine reachable_map_of_adj id fun c d hcd ↦ ?_
    by_cases hc : s(c, d) = s(x, y)
    · have h := reach_uncovered_reachable hF₀ hmax hF' (ExchangeStep.uncovered hval huv hxy) j
      simp only [update_self] at h
      rcases Sym2.eq_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    · exact Adj.reachable
        ⟨Or.inl (deleteEdges_adj.2 ⟨hcd.1, fun h ↦ hc (Set.mem_singleton_iff.1 h)⟩), hcd.2⟩
  · refine reachable_map_of_adj id fun c d hcd ↦ ?_
    rcases adj_new hcd.1 with h | h
    · exact Adj.reachable ⟨h.1, hcd.2⟩
    · have h' := reach_uncovered_reachable hF₀ hmax hF huv j
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'
      · exact h'.symm

theorem reach_reachable_iff {F : Fin k → SimpleGraph V}
    (hF : Relation.ReflTransGen (ExchangeStep G) F₀ F) (j : Fin k) (a b : V) :
    (F j ⊓ exchangeGraph G F₀).Reachable a b ↔ (F₀ j ⊓ exchangeGraph G F₀).Reachable a b := by
  induction hF with
  | refl => rfl
  | tail h hstep ih => exact (step_reachable_iff hF₀ hmax h hstep j a b).symm.trans ih

end Core

/-- **Core exchange lemma.** For every finite graph `G` there are `k` pairwise edge-disjoint
forests `F i ≤ G` and a subgraph `H ≤ G` such that each `F i ⊓ H` has the same connected
components as `H`, and every edge of `G` outside `H` belongs to some `F i`. -/
theorem exists_forests_core [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ (F : Fin k → SimpleGraph V) (H : SimpleGraph V), (∀ i, F i ≤ G ∧ (F i).IsAcyclic) ∧
      (Pairwise fun i j ↦ Disjoint (F i) (F j)) ∧ H ≤ G ∧
      (∀ i a b, H.Reachable a b → (F i ⊓ H).Reachable a b) ∧
      (∀ a b, G.Adj a b → ¬ H.Adj a b → ∃ i, (F i).Adj a b) := by
  have : Finite (SimpleGraph V) := Finite.of_injective _ fun _ _ h ↦ SimpleGraph.ext h
  have hval0 : ValidForests G (fun _ : Fin k ↦ (⊥ : SimpleGraph V)) :=
    ⟨fun _ ↦ ⟨bot_le, isAcyclic_bot⟩, fun _ _ _ ↦ disjoint_bot_left⟩
  obtain ⟨F₀, hF₀, hmax⟩ := Set.exists_max_image
    {F : Fin k → SimpleGraph V | ValidForests G F} totalEdges (Set.toFinite _) ⟨_, hval0⟩
  refine ⟨F₀, exchangeGraph G F₀, hF₀.1, hF₀.2, fun a b h ↦ ?_, fun i a b hab ↦ ?_,
    fun a b hab hH ↦ ?_⟩
  · obtain ⟨_, _, hu⟩ := exchangeGraph_adj.1 h
    exact hu.1
  · refine reachable_map_of_adj id (fun c d h ↦ ?_) hab
    obtain ⟨F, hF, hu⟩ := exchangeGraph_adj.1 h
    exact (reach_reachable_iff hF₀ hmax hF i c d).1 (reach_uncovered_reachable hF₀ hmax hF hu i)
  · by_contra h
    exact hH (exchangeGraph_adj.2 ⟨F₀, .refl, hab, fun j hj ↦ h ⟨j, hj⟩⟩)

end NashWilliamsTutte

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/



/-!
# The Nash-Williams–Tutte tree packing theorem and Nash-Williams' arboricity theorem

For a finite simple graph `G` on `V`:

* `NashWilliamsTutte.tree_packing`: **Nash-Williams (1961), Tutte (1961).**
  `G` has `k` edge-disjoint spanning trees if and only if, for every partition of `V` into `m`
  parts, at least `k (m - 1)` edges of `G` join different parts. A partition is given by a map
  `f : V → V` (its parts are the
  nonempty fibres, `#(univ.image f)` of them), and the edges of `G` joining different parts are
  those of `G ⊓ (⊤ : SimpleGraph V).comap f`.
* `NashWilliamsTutte.arboricity`: **Nash-Williams (1964).** The edges of `G` can be covered by `k`
  forests if and only if every nonempty vertex set `S` spans at most `k (#S - 1)` edges.
* `NashWilliamsTutte.exists_trees_of_isEdgeConnected`: **corollary.** A `2k`-edge-connected finite
  graph (Mathlib's `SimpleGraph.IsEdgeConnected`) has `k` edge-disjoint spanning trees.

Spanning trees are subgraphs `T ≤ G` on the same vertex type with Mathlib's `SimpleGraph.IsTree`;
forests are subgraphs with `SimpleGraph.IsAcyclic`; edge-disjointness is `Disjoint` in the lattice
of simple graphs.
-/


open Finset Fintype SimpleGraph

namespace NashWilliamsTutte

/-- **Nash-Williams–Tutte tree packing theorem.** A finite graph on a nonempty vertex type has `k`
pairwise edge-disjoint spanning trees if and only if, for every map `f : V → V`, the number of
edges of `G` whose endpoints have different images under `f` is at least `k` times the number of
nonempty fibres of `f` minus one. -/
theorem tree_packing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) :
    (∃ T : Fin k → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
        Pairwise fun i j ↦ Disjoint (T i) (T j)) ↔
      ∀ f : V → V,
        k * (#(univ.image f) - 1) ≤ (G ⊓ (⊤ : SimpleGraph V).comap f).edgeSet.ncard := by
  constructor
  · rintro ⟨T, hT, hdisj⟩ f
    have h1 : ∀ i, #(univ.image f) - 1 ≤
        ((T i).edgeSet ∩ ((⊤ : SimpleGraph V).comap f).edgeSet).ncard := fun i ↦ by
      have := card_image_le_ncard_crossing_add_one (hT i).2.connected f
      omega
    have h2 := sum_ncard_le_of_pairwise_disjoint
      (fun i ↦ (T i).edgeSet ∩ ((⊤ : SimpleGraph V).comap f).edgeSet)
      (G ⊓ (⊤ : SimpleGraph V).comap f).edgeSet
      (fun i ↦ by rw [edgeSet_inf]; exact Set.inter_subset_inter_left _ (edgeSet_mono (hT i).1))
      (fun i j hij ↦ (disjoint_edgeSet.2 (hdisj hij)).mono Set.inter_subset_left
        Set.inter_subset_left)
    calc k * (#(univ.image f) - 1) = ∑ _i : Fin k, (#(univ.image f) - 1) := by simp
      _ ≤ ∑ i, ((T i).edgeSet ∩ ((⊤ : SimpleGraph V).comap f).edgeSet).ncard :=
          sum_le_sum fun i _ ↦ h1 i
      _ ≤ _ := h2
  · intro hcond
    obtain ⟨F, H, hF, hdisj, -, hreach, hcov⟩ := exists_forests_core G k
    refine ⟨F, fun i ↦ ⟨(hF i).1, ?_⟩, hdisj⟩
    let f : V → V := fun v ↦ Quot.out (H.connectedComponentMk v)
    have hfr : ∀ v, H.Reachable v (f v) := fun v ↦
      (ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v))).symm
    have hfeq : ∀ a b, H.Adj a b → f a = f b := fun a b hab ↦ by
      simp only [f, ConnectedComponent.sound hab.reachable]
    have hcf := hcond f
    set m := #(univ.image f)
    set C := (G ⊓ (⊤ : SimpleGraph V).comap f).edgeSet
    have hC : C ⊆ ⋃ j, (F j).edgeSet ∩ C := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have he' : G.Adj a b ∧ f a ≠ f b := by simpa [C] using he
        obtain ⟨j, hj⟩ := hcov a b he'.1 fun h ↦ he'.2 (hfeq a b h)
        exact Set.mem_iUnion.2 ⟨j, hj, he⟩
    have hsum : C.ncard ≤ ∑ j, ((F j).edgeSet ∩ C).ncard :=
      (Set.ncard_le_ncard hC (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
    have hbound : ∀ j, ((F j).edgeSet ∩ C).ncard + Nat.card V ≤
        (F j).edgeSet.ncard + m := by
      intro j
      have hLB := card_le_ncard_edgeSet_add_card_image (F j ⊓ H) f
        fun v ↦ hreach j _ _ (hfr v)
      have hdj : Disjoint ((F j).edgeSet ∩ C) (F j ⊓ H).edgeSet := by
        rw [Set.disjoint_left]
        intro e he he'
        induction e using Sym2.ind with
        | _ a b =>
          have h1 : G.Adj a b ∧ f a ≠ f b := by simpa [C] using he.2
          exact h1.2 (hfeq a b he'.2)
      have hsub : (F j).edgeSet ∩ C ∪ (F j ⊓ H).edgeSet ⊆ (F j).edgeSet :=
        Set.union_subset Set.inter_subset_left (edgeSet_mono inf_le_left)
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)] at this
      omega
    by_contra hnt
    have hlt : ∑ j, ((F j).edgeSet ∩ C).ncard < ∑ _j : Fin k, (m - 1) := by
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
      · have := (IsAcyclic.ncard_edgeSet_add_one_le (hF j).2).1
        have := hbound j
        omega
      · have h1 := IsAcyclic.ncard_edgeSet_add_one_le (hF i).2
        have h2 : ¬ Nat.card V ≤ (F i).edgeSet.ncard + 1 := fun h ↦ hnt (h1.2 h)
        have := hbound i
        omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega

/-- **Nash-Williams' arboricity theorem.** The edges of a finite graph can be covered by `k`
forests if and only if every nonempty set `S` of vertices spans at most `k (#S - 1)` edges. -/
theorem arboricity {V : Type*} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    (∃ F : Fin k → SimpleGraph V, (∀ i, F i ≤ G ∧ (F i).IsAcyclic) ∧ G = ⨆ i, F i) ↔
      ∀ S : Finset V, S.Nonempty → (G.induce (S : Set V)).edgeSet.ncard ≤ k * (#S - 1) := by
  constructor
  · rintro ⟨F, hF, hG⟩ S hS
    have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
    have hcardS : Nat.card (S : Set V) = #S := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hsub : (G.induce (S : Set V)).edgeSet ⊆ ⋃ i, ((F i).induce (S : Set V)).edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        rw [hG, iSup_adj] at hab
        obtain ⟨i, hi⟩ := hab
        exact Set.mem_iUnion.2 ⟨i, hi⟩
    calc (G.induce (S : Set V)).edgeSet.ncard
        ≤ ∑ i, ((F i).induce (S : Set V)).edgeSet.ncard :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
      _ ≤ ∑ _i : Fin k, (#S - 1) := sum_le_sum fun i _ ↦ by
          have := (IsAcyclic.ncard_edgeSet_add_one_le ((hF i).2.induce (S : Set V))).1
          omega
      _ = k * (#S - 1) := by simp
  · intro hcond
    have := Fintype.ofFinite V
    classical
    obtain ⟨F, H, hF, hdisj, -, hreach, hcov⟩ := exists_forests_core G k
    refine ⟨F, hF, le_antisymm (fun u v huv ↦ ?_) (iSup_le fun i ↦ (hF i).1)⟩
    rw [iSup_adj]
    by_contra hnot
    have hH : H.Adj u v := by
      by_contra h
      exact hnot (hcov u v huv h)
    let S : Finset V := univ.filter fun w ↦ H.Reachable u w
    have hu : u ∈ S := by simp [S]
    have hv : v ∈ S := by simpa [S] using hH.reachable
    have hcardS : Nat.card (S : Set V) = #S := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hconn : ∀ i, ((F i ⊓ H).induce (S : Set V)).Connected := by
      intro i
      have hS : (S : Set V) = ((F i ⊓ H).connectedComponentMk u).supp := by
        ext w
        simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
          ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact ⟨fun h ↦ (hreach i u w h).symm, fun h ↦ (h.mono inf_le_right).symm⟩
      rw [hS]
      exact ((F i ⊓ H).connectedComponentMk u).connected_toSimpleGraph
    let e : Sym2 (S : Set V) := s(⟨u, hu⟩, ⟨v, hv⟩)
    have he : e ∈ (G.induce (S : Set V)).edgeSet := huv
    have h1 := sum_ncard_le_of_pairwise_disjoint
      (fun i ↦ ((F i ⊓ H).induce (S : Set V)).edgeSet) ((G.induce (S : Set V)).edgeSet \ {e})
      (fun i x hx ↦ by
        induction x using Sym2.ind with
        | _ a b =>
          have hab : (F i ⊓ H).Adj a b := hx
          refine ⟨(hF i).1 hab.1, fun h ↦ ?_⟩
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot ⟨i, hab.1⟩
          · exact hnot ⟨i, hab.1.symm⟩)
      (fun i j hij ↦ by
        rw [Function.onFun, disjoint_edgeSet, disjoint_iff_adj]
        intro a b hi hj
        exact disjoint_iff_adj.1 (hdisj hij) a b hi.1 hj.1)
    have h2 := Set.ncard_sdiff_singleton_add_one he (Set.toFinite _)
    have h3 := hcond S ⟨u, hu⟩
    have h4 : ∑ _i : Fin k, (#S - 1) ≤ ∑ i, ((F i ⊓ H).induce (S : Set V)).edgeSet.ncard :=
      sum_le_sum fun i _ ↦ by
        have := (hconn i).card_vert_le_card_edgeSet_add_one
        rw [Nat.card_coe_set_eq (((F i ⊓ H).induce (S : Set V)).edgeSet), hcardS] at this
        omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
    omega

/-- **Corollary.** A finite `2k`-edge-connected graph on a nonempty vertex type has `k` pairwise
edge-disjoint spanning trees. -/
theorem exists_trees_of_isEdgeConnected {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) (hG : G.IsEdgeConnected (2 * k)) :
    ∃ T : Fin k → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      Pairwise fun i j ↦ Disjoint (T i) (T j) := by
  have := Fintype.ofFinite V
  classical
  refine (tree_packing G k).2 fun f ↦ ?_
  by_cases hm : #(univ.image f) ≤ 1
  · simp [Nat.sub_eq_zero_of_le hm]
  push Not at hm
  set K := G ⊓ (⊤ : SimpleGraph V).comap f
  have hfib : ∀ r ∈ univ.image f, 2 * k ≤ #(univ.filter fun d : K.Dart ↦ f d.fst = r) := by
    intro r hr
    obtain ⟨x, -, hx⟩ := mem_image.1 hr
    obtain ⟨r', hr', hr'r⟩ := exists_mem_ne hm r
    obtain ⟨y, -, hy⟩ := mem_image.1 hr'
    by_contra hlt
    push Not at hlt
    set s : Set (Sym2 V) :=
      ↑((univ.filter fun d : K.Dart ↦ f d.fst = r).image Dart.edge)
    have hs : s.encard < (2 * k : ℕ) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast card_image_le.trans_lt hlt
    have hreach := hG x y hs
    have : f y = r := reachable_closed (fun w ↦ f w = r) (fun a b hab ha ↦ by
      by_contra hb
      rw [deleteEdges_adj] at hab
      refine hab.2 ?_
      have hK : K.Adj a b := ⟨hab.1, by simp [ha, Ne.symm hb]⟩
      exact mem_image.2 ⟨⟨(a, b), hK⟩, by simp [ha], rfl⟩) hreach hx
    exact hr'r (hy.symm.trans this)
  have hdart : Fintype.card K.Dart =
      ∑ r ∈ univ.image f, #(univ.filter fun d : K.Dart ↦ f d.fst = r) :=
    card_eq_sum_card_fiberwise fun d _ ↦ mem_image_of_mem _ (mem_univ _)
  have hsum : ∑ _r ∈ univ.image f, 2 * k ≤
      ∑ r ∈ univ.image f, #(univ.filter fun d : K.Dart ↦ f d.fst = r) :=
    sum_le_sum hfib
  have h2 := K.dart_card_eq_twice_card_edges
  simp only [edgeFinset_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at h2 hdart
  rw [h2] at hdart
  rw [sum_const, smul_eq_mul, ← hdart] at hsum
  have hcount : k * #(univ.image f) ≤ K.edgeSet.ncard := by
    rw [Nat.mul_comm (#(univ.image f)) (2 * k), Nat.mul_assoc] at hsum
    omega
  exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hcount

end NashWilliamsTutte


namespace Tutte3flow4edgeDag.TreePacking

open Specs Finset SimpleGraph
open scoped Classical

theorem edgeConnected_of_locked {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : isFourEdgeConnected G) : G.IsEdgeConnected 4 := by
  intro u v d hd
  by_contra h
  let H := G.deleteEdges d
  let S := univ.filter fun x => H.Reachable u x
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _, Reachable.rfl⟩
  have hv : v ∉ S := by simpa [S,H] using h
  have hS : S.card < n := by
    simpa using card_lt_card ((ssubset_iff_of_subset (subset_univ S)).mpr ⟨v,mem_univ _,hv⟩)
  let E := univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)
  have hE : 4 ≤ E.card := hc S ⟨u,hu⟩ hS
  let D := d.toFinite.toFinset
  have hD : D.card < 4 := by
    rw [← show (D : Set (Sym2 (Fin n))) = d by simp [D], Set.encard_coe_eq_coe_finsetCard] at hd
    exact_mod_cast hd
  have hED : E.card ≤ D.card := by
    refine card_le_card_of_injOn (fun p : Fin n × Fin n => s(p.1,p.2)) ?_ ?_
    · intro p hp
      obtain ⟨h₁,h₂,hadj⟩ := (mem_filter.mp hp).2
      have h₁' : H.Reachable u p.1 := (mem_filter.mp h₁).2
      have h₂' : ¬ H.Reachable u p.2 := fun hh => h₂ (mem_filter.mpr ⟨mem_univ _,hh⟩)
      suffices s(p.1,p.2) ∈ d by simpa [D]
      by_contra hnd
      apply h₂'
      exact h₁'.trans (Adj.reachable (G.deleteEdges_adj.mpr ⟨hadj,hnd⟩))
    · intro p hp q hq he
      rcases Sym2.mk_eq_mk_iff.mp he with he | he
      · exact he
      · subst p
        exact ((mem_filter.mp hq).2.2.1 ((mem_filter.mp hp).2.1)).elim
  omega

theorem two_trees {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (hc : isFourEdgeConnected G) :
    ∃ T : Fin 2 → SimpleGraph (Fin n), (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      Pairwise fun i j => Disjoint (T i) (T j) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact NashWilliamsTutte.exists_trees_of_isEdgeConnected G 2 (edgeConnected_of_locked G hc)

end Tutte3flow4edgeDag.TreePacking

#print axioms Tutte3flow4edgeDag.TreePacking.two_trees






namespace Tutte3flow4edgeDag

open Specs
open scoped Classical

/-- Two conserved integer circulations of magnitude at most one covering every edge
give a nowhere-zero integer four-flow. -/
theorem four_flow_of_two_unit_circulations {n : ℕ} (G : SimpleGraph (Fin n))
    (f g : Fin n → Fin n → ℤ)
    (hskew : ∀ u v, f u v = -f v u ∧ g u v = -g v u)
    (hoff : ∀ u v, ¬ G.Adj u v → f u v = 0 ∧ g u v = 0)
    (hsmall : ∀ u v, |f u v| ≤ 1 ∧ |g u v| ≤ 1)
    (hcover : ∀ u v, G.Adj u v → f u v ≠ 0 ∨ g u v ≠ 0)
    (hbal : ∀ u, (∑ v, f u v) = 0 ∧ (∑ v, g u v) = 0) :
    hasNowhereZeroKFlow G 4 := by
  refine ⟨fun u v => f u v + 2 * g u v, ?_, ?_, ?_, ?_⟩
  · intro u v
    obtain ⟨hf, hg⟩ := hskew u v
    dsimp
    omega
  · intro u v h
    obtain ⟨hf, hg⟩ := hoff u v h
    simp [hf, hg]
  · intro u v h
    obtain ⟨hf, hg⟩ := hsmall u v
    obtain ⟨hf₁, hf₂⟩ := abs_le.mp hf
    obtain ⟨hg₁, hg₂⟩ := abs_le.mp hg
    have hzero : f u v + 2 * g u v ≠ 0 := by
      rcases hcover u v h with h | h <;> omega
    have hpos := abs_pos.mpr hzero
    dsimp
    have hle : |f u v + 2 * g u v| ≤ 3 := abs_le.mpr ⟨by omega, by omega⟩
    omega
  · intro u
    obtain ⟨hf, hg⟩ := hbal u
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg]

end Tutte3flow4edgeDag

#print axioms Tutte3flow4edgeDag.four_flow_of_two_unit_circulations

namespace CrowdSharpModularFlow

open scoped BigOperators Classical

/-- Uniform divisible row weights can be assigned integrally to positive columns
with the prescribed column quotas, by Hall's theorem. -/
theorem integral_allocation {E V : Type*} [Fintype E] [Fintype V]
    (k : ℕ) (hk : 0 < k) (weight : E → V → ℕ) (quota : V → ℕ)
    (edge_total : ∀ e, ∑ v : V, weight e v = k)
    (vertex_total : ∀ v, ∑ e : E, weight e v = k * quota v) :
    ∃ owner : E → V,
      (∀ e, weight e (owner e) ≠ 0) ∧
      ∀ v, (Finset.univ.filter (fun e => owner e = v)).card = quota v := by
  classical
  let Slot := Σ v : V, Fin (quota v)
  let permissible (e : E) (q : Slot) : Prop := weight e q.1 ≠ 0
  have hHall (s : Finset E) :
      s.card ≤ (Finset.univ.filter (fun q : Slot => ∃ e ∈ s, permissible e q)).card := by
    let t : Finset V := Finset.univ.filter (fun v => ∃ e ∈ s, weight e v ≠ 0)
    have slots :
        (Finset.univ.filter (fun q : Slot => ∃ e ∈ s, permissible e q)) =
          t.sigma (fun _ => Finset.univ) := by
      ext ⟨w, j⟩
      have h := Finset.mem_sigma (s := t)
        (t := fun v => (Finset.univ : Finset (Fin (quota v)))) (a := ⟨w, j⟩)
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, t, permissible] using h.symm
    rw [slots, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    have restricted (e : E) (he : e ∈ s) :
        ∑ v ∈ t, weight e v = k := by
      rw [← edge_total e]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      by_contra hn
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, he, hn⟩⟩)
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k * s.card = ∑ e ∈ s, ∑ v ∈ t, weight e v := by
        rw [Finset.sum_congr rfl restricted]
        simp [Nat.mul_comm]
      _ = ∑ v ∈ t, ∑ e ∈ s, weight e v := Finset.sum_comm
      _ ≤ ∑ v ∈ t, ∑ e : E, weight e v :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _))
      _ = k * ∑ v ∈ t, quota v := by simp only [vertex_total, Finset.mul_sum]
  obtain ⟨matchSlot, h_inj, hweight⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective permissible).mp hHall
  have same_size : Fintype.card E = Fintype.card Slot := by
    have h : k * Fintype.card E = k * ∑ v : V, quota v := calc
      k * Fintype.card E = ∑ e : E, ∑ v : V, weight e v := by
        simp [edge_total, Nat.mul_comm]
      _ = ∑ v : V, ∑ e : E, weight e v := Finset.sum_comm
      _ = k * ∑ v : V, quota v := by simp only [vertex_total, Finset.mul_sum]
    simp only [Slot, Fintype.card_sigma, Fintype.card_fin]
    exact Nat.eq_of_mul_eq_mul_left hk h
  have h_surj : Function.Surjective matchSlot := by
    by_contra hnot
    exact (Fintype.card_lt_of_injective_not_surjective matchSlot h_inj hnot).ne same_size
  refine ⟨fun e => (matchSlot e).1, hweight, ?_⟩
  intro v
  have eq : (Finset.univ.filter (fun q : Slot => q.1 = v)) =
      ({v} : Finset V).sigma (fun _ => Finset.univ) := by
    ext ⟨w, j⟩
    have h := Finset.mem_sigma (s := ({v} : Finset V))
      (t := fun w => (Finset.univ : Finset (Fin (quota w)))) (a := ⟨w, j⟩)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_singleton] using h.symm
  calc
    _ = (Finset.univ.filter (fun q : Slot => q.1 = v)).card :=
      Finset.card_bijective matchSlot ⟨h_inj, h_surj⟩ (by intro e; simp)
    _ = quota v := by rw [eq, Finset.card_sigma]; simp

end CrowdSharpModularFlow

namespace CrowdSharpModularFlow

open scoped BigOperators Classical

private abbrev OrderedEdge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

private def edgeAt {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Adj u v) : OrderedEdge G :=
  if huv : u < v then ⟨(u, v), huv, h⟩
  else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) h.ne.symm, h.symm⟩

private theorem edgeAt_symm {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Adj u v) : edgeAt h.symm = edgeAt h := by
  rcases lt_or_gt_of_ne h.ne with hlt | hlt
  · simp [edgeAt, hlt, not_lt_of_gt hlt]
  · simp [edgeAt, hlt, not_lt_of_gt hlt]

private theorem withEndpoints {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Adj u v) : ((edgeAt h).1.1 = u ∧ (edgeAt h).1.2 = v) ∨
      ((edgeAt h).1.1 = v ∧ (edgeAt h).1.2 = u) := by
  unfold edgeAt
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private theorem sum_incident {n : ℕ} {G : SimpleGraph (Fin n)} {A : Type*}
    [AddCommMonoid A] (u : Fin n) (row : Fin n → A) (edges : OrderedEdge G → A)
    (row_zero : ∀ v, ¬G.Adj u v → row v = 0)
    (edge_zero : ∀ e, e.1.1 ≠ u → e.1.2 ≠ u → edges e = 0)
    (edge_agrees : ∀ v (h : G.Adj u v), row v = edges (edgeAt h)) :
    ∑ v : Fin n, row v = ∑ e : OrderedEdge G, edges e := by
  classical
  let N := Finset.univ.filter (fun v => G.Adj u v)
  let E : Finset (OrderedEdge G) := Finset.univ.filter fun e => e.1.1 = u ∨ e.1.2 = u
  have memN (v : Fin n) : v ∈ N ↔ G.Adj u v := by simp [N]
  have memE (e : OrderedEdge G) : e ∈ E ↔ e.1.1 = u ∨ e.1.2 = u := by simp [E]
  calc
    _ = ∑ v ∈ N, row v :=
      (Finset.sum_subset (Finset.subset_univ N) (fun v _ h => row_zero v (mt (memN v).mpr h))).symm
    _ = ∑ e ∈ E, edges e := by
      apply Finset.sum_bij (fun v hv => edgeAt ((memN v).mp hv))
      · intro v hv
        exact (memE _).mpr ((withEndpoints ((memN v).mp hv)).elim
          (fun h => Or.inl h.1) (fun h => Or.inr h.2))
      · intro v hv w hw heq
        rcases withEndpoints ((memN v).mp hv) with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
          rcases withEndpoints ((memN w).mp hw) with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
        · exact hv2.symm.trans ((congrArg (fun e : OrderedEdge G => e.1.2) heq).trans hw2)
        · exact (((memN w).mp hw).ne
            (hv1.symm.trans ((congrArg (fun e : OrderedEdge G => e.1.1) heq).trans hw1))).elim
        · exact (((memN v).mp hv).ne
            (hv1.symm.trans ((congrArg (fun e : OrderedEdge G => e.1.1) heq).trans hw1)).symm).elim
        · exact hv1.symm.trans ((congrArg (fun e : OrderedEdge G => e.1.1) heq).trans hw1)
      · rintro ⟨⟨a,b⟩, hab, ha⟩ he
        rcases (memE _).mp he with h | h
        · change a = u at h
          subst a
          exact ⟨b, (memN _).mpr ha, by simp [edgeAt, hab]⟩
        · change b = u at h
          subst b
          exact ⟨a, (memN _).mpr ha.symm, by simp [edgeAt, not_lt_of_gt hab]⟩
      · intro v hv
        exact edge_agrees _ ((memN v).mp hv)
    _ = _ := Finset.sum_subset (Finset.subset_univ E) (fun e _ h =>
      edge_zero e (fun h1 => h ((memE e).mpr (Or.inl h1))) (fun h2 => h ((memE e).mpr (Or.inr h2))))

/-- Lift a nowhere-zero flow over Z/kZ to a bounded integer flow. -/
theorem modular_to_integer {k n : ℕ} [NeZero k] (G : SimpleGraph (Fin n)) (g : Fin n → Fin n → ZMod k)
    (skew : ∀ u v, g u v = -g v u) (zero : ∀ u v, ¬G.Adj u v → g u v = 0)
    (nz : ∀ u v, G.Adj u v → g u v ≠ 0) (conserved : ∀ u, ∑ v : Fin n, g u v = 0) :
    ∃ f : Fin n → Fin n → ℤ,
      (∀ u v, f u v = -f v u) ∧
      (∀ u v, ¬G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 1 ≤ |f u v| ∧ |f u v| < k) ∧
      (∀ u, ∑ v : Fin n, f u v = 0) := by
  classical
  have val_sum {u v} (h : G.Adj u v) : (g u v).val + (g v u).val = k := by
    letI : NeZero (g u v) := ⟨nz u v h⟩
    rw [skew v u, ZMod.val_neg_of_ne_zero (g u v)]
    have hlt := (g u v).val_lt
    omega
  let weight (e : OrderedEdge G) (u : Fin n) : ℕ :=
    if e.1.1 = u then (g e.1.1 e.1.2).val else
    if e.1.2 = u then (g e.1.2 e.1.1).val else 0
  have weight_at {u v} (h : G.Adj u v) : weight (edgeAt h) u = (g u v).val := by
    rcases withEndpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [weight, h1, h2]
    · simp [weight, h1, h2, h.ne.symm]
  let quota (u : Fin n) := (∑ v : Fin n, (g u v).val) / k
  have mul_quota (u : Fin n) : ∑ v : Fin n, (g u v).val = k * quota u := by
    have cast_zero : ((∑ v : Fin n, (g u v).val : ℕ) : ZMod k) = 0 := by
      simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using conserved u
    exact (Nat.mul_div_cancel' ((ZMod.natCast_eq_zero_iff _ k).mp cast_zero)).symm
  have at_edge (e : OrderedEdge G) : ∑ u : Fin n, weight e u = k := by
    have hne : e.1.1 ≠ e.1.2 := e.2.1.ne
    have split_weight (u : Fin n) :
        weight e u = (if e.1.1 = u then (g e.1.1 e.1.2).val else 0) +
          (if e.1.2 = u then (g e.1.2 e.1.1).val else 0) := by
      by_cases h : e.1.1 = u
      · simp [weight, h, show e.1.2 ≠ u from h ▸ hne.symm]
      · simp [weight, h]
    simp only [split_weight, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact val_sum e.2.2
  have at_vertex (u : Fin n) : ∑ e : OrderedEdge G, weight e u = k * quota u := by
    have h := sum_incident u (fun v => (g u v).val) (fun e => weight e u)
      (fun v h => by simp [zero u v h])
      (fun e h1 h2 => by simp [weight, h1, h2])
      (fun _ h => (weight_at h).symm)
    rw [← h, mul_quota]
  obtain ⟨owner, howner, card_owner⟩ := integral_allocation k (Nat.pos_of_ne_zero (NeZero.ne k))
    weight quota at_edge at_vertex
  have owner_endpoint (e : OrderedEdge G) : owner e = e.1.1 ∨ owner e = e.1.2 := by
    by_contra hn
    apply howner e
    simp only [not_or] at hn
    simp [weight, Ne.symm hn.1, Ne.symm hn.2]
  let f (u v : Fin n) : ℤ :=
    if h : G.Adj u v then ((g u v).val : ℤ) - (if owner (edgeAt h) = u then (k : ℤ) else 0) else 0
  have edge_owner {u v} (h : G.Adj u v) : owner (edgeAt h) = u ∨ owner (edgeAt h) = v := by
    rcases withEndpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simpa [h1, h2, or_comm] using owner_endpoint (edgeAt h)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u v
    by_cases h : G.Adj u v
    · have hsum : ((g u v).val : ℤ) + (g v u).val = k := by exact_mod_cast val_sum h
      rcases edge_owner h with hown | hown
      · have hne : owner (edgeAt h) ≠ v := fun he => h.ne (hown.symm.trans he)
        simp only [f, dite_eq_left h, dite_eq_left h.symm, edgeAt_symm h, ite_eq_left hown, ite_eq_right hne,
          sub_zero]
        omega
      · have hne : owner (edgeAt h) ≠ u := fun he => h.ne (he.symm.trans hown)
        simp only [f, dite_eq_left h, dite_eq_left h.symm, edgeAt_symm h, ite_eq_left hown, ite_eq_right hne,
          sub_zero]
        omega
    · have h' : ¬G.Adj v u := fun hv => h hv.symm
      simp [f, h, h']
  · intro u v h
    simp [f, h]
  · intro u v h
    have hpos : 0 < (g u v).val :=
      Nat.pos_of_ne_zero (fun he => nz u v h ((ZMod.val_eq_zero (g u v)).mp he))
    have hlt := (g u v).val_lt
    simp only [f, dite_eq_left h]
    split
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [sub_zero, abs_of_nonneg (by omega)]
      omega
  · intro u
    let out (e : OrderedEdge G) : ℤ :=
      (weight e u : ℤ) - (if owner e = u then (k : ℤ) else 0)
    have h_out := sum_incident u (f u) out
      (fun v hv => by simp [f, hv])
      (fun e h1 h2 => by
        have hn : owner e ≠ u := by
          rcases owner_endpoint e with h | h <;> rw [h] <;> assumption
        simp [out, weight, h1, h2, hn])
      (fun v h => by simp only [f, dite_eq_left h, out, weight_at h])
    rw [h_out]
    simp only [out, Finset.sum_sub_distrib, ← Nat.cast_sum, at_vertex, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_comm]
    rw [← card_owner u]
    apply sub_eq_zero.mpr
    congr 3
    apply @Finset.filter_congr_decidable

end CrowdSharpModularFlow

#print axioms CrowdSharpModularFlow.modular_to_integer


namespace Tutte3flow4edgeDag.JaegerFourFlowOnFourEdgeConnectedWitness

open Finset SimpleGraph Specs
open scoped Classical BigOperators

private def step {n : ℕ} (x y a b : Fin n) : ZMod 2 :=
  (if a = x ∧ b = y then 1 else 0) - (if a = y ∧ b = x then 1 else 0)

private theorem step_skew {n : ℕ} (x y a b : Fin n) :
    step x y a b = -step x y b a := by
  have h₁ : (a = x ∧ b = y) ↔ (b = y ∧ a = x) := and_comm
  have h₂ : (a = y ∧ b = x) ↔ (b = x ∧ a = y) := and_comm
  simp only [step, h₁, h₂, neg_sub]

private theorem step_sum {n : ℕ} (x y a : Fin n) :
    (∑ b, step x y a b) =
      (if a = x then (1:ZMod 2) else 0) - (if a = y then 1 else 0) := by
  have hs (u v : Fin n) :
      (∑ b : Fin n, if a = u ∧ b = v then (1:ZMod 2) else 0) =
        if a = u then 1 else 0 := by
    by_cases h : a = u
    · simp only [h, true_and, ite_true, Finset.sum_ite_eq', mem_univ]
    · simp [h]
  simp only [step, sum_sub_distrib, hs]

private theorem step_off {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y a b : Fin n} (h : G.Adj x y) (hn : ¬ G.Adj a b) :
    step x y a b = 0 := by
  have h₁ : ¬(a=x ∧ b=y) := by rintro ⟨rfl,rfl⟩; exact hn h
  have h₂ : ¬(a=y ∧ b=x) := by rintro ⟨rfl,rfl⟩; exact hn h.symm
  simp [step,h₁,h₂]

private def walkFlow {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (p : G.Walk x y) (a b : Fin n) : ZMod 2 :=
  match p with
  | .nil => 0
  | .cons (v := z) _ q => step x z a b + walkFlow q a b

private theorem walkFlow_skew {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (p : G.Walk x y) (a b : Fin n) :
    walkFlow p a b = -walkFlow p b a := by
  induction p with
  | nil => simp [walkFlow]
  | cons h q ih => simp only [walkFlow,neg_add,ih,step_skew _ _ a b]

private theorem walkFlow_off {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (p : G.Walk x y) {a b : Fin n} (hn : ¬ G.Adj a b) : walkFlow p a b = 0 := by
  induction p with
  | nil => rfl
  | cons h q ih => simp [walkFlow,step_off h hn,ih]

private theorem walkFlow_sum {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (p : G.Walk x y) (a : Fin n) :
    (∑ b, walkFlow p a b) =
      (if a = x then (1:ZMod 2) else 0) - (if a = y then 1 else 0) := by
  induction p with
  | nil => simp [walkFlow]
  | cons h q ih =>
    simp only [walkFlow,sum_add_distrib,step_sum,ih]
    abel

private theorem ordered_step {n : ℕ} {q : Fin n × Fin n} (hq : q.1 < q.2)
    {a b : Fin n} (hab : a < b) :
    step q.1 q.2 a b = if q = (a,b) then 1 else 0 := by
  have hav : ¬(a=q.2 ∧ b=q.1) := by
    rintro ⟨rfl,rfl⟩
    exact (not_lt_of_ge hq.le) hab
  have hf : (a=q.1 ∧ b=q.2) ↔ q=(a,b) := by
    simp [Prod.ext_iff,eq_comm]
  simp [step,hav,hf]

/-- Each non-tree edge is in its own fundamental cycle and in no other one. -/
private theorem modTwo_cover {n : ℕ} {G T : SimpleGraph (Fin n)}
    (hT : T ≤ G) (hc : T.Connected) :
    ∃ f : Fin n → Fin n → ZMod 2,
      (∀ a b, f a b = -f b a) ∧
      (∀ a b, ¬G.Adj a b → f a b = 0) ∧
      (∀ a b, G.Adj a b → ¬T.Adj a b → f a b ≠ 0) ∧
      (∀ a, ∑ b, f a b = 0) := by
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ¬ T.Adj p.1 p.2)
  let P (p : Fin n × Fin n) : T.Walk p.2 p.1 := Classical.choice (hc.preconnected p.2 p.1)
  let F (p : Fin n × Fin n) (a b : Fin n) := step p.1 p.2 a b + walkFlow (P p) a b
  let f (a b : Fin n) := ∑ p ∈ E, F p a b
  have hskew (a b : Fin n) : f a b = -f b a := by
    simp only [f, ← sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [F]
    rw [step_skew _ _ a b,walkFlow_skew _ a b,neg_add]
  have hoff (a b : Fin n) (hab : ¬G.Adj a b) : f a b=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    simp only [F, step_off (mem_filter.mp hp).2.2.1 hab,
      walkFlow_off (P p) (fun h => hab (hT h)), add_zero]
  have hfwd (a b : Fin n) (hab : a < b) (hG : G.Adj a b) (hnot : ¬T.Adj a b) :
      f a b = 1 := by
    calc
      (∑ p ∈ E, F p a b) = ∑ p ∈ E, if p = (a,b) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        change step p.1 p.2 a b + walkFlow (P p) a b = _
        rw [walkFlow_off (P p) hnot,add_zero]
        exact ordered_step (mem_filter.mp hp).2.1 hab
      _ = 1 := by simp [E,hab,hG,hnot]
  refine ⟨f,hskew,hoff,?_,?_⟩
  · intro a b hab hnot
    rcases lt_or_gt_of_ne hab.ne with hlt | hlt
    · rw [hfwd _ _ hlt hab hnot]
      decide
    · rw [hskew a b, hfwd _ _ hlt hab.symm (fun h => hnot h.symm)]
      decide
  · intro a
    simp only [f]
    rw [sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    simp only [F,sum_add_distrib,step_sum,walkFlow_sum]
    abel

private theorem orient_modTwo_support {n : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → Fin n → ZMod 2) (hskew : ∀ u v, f u v = -f v u)
    (hoff : ∀ u v, ¬ G.Adj u v → f u v = 0) (hbal : ∀ u, ∑ v, f u v = 0) :
    ∃ g : Fin n → Fin n → ℤ,
      (∀ u v, g u v = -g v u) ∧
      (∀ u v, f u v = 0 → g u v = 0) ∧
      (∀ u v, |g u v| ≤ 1) ∧
      (∀ u v, f u v ≠ 0 → g u v ≠ 0) ∧
      (∀ u, ∑ v, g u v = 0) := by
  let H : SimpleGraph (Fin n) :=
    { Adj := fun u v => f u v ≠ 0
      symm := ⟨by
        intro u v h
        have hn := hskew u v
        exact fun hz => h (by simpa [hz] using hn)⟩
      loopless := ⟨fun u => not_not.mpr (hoff u u G.irrefl)⟩ }
  obtain ⟨g,hs,hz,hn,hb⟩ := CrowdSharpModularFlow.modular_to_integer H f hskew
    (fun u v h => not_not.mp h) (fun _ _ h => h) hbal
  refine ⟨g,hs,fun u v h => hz u v (fun hh => hh h),?_,?_,hb⟩
  · intro u v
    by_cases hf : f u v = 0
    · simp [hz u v (show ¬ H.Adj u v from fun hh => hh hf)]
    · have hh := (hn u v hf).2
      omega
  · intro u v hf hg
    have hh := (hn u v hf).1
    simp [hg] at hh

theorem jaeger_4flow_on_4ec_ok : JaegerFourFlowOnFourEdgeConnectedWitnessSpec := by
  intro n G hn hG
  obtain ⟨T,hT,hdis⟩ := TreePacking.two_trees G hn hG
  obtain ⟨f,hfs,hfz,hfc,hfb⟩ := modTwo_cover (hT 0).1 (hT 0).2.connected
  obtain ⟨g,hgs,hgz,hgc,hgb⟩ := modTwo_cover (hT 1).1 (hT 1).2.connected
  obtain ⟨F,hFs,hFz,hFm,hFc,hFb⟩ := orient_modTwo_support G f hfs hfz hfb
  obtain ⟨K,hKs,hKz,hKm,hKc,hKb⟩ := orient_modTwo_support G g hgs hgz hgb
  refine four_flow_of_two_unit_circulations G F K
    (fun a b => ⟨hFs a b,hKs a b⟩)
    (fun a b h => ⟨hFz a b (hfz a b h),hKz a b (hgz a b h)⟩)
    (fun a b => ⟨hFm a b,hKm a b⟩) ?_
    (fun a => ⟨hFb a,hKb a⟩)
  intro a b h
  by_cases h₀ : (T 0).Adj a b
  · have hd := hdis (by decide : (0:Fin 2) ≠ 1)
    have h₁ : ¬ (T 1).Adj a b := fun hb => by
      have hh : (T 0 ⊓ T 1) = ⊥ := disjoint_iff.mp hd
      have hx : (T 0 ⊓ T 1).Adj a b := ⟨h₀,hb⟩
      rw [hh] at hx
      exact hx
    exact Or.inr (hKc _ _ (hgc _ _ h h₁))
  · exact Or.inl (hFc _ _ (hfc _ _ h h₀))

end Tutte3flow4edgeDag.JaegerFourFlowOnFourEdgeConnectedWitness

#print axioms Tutte3flow4edgeDag.JaegerFourFlowOnFourEdgeConnectedWitness.jaeger_4flow_on_4ec_ok
