import TuttePetersen4flowDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/- The Nash-Williams–Tutte tree-packing proof is by Juan Pablo Traverso Gianini.
   Upstream: github.com/jtraverso/nash-williams-trees at
   101e48847a929dd8102521f57723e2137989ce2e.
   Lean Pool port: github.com/LeanPool/lean-pool at
   babbe95b04ae2cbf4d160ff0345690cd64832e20.
   The original copyright notices and Apache-2.0 license appear below. -/

section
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
end

section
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
end

/-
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

namespace TuttePetersen4flowDag.FourEdgeConnectedJaeger4FlowEliminator

open Specs
open scoped Classical

private noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    Finset (Fin n) := Finset.univ.filter (G.Adj u)

private def indicator {n : ℕ} (a u : Fin n) : ℤ := if u = a then 1 else 0

private theorem orient_with_boundary {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Fin n)
    (parity : ∀ u, ((neighbors G u).card : ℤ) % 2 = (indicator s u - indicator t u) % 2) :
    ∃ f : Fin n → Fin n → ℤ,
      (∀ u v, f u v = -f v u) ∧ (∀ u v, ¬G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → |f u v| = 1) ∧
      (∀ u, (∑ v, f u v) = indicator s u - indicator t u) := by
  classical
  generalize hk : Nat.card G.edgeSet = k
  induction k using Nat.strong_induction_on generalizing G s t with
  | ind k ih =>
    have step (a b c : Fin n) (hab : G.Adj a b)
        (hpar : ∀ u, ((neighbors G u).card : ℤ) % 2 =
          (indicator a u - indicator c u) % 2) :
        ∃ f : Fin n → Fin n → ℤ,
          (∀ u v, f u v = -f v u) ∧ (∀ u v, ¬G.Adj u v → f u v = 0) ∧
          (∀ u v, G.Adj u v → |f u v| = 1) ∧
          (∀ u, (∑ v, f u v) = indicator a u - indicator c u) := by
      let H := G.deleteEdges ({s(a, b)} : Finset (Sym2 (Fin n)))
      have hne := hab.ne
      have adj (u v : Fin n) : H.Adj u v ↔ G.Adj u v ∧
          ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
        simp [H, SimpleGraph.deleteEdges_adj]
      have measure : Nat.card H.edgeSet < k := by
        rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card,
          show H.edgeFinset = G.edgeFinset.erase s(a, b) by
          simp [H, Finset.sdiff_singleton_eq_erase]]
        exact Finset.card_erase_lt_of_mem (by simpa using hab)
      have degree (u : Fin n) : ((neighbors G u).card : ℤ) =
          ((neighbors H u).card : ℤ) + indicator a u + indicator b u := by
        by_cases ha : u = a
        · subst u
          have he : neighbors H a = (neighbors G a).erase b := by
            ext v
            simp [neighbors, adj, hne, and_comm]
          have hm : b ∈ neighbors G a := by simpa [neighbors] using hab
          have hpos := Finset.card_pos.mpr ⟨b, hm⟩
          simp [he, Finset.card_erase_of_mem hm, indicator, hne]
          omega
        · by_cases hb : u = b
          · subst u
            have he : neighbors H b = (neighbors G b).erase a := by
              ext v
              simp [neighbors, adj, hne.symm, and_comm]
            have hm : a ∈ neighbors G b := by simpa [neighbors] using hab.symm
            have hpos := Finset.card_pos.mpr ⟨a, hm⟩
            simp [he, Finset.card_erase_of_mem hm, indicator, hne.symm]
            omega
          · have he : neighbors H u = neighbors G u := by
              ext v
              simp [neighbors, adj, ha, hb]
            simp [he, indicator, ha, hb]
      have parityH (u : Fin n) : ((neighbors H u).card : ℤ) % 2 =
          (indicator b u - indicator c u) % 2 := by
        have hd := degree u
        have hp := hpar u
        simp only [indicator] at hd hp ⊢
        split_ifs at hd hp ⊢ <;> omega
      obtain ⟨g, hanti, hzero, hunit, hsum⟩ := ih _ measure H b c parityH rfl
      let edge (u v : Fin n) := indicator a u * indicator b v - indicator b u * indicator a v
      have edge_zero (u v : Fin n) (he : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :
          edge u v = 0 := by
        have first : indicator a u * indicator b v = 0 := by
          by_cases hu : u = a
          · have hv : v ≠ b := fun h => he (Or.inl ⟨hu, h⟩)
            simp [indicator, hv]
          · simp [indicator, hu]
        have second : indicator b u * indicator a v = 0 := by
          by_cases hu : u = b
          · have hv : v ≠ a := fun h => he (Or.inr ⟨hu, h⟩)
            simp [indicator, hv]
          · simp [indicator, hu]
        simp [edge, first, second]
      refine ⟨fun u v => g u v + edge u v, ?_, ?_, ?_, ?_⟩
      · intro u v
        change g u v + edge u v = -(g v u + edge v u)
        rw [hanti u v]
        dsimp [edge]
        ring
      · intro u v huv
        change g u v + edge u v = 0
        have he : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact huv hab
          · exact huv hab.symm
        rw [hzero u v (fun h => huv ((adj u v).mp h).1), edge_zero u v he, add_zero]
      · intro u v huv
        change |g u v + edge u v| = 1
        by_cases he : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        · rw [hzero u v (fun h => ((adj u v).mp h).2 he), zero_add]
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [edge, indicator, hne, hne.symm]
          · simp [edge, indicator, hne, hne.symm]
        · rw [edge_zero u v he, add_zero]
          exact hunit u v ((adj u v).mpr ⟨huv, he⟩)
      · intro u
        change (∑ v, (g u v + edge u v)) = _
        rw [Finset.sum_add_distrib, hsum]
        have sum_indicator (a : Fin n) : (∑ v, indicator a v) = 1 := by simp [indicator]
        have sum_edge : (∑ v, edge u v) = indicator a u - indicator b u := by
          simp only [edge, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator, mul_one]
        rw [sum_edge]
        ring
    by_cases hst : s = t
    · subst t
      by_cases he : ∃ a b, G.Adj a b
      · obtain ⟨a, b, hab⟩ := he
        simpa only [sub_self] using step a b a hab (by simpa only [sub_self] using parity)
      · exact ⟨fun _ _ => 0, by simp, by simp,
          fun u v h => False.elim (he ⟨u, v, h⟩), by simp⟩
    · have hodd : ((neighbors G s).card : ℤ) % 2 = 1 := by
        simpa [indicator, hst] using parity s
      have hpos : 0 < (neighbors G s).card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact step s b t (by simpa [neighbors] using hb) parity

private def directedEdge {n : Nat} (u v x y : Fin n) : ℤ :=
  (if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0)

private theorem edge_skew {n : Nat} (u v x y : Fin n) :
    directedEdge u v x y = -directedEdge u v y x := by
  simp only [directedEdge]
  have swap (a b : Fin n) : (if y = a ∧ x = b then (1 : ℤ) else 0) =
      (if x = b ∧ y = a then 1 else 0) := by
    by_cases h : y = a ∧ x = b
    · simp [h, h.2, h.1]
    · have h' : ¬(x = b ∧ y = a) := fun hab => h ⟨hab.2, hab.1⟩
      simp [h, h']
  rw [swap u v, swap v u]
  ring

private theorem sum_edge {n : Nat} (u v x : Fin n) :
    (∑ y : Fin n, directedEdge u v x y) = indicator u x - indicator v x := by
  have h (a b : Fin n) : (∑ y : Fin n, if x = a ∧ y = b then (1 : ℤ) else 0) =
      indicator a x := by
    by_cases hx : x = a <;> simp [indicator, hx, Finset.sum_ite_eq']
  simp only [directedEdge, Finset.sum_sub_distrib, h]

private def walkFlow {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    G.Walk u v → Fin n → Fin n → ℤ
  | .nil => fun _ _ => 0
  | .cons (u := a) (v := b) _ p => fun x y => directedEdge a b x y + walkFlow p x y

private theorem walk_skew {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (a b : Fin n) : walkFlow p a b = -walkFlow p b a := by
  induction p with
  | nil => simp [walkFlow]
  | cons _ _ ih => simp only [walkFlow, edge_skew _ _ a b, ih]; ring

private theorem walk_sum {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (x : Fin n) :
    (∑ y, walkFlow p x y) = indicator u x - indicator v x := by
  induction p with
  | nil => simp [walkFlow]
  | cons _ _ ih =>
    simp only [walkFlow, Finset.sum_add_distrib, sum_edge, ih]
    ring

private theorem walk_zero {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) {x y : Fin n} (h : ¬G.Adj x y) : walkFlow p x y = 0 := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    have h₁ : ¬ (x = a ∧ y = b) := fun ⟨hx, hy⟩ => h (hx ▸ hy ▸ hab)
    have h₂ : ¬ (x = b ∧ y = a) := fun ⟨hx, hy⟩ => h (hx ▸ hy ▸ hab.symm)
    simp [walkFlow, directedEdge, h₁, h₂, ih]

private theorem sum_mod_two {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ) :
    (∑ i ∈ S, f i) % 2 = (∑ i ∈ S, f i % 2) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc
      _ = (f a % 2 + (∑ i ∈ s, f i) % 2) % 2 := Int.add_emod ..
      _ = _ := by
        rw [ih]
        conv_rhs => rw [Int.add_emod, Int.emod_emod]

private theorem unitFlowOutsideConnected {n : Nat} (G T : SimpleGraph (Fin n))
    (hT : T ≤ G) (hconn : T.Connected) (root : Fin n) :
    ∃ f : Fin n → Fin n → ℤ,
      (∀ u v, f u v = -f v u) ∧
      (∀ u v, ¬G.Adj u v → f u v = 0) ∧
      (∀ u v, |f u v| ≤ 1) ∧
      (∀ u v, G.Adj u v → ¬T.Adj u v → |f u v| = 1) ∧
      (∀ u, ∑ v, f u v = 0) := by
  classical
  let out := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ ¬T.Adj p.1 p.2)
  let path (p : Fin n × Fin n) : T.Walk p.2 p.1 := Classical.choice (hconn.preconnected p.2 p.1)
  let F (a b : Fin n) : ℤ := ∑ p ∈ out, (directedEdge p.1 p.2 a b + walkFlow (path p) a b)
  have hskew (a b : Fin n) : F a b = -F b a := by
    simp only [F, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [edge_skew p.1 p.2 a b, walk_skew (path p) a b]
    ring
  have hzero (a b : Fin n) (h : ¬G.Adj a b) : F a b = 0 := by
    dsimp only [F]
    apply Finset.sum_eq_zero
    intro p hp
    have hG := (Finset.mem_filter.mp hp).2.2.1
    have h₁ : ¬ (a = p.1 ∧ b = p.2) := fun ⟨ha, hb⟩ => h (ha ▸ hb ▸ hG)
    have h₂ : ¬ (a = p.2 ∧ b = p.1) := fun ⟨ha, hb⟩ => h (ha ▸ hb ▸ hG.symm)
    simp [directedEdge, h₁, h₂, walk_zero (path p) (fun hab => h (hT hab))]
  have hbal (a : Fin n) : ∑ b, F a b = 0 := by
    simp only [F]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    rw [Finset.sum_add_distrib, sum_edge, walk_sum]
    ring
  have outside (a b : Fin n) (hlt : a < b) (hG : G.Adj a b) (hnot : ¬T.Adj a b) :
      F a b = 1 := by
    have hab : (a,b) ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hG, hnot⟩
    have hba : (b,a) ∉ out := fun h => (not_lt_of_ge hlt.le) ((Finset.mem_filter.mp h).2.1)
    have hL (p : Fin n × Fin n) : (a = p.1 ∧ b = p.2) ↔ p = (a,b) := by
      cases p
      simp [Prod.mk.injEq, eq_comm]
    have hR (p : Fin n × Fin n) : (a = p.2 ∧ b = p.1) ↔ p = (b,a) := by
      cases p
      simp [Prod.mk.injEq, eq_comm, and_comm]
    simp only [F, walk_zero (path _) hnot, add_zero, directedEdge, hL, hR,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', hab, hba, ite_true, ite_false, sub_zero]
  let U : SimpleGraph (Fin n) := {
    Adj := fun u v => F u v % 2 = 1
    symm := ⟨fun {u v} huv => by rw [hskew v u]; omega⟩
    loopless := ⟨fun u hu => by have h := hskew u u; omega⟩ }
  have hpar (a : Fin n) : ((neighbors U a).card : ℤ) % 2 =
      (indicator root a - indicator root a) % 2 := by
    have hmod (b : Fin n) : (if F a b % 2 = 1 then (1 : ℤ) else 0) = F a b % 2 := by
      split_ifs <;> omega
    rw [neighbors, Finset.card_filter]
    push_cast
    change (∑ b : Fin n, (if F a b % 2 = 1 then (1 : ℤ) else 0)) % 2 = _
    simp_rw [hmod]
    rw [← sum_mod_two, hbal, sub_self]
  obtain ⟨f, hfa, hfz, hfu, hfs⟩ := orient_with_boundary U root root hpar
  refine ⟨f, hfa, ?_, ?_, ?_, fun u => by simpa using hfs u⟩
  · intro u v huv
    apply hfz
    change F u v % 2 ≠ 1
    simp [hzero u v huv]
  · intro u v
    by_cases h : U.Adj u v
    · rw [hfu u v h]
    · simp [hfz u v h]
  · intro u v huv hn
    apply hfu
    change F u v % 2 = 1
    rcases lt_trichotomy u v with hl | rfl | hr
    · simp [outside u v hl huv hn]
    · exact (G.irrefl huv).elim
    · rw [hskew u v, outside v u hr huv.symm (fun ht => hn ht.symm)]
      decide

theorem fourFlowFromConnectedPair {n : Nat} (G U V : SimpleGraph (Fin n)) (root : Fin n)
    (hU : U ≤ G) (hV : V ≤ G) (hUc : U.Connected) (hVc : V.Connected)
    (hdisj : Disjoint U V) : hasNowhereZero4Flow G := by
  obtain ⟨a, ha, haz, hab, hau, has⟩ := unitFlowOutsideConnected G U hU hUc root
  obtain ⟨b, hb, hbz, hbb, hbu, hbs⟩ := unitFlowOutsideConnected G V hV hVc root
  refine ⟨fun u v => a u v + 2*b u v, ?_, ?_, ?_, ?_⟩
  · intro u v
    change a u v + 2 * b u v = -(a v u + 2 * b v u)
    rw [ha u v, hb u v]
    ring
  · intro u v hn
    simp [haz u v hn, hbz u v hn]
  · intro u v h
    have hc : |a u v| = 1 ∨ |b u v| = 1 := by
      by_cases hu : U.Adj u v
      · apply Or.inr
        apply hbu u v h
        intro hv
        have hab : (U ⊓ V).Adj u v := ⟨hu, hv⟩
        rw [disjoint_iff.mp hdisj] at hab
        exact hab
      · exact Or.inl (hau u v h hu)
    obtain ⟨al, ah⟩ := abs_le.mp (hab u v)
    obtain ⟨bl, bh⟩ := abs_le.mp (hbb u v)
    rcases abs_cases (a u v) with ⟨ha', _⟩ | ⟨ha', _⟩ <;>
      rcases abs_cases (b u v) with ⟨hb', _⟩ | ⟨hb', _⟩ <;>
      rcases abs_cases (a u v + 2*b u v) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [ha', hb'] at hc <;> rw [h'] <;> omega
  · intro u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, has, hbs, mul_zero, add_zero]

private theorem edgeConnectedOfCutFour {n : Nat} (G : SimpleGraph (Fin n))
    (hcut : ∀ S : Finset (Fin n), S.Nonempty → S.card < n →
      4 ≤ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)).card) : G.IsEdgeConnected 4 := by
  classical
  intro a b s hs
  by_contra hn
  let S := Finset.univ.filter (fun u => (G.deleteEdges s).Reachable a u)
  have ha : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩
  have hb : b ∉ S := fun h => hn (Finset.mem_filter.mp h).2
  have hS : S.card < n := by
    have hsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun he => hb (he ▸ Finset.mem_univ b)⟩
    simpa using Finset.card_lt_card hsub
  let cut := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2)
  have h4 : 4 ≤ cut.card := hcut S ⟨a, ha⟩ hS
  let edgeMap (p : Fin n × Fin n) : Sym2 (Fin n) := s(p.1, p.2)
  have hle : cut.card ≤ s.toFinset.card := by
    apply Finset.card_le_card_of_injOn edgeMap
    · intro p hp
      obtain ⟨hpin, hpout, hpa⟩ := (Finset.mem_filter.mp hp).2
      apply Set.mem_toFinset.mpr
      by_contra hnot
      have hreach : (G.deleteEdges s).Reachable a p.1 := (Finset.mem_filter.mp hpin).2
      have hstep : (G.deleteEdges s).Adj p.1 p.2 :=
        (SimpleGraph.deleteEdges_adj ..).mpr ⟨hpa, hnot⟩
      exact hpout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.trans hstep.reachable⟩)
    · intro p hp q hq he
      rcases Sym2.mk_eq_mk_iff.mp he with hh | hh
      · exact hh
      · have heq : p.1 = q.2 := congrArg Prod.fst hh
        have hp' := (Finset.mem_filter.mp hp).2.1
        rw [heq] at hp'
        exact False.elim (((Finset.mem_filter.mp hq).2.2.1) hp')
  have hcast : (s.toFinset.card : ENat) < 4 := by
    rwa [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
  have hsmall : s.toFinset.card < 4 := by exact_mod_cast hcast
  omega

theorem four_ec_jaeger_p4f_ok : FourEdgeConnectedJaeger4FlowEliminatorSpec := by
  intro n G hn hcut
  let root : Fin n := ⟨0, by omega⟩
  let : Nonempty (Fin n) := ⟨root⟩
  obtain ⟨T, hT, hd⟩ := NashWilliamsTutte.exists_trees_of_isEdgeConnected G 2 (edgeConnectedOfCutFour G hcut)
  exact fourFlowFromConnectedPair G (T 0) (T 1) root (hT 0).1 (hT 1).1
    (hT 0).2.connected (hT 1).2.connected (hd (by decide))

#print axioms four_ec_jaeger_p4f_ok

end TuttePetersen4flowDag.FourEdgeConnectedJaeger4FlowEliminator
