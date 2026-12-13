import ErdosGallaiGraphicDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Formalizes the graph-switch argument of Tripathi, Venugopalan, and West.
   https://dwest.web.illinois.edu/pubs/tripathi.pdf -/

namespace Mode5ErdosGallai

open Finset SimpleGraph
open scoped Classical

noncomputable section
variable {n : ℕ}

abbrev Gph (n : ℕ) := SimpleGraph (Fin n)

def occ (E : Finset (Sym2 (Fin n))) (i : Fin n) : ℕ := (E.filter (fun e => i ∈ e)).card

def edit (G : Gph n) (R A : Finset (Sym2 (Fin n))) : Gph n :=
  SimpleGraph.fromEdgeSet ↑((G.edgeFinset \ R) ∪ A)

lemma edit_edges (G : Gph n) (R A : Finset (Sym2 (Fin n)))
    (hA : ∀ e ∈ A, ¬ e.IsDiag) : (edit G R A).edgeFinset = (G.edgeFinset \ R) ∪ A := by
  ext e
  rw [mem_edgeFinset]
  simp only [edit,edgeSet_fromEdgeSet,Set.mem_sdiff,coe_mem,Sym2.mem_diagSet]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rcases mem_union.mp h with h|h
  · exact G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp h).1
  · exact hA e h

theorem degree_edit (G : Gph n) (R A : Finset (Sym2 (Fin n)))
    (hR : R ⊆ G.edgeFinset) (hA : Disjoint G.edgeFinset A) (hdiag : ∀ e ∈ A, ¬ e.IsDiag) (i : Fin n) :
    (edit G R A).degree i + occ R i = G.degree i + occ A i := by
  rw [← card_incidenceFinset_eq_degree (G:=edit G R A),← card_incidenceFinset_eq_degree (G:=G)]
  rw [incidenceFinset_eq_filter,incidenceFinset_eq_filter,edit_edges _ _ _ hdiag]
  unfold occ
  have hsplit : (((G.edgeFinset \ R) ∪ A).filter (fun e => i ∈ e)) =
      ((G.edgeFinset.filter (fun e => i ∈ e)) \ R.filter (fun e => i ∈ e)) ∪
      A.filter (fun e => i ∈ e) := by ext; simp; tauto
  rw [hsplit,card_union_of_disjoint,card_sdiff_of_subset]
  · have hs := card_le_card (filter_subset_filter (fun e => i ∈ e) hR)
    omega
  · exact filter_subset_filter _ hR
  · apply disjoint_of_subset_left sdiff_subset
    exact disjoint_of_subset_left (filter_subset ..) (disjoint_of_subset_right (filter_subset ..) hA)

lemma edit_keeps_tail (G : Gph n) (R A : Finset (Sym2 (Fin n))) (r : Fin n)
    (hG : ∀ u v, r < u → r < v → ¬ G.Adj u v)
    (hA : ∀ u v, r < u → r < v → s(u,v) ∉ A) :
    ∀ u v, r < u → r < v → ¬ (edit G R A).Adj u v := by
  intro u v hu hv hadj
  have he := hadj.1
  change s(u,v) ∈ (G.edgeFinset \ R) ∪ A at he
  rcases mem_union.mp he with he|he
  · exact hG u v hu hv (mem_edgeFinset.mp (mem_sdiff.mp he).1)
  · exact hA u v hu hv he

lemma occ_edge (i u v : Fin n) : occ {s(u,v)} i = (if i = u ∨ i = v then 1 else 0) := by
  simp only [occ,Finset.filter_singleton,Sym2.mem_iff]
  split <;> simp

lemma occ_pair (i u v x y : Fin n) (h : s(u,v) ≠ s(x,y)) :
    occ {s(u,v),s(x,y)} i = occ {s(u,v)} i + occ {s(x,y)} i := by
  unfold occ
  rw [show ({s(u,v),s(x,y)} : Finset _) = {s(u,v)} ∪ {s(x,y)} by ext; simp,filter_union,
    card_union_of_disjoint]
  exact disjoint_of_subset_left (filter_subset ..)
    (disjoint_of_subset_right (filter_subset ..) (Finset.disjoint_singleton.mpr (by simpa only [mem_singleton] using h)))

lemma first_missing_neighbor (G : Gph n) {r i : Fin n} (h : G.degree r < G.degree i) :
    ∃ u, G.Adj i u ∧ ¬ G.Adj r u := by
  by_contra! h'
  have hsub : G.neighborFinset i ⊆ G.neighborFinset r := by
    intro u hu
    exact (G.mem_neighborFinset r u).mpr (h' _ ((G.mem_neighborFinset i u).mp hu))
  exact h.not_ge (by simpa using card_le_card hsub)

end
end Mode5ErdosGallai


namespace Mode5ErdosGallai
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

def TailIndependent (G : Gph n) (r : Fin n) : Prop :=
  ∀ u v, r < u → r < v → ¬ G.Adj u v

def Changes (G G' : Gph n) (r t : Fin n) (a b : ℤ) : Prop :=
  ∀ i : Fin n, (G'.degree i : ℤ) - (G.degree i : ℤ) =
    (if i = r then a else 0) + (if i = t then b else 0)

private theorem changes_of_edit (G : Gph n) (R A : Finset (Sym2 (Fin n)))
    (r t : Fin n) (a b : ℤ) (hR : R ⊆ G.edgeFinset) (hA : Disjoint G.edgeFinset A)
    (hdiag : ∀ e ∈ A, ¬ e.IsDiag)
    (h : ∀ i, (occ A i : ℤ) - (occ R i : ℤ) = (if i=r then a else 0)+(if i=t then b else 0)) :
    Changes G (edit G R A) r t a b := by
  intro i
  have he := degree_edit G R A hR hA hdiag i
  have hh := h i
  omega

private theorem new_edges_safe (G : Gph n) (r : Fin n) (R A : Finset (Sym2 (Fin n)))
    (h : TailIndependent G r) (hA : ∀ e ∈ A, ∃ u v, e = s(u,v) ∧ (u ≤ r ∨ v ≤ r)) :
    TailIndependent (edit G R A) r := by
  apply edit_keeps_tail G R A r h
  intro u v hu hv he
  obtain ⟨x,y,hxy,h'⟩ := hA _ he
  have hxy' := (Sym2.mk_eq_mk_iff (p:=(u,v)) (q:=(x,y))).mp hxy
  change (u,v) = (x,y) ∨ (u,v) = (y,x) at hxy'
  simp only [Prod.mk.injEq] at hxy'
  rcases hxy' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem valid_added_edges (G : Gph n) (A : Finset (Sym2 (Fin n)))
    (hA : ∀ e ∈ A, ∃ u v, e=s(u,v) ∧ u ≠ v ∧ ¬ G.Adj u v) :
    Disjoint G.edgeFinset A ∧ ∀ e ∈ A, ¬ e.IsDiag := by
  constructor
  · refine Finset.disjoint_left.mpr fun e hG hAe => ?_
    obtain ⟨u,v,rfl,_,hnot⟩ := hA e hAe
    exact hnot (mem_edgeFinset.mp hG)
  · intro e he
    obtain ⟨u,v,rfl,hn,_⟩ := hA e he
    exact fun h => hn (Sym2.mk_isDiag_iff.mp h)

theorem add_at_deficit (G : Gph n) {r t : Fin n} (hrt : r ≠ t)
    (hn : ¬ G.Adj r t) (hTail : TailIndependent G r) :
    ∃ G' : Gph n, Changes G G' r t 1 1 ∧ TailIndependent G' r := by
  let A : Finset (Sym2 (Fin n)) := {s(r,t)}
  have hv : Disjoint G.edgeFinset A ∧ ∀ e ∈ A, ¬ e.IsDiag := by
    apply valid_added_edges
    intro e he
    simp only [A,Finset.mem_singleton] at he
    exact ⟨r,t,he,hrt,hn⟩
  refine ⟨edit G ∅ A,changes_of_edit G ∅ A r t 1 1 (by simp) hv.1 hv.2 ?_,
    new_edges_safe G r ∅ A hTail ?_⟩
  · intro x
    have h0 : occ (∅ : Finset (Sym2 (Fin n))) x = 0 := by simp [occ]
    rw [h0]
    simp only [A,occ_edge,Nat.cast_zero,sub_zero]
    split_ifs <;> first | omega | grind
  · intro e he
    exact ⟨r,t,by simpa only [A,mem_singleton] using he,Or.inl le_rfl⟩

theorem split_edge_at_deficit (G : Gph n) {r i u : Fin n}
    (hri : r ≠ i) (hru : r ≠ u) (hui : G.Adj i u)
    (hi : ¬ G.Adj r i) (hu : ¬ G.Adj r u) (hTail : TailIndependent G r) :
    ∃ G' : Gph n, Changes G G' r r 2 0 ∧ TailIndependent G' r := by
  let R : Finset (Sym2 (Fin n)) := {s(i,u)}
  let A : Finset (Sym2 (Fin n)) := {s(r,i),s(r,u)}
  have hiu := hui.ne
  have hAne : s(r,i) ≠ s(r,u) := by simp [Sym2.mk_eq_mk_iff,hiu,hri,hru]
  have hv : Disjoint G.edgeFinset A ∧ ∀ e ∈ A, ¬ e.IsDiag := by
    apply valid_added_edges
    intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,i,rfl,hri,hi⟩
    · exact ⟨r,u,rfl,hru,hu⟩
  have hR : R ⊆ G.edgeFinset := by
    intro e he
    simp only [R,mem_singleton] at he
    subst e
    exact mem_edgeFinset.mpr hui
  refine ⟨edit G R A,changes_of_edit G R A r r 2 0 hR hv.1 hv.2 ?_,
    new_edges_safe G r R A hTail ?_⟩
  · intro x
    simp only [R,A,occ_pair _ _ _ _ _ hAne,occ_edge]
    split_ifs <;> first | omega | grind
  · intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,i,rfl,Or.inl le_rfl⟩
    · exact ⟨r,u,rfl,Or.inl le_rfl⟩

theorem transfer_from_neighbor (G : Gph n) {r i u k : Fin n}
    (hir : i < r) (hrk : r < k) (hru : r ≠ u) (hkr : G.Adj r k) (hiu : G.Adj i u)
    (hri : ¬ G.Adj r i) (hru' : ¬ G.Adj r u) (hTail : TailIndependent G r) :
    ∃ G' : Gph n, Changes G G' r k 1 (-1) ∧ TailIndependent G' r := by
  let R : Finset (Sym2 (Fin n)) := {s(r,k),s(i,u)}
  let A : Finset (Sym2 (Fin n)) := {s(r,i),s(r,u)}
  have hku : k ≠ u := fun he => hru' (he ▸ hkr)
  have hik : i ≠ k := (hir.trans hrk).ne
  have hRne : s(r,k) ≠ s(i,u) := by simp [Sym2.mk_eq_mk_iff,hir.ne.symm,hru]
  have hAne : s(r,i) ≠ s(r,u) := by simp [Sym2.mk_eq_mk_iff,hiu.ne,hir.ne.symm,hru]
  have hv : Disjoint G.edgeFinset A ∧ ∀ e ∈ A, ¬ e.IsDiag := by
    apply valid_added_edges
    intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,i,rfl,hir.ne.symm,hri⟩
    · exact ⟨r,u,rfl,hru,hru'⟩
  have hR : R ⊆ G.edgeFinset := by
    intro e he
    simp only [R,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact mem_edgeFinset.mpr hkr
    · exact mem_edgeFinset.mpr hiu
  refine ⟨edit G R A,changes_of_edit G R A r k 1 (-1) hR hv.1 hv.2 ?_,
    new_edges_safe G r R A hTail ?_⟩
  · intro x
    simp only [R,A,occ_pair _ _ _ _ _ hRne,occ_pair _ _ _ _ _ hAne,occ_edge,Nat.cast_add]
    split_ifs <;> first | omega | grind
  · intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,i,rfl,Or.inl le_rfl⟩
    · exact ⟨r,u,rfl,Or.inl le_rfl⟩

theorem fill_tail_deficit (G : Gph n) {r i u k : Fin n}
    (hir : i < r) (hrk : r < k) (hru : r ≠ u)
    (hiu : G.Adj i u) (hru' : ¬ G.Adj r u) (hik : ¬ G.Adj i k)
    (hTail : TailIndependent G r) :
    ∃ G' : Gph n, Changes G G' r k 1 1 ∧ TailIndependent G' r := by
  let R : Finset (Sym2 (Fin n)) := {s(i,u)}
  let A : Finset (Sym2 (Fin n)) := {s(r,u),s(i,k)}
  have hku : k ≠ u := fun he => hik (he.symm ▸ hiu)
  have hik' : i ≠ k := (hir.trans hrk).ne
  have hAne : s(r,u) ≠ s(i,k) := by simp [Sym2.mk_eq_mk_iff,hir.ne.symm,hrk.ne]
  have hv : Disjoint G.edgeFinset A ∧ ∀ e ∈ A, ¬ e.IsDiag := by
    apply valid_added_edges
    intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,u,rfl,hru,hru'⟩
    · exact ⟨i,k,rfl,hik',hik⟩
  have hR : R ⊆ G.edgeFinset := by
    intro e he
    simp only [R,mem_singleton] at he
    subst e
    exact mem_edgeFinset.mpr hiu
  refine ⟨edit G R A,changes_of_edit G R A r k 1 1 hR hv.1 hv.2 ?_,
    new_edges_safe G r R A hTail ?_⟩
  · intro x
    simp only [R,A,occ_pair _ _ _ _ _ hAne,occ_edge,Nat.cast_add]
    split_ifs <;> first | omega | grind
  · intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨r,u,rfl,Or.inl le_rfl⟩
    · exact ⟨i,k,rfl,Or.inl hir.le⟩

theorem fill_prefix_nonedges (G : Gph n) {r i j u w : Fin n}
    (hir : i < r) (hij : i < j) (hjr : j < r) (hru : r < u) (hrw : r < w)
    (hij' : ¬ G.Adj i j) (hiu : G.Adj i u) (hjw : G.Adj j w)
    (hru' : ¬ G.Adj r u) (hTail : TailIndependent G r) :
    ∃ G' : Gph n, Changes G G' r w 1 (-1) ∧ TailIndependent G' r := by
  let R : Finset (Sym2 (Fin n)) := {s(i,u),s(j,w)}
  let A : Finset (Sym2 (Fin n)) := {s(i,j),s(r,u)}
  have hRne : s(i,u) ≠ s(j,w) := by
    simp [Sym2.mk_eq_mk_iff,hij.ne,(hir.trans hrw).ne]
  have hAne : s(i,j) ≠ s(r,u) := by
    simp [Sym2.mk_eq_mk_iff,hir.ne,(hir.trans hru).ne]
  have hv : Disjoint G.edgeFinset A ∧ ∀ e ∈ A, ¬ e.IsDiag := by
    apply valid_added_edges
    intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨i,j,rfl,hij.ne,hij'⟩
    · exact ⟨r,u,rfl,hru.ne,hru'⟩
  have hR : R ⊆ G.edgeFinset := by
    intro e he
    simp only [R,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact mem_edgeFinset.mpr hiu
    · exact mem_edgeFinset.mpr hjw
  refine ⟨edit G R A,changes_of_edit G R A r w 1 (-1) hR hv.1 hv.2 ?_,
    new_edges_safe G r R A hTail ?_⟩
  · intro x
    simp only [R,A,occ_pair _ _ _ _ _ hRne,occ_pair _ _ _ _ _ hAne,occ_edge,Nat.cast_add]
    split_ifs <;> first | omega | grind
  · intro e he
    simp only [A,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨i,j,rfl,Or.inl hir.le⟩
    · exact ⟨r,u,rfl,Or.inl le_rfl⟩

end
end Mode5ErdosGallai



namespace Mode5ErdosGallai

open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

abbrev weight (i : Fin n) : ℤ := (n : ℤ) - (i.val : ℤ)
def score (G : Gph n) : ℤ := ∑ i : Fin n, weight i * G.degree i

private theorem score_difference {G G' : Gph n} {r t : Fin n} {a b : ℤ}
    (h : Changes G G' r t a b) : score G' - score G = weight r*a + weight t*b := by
  unfold score
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i : Fin n, (weight i * (if i=r then a else 0) + weight i * (if i=t then b else 0)) := by
      apply sum_congr rfl
      intro i _
      rw [← mul_sub,h i,mul_add]
    _ = _ := by
      rw [sum_add_distrib]
      simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

def FirstDeficient (d : Fin n → ℕ) (G : Gph n) (r : Fin n) : Prop :=
  G.degree r < d r ∧ ∀ i, i < r → G.degree i = d i

def Admissible (d : Fin n → ℕ) (G : Gph n) : Prop :=
  (∀ i, G.degree i ≤ d i) ∧ ∀ r, FirstDeficient d G r → TailIndependent G r

private theorem bot_admissible (d : Fin n → ℕ) : Admissible d (⊥ : Gph n) := by
  exact ⟨fun i => by simp, fun _ _ _ _ _ _ h => by simpa using h⟩

private theorem exists_best (d : Fin n → ℕ) :
    ∃ G : Gph n, Admissible d G ∧ ∀ H : Gph n, Admissible d H → score H ≤ score G := by
  let F : Finset (Gph n) :=
    (univ : Finset (Sym2 (Fin n))).powerset.image (fun X : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (↑X : Set _))
  have hall (G : Gph n) : G ∈ F := by
    apply mem_image.mpr
    refine ⟨G.edgeFinset,mem_powerset.mpr (subset_univ _),?_⟩
    rw [coe_edgeFinset,fromEdgeSet_edgeSet]
  let T := F.filter (Admissible d)
  obtain ⟨G,hG,hm⟩ := exists_max_image T score
    ⟨⊥,mem_filter.mpr ⟨hall _,bot_admissible d⟩⟩
  exact ⟨G,(mem_filter.mp hG).2,fun H h => hm H (mem_filter.mpr ⟨hall H,h⟩)⟩

private theorem contradict_best {d : Fin n → ℕ} {G G' : Gph n} {r t : Fin n} {a b : ℤ}
    (hG : Admissible d G) (hbest : ∀ H, Admissible d H → score H ≤ score G)
    (hfirst : FirstDeficient d G r) (hrt : r ≤ t) (h : Changes G G' r t a b)
    (hind : TailIndependent G' r)
    (hra : (G.degree r : ℤ) + a + (if r=t then b else 0) ≤ d r)
    (htb : r ≠ t → (G.degree t : ℤ) + b ≤ d t)
    (hscore : 0 < weight r*a + weight t*b) : False := by
  have hG' : Admissible d G' := by
    constructor
    · intro i
      have hi := h i
      have hcap := hG.1 i
      by_cases hir : i=r
      · subst i
        simp only [ite_true] at hi
        omega
      by_cases hit : i=t
      · subst i
        simp only [hir,ite_false,ite_true,zero_add] at hi
        exact_mod_cast (show (G'.degree t : ℤ) ≤ d t by have hh := htb (Ne.symm hir); omega)
      · simp only [hir,hit,ite_false,add_zero] at hi
        omega
    · intro v hv
      have hle : r ≤ v := by
        by_contra! hv'
        have hi := h v
        have hvr : v ≠ r := hv'.ne
        have hvt : v ≠ t := (hv'.trans_le hrt).ne
        simp only [hvr,hvt,ite_false,add_zero] at hi
        have hh := hfirst.2 v hv'
        have hc := hv.1
        omega
      intro i j hi hj
      exact hind i j (hle.trans_lt hi) (hle.trans_lt hj)
  have hh := score_difference h
  have hbest' := hbest G' hG'
  omega

private theorem later_deficiency {G : Gph n} {d : Fin n → ℕ} {r : Fin n}
    (hG : Admissible d G) (hfirst : FirstDeficient d G r)
    (heven : (∑ i, d i)%2=0) (hone : G.degree r+1=d r) :
    ∃ k, r < k ∧ G.degree k < d k := by
  by_contra! h
  have heq (i : Fin n) (hi : i ∈ (univ : Finset (Fin n)).erase r) : d i = G.degree i := by
    have hr := (mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hr with hl|hl
    · exact (hfirst.2 i hl).symm
    · exact le_antisymm (h i hl) (hG.1 i)
  have hs := sum_congr rfl heq
  have hs₁ := sum_erase_add (s:=(univ : Finset (Fin n))) d (mem_univ r)
  have hs₂ := sum_erase_add (s:=(univ : Finset (Fin n))) (fun i => G.degree i) (mem_univ r)
  have hs₃ := sum_degrees_eq_twice_card_edges G
  have heqsum : (∑ i, d i) = (∑ i, G.degree i) + 1 := by
    rw [← hs₁,← hs₂,hs,← hone]
    omega
  rw [heqsum,hs₃] at heven
  omega


private theorem missing_neighbor_ne_r (G : Gph n) {r i : Fin n}
    (hd : G.degree r < G.degree i) : ∃ u, u ≠ r ∧ G.Adj i u ∧ ¬ G.Adj r u := by
  by_cases h : G.Adj r i
  · by_contra! hh
    have hsub : (G.neighborFinset i).erase r ⊆ (G.neighborFinset r).erase i := by
      intro u hu
      obtain ⟨hur,hu⟩ := Finset.mem_erase.mp hu
      have hui := (G.mem_neighborFinset i u).mp hu
      exact Finset.mem_erase.mpr ⟨hui.ne.symm,(G.mem_neighborFinset r u).mpr (hh u hur hui)⟩
    have hd' := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset i r).mpr h.symm),
      Finset.card_erase_of_mem ((G.mem_neighborFinset r i).mpr h),
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at hd'
    have hp := (G.degree_pos_iff_mem_support (v:=r)).mpr ⟨i,h⟩
    omega
  · obtain ⟨u,hu,hru⟩ := first_missing_neighbor G hd
    exact ⟨u,fun he => h (he ▸ hu.symm),hu,hru⟩

private theorem saturation_prefix {G : Gph n} {d : Fin n → ℕ} {r : Fin n}
    (hG : Admissible d G) (hbest : ∀ H, Admissible d H → score H ≤ score G)
    (hfirst : FirstDeficient d G r) (hsorted : Antitone d) (heven : (∑ i,d i)%2=0) :
    ∀ i, i < r → G.Adj r i := by
  intro i hir
  by_contra hnot
  have hdeg : G.degree r < G.degree i := hfirst.1.trans_le (by rw [hfirst.2 i hir]; exact hsorted hir.le)
  obtain ⟨u,hurne,hiu,hru⟩ := missing_neighbor_ne_r G hdeg
  have hrune := hurne.symm
  have hTail := hG.2 r hfirst
  have hrp : 0 < weight r := by simp only [weight]; have := r.isLt; omega
  by_cases hgap : G.degree r+2 ≤ d r
  · obtain ⟨G',hchange,htail⟩ := split_edge_at_deficit G hir.ne.symm hrune hiu hnot hru hTail
    exact contradict_best hG hbest hfirst le_rfl hchange htail (by simp; omega) (by simp) (by simp only [weight]; omega)
  have hone : G.degree r+1=d r := by have := hfirst.1; omega
  obtain ⟨k,hrk,hk⟩ := later_deficiency hG hfirst heven hone
  have hkp : 0 < weight k := by simp only [weight]; have := k.isLt; omega
  by_cases hrAdj : G.Adj r k
  · obtain ⟨G',hchange,htail⟩ := transfer_from_neighbor G hir hrk hrune hrAdj hiu hnot hru hTail
    exact contradict_best hG hbest hfirst hrk.le hchange htail
      (by simp [hrk.ne]; omega) (by omega) (by simp only [weight]; omega)
  · obtain ⟨G',hchange,htail⟩ := add_at_deficit G hrk.ne hrAdj hTail
    exact contradict_best hG hbest hfirst hrk.le hchange htail
      (by simp [hrk.ne]; omega) (by omega) (by simp only [weight]; omega)

private theorem prefix_clique {G : Gph n} {d : Fin n → ℕ} {r : Fin n}
    (hG : Admissible d G) (hbest : ∀ H, Admissible d H → score H ≤ score G)
    (hfirst : FirstDeficient d G r) (hsorted : Antitone d) (hSat : ∀ i, i < r → G.Adj r i) :
    ∀ i j, i ≤ r → j ≤ r → i ≠ j → G.Adj i j := by
  have hCase (i j : Fin n) (hij : i < j) (hjr : j < r) : G.Adj i j := by
    by_contra hnot
    have hir := hij.trans hjr
    have hdeg (k : Fin n) (hk : k < r) : G.degree r < G.degree k :=
      hfirst.1.trans_le (by rw [hfirst.2 k hk]; exact hsorted hk.le)
    obtain ⟨u,hurne,hiu,hru⟩ := missing_neighbor_ne_r G (hdeg i hir)
    obtain ⟨w,hwrne,hjw,hrw⟩ := missing_neighbor_ne_r G (hdeg j hjr)
    have hu : r < u := by
      rcases lt_trichotomy u r with hl|rfl|hl
      · exact (hru (hSat u hl)).elim
      · contradiction
      · exact hl
    have hw : r < w := by
      rcases lt_trichotomy w r with hl|rfl|hl
      · exact (hrw (hSat w hl)).elim
      · contradiction
      · exact hl
    obtain ⟨G',hchange,htail⟩ := fill_prefix_nonedges G hir hij hjr hu hw hnot hiu hjw hru (hG.2 r hfirst)
    exact contradict_best hG hbest hfirst hw.le hchange htail
      (by simp [hw.ne]; have := hfirst.1; omega) (by have := hG.1 w; omega) (by simp only [weight]; omega)
  intro i j hi hj hne
  rcases hi.lt_or_eq with hi|rfl
  · rcases hj.lt_or_eq with hj|rfl
    · rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact hCase i j hlt hj
      · exact (hCase j i hlt hi).symm
    · exact (hSat i hi).symm
  · exact hSat j (hj.lt_of_ne hne.symm)

theorem tail_degree {G : Gph n} {d : Fin n → ℕ} {r : Fin n}
    (hG : Admissible d G) (hbest : ∀ H, Admissible d H → score H ≤ score G)
    (hfirst : FirstDeficient d G r) (hsorted : Antitone d) :
    ∀ k, r < k → G.degree k = min (d k) (r.val+1) := by
  intro k hk
  have hTail := hG.2 r hfirst
  have hsub : G.neighborFinset k ⊆ Iic r := by
    intro i hi
    rw [mem_Iic]
    by_contra! hri
    exact hTail k i hk hri ((G.mem_neighborFinset k i).mp hi)
  have hc : G.degree k ≤ (r.val+1) := by simpa using card_le_card hsub
  have hle := le_min (hG.1 k) hc
  apply le_antisymm hle
  by_contra! hlt
  have hkd : G.degree k < d k := hlt.trans_le (min_le_left ..)
  have hkc : G.degree k < (Iic r).card := by simpa using hlt.trans_le (min_le_right ..)
  have hkr : G.Adj r k := by
    by_contra hn
    obtain ⟨G',hchange,htail⟩ := add_at_deficit G hk.ne hn hTail
    have hr' := r.isLt
    have hk' := k.isLt
    exact contradict_best hG hbest hfirst hk.le hchange htail
      (by simp [hk.ne]; have := hfirst.1; omega) (by omega) (by simp only [weight]; omega)
  have hex : ∃ i ∈ Iic r, i ∉ G.neighborFinset k := by
    by_contra! hnot
    have hcard := card_le_card (show Iic r ⊆ G.neighborFinset k from hnot)
    rw [card_neighborFinset_eq_degree] at hcard
    exact hkc.not_ge hcard
  obtain ⟨i,hi,hn⟩ := hex
  rw [mem_Iic] at hi
  have hik : ¬ G.Adj i k := fun h => hn ((G.mem_neighborFinset k i).mpr h.symm)
  have hir : i < r := hi.lt_of_ne (fun he => hik (he ▸ hkr))
  have hdeg : G.degree r < G.degree i := hfirst.1.trans_le (by rw [hfirst.2 i hir]; exact hsorted hir.le)
  obtain ⟨u,hurne,hiu,hru⟩ := missing_neighbor_ne_r G hdeg
  have hruNe := hurne.symm
  obtain ⟨G',hchange,htail⟩ := fill_tail_deficit G hir hk hruNe hiu hru hik hTail
  have hr' := r.isLt
  have hk' := k.isLt
  exact contradict_best hG hbest hfirst hk.le hchange htail
    (by simp [hk.ne]; have := hfirst.1; omega) (by omega) (by simp only [weight]; omega)

end
end Mode5ErdosGallai



namespace Mode5ErdosGallai
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

private theorem saturated_sum {G : Gph n} {d : Fin n → ℕ} {r : Fin n}
    (hc : ∀ i j, i ≤ r → j ≤ r → i ≠ j → G.Adj i j)
    (ht : TailIndependent G r)
    (hd : ∀ j, r < j → G.degree j = min (d j) (r.val+1)) :
    (∑ i ∈ Iic r, G.degree i) =
      (r.val+1)*r.val + ∑ j ∈ Ioi r,min (d j) (r.val+1) := by
  let P := Iic r
  let S := Ioi r
  let w (i j : Fin n) : ℕ := if G.Adj i j then 1 else 0
  have hf (T : Finset (Fin n)) (i : Fin n) :
      (∑ j ∈ T,w i j) = (T.filter (G.Adj i)).card := by
    simp [w]
  have hS : S = univ \ P := by ext i; simp [S,P,not_le]
  have hsplit (i : Fin n) : (∑ j ∈ P,w i j) + (∑ j ∈ S,w i j) = G.degree i := by
    rw [hS,add_comm,sum_sdiff (subset_univ P),hf,← neighborFinset_eq_filter,card_neighborFinset_eq_degree]
  have hP : P.card = r.val+1 := Fin.card_Iic r
  have hinner (i : Fin n) (hi : i ∈ P) : (∑ j ∈ P,w i j) = r.val := by
    rw [hf,show P.filter (G.Adj i) = P.erase i by
      ext j
      simp only [mem_filter,mem_erase,P,mem_Iic]
      exact ⟨fun ⟨hj,h⟩ => ⟨h.ne.symm,hj⟩,
        fun ⟨hne,hj⟩ => ⟨hj,hc i j (mem_Iic.mp hi) hj hne.symm⟩⟩,
      card_erase_of_mem hi,hP,Nat.add_sub_cancel]
  have houter (j : Fin n) (hj : j ∈ S) : (∑ i ∈ P,w j i) = G.degree j := by
    have hjr : r < j := mem_Ioi.mp hj
    have hzero : ∑ i ∈ S,w j i = 0 := sum_eq_zero fun i hi =>
      if_neg (ht j i hjr (mem_Ioi.mp hi))
    simpa only [hzero,add_zero] using hsplit j
  calc
    _ = (∑ i ∈ P,∑ j ∈ P,w i j) + ∑ i ∈ P,∑ j ∈ S,w i j := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (hsplit i).symm
    _ = (r.val+1)*r.val + ∑ j ∈ S,min (d j) (r.val+1) := by
      congr 1
      · calc
          _ = ∑ i ∈ P,r.val := sum_congr rfl hinner
          _ = _ := by simp [hP]
      · rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        have hsym : (∑ i ∈ P,w i j) = ∑ i ∈ P,w j i := by
          apply sum_congr rfl
          intro i _
          by_cases h : G.Adj i j
          · simp only [w,ite_eq_left h,ite_eq_left h.symm]
          · simp only [w,ite_eq_right h,ite_eq_right fun hh : G.Adj j i => h hh.symm]
        rw [hsym,houter j hj,hd j (mem_Ioi.mp hj)]

theorem realization (d : Fin n → ℕ) (hOrder : Antitone d)
    (hEG : ErdosGallaiGraphicDag.Specs.SatisfiesErdosGallai d) :
    ∃ G : Gph n, ∀ i, G.degree i = d i := by
  obtain ⟨G,hG,hbest⟩ := exists_best d
  refine ⟨G,?_⟩
  by_contra! hh
  let D := univ.filter (fun i : Fin n => G.degree i < d i)
  have hD : D.Nonempty := by
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,(hG.1 i).lt_of_ne hi⟩⟩
  let r := D.min' hD
  have hr : r ∈ D := min'_mem _ _
  have hfirst : FirstDeficient d G r := by
    refine ⟨(mem_filter.mp hr).2,?_⟩
    intro i hi
    apply (hG.1 i).antisymm
    by_contra! hd
    have he : i ∈ D := mem_filter.mpr ⟨mem_univ _,hd⟩
    exact hi.not_ge (min'_le _ _ he)
  have hSat := saturation_prefix hG hbest hfirst hOrder hEG.1
  have hCl := prefix_clique hG hbest hfirst hOrder hSat
  have hTd := tail_degree hG hbest hfirst hOrder
  have hsum := saturated_sum hCl (hG.2 r hfirst) hTd
  have hlt : (∑ i ∈ Iic r,G.degree i) < ∑ i ∈ Iic r,d i :=
    sum_lt_sum (fun i _ => hG.1 i) ⟨r,mem_Iic.mpr le_rfl,hfirst.1⟩
  have hpre : (univ.filter (fun i : Fin n => i.val < r.val+1)) = Iic r := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Iic,Fin.le_iff_val_le_val,Nat.lt_succ_iff]
  have hpost : (univ.filter (fun i : Fin n => r.val+1 ≤ i.val)) = Ioi r := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Ioi,Fin.lt_iff_val_lt_val,Nat.succ_le_iff]
  have hineq := hEG.2 (r.val+1) (by omega) (by have := r.isLt; omega)
  rw [hpre,hpost,Nat.add_sub_cancel] at hineq
  omega

end
end Mode5ErdosGallai

namespace ErdosGallaiGraphicDag.ErdosGallaiSufficiencyWitness

theorem erdos_gallai_sufficiency_ok :
    ErdosGallaiGraphicDag.Specs.ErdosGallaiSufficiencyWitnessSpec := by
  classical
  intro _ n d ho hg
  obtain ⟨G,hG⟩ := Mode5ErdosGallai.realization d ho hg
  refine ⟨fun i j => decide (G.Adj i j), ?_, ?_, ?_⟩
  · intro i
    exact decide_eq_false (G.loopless.irrefl i)
  · intro i j
    by_cases h : G.Adj i j
    · simp only [decide_eq_true h,decide_eq_true h.symm]
    · have h' : ¬ G.Adj j i := fun hh => h hh.symm
      simp only [decide_eq_false h,decide_eq_false h']
  · intro i
    rw [← hG i,← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
    congr 1

end ErdosGallaiGraphicDag.ErdosGallaiSufficiencyWitness

#print axioms ErdosGallaiGraphicDag.ErdosGallaiSufficiencyWitness.erdos_gallai_sufficiency_ok
