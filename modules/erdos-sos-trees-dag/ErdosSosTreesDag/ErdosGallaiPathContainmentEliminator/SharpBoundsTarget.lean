import ErdosSosTreesDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace ErdosSosTreesDag.ErdosGallaiPathContainmentEliminator

open SimpleGraph
open scoped Classical

theorem maximalPath_end_closed {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.IsPath)
    (hmax : ∀ x y (p : G.Walk x y), p.IsPath → p.length ≤ w.length) :
    (∀ x, G.Adj a x → x ∈ w.support) ∧ (∀ x, G.Adj b x → x ∈ w.support) := by
  constructor
  · intro x hx
    by_contra hn
    have hlong := hmax x b (w.cons hx.symm) ((Walk.cons_isPath_iff _ _).mpr ⟨hw, hn⟩)
    simp at hlong
  · intro x hx
    by_contra hn
    have hlong := hmax a x (w.concat hx) ((Walk.isPath_concat hx).mpr ⟨hw, hn⟩)
    simp at hlong

theorem guest_path {k : ℕ} (T : SimpleGraph (Fin k)) (hk : 2 ≤ k)
    (hconn : T.Connected) (htree : T.edgeFinset.card + 1 = k)
    (hdeg : ∀ v, T.degree v ≤ 2) :
    ∃ f : T →g pathGraph k, Function.Injective f := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, w, hw, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length T
  have hend := maximalPath_end_closed w hw hmax
  have hclosed (v x : Fin k) (hv : v ∈ w.support) (hadj : T.Adj v x) :
      x ∈ w.support := by
    by_contra hx
    obtain ⟨i, hi, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have h0 : 0 < i := by
      by_contra! h
      have he : i = 0 := by omega
      subst i
      rw [Walk.getVert_zero] at hi
      exact hx (hend.1 x (hi ▸ hadj))
    have h1 : i < w.length := by
      by_contra! h
      have he : i = w.length := by omega
      subst i
      rw [Walk.getVert_length] at hi
      exact hx (hend.2 x (hi ▸ hadj))
    let l := w.getVert (i - 1)
    let r := w.getVert (i + 1)
    have hleft : T.Adj v l := by
      have h := (w.adj_getVert_succ (i := i - 1) (by omega)).symm
      rw [show i - 1 + 1 = i by omega, hi] at h
      exact h
    have hright : T.Adj v r := by
      have h := w.adj_getVert_succ h1
      rw [hi] at h
      exact h
    have hne : l ≠ r := fun h =>
      (by omega : i - 1 ≠ i + 1) (hw.getVert_injOn
        (by show i - 1 ≤ w.length; omega) (by show i + 1 ≤ w.length; omega) h)
    have hxl : x ≠ l := fun h => hx (h.symm ▸ w.getVert_mem_support (i - 1))
    have hxr : x ≠ r := fun h => hx (h.symm ▸ w.getVert_mem_support (i + 1))
    have hsub : ({l, r, x} : Finset (Fin k)) ⊆ T.neighborFinset v := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact (T.mem_neighborFinset v _).mpr (by assumption)
    have hc := Finset.card_le_card hsub
    rw [T.card_neighborFinset_eq_degree] at hc
    simp [hne, hxl.symm, hxr.symm] at hc
    have := hdeg v
    omega
  have hsupport (v : Fin k) : v ∈ w.support := by
    have h := (T.reachable_iff_reflTransGen a v).mp (hconn a v)
    induction h with
    | refl => exact w.start_mem_support
    | tail _ huv ih => exact hclosed _ _ ih huv
  have hb : Function.Bijective (fun i : Fin (w.length + 1) => w.getVert i.val) := by
    refine ⟨?_, fun v => ?_⟩
    · intro i j h
      apply Fin.ext
      exact hw.getVert_injOn (by show i.val ≤ w.length; omega)
        (by show j.val ≤ w.length; omega) h
    · obtain ⟨i, hi, hiv⟩ := Walk.mem_support_iff_exists_getVert.mp (hsupport v)
      exact ⟨⟨i, by omega⟩, hi⟩
  have hlen := Fintype.card_congr (Equiv.ofBijective _ hb)
  simp only [Fintype.card_fin] at hlen
  have heq : w.edges.toFinset = T.edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact T.mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · rw [List.card_toFinset, hw.isTrail.edges_nodup.dedup, Walk.length_edges]
      omega
  let toSub : T →g w.toSubgraph.coe :=
    ⟨fun v => ⟨v, w.mem_verts_toSubgraph.mpr (hsupport v)⟩, by
      intro u v huv
      apply w.toSubgraph_adj_iff.mpr
      suffices hh : s(u, v) ∈ w.edges by
        obtain ⟨i, hi, hij⟩ := (w.mk_mem_edges_iff_exists).mp hh
        exact ⟨i, hij, hi⟩
      apply List.mem_toFinset.mp
      rw [heq]
      exact T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr huv)⟩
  let f := hw.pathGraphIsoToSubgraph.symm.toHom.comp toSub
  have hf : Function.Injective f :=
    hw.pathGraphIsoToSubgraph.symm.injective.comp (fun _ _ h => congrArg Subtype.val h)
  let index : pathGraph (w.length + 1) →g pathGraph k :=
    ⟨Fin.castLE hlen.le, by simp [pathGraph_adj]⟩
  exact ⟨index.comp f, (Fin.castLE_injective hlen.le).comp hf⟩

theorem closes_maximal_cycle {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.IsPath) (hL : 2 ≤ w.length)
    {i : ℕ} (hi : i < w.length)
    (hA : G.Adj a (w.getVert (i + 1))) (hB : G.Adj b (w.getVert i)) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = w.length + 1 ∧
      ∀ v, v ∈ c.support ↔ v ∈ w.support := by
  let p := w.take i
  let q := w.drop (i + 1)
  let r := p.append (q.reverse.cons hB.symm)
  let c := r.reverse.cons hA
  have hp : p.support = w.support.take (i + 1) := w.support_take i
  have hq : q.support = w.support.drop (i + 1) := by
    simp [q, Nat.min_eq_left (show i + 1 ≤ w.length by omega)]
  have hsplit : p.support ++ q.support = w.support := by rw [hp, hq, List.take_append_drop]
  have hn : (p.support ++ q.support).Nodup := hsplit ▸ hw.support_nodup
  have hr : r.IsPath := by
    apply (Walk.isPath_append _ _).mpr
    refine ⟨hw.take _, ?_, ?_⟩
    · simpa using (hw.drop (i + 1)).reverse
    · simpa [Walk.support_reverse, List.disjoint_left] using hn.disjoint
  have hcL : c.length = w.length + 1 := by
    simp [c, r, p, q, min_eq_left hi.le]
    omega
  refine ⟨c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [c] using hr.reverse, by omega⟩, hcL, ?_⟩
  intro v
  rw [← hsplit]
  simp only [c, r, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse,
    Walk.mem_support_append_iff, List.mem_append]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (h ▸ p.start_mem_support)
    · exact Or.inl h
    · exact Or.inl (h ▸ p.end_mem_support)
    · exact Or.inr h
  · intro h
    aesop

theorem maximal_cycle_covers {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hc : G.Connected) {a : V} (c : G.Walk a a) (hcycle : c.IsCycle)
    (hmax : ∀ x y (p : G.Walk x y), p.IsPath → p.length < c.length) :
    ∀ x, x ∈ c.support := by
  have hclosed (v x : V) (hv : v ∈ c.support) (ha : G.Adj v x) : x ∈ c.support := by
    by_contra hn
    let rot := c.rotate v hv
    have hrot : rot.IsCycle := hcycle.rotate hv
    have hpath := hrot.isPath_dropLast
    have hns : x ∉ rot.dropLast.support := by
      intro hs
      exact hn ((c.mem_support_rotate_iff v hv).mp
        ((List.mem_of_mem_dropLast (by simpa [Walk.support_dropLast hrot.not_nil] using hs))))
    have hstep := hmax x rot.penultimate (rot.dropLast.cons ha.symm)
      ((Walk.cons_isPath_iff _ _).mpr ⟨hpath, hns⟩)
    simp [rot, Walk.length_dropLast] at hstep
    have := hcycle.three_le_length
    omega
  intro x
  have h := (G.reachable_iff_reflTransGen a x).mp (hc a x)
  induction h with
  | refl => exact c.start_mem_support
  | tail _ huv ih => exact hclosed _ _ ih huv

theorem long_path_of_connected_min_degree {V : Type*}
    [Fintype V] (G : SimpleGraph V) (hc : G.Connected) (k : ℕ) (hk : 2 ≤ k)
    (hcard : k ≤ Fintype.card V) (hdeg : ∀ x, k - 2 < 2 * G.degree x) :
    ∃ (a b : V) (w : G.Walk a b), w.IsPath ∧ k ≤ w.length + 1 := by
  classical
  have : Nonempty V := hc.nonempty
  obtain ⟨a, b, w, hw, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  by_cases hlong : k ≤ w.length + 1
  · exact ⟨a, b, w, hw, hlong⟩
  exfalso
  have hend := maximalPath_end_closed w hw hmax
  have hshort (hcover : ∀ v, v ∈ w.support) : False := by
    have hs : Function.Surjective (fun i : Fin (w.length + 1) => w.getVert i.val) := by
      intro v
      obtain ⟨i, he, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (hcover v)
      exact ⟨⟨i, by omega⟩, he⟩
    have h := Fintype.card_le_of_surjective _ hs
    simp only [Fintype.card_fin] at h
    omega
  have hL : 2 ≤ w.length := by
    by_contra! h
    apply hshort
    have hclosed (v x : V) (hv : v ∈ w.support) (hx : G.Adj v x) : x ∈ w.support := by
      obtain ⟨i, hi, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      by_cases h0 : i = 0
      · rw [h0, Walk.getVert_zero] at hi
        exact hend.1 x (hi ▸ hx)
      · have he : i = w.length := by omega
        rw [he, Walk.getVert_length] at hi
        exact hend.2 x (hi ▸ hx)
    intro v
    have h := (G.reachable_iff_reflTransGen a v).mp (hc a v)
    induction h with
    | refl => exact w.start_mem_support
    | tail _ huv ih => exact hclosed _ _ ih huv
  let A := (Finset.range w.length).filter (fun i => G.Adj a (w.getVert (i + 1)))
  let B := (Finset.range w.length).filter (fun i => G.Adj b (w.getVert i))
  have ha : G.degree a ≤ A.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card (t := A.image (fun i => w.getVert (i + 1))) ?_).trans
      Finset.card_image_le
    intro v hv
    have hadj := (G.mem_neighborFinset a v).mp hv
    obtain ⟨i, hiv, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hend.1 v hadj)
    have hpos : i ≠ 0 := by
      intro he
      rw [he, Walk.getVert_zero] at hiv
      exact (G.ne_of_adj hadj) hiv
    have heq : i - 1 + 1 = i := by omega
    exact Finset.mem_image.mpr ⟨i - 1,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [heq, hiv]⟩,
      by rwa [heq]⟩
  have hb : G.degree b ≤ B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card (t := B.image w.getVert) ?_).trans Finset.card_image_le
    intro v hv
    have hadj := (G.mem_neighborFinset b v).mp hv
    obtain ⟨i, hiv, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hend.2 v hadj)
    have hit : i < w.length := by
      by_contra! he
      rw [show i = w.length by omega, Walk.getVert_length] at hiv
      exact (G.ne_of_adj hadj) hiv
    exact Finset.mem_image.mpr ⟨i,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hit, by rwa [hiv]⟩, hiv⟩
  have hover : ¬ Disjoint A B := by
    intro h
    have hunion : A ∪ B ⊆ Finset.range w.length :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hu := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint h, Finset.card_range] at hu
    have hda := hdeg a
    have hdb := hdeg b
    omega
  obtain ⟨i, hAi, hBi⟩ := Finset.not_disjoint_iff.mp hover
  obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hAi
  obtain ⟨c, hcyc, hclen, hcov⟩ :=
    closes_maximal_cycle w hw hL (Finset.mem_range.mp hi) ha (Finset.mem_filter.mp hBi).2
  apply hshort
  intro v
  apply (hcov v).mp
  apply maximal_cycle_covers hc c hcyc _ v
  intro x y p hp
  have hh := hmax x y p hp
  omega

universe u

theorem erdos_gallai_host (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      (k - 2) * n < 2 * G.edgeFinset.card →
      ∃ (a b : V) (w : G.Walk a b), w.IsPath ∧ k ≤ w.length + 1 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hV hG
    by_cases hd : ∃ v, 2 * G.degree v ≤ k - 2
    · obtain ⟨v, hv⟩ := hd
      let S : Set V := ({v} : Set V)ᶜ
      let H := G.induce S
      have hS : Fintype.card S = n - 1 := by
        change Fintype.card (↑(({v} : Set V)ᶜ)) = n - 1
        rw [Fintype.card_compl_set, hV]
        simp
      have hn : 0 < n := hV ▸ Fintype.card_pos_iff.mpr ⟨v⟩
      have hE : H.edgeFinset.card = G.edgeFinset.card - G.degree v := by
        exact (G.card_edgeFinset_induce_compl_singleton v).trans
          (G.card_edgeFinset_deleteIncidenceSet v)
      have hHd : (k - 2) * (n - 1) < 2 * H.edgeFinset.card := by
        have hlev := G.degree_le_card_edgeFinset v
        have he : H.edgeFinset.card + G.degree v = G.edgeFinset.card := by omega
        have he2 : 2 * H.edgeFinset.card + 2 * G.degree v = 2 * G.edgeFinset.card := by
          rw [← Nat.mul_add, he]
        have hx : (k - 2) * (n - 1) + (k - 2) = (k - 2) * n := by
          calc
            _ = (k - 2) * ((n - 1) + 1) := by simp [Nat.mul_add]
            _ = (k - 2) * n := by rw [show (n - 1) + 1 = n by omega]
        omega
      obtain ⟨a, b, w, hw, hW⟩ := ih (n - 1) (by omega) S H hS hHd
      let f : H →g G := ⟨Subtype.val, id⟩
      exact ⟨f a, f b, w.map f, hw.map (f := f) Subtype.val_injective, by simpa using hW⟩
    · push Not at hd
      obtain ⟨v, hv⟩ : ∃ v, k - 1 ≤ G.degree v := by
        by_contra! h
        have hsum : ∑ v : V, G.degree v ≤ ∑ _ : V, (k - 2) :=
          Finset.sum_le_sum (fun v _ => by have := h v; omega)
        simp only [G.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, hV,
          Nat.nsmul_eq_mul] at hsum
        exact (not_lt_of_ge (by simpa only [Nat.mul_comm n] using hsum)) hG
      let C := G.connectedComponentMk v
      let vC : C := ⟨v, rfl⟩
      have hdeg (a : C) : G.degree a.val ≤ C.toSimpleGraph.degree a := by
        rw [← G.card_neighborSet_eq_degree, ← C.toSimpleGraph.card_neighborSet_eq_degree]
        let g : G.neighborSet a.val → C.toSimpleGraph.neighborSet a := fun b =>
          ⟨⟨b.val, C.mem_supp_of_adj_mem_supp a.property b.property⟩, b.property⟩
        exact Fintype.card_le_of_injective g (fun b c h =>
          Subtype.ext (congrArg (fun z : C.toSimpleGraph.neighborSet a => z.val.val) h))
      have hC : k ≤ Fintype.card C := by
        have hb := C.toSimpleGraph.degree_lt_card_verts vC
        have ha := hdeg vC
        change G.degree v ≤ _ at ha
        omega
      obtain ⟨a, b, w, hw, hW⟩ := long_path_of_connected_min_degree C.toSimpleGraph
        C.connected_toSimpleGraph k hk hC (fun a =>
          (hd a.val).trans_le (Nat.mul_le_mul_left 2 (hdeg a)))
      let f := C.toSimpleGraph_hom
      exact ⟨f a, f b, w.map f, hw.map (f := f) Subtype.val_injective, by simpa using hW⟩

theorem reduces_to_erdos_gallai
    (host : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
      2 ≤ k → (k - 2) * n < 2 * G.edgeFinset.card →
      ∃ (a b : Fin n) (w : G.Walk a b), w.IsPath ∧ k ≤ w.length + 1) :
    Specs.ErdosGallaiPathContainmentEliminatorSpec := by
  intro n k G T hk hconn htree hdeg hG
  obtain ⟨g, hg⟩ := guest_path T hk hconn htree hdeg
  obtain ⟨a, b, w, hw, hlen⟩ := host n k G hk hG
  let index : pathGraph k →g pathGraph (w.length + 1) :=
    ⟨Fin.castLE hlen, by simp [pathGraph_adj]⟩
  let f := hw.pathGraphCopy.toHom.comp (index.comp g)
  exact ⟨f, hw.pathGraphCopy.injective.comp ((Fin.castLE_injective hlen).comp hg), fun _ _ h => f.map_adj h⟩

theorem erdos_gallai_paths_es_ok : Specs.ErdosGallaiPathContainmentEliminatorSpec :=
  reduces_to_erdos_gallai (fun n k G hk hG =>
    erdos_gallai_host k hk n (Fin n) G (Fintype.card_fin n) hG)

#print axioms erdos_gallai_paths_es_ok

end ErdosSosTreesDag.ErdosGallaiPathContainmentEliminator
