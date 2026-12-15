import MatthewsSumnerDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Combinatorics.SimpleGraph.Finite

open scoped Classical

namespace MatthewsSumnerDag.SmallOrdersFiveToEightDiracEliminator

open MatthewsSumnerDag.Specs

theorem min_degree_of_four_connected : FourConnectedMinDegreeFourWitnessSpec := by
  intro n G hc
  have hn := hc.1
  refine ⟨hn, fun v => ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun u => G.Adj v u)
  by_contra h
  have hS : S.card < 4 := Nat.lt_of_not_ge h
  have hv : v ∉ S := by simp [S]
  obtain ⟨w, hw⟩ : ∃ w : Fin n, w ∉ insert v S := by
    by_contra he
    push Not at he
    have hfull := Finset.eq_univ_of_forall he
    have hcard := Finset.card_insert_le v S
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hwS : w ∉ S := fun hw' => hw (Finset.mem_insert_of_mem hw')
  have hwv : w ≠ v := fun hEq => hw (hEq ▸ Finset.mem_insert_self _ _)
  have hreach := hc.2 S hS v w hv hwS
  have impossible (y : Fin n)
      (hpath : Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) v y) :
      y = v := by
    induction hpath with
    | refl => rfl
    | tail _ edge ih =>
      rcases ih with rfl
      exact (edge.2.1 (by simp [S, edge.2.2])).elim
  exact hwv (impossible w hreach)

theorem connected_of_four_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : isKConnected G 4) : G.Connected := by
  have hn := hc.1
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  intro x y
  rw [SimpleGraph.reachable_iff_reflTransGen]
  let R (a b : Fin n) : Prop := a ∉ (∅ : Finset (Fin n)) ∧ b ∉ (∅ : Finset (Fin n)) ∧ G.Adj a b
  have h : Relation.ReflTransGen R x y := hc.2 ∅ (by simp) x y (by simp) (by simp)
  exact Relation.ReflTransGen.mono (r := R) (p := G.Adj) (fun _ _ he => he.2.2) x y h

private theorem path_closing_pair {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (hp : p.IsPath)
    (hmax : ∀ (x y : Fin n) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hdegree : ∀ x : Fin n, 4 ≤ G.degree x) (hn : n ≤ 8) :
    ∃ i : Fin p.length, G.Adj u (p.getVert (i.val + 1)) ∧ G.Adj v (p.getVert i.val) := by
  classical
  let A : Finset (Fin p.length) := Finset.univ.filter (fun i => G.Adj u (p.getVert (i.val + 1)))
  let B : Finset (Fin p.length) := Finset.univ.filter (fun i => G.Adj v (p.getVert i.val))
  have hA : 4 ≤ A.card := by
    apply (hdegree u).trans
    rw [← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert (i.val + 1))
    intro x hx
    have ha : G.Adj u x := (G.mem_neighborFinset u x).mp hx
    have hs : x ∈ p.support := by
      by_contra hout
      have hc := hmax x v (p.cons ha.symm) (hp.cons hout)
      rw [SimpleGraph.Walk.length_cons] at hc
      omega
    obtain ⟨j, he, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hs
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact G.loopless.irrefl u (by simpa only [← he, p.getVert_zero] using ha)
    have he' : j - 1 + 1 = j := by omega
    refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
    · change (⟨j - 1, _⟩ : Fin p.length) ∈ A
      simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and, he', he] using ha
    · change p.getVert (j - 1 + 1) = x
      rwa [he']
  have hB : 4 ≤ B.card := by
    apply (hdegree v).trans
    rw [← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val)
    intro x hx
    have ha : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hs : x ∈ p.support := by
      by_contra hout
      have hc := hmax u x (p.concat ha) (hp.concat hout ha)
      rw [SimpleGraph.Walk.length_concat] at hc
      omega
    obtain ⟨j, he, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hs
    have hjne : j ≠ p.length := by
      rintro rfl
      exact G.loopless.irrefl v (by simpa only [← he, p.getVert_length] using ha)
    refine ⟨⟨j, by omega⟩, ?_, he⟩
    change (⟨j, _⟩ : Fin p.length) ∈ B
    simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, he] using ha
  have hlength : p.length < n := by
    simpa only [Fintype.card_fin] using hp.length_lt
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ A) (Finset.subset_univ B) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨i, (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2,
    (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2⟩

private def reverseSuffix (length turn j : ℕ) : ℕ :=
  if j ≤ turn then j else length + turn + 1 - j

private theorem closed_path_order {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (i : Fin p.length)
    (hu : G.Adj u (p.getVert (i.val + 1))) (hv : G.Adj v (p.getVert i.val)) :
    ∃ f : Fin (p.length + 1) → V, Function.Injective f ∧
      (∀ a b, b.val = (a.val + 1) % (p.length + 1) → G.Adj (f a) (f b)) := by
  let t := i.val
  have ht : t < p.length := i.isLt
  have hbound (j : ℕ) (hj : j ≤ p.length) : reverseSuffix p.length t j ≤ p.length := by
    unfold reverseSuffix
    split <;> omega
  have hinvol (j : ℕ) (hj : j ≤ p.length) :
      reverseSuffix p.length t (reverseSuffix p.length t j) = j := by
    unfold reverseSuffix
    split <;> (try split) <;> omega
  let f (a : Fin (p.length + 1)) := p.getVert (reverseSuffix p.length t a.val)
  refine ⟨f, ?_, ?_⟩
  · intro a b he
    have ha := a.isLt
    have hb := b.isLt
    have h := hp.getVert_injOn (show reverseSuffix p.length t a.val ≤ p.length from hbound _ (by omega))
      (show reverseSuffix p.length t b.val ≤ p.length from hbound _ (by omega)) he
    apply Fin.ext
    rw [← hinvol a.val (by omega), ← hinvol b.val (by omega), h]
  · intro a b hb
    have ha := a.isLt
    by_cases hend : a.val = p.length
    · have hb0 : b.val = 0 := by rw [hb, hend, Nat.mod_self]
      change G.Adj (p.getVert (reverseSuffix p.length t a.val))
        (p.getVert (reverseSuffix p.length t b.val))
      rw [hend, hb0, show reverseSuffix p.length t p.length = t + 1 by
        simp only [reverseSuffix, ite_eq_right (by omega : ¬p.length ≤ t)]; omega,
        show reverseSuffix p.length t 0 = 0 by simp [reverseSuffix], p.getVert_zero]
      exact hu.symm
    · have hh : b.val = a.val + 1 := hb.trans (Nat.mod_eq_of_lt (by omega))
      change G.Adj (p.getVert (reverseSuffix p.length t a.val))
        (p.getVert (reverseSuffix p.length t b.val))
      rw [hh]
      rcases lt_trichotomy a.val t with hlt | heq | hgt
      · simpa only [reverseSuffix, ite_eq_left hlt.le, ite_eq_left (by omega : a.val + 1 ≤ t)]
          using p.adj_getVert_succ (i := a.val) (by omega)
      · rw [heq, show reverseSuffix p.length t t = t by simp [reverseSuffix],
          show reverseSuffix p.length t (t + 1) = p.length by
            simp only [reverseSuffix, ite_eq_right (by omega : ¬t + 1 ≤ t)]; omega, p.getVert_length]
        exact hv.symm
      · rw [show reverseSuffix p.length t a.val = reverseSuffix p.length t (a.val + 1) + 1 by
          simp only [reverseSuffix, ite_eq_right hgt.not_ge,
            ite_eq_right (by omega : ¬a.val + 1 ≤ t)]; omega]
        exact (p.adj_getVert_succ (i := reverseSuffix p.length t (a.val + 1)) (by
          simp only [reverseSuffix, ite_eq_right (by omega : ¬a.val + 1 ≤ t)]; omega)).symm
private theorem cyclic_order_spans {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) (hc : G.Connected)
    (hmax : ∀ (x y : Fin n) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (f : Fin (p.length + 1) → Fin n) (hfi : Function.Injective f)
    (hcycle : ∀ a b, b.val = (a.val + 1) % (p.length + 1) → G.Adj (f a) (f b)) :
    Function.Surjective f := by
  let closed (x y : Fin n) (hx : x ∈ Set.range f) (hxy : G.Adj x y) : y ∈ Set.range f := by
    obtain ⟨j, rfl⟩ := hx
    by_contra hy
    let g (k : Fin (p.length + 1)) := f (k + j)
    let l := List.ofFn g
    have hlne : l ≠ [] := fun h => Nat.succ_ne_zero _ (List.ofFn_eq_nil_iff.mp h)
    have hg : Function.Injective g := fun a b h => add_right_cancel (hfi h)
    have hstep (a : Fin (p.length + 1)) : (a + 1).val = (a.val + 1) % (p.length + 1) := by
      rw [Fin.val_add]
      change (a.val + 1 % (p.length + 1)) % (p.length + 1) = _
      rw [Nat.add_mod_mod]
    have hl : l.IsChain G.Adj := by
      apply List.isChain_ofFn.mpr
      intro k hk
      let a : Fin (p.length + 1) := ⟨k, by omega⟩
      let b : Fin (p.length + 1) := ⟨k + 1, hk⟩
      apply hcycle (a + j) (b + j)
      have ha : a + 1 = b := Fin.ext ((hstep a).trans (Nat.mod_eq_of_lt hk))
      rw [← ha, add_right_comm]
      exact hstep (a + j)
    let w := SimpleGraph.Walk.ofSupport l hlne hl
    have hhead : l.head hlne = f j := by
      rw [List.head_ofFn]
      change f ((0 : Fin (p.length + 1)) + j) = f j
      rw [zero_add]
    have hy' : y ∉ w.support := by
      rw [SimpleGraph.Walk.support_ofSupport]
      intro h
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp h
      exact hy ⟨k + j, hk⟩
    have hw : w.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]
      exact List.nodup_ofFn_ofInjective hg
    have hlen : w.length = p.length := by
      rw [SimpleGraph.Walk.length_ofSupport]
      simp [l]
    have hyedge : G.Adj y (l.head hlne) := hhead.symm ▸ hxy.symm
    have h := hmax _ _ (w.cons hyedge) (hw.cons hy')
    rw [SimpleGraph.Walk.length_cons, hlen] at h
    omega
  have follow {x y : Fin n} (q : G.Walk x y) :
      x ∈ Set.range f → y ∈ Set.range f := by
    induction q with
    | nil => exact id
    | cons e _ ih => exact fun hx => ih (closed _ _ hx e)
  intro y
  obtain ⟨q⟩ := hc.preconnected (f 0) y
  exact follow q ⟨0, rfl⟩

theorem n5_to_8_dirac_4conn_ok : SmallOrdersFiveToEightDiracEliminatorSpec := by
  intro n G hn h4
  classical
  have hc := connected_of_four_connected h4
  let : Nonempty (Fin n) := hc.nonempty
  have hd (x : Fin n) : 4 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    exact (min_degree_of_four_connected n G h4).2 x
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  obtain ⟨j, hu, hv⟩ := path_closing_pair p hp hmax hd hn
  obtain ⟨f, hfinj, hcycle⟩ := closed_path_order p hp j hu hv
  let e := Equiv.ofBijective f ⟨hfinj, cyclic_order_spans p hc hmax f hfinj hcycle⟩
  have hsize : p.length + 1 = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  let cast : Fin n ≃ Fin (p.length + 1) :=
    ⟨fun a => a.cast hsize.symm, fun a => a.cast hsize, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
  refine ⟨cast.trans e, ?_⟩
  intro a b hab
  apply hcycle
  change b.val = (a.val + 1) % (p.length + 1)
  exact hab.trans (congrArg (fun m => (a.val + 1) % m) hsize.symm)

end MatthewsSumnerDag.SmallOrdersFiveToEightDiracEliminator
