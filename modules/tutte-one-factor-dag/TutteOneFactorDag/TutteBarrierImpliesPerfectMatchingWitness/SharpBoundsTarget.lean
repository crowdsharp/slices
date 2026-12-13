import TutteOneFactorDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.EquivFin

namespace TutteOneFactorDag.TutteBarrierImpliesPerfectMatchingWitness

theorem tutte_implies_pm_ok : Specs.TutteBarrierImpliesPerfectMatchingWitnessSpec := by
  classical
  intro m adj hlo hsym hbar
  let V := Fin (2*m)
  let G : SimpleGraph V :=
    ⟨fun u v => adj u v = true, ⟨fun u v h => (hsym u v).symm.trans h⟩,
      ⟨fun u h => by simp [hlo u] at h⟩⟩
  have hNo (U : Set V) : ¬ G.IsTutteViolator U := by
    let H := (⊤ : G.Subgraph).deleteVerts U
    let C : Set H.coe.ConnectedComponent := H.coe.oddComponents
    letI : Fintype C := Fintype.ofFinite C
    let k := Fintype.card C
    let e : Fin k ≃ C := (Fintype.equivFin C).symm
    let emb : H.verts ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let part : Fin k → Finset V := fun i => ((e i).val.supp.toFinset).map emb
    have inPart (i : Fin k) (x : V) :
        x ∈ part i ↔ ∃ y : H.verts, y ∈ (e i).val.supp ∧ y.val = x := by
      simp [part, emb]
    have outside (x : H.verts) : x.val ∉ U := x.property.2
    have hdU (i : Fin k) : Disjoint (part i) U.toFinset := by
      refine Finset.disjoint_left.mpr fun x hx hu => ?_
      obtain ⟨y, _, rfl⟩ := (inPart i x).mp hx
      exact outside y (Set.mem_toFinset.mp hu)
    have hd (i j : Fin k) (hij : i ≠ j) : Disjoint (part i) (part j) := by
      refine Finset.disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨u, hu, rfl⟩ := (inPart i x).mp hx
      obtain ⟨v, hv, he⟩ := (inPart j u.val).mp hy
      have hEq : v = u := Subtype.ext he
      subst v
      exact hij (e.injective (Subtype.ext (SimpleGraph.ConnectedComponent.eq_of_common_vertex hu hv)))
    have hsep (i : Fin k) (x : V) (hx : x ∈ part i) (y : V)
        (hy : y ∉ U.toFinset) (hy' : y ∉ part i) : adj x y = false := by
      cases ha : adj x y
      · rfl
      · exfalso
        obtain ⟨v, hv, rfl⟩ := (inPart i x).mp hx
        let w : H.verts := ⟨y, ⟨Set.mem_univ _, fun h => hy (Set.mem_toFinset.mpr h)⟩⟩
        have hh : H.coe.Adj v w := by
          change H.Adj v.val w.val
          exact SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨Set.mem_univ _, outside v, Set.mem_univ _, outside w, ha⟩
        exact hy' ((inPart i y).mpr ⟨w, ((e i).val.mem_supp_congr_adj hh).mp hv, rfl⟩)
    have ho (i : Fin k) : (part i).card % 2 = 1 := by
      change (((e i).val.supp.toFinset).map emb).card % 2 = 1
      rw [Finset.card_map, ← Set.ncard_eq_toFinset_card']
      exact Nat.odd_iff.mp (e i).property
    have hbound := hbar U.toFinset k part hdU hd hsep
    have hfilter : Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1) = Finset.univ := by
      ext i
      simp [ho i]
    rw [hfilter, Finset.card_univ, Fintype.card_fin] at hbound
    intro hbad
    have hlt : U.toFinset.card < k := by
      simpa only [SimpleGraph.IsTutteViolator, H, C, k, Set.ncard_eq_toFinset_card',
        Set.toFinset_card] using hbad
    exact (not_lt_of_ge hbound) hlt
  obtain ⟨M,hM⟩ := G.tutte.mpr hNo
  choose f hf hunique using SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  have hi : Function.Involutive f := fun v => (hunique (f v) v (hf v).symm).symm
  exact ⟨hi.toPerm, fun v => ⟨hi v, M.adj_sub (hf v)⟩⟩

#print axioms tutte_implies_pm_ok
end TutteOneFactorDag.TutteBarrierImpliesPerfectMatchingWitness
