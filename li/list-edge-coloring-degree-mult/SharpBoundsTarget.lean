import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Tauto

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Simple-Graph List Chromatic Index Degree Multiplier (χ'_ℓ(G) ≤ C · Δ + 1) (`list-edge-coloring-degree-mult`):
    Multiplier C in χ'_ℓ(G) ≤ C · Δ(G) + 1 across all finite simple graphs. -/
def ListEdgeColoringDegreeMultBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n Delta K : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Fin n → Finset ℕ),
    1 ≤ Delta → C * (Delta : ℝ) + 1 ≤ (K : ℝ) →
    (∀ u : Fin n, adj u u = false ∧ ((Finset.univ.filter (fun v : Fin n => adj u v = true)).card) ≤ Delta) →
    (∀ u v : Fin n, adj u v = adj v u ∧ L u v = L v u) →
    (∀ u v : Fin n, adj u v = true → K ≤ (L u v).card) →
    ∃ c : Fin n → Fin n → ℕ,
      (∀ u v, adj u v = true → c u v = c v u ∧ c u v ∈ L u v) ∧
      (∀ u v w, adj u v = true → adj u w = true → v ≠ w → c u v ≠ c u w)

end SharpBounds

namespace SharpBounds

private theorem greedyLists (n D : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Fin n → Finset ℕ)
    (hD : 1 ≤ D)
    (deg : ∀ u, adj u u = false ∧ (Finset.univ.filter (fun v => adj u v = true)).card ≤ D)
    (sym : ∀ u v, adj u v = adj v u ∧ L u v = L v u)
    (large : ∀ u v, adj u v = true → 2*D-1 ≤ (L u v).card) :
    ∃ c : Fin n → Fin n → ℕ,
      (∀ u v,adj u v=true → c u v=c v u ∧ c u v∈L u v) ∧
      (∀ u v w,adj u v=true → adj u w=true → v≠w → c u v≠c u w) := by
  classical
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v=true)
  let done (S : Finset (Fin n × Fin n)) (u v : Fin n) := (u,v)∈S ∨ (v,u)∈S
  let all := Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2=true)
  have build (S : Finset (Fin n × Fin n)) (hs : S ⊆ all) :
      ∃ c : Fin n → Fin n → ℕ, (∀ u v,c u v=c v u) ∧
      (∀ u v,done S u v → c u v∈L u v) ∧
      (∀ u v w,done S u v → done S u w → v≠w → c u v≠c u w) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,fun _ _ => rfl,by simp [done],by simp [done]⟩
    | @insert p S hnot ih =>
      obtain ⟨a,b⟩ := p
      have hs' := Finset.insert_subset_iff.mp hs
      obtain ⟨c,cs,cm,cd⟩ := ih hs'.2
      have hab := (Finset.mem_filter.mp hs'.1).2
      have hba : adj b a=true := (sym b a).1.trans hab
      let used (i k : Fin n) := ((N i).erase k).image (c i)
      have count (i k : Fin n) (hik : adj i k=true) : (used i k).card ≤ D-1 := by
        have hk : k∈N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hik⟩
        exact Finset.card_image_le.trans ((Finset.card_erase_of_mem hk).le.trans (Nat.sub_le_sub_right (deg i).2 1))
      have hsize := Finset.card_union_le (used a b) (used b a)
      have h1 := count a b hab
      have h2 := count b a hba
      have h3 := large a b hab
      obtain ⟨col,hcol,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (used a b ∪ used b a).card < (L a b).card by omega)
      let fresh (u v : Fin n) := (u=a ∧ v=b) ∨ (u=b ∧ v=a)
      have newDone (u v : Fin n) : done (insert (a,b) S) u v ↔ fresh u v ∨ done S u v := by
        simp only [done,fresh,Finset.mem_insert,Prod.mk.injEq]; tauto
      have edge (u v : Fin n) (h : done S u v) : adj u v=true := by
        rcases h with h|h
        · exact (Finset.mem_filter.mp (hs'.2 h)).2
        · exact (sym u v).1.trans (Finset.mem_filter.mp (hs'.2 h)).2
      have sep (u v w : Fin n) (hf : fresh u v) (hw : done S u w) (hne : v≠w) : col ≠ c u w := by
        have hmem : w∈N u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge u w hw⟩
        intro he
        apply hfree
        rw [he]
        rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne,hmem⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hne,hmem⟩))
      let c' (u v : Fin n) := if fresh u v then col else c u v
      refine ⟨c',?_,?_,?_⟩
      · intro u v
        have h : fresh u v ↔ fresh v u := by unfold fresh; tauto
        simp [c',h,cs u v]
      · intro u v h
        rcases (newDone u v).mp h with h|h
        · rw [show c' u v = col by simp [c',h]]
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hcol
          · exact (sym _ _).2 ▸ hcol
        · by_cases hf : fresh u v
          · simp only [c',if_pos hf]
            rcases hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact hcol
            · exact (sym _ _).2 ▸ hcol
          · simpa [c',hf] using cm u v h
      · intro u v w hv hw hne
        have hv' := (newDone u v).mp hv
        have hw' := (newDone u w).mp hw
        by_cases fv : fresh u v <;> by_cases fw : fresh u w
        · exfalso
          unfold fresh at fv fw
          grind
        · simpa [c',fv,fw] using sep u v w fv (hw'.resolve_left fw) hne
        · simpa [c',fv,fw] using (sep u w v fw (hv'.resolve_left fv) hne.symm).symm
        · simpa [c',fv,fw] using cd u v w (hv'.resolve_left fv) (hw'.resolve_left fw) hne
  obtain ⟨c,cs,cm,cd⟩ := build all (fun _ h => h)
  have hd (u v : Fin n) (h : adj u v=true) : done all u v := Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact ⟨c,fun u v h => ⟨cs u v,cm u v (hd u v h)⟩,fun u v w h k => cd u v w (hd u v h) (hd u w k)⟩

theorem target_bound : ListEdgeColoringDegreeMultBound (2) := by
  refine ⟨by norm_num,?_⟩
  intro n D K adj L hD hK deg sym hl
  have hk : 2 * D + 1 ≤ K := by exact_mod_cast hK
  exact greedyLists n D adj L hD deg sym (fun u v h => (show 2*D-1 ≤ K by omega).trans (hl u v h))

end SharpBounds

#print axioms SharpBounds.target_bound
