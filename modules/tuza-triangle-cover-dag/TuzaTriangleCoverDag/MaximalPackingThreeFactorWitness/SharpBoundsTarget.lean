import TuzaTriangleCoverDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

open scoped Classical

namespace TuzaTriangleCoverDag.MaximalPackingThreeFactorWitness

private def triEdges {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)}

private theorem edgesDisjoint {n : ℕ} (t u : Fin n × Fin n × Fin n) :
    Disjoint (triEdges t) (triEdges u) ↔
      (t.1, t.2.1) ≠ (u.1, u.2.1) ∧
      (t.1, t.2.1) ≠ (u.2.1, u.2.2) ∧
      (t.1, t.2.1) ≠ (u.1, u.2.2) ∧
      (t.2.1, t.2.2) ≠ (u.1, u.2.1) ∧
      (t.2.1, t.2.2) ≠ (u.2.1, u.2.2) ∧
      (t.2.1, t.2.2) ≠ (u.1, u.2.2) ∧
      (t.1, t.2.2) ≠ (u.1, u.2.1) ∧
      (t.1, t.2.2) ≠ (u.2.1, u.2.2) ∧
      (t.1, t.2.2) ≠ (u.1, u.2.2) := by
  simp only [triEdges, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or, and_assoc]
theorem maximal_packing_three_tuza_ok : TuzaTriangleCoverDag.Specs.MaximalPackingThreeFactorWitnessSpec := by
  classical
  intro n adj _ _
  let valid (t : Fin n × Fin n × Fin n) :=
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 = true ∧ adj t.2.1 t.2.2 = true ∧ adj t.1 t.2.2 = true
  let packing (P : Finset (Fin n × Fin n × Fin n)) :=
    (∀ t ∈ P, valid t) ∧ ∀ t ∈ P, ∀ u ∈ P, t ≠ u → Disjoint (triEdges t) (triEdges u)
  let candidates := Finset.univ.filter packing
  have memPack (P) : P ∈ candidates ↔ packing P := by simp [candidates]
  have hExists : candidates.Nonempty := ⟨∅, (memPack ∅).mpr (by simp [packing])⟩
  obtain ⟨P, hP, hMax⟩ := candidates.exists_max_image Finset.card hExists
  obtain ⟨hValid, hDisjoint⟩ := (memPack P).mp hP
  let C := P.biUnion triEdges
  refine ⟨P, C, ⟨hValid, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hne
    exact (edgesDisjoint a b).mp (hDisjoint a ha b hb hne)
  · intro e he
    obtain ⟨t, ht, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hab, hbc, eab, ebc, eac⟩ := hValid t ht
    simp only [triEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hab, eab⟩
    · exact ⟨hbc, ebc⟩
    · exact ⟨lt_trans hab hbc, eac⟩
  · intro a b c hab hbc eab ebc eac
    let t : Fin n × Fin n × Fin n := (a,b,c)
    by_contra! hmiss
    have htC : Disjoint (triEdges t) C := by
      simp only [t, triEdges, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
      exact hmiss
    have hnot : t ∉ P := by
      intro ht
      have he : (a,b) ∈ triEdges t := by simp [t, triEdges]
      exact Finset.disjoint_left.mp htC he (Finset.mem_biUnion.mpr ⟨t, ht, he⟩)
    have htP (u) (hu : u ∈ P) : Disjoint (triEdges t) (triEdges u) := by
      apply Finset.disjoint_left.mpr
      intro e he₁ he₂
      exact Finset.disjoint_left.mp htC he₁ (Finset.mem_biUnion.mpr ⟨u, hu, he₂⟩)
    have extend : packing (insert t P) := by
      constructor
      · intro u hu
        rcases Finset.mem_insert.mp hu with h | hm
        · subst u
          exact ⟨hab, hbc, eab, ebc, eac⟩
        · exact hValid u hm
      · intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with he | hpu
        · subst u
          exact htP v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm hne))
        · rcases Finset.mem_insert.mp hv with he | hpv
          · subst v
            exact (htP u hpu).symm
          · exact hDisjoint u hpu v hpv hne
    have hc := hMax (insert t P) ((memPack _).mpr extend)
    rw [Finset.card_insert_of_notMem hnot] at hc
    omega
  · calc
      C.card ≤ ∑ t ∈ P, (triEdges t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ P, 3 := Finset.sum_le_sum fun t _ => Finset.card_le_three
      _ = 3 * P.card := by simp [Nat.mul_comm]

end TuzaTriangleCoverDag.MaximalPackingThreeFactorWitness
