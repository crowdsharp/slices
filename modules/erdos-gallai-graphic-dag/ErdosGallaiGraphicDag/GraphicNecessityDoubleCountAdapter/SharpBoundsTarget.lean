import ErdosGallaiGraphicDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace ErdosGallaiGraphicDag.GraphicNecessityDoubleCountAdapter
open ErdosGallaiGraphicDag.Specs
theorem graphic_necessity_ok : GraphicNecessityDoubleCountAdapterSpec := by
  intro n d graphic
  obtain ⟨adj, hdiag, hsymm, hcount⟩ := graphic
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => adj u v = true
      symm := ⟨by intro u v h; rwa [hsymm v u]⟩
      loopless := ⟨by intro u hu; simpa [hdiag u] using hu⟩ }
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adj u v = true))
  have hdegree (u : Fin n) : G.degree u = d u := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    exact hcount u
  constructor
  · have h := G.sum_degrees_eq_twice_card_edges
    simp_rw [hdegree] at h
    omega
  · intro k _ hkn
    let S := Finset.univ.filter (fun u : Fin n => u.val < k)
    let T := Finset.univ.filter (fun u : Fin n => k ≤ u.val)
    let w := fun u v : Fin n => if adj u v = true then (1 : ℕ) else 0
    change (∑ u ∈ S, d u) ≤ k * (k - 1) + ∑ v ∈ T, min (d v) k
    have hS : S.card = k := by
      calc
        _ = (Finset.range k).card := by
          apply Finset.card_nbij Fin.val
          · intro u hu
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
          · intro u _ v _ h
            exact Fin.ext h
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨⟨j, hj'.trans_le hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
        _ = _ := Finset.card_range k
    have hT : T = Finset.univ \ S := by
      ext u
      simp [S, T, not_lt]
    have hsplit (u : Fin n) :
        (∑ v ∈ S, w u v) + (∑ v ∈ T, w u v) = d u := by
      rw [hT, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
      simp [w, hcount]
    have hcard (R : Finset (Fin n)) (u : Fin n) : (∑ v ∈ R, w u v) ≤ R.card := by
      calc
        _ ≤ ∑ _ ∈ R, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro v _
          dsimp [w]
          split <;> omega
        _ = _ := by simp
    have hinner : (∑ u ∈ S, ∑ v ∈ S, w u v) ≤ k * (k - 1) := by
      calc
        _ ≤ ∑ _ ∈ S, (k - 1) := by
          apply Finset.sum_le_sum
          intro u hu
          have h := Finset.sum_erase_add S (w u) hu
          have hzero : w u u = 0 := by simp [w, hdiag]
          rw [hzero, add_zero] at h
          rw [← h]
          simpa only [Finset.card_erase_of_mem hu, hS] using hcard (S.erase u) u
        _ = _ := by simp [hS]
    have hcross : (∑ u ∈ S, ∑ v ∈ T, w u v) ≤ ∑ v ∈ T, min (d v) k := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro v _
      have heq : (∑ u ∈ S, w u v) = ∑ u ∈ S, w v u := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [w, hsymm u v]
      rw [heq]
      have hd := hsplit v
      exact le_min (by omega) (by simpa only [hS] using hcard S v)
    calc
      _ = (∑ u ∈ S, ∑ v ∈ S, w u v) + ∑ u ∈ S, ∑ v ∈ T, w u v := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun u _ => (hsplit u).symm)
      _ ≤ _ := Nat.add_le_add hinner hcross
#print axioms graphic_necessity_ok
end ErdosGallaiGraphicDag.GraphicNecessityDoubleCountAdapter
