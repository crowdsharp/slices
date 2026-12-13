import ShapleyScarfTtcDag.Specs
import Mathlib.Data.Nat.Find

namespace ShapleyScarfTtcDag.FiniteSubmarketTopCycleExistenceWitness

open Finset

theorem fin_submarket_cycle_ok : Specs.FiniteSubmarketTopCycleExistenceWitnessSpec := by
  classical
  intro n R next hR hnext
  let A : ℕ → Finset (Fin n) := Nat.rec R (fun _ s => s.image next)
  have hdown (k : ℕ) : A (k + 1) ⊆ A k := by
    induction k with
    | zero =>
      rintro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact hnext y hy
    | succ k ih => exact image_subset_image ih
  have hsub (k : ℕ) : A k ⊆ R := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (hdown k).trans ih
  have hnon (k : ℕ) : (A k).Nonempty := by
    induction k with
    | zero => exact hR
    | succ k ih => exact ih.image _
  have hex : ∃ m : ℕ, ∃ k : ℕ, (A k).card = m := ⟨R.card, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have hle : (A k).card ≤ (A (k + 1)).card := by
    rw [hk]
    exact Nat.find_min' hex ⟨k + 1, rfl⟩
  have hfix : (A k).image next = A k := eq_of_subset_of_card_le (hdown k) hle
  have hinj := injOn_of_card_image_eq (congrArg Finset.card hfix)
  refine ⟨A k, hnon k, hsub k, ?_, ?_⟩
  · intro i hi
    rw [← hfix]
    exact mem_image_of_mem next hi
  · exact fun i hi j hj h => hinj hi hj h

#print axioms fin_submarket_cycle_ok
end ShapleyScarfTtcDag.FiniteSubmarketTopCycleExistenceWitness
