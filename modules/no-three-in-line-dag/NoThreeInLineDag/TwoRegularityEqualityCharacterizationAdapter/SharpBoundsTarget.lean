import NoThreeInLineDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace NoThreeInLineDag.TwoRegularityEqualityCharacterizationAdapter

private theorem card_eq_twice_iff_fibers {α : Type} {N : ℕ} (S : Finset α) (f : α → Fin N)
    (hcap : ∀ i, (S.filter (fun p => f p = i)).card ≤ 2) :
    S.card = 2 * N ↔ ∀ i, (S.filter (fun p => f p = i)).card = 2 := by
  have hsum : S.card = ∑ i : Fin N, (S.filter fun p => f p = i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hfull : (∑ _ : Fin N, (2 : ℕ)) = 2 * N := by simp [Nat.mul_comm]
  refine ⟨fun he i => ?_, fun hall => ?_⟩
  · by_contra hne
    have hlt : (S.filter (fun p => f p = i)).card < 2 := lt_of_le_of_ne (hcap i) hne
    have hstrict : (∑ j : Fin N, (S.filter fun p => f p = j).card) < ∑ _ : Fin N, (2 : ℕ) :=
      Finset.sum_lt_sum (fun j _ => hcap j) ⟨i, Finset.mem_univ _, hlt⟩
    rw [← hsum, hfull, he] at hstrict
    exact (lt_irrefl _) hstrict
  · rw [hsum]
    simp_rw [hall]
    exact hfull
theorem two_regularity_2n_char_ok : NoThreeInLineDag.Specs.TwoRegularityEqualityCharacterizationAdapterSpec := by
  intro hceil N S hS
  obtain ⟨hrows, hcols, _⟩ := hceil N S hS
  have hrowCount := card_eq_twice_iff_fibers S (Prod.fst : Fin N × Fin N → Fin N) hrows
  have hcolCount := card_eq_twice_iff_fibers S (Prod.snd : Fin N × Fin N → Fin N) hcols
  exact ⟨fun h => ⟨hrowCount.mp h, hcolCount.mp h⟩, fun h => hrowCount.mpr h.1⟩

end NoThreeInLineDag.TwoRegularityEqualityCharacterizationAdapter
