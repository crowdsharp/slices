import ErdosTuranBasisDag.Specs

namespace ErdosTuranBasisDag.OddTargetAtLeastTwoRepsEliminator

open Specs

theorem odd_target_even_reps_ok : OddTargetAtLeastTwoRepsEliminatorSpec := by
  classical
  intro A hA m
  let n := 2 * m + 1
  let R := (Finset.Icc 0 n).filter (fun a => a ∈ A ∧ n - a ∈ A)
  change R.card % 2 = 0 ∧ 2 ≤ R.card
  have hr (a : ℕ) (ha : a ∈ R) : a ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have href (a : ℕ) (ha : a ∈ R) : n - a ∈ R := by
    have hle := hr a ha
    have hs := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
      hs.2, by simpa only [show n - (n - a) = a by omega] using hs.1⟩
  have hc : (R.filter (fun a => a ≤ m)).card =
      (R.filter (fun a => ¬ a ≤ m)).card := by
    refine Finset.card_bij' (fun a _ => n - a) (fun a _ => n - a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hm, hle⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨href a hm, by dsimp [n]; omega⟩
    · intro a ha
      obtain ⟨hm, hle⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨href a hm, by dsimp [n] at *; omega⟩
    · intro a ha
      have := hr a (Finset.mem_filter.mp ha).1
      omega
    · intro a ha
      have := hr a (Finset.mem_filter.mp ha).1
      omega
  have hsum := Finset.card_filter_add_card_filter_not (s := R) (p := fun a => a ≤ m)
  have hpos : 0 < R.card := by
    obtain ⟨a, ha, b, hb, hab⟩ := hA n
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩,
        ha, by simpa only [show n - a = b by omega] using hb⟩⟩
  omega

#print axioms odd_target_even_reps_ok

end ErdosTuranBasisDag.OddTargetAtLeastTwoRepsEliminator
