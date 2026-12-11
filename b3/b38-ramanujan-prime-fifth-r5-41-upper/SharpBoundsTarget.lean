import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

open Classical

namespace SharpBounds

/-- Fifth Ramanujan Prime R₅ ≤ C (π(x) − π(x/2) ≥ 5 Across [R₅, 400]) (`min{R <= 400 : forall x in [R, 400], pi(x) - pi(x/2) >= 5} <= C  (sharp R_5 = 41)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ R : ℕ, 2 ≤ R ∧ R ≤ 400 ∧ (∀ x ∈ Finset.Icc R 400, 5 ≤ (((Finset.Icc 2 x).filter Nat.Prime).card) - (((Finset.Icc 2 (x / 2)).filter Nat.Prime).card)) ∧ (R : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem halfCount (x : ℕ) : Nat.primeCounting x - Nat.primeCounting (x/2) = ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (show (x/2).primesLE ⊆ x.primesLE from fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self ..),(Nat.mem_primesLE.mp hp).2⟩)]
  congr 1
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  by_cases hp : Nat.Prime p <;> simp [hp] <;> omega

private theorem countFromTwo (x : ℕ) : ((Finset.Icc 2 x).filter Nat.Prime).card = Nat.primeCounting x := by
  rw [← Nat.primesLE_eq_filter_Icc_two,Nat.primesLE_card_eq_primeCounting]
private theorem interval5 (x : ℕ) (lo : 41 ≤ x) (hi : x ≤ 400) : 5 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=5) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 5 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs ▸ Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h41 : x ≤ 45
  · apply hit ({23,29,31,37,41} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h46 : x ≤ 57
  · apply hit ({29,31,37,41,43} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h58 : x ≤ 73
  · apply hit ({37,41,43,47,53} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h74 : x ≤ 117
  · apply hit ({59,61,67,71,73} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h118 : x ≤ 201
  · apply hit ({101,103,107,109,113} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h202 : x ≤ 361
  · apply hit ({181,191,193,197,199} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h362 : x ≤ 400
  · apply hit ({337,347,349,353,359} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : target_pred (41) := by
  refine ⟨41,by norm_num,by norm_num,?_,by norm_num⟩
  intro x hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hx
  simp only [countFromTwo]
  exact interval5 x lo hi
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
