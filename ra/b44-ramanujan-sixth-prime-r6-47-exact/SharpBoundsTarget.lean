import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

open Classical

namespace SharpBounds

/-- Exact Sixth Ramanujan Prime R₆ ≤ C (∀ m ∈ [R₆, 500], π(m) − π(m/2) ≥ 6; Sharp 47) (`min{R >= 2 : forall m in [R, 500], pi(m) - pi(m/2) >= 6} <= C  (53 -> sharp 47)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ R ∈ Finset.Icc 2 100, (∀ m ∈ Finset.Icc R 500, 6 ≤ (((Finset.Icc (m / 2 + 1) m).filter Nat.Prime).card)) ∧ ((R : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem halfCount (x : ℕ) : Nat.primeCounting x - Nat.primeCounting (x/2) = ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (show (x/2).primesLE ⊆ x.primesLE from fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self ..),(Nat.mem_primesLE.mp hp).2⟩)]
  congr 1
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
private theorem interval6 (x : ℕ) (lo : 47 ≤ x) (hi : x ≤ 500) : 6 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=6) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 6 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs ▸ Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h47 : x ≤ 57
  · apply hit ({29,31,37,41,43,47} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h58 : x ≤ 61
  · apply hit ({31,37,41,43,47,53} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h62 : x ≤ 81
  · apply hit ({41,43,47,53,59,61} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h82 : x ≤ 117
  · apply hit ({59,61,67,71,73,79} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h118 : x ≤ 193
  · apply hit ({97,101,103,107,109,113} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h194 : x ≤ 333
  · apply hit ({167,173,179,181,191,193} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h334 : x ≤ 500
  · apply hit ({293,307,311,313,317,331} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : target_pred (47) := by
  refine ⟨47,by decide,?_,by norm_num⟩
  intro x hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hx
  rw [← halfCount]
  exact interval6 x lo hi
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
