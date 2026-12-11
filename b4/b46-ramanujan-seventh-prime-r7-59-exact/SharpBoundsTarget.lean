import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

open Classical

namespace SharpBounds

/-- Exact Seventh Ramanujan Prime R₇ ≤ C (∀ m ∈ [R₇, 600], π(m) − π(m/2) ≥ 7; Sharp 59) (`min{R >= 2 : forall m in [R, 600], pi(m) - pi(m/2) >= 7} <= C  (67 -> sharp 59)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ R ∈ Finset.Icc 2 100, (∀ m ∈ Finset.Icc R 600, 7 ≤ (((Finset.Icc (m / 2 + 1) m).filter Nat.Prime).card)) ∧ ((R : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem halfCount (x : ℕ) : Nat.primeCounting x - Nat.primeCounting (x/2) = ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (show (x/2).primesLE ⊆ x.primesLE from fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self ..),(Nat.mem_primesLE.mp hp).2⟩)]
  congr 1
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
private theorem interval7 (x : ℕ) (lo : 59 ≤ x) (hi : x ≤ 600) : 7 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=7) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 7 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs ▸ Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h59 : x ≤ 61
  · apply hit ({31,37,41,43,47,53,59} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h62 : x ≤ 73
  · apply hit ({37,41,43,47,53,59,61} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h74 : x ≤ 93
  · apply hit ({47,53,59,61,67,71,73} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h94 : x ≤ 121
  · apply hit ({61,67,71,73,79,83,89} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h122 : x ≤ 177
  · apply hit ({89,97,101,103,107,109,113} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h178 : x ≤ 277
  · apply hit ({139,149,151,157,163,167,173} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h278 : x ≤ 481
  · apply hit ({241,251,257,263,269,271,277} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h482 : x ≤ 600
  · apply hit ({443,449,457,461,463,467,479} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : target_pred (59) := by
  refine ⟨59,by decide,?_,by norm_num⟩
  intro x hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hx
  rw [← halfCount]
  exact interval7 x lo hi
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
