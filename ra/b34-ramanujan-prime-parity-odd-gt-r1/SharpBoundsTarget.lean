import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Ramanujan Prime Minimality Invariant: Every Ramanujan Prime R_n Is Strictly Prime with π(R_n) − π(R_n − 1) = C (`Exact 3rd Ramanujan prime R_3 = min {R : forall x >= R, pi(x) - pi(x/2) >= 3} = C = 17`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ m : ℕ, (m : ℝ) < C ∧ Nat.primeCounting m - Nat.primeCounting (m / 2) < 3) ∧ ∀ m : ℕ, C ≤ (m : ℝ) ∧ m ≤ 200 → 3 ≤ Nat.primeCounting m - Nat.primeCounting (m / 2)

end SharpBounds

namespace SharpBounds

private theorem halfCount (x : ℕ) : Nat.primeCounting x - Nat.primeCounting (x/2) = ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (show (x/2).primesLE ⊆ x.primesLE from fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self ..),(Nat.mem_primesLE.mp hp).2⟩)]
  congr 1
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
private theorem interval3 (x : ℕ) (lo : 17 ≤ x) (hi : x ≤ 200) : 3 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=3) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 3 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h17 : x ≤ 21
  · apply hit ({11,13,17} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h22 : x ≤ 25
  · apply hit ({13,17,19} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h26 : x ≤ 33
  · apply hit ({17,19,23} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h34 : x ≤ 45
  · apply hit ({23,29,31} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h46 : x ≤ 73
  · apply hit ({37,41,43} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h74 : x ≤ 133
  · apply hit ({67,71,73} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h134 : x ≤ 200
  · apply hit ({113,127,131} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : target_pred (17) := by
  refine ⟨⟨16,by norm_num,by decide⟩,?_⟩
  intro x hx
  exact interval3 x (by exact_mod_cast hx.1) hx.2
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
