import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Exact 4th Ramanujan Prime R₄ = 29 (Last Drop at m = 28 Where (14, 28] Contains Only {17, 19, 23}) (`R_4 = min {R : forall m in [R, 400], pi(m) - pi(m/2) >= 4} = C = 29`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ m : ℕ, 28 ≤ m ∧ (m : ℝ) < C ∧ Nat.primeCounting m - Nat.primeCounting (m / 2) < 4) ∧ ∀ m : ℕ, C ≤ (m : ℝ) ∧ m ≤ 400 → 4 ≤ Nat.primeCounting m - Nat.primeCounting (m / 2)

end SharpBounds

namespace SharpBounds

private theorem halfCount (x : ℕ) : Nat.primeCounting x - Nat.primeCounting (x/2) = ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting,← Nat.primesLE_card_eq_primeCounting,
    ← Finset.card_sdiff_of_subset (show (x/2).primesLE ⊆ x.primesLE from fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.div_le_self ..),(Nat.mem_primesLE.mp hp).2⟩)]
  congr 1
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,Finset.mem_filter,Finset.mem_Icc]
  by_cases hp : Nat.Prime p <;> simp [hp] <;> omega
private theorem interval4 (x : ℕ) (lo : 29 ≤ x) (hi : x ≤ 400) : 4 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=4) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 4 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h29 : x ≤ 33
  · apply hit ({17,19,23,29} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h34 : x ≤ 37
  · apply hit ({19,23,29,31} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h38 : x ≤ 45
  · apply hit ({23,29,31,37} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h46 : x ≤ 61
  · apply hit ({31,37,41,43} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h62 : x ≤ 93
  · apply hit ({47,53,59,61} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h94 : x ≤ 145
  · apply hit ({73,79,83,89} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h146 : x ≤ 253
  · apply hit ({127,131,137,139} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h254 : x ≤ 400
  · apply hit ({233,239,241,251} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : target_pred (29) := by
  refine ⟨⟨28,by decide,by norm_num,by decide⟩,?_⟩
  intro x hx
  exact interval4 x (by exact_mod_cast hx.1) hx.2
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
