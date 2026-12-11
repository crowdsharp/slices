import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

open Classical

namespace SharpBounds

/-- Sondow Ratio Ceiling max_{1≤n≤10} R_n / p_{2n} ≤ C Across the First 10 Ramanujan Primes (`max_{1 <= n <= 10} R_n / p_{2n} <= C  (11 / 7 = 1.571429... at n = 2: R_2 = 11, p_4 = 7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n R p2n : ℕ, 1 ≤ n ∧ n ≤ 10 ∧ R ≤ 400 ∧ p2n ≤ 400 ∧ Nat.Prime p2n ∧ (((Finset.Icc 2 p2n).filter Nat.Prime).card) = 2 * n ∧ (∀ x ∈ Finset.Icc R 400, n ≤ (((Finset.Icc 2 x).filter Nat.Prime).card) - (((Finset.Icc 2 (x / 2)).filter Nat.Prime).card)) ∧ (∀ R' : ℕ, 2 ≤ R' ∧ R' < R → ∃ x ∈ Finset.Icc R' 400, (((Finset.Icc 2 x).filter Nat.Prime).card) - (((Finset.Icc 2 (x / 2)).filter Nat.Prime).card) < n) → (R : ℝ) ≤ C * (p2n : ℝ)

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
private theorem interval1 (x : ℕ) (lo : 2 ≤ x) (hi : x ≤ 400) : 1 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=1) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 1 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h2 : x ≤ 3
  · apply hit ({2} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h4 : x ≤ 5
  · apply hit ({3} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h6 : x ≤ 9
  · apply hit ({5} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h10 : x ≤ 13
  · apply hit ({7} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h14 : x ≤ 25
  · apply hit ({13} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h26 : x ≤ 45
  · apply hit ({23} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h46 : x ≤ 85
  · apply hit ({43} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h86 : x ≤ 165
  · apply hit ({83} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h166 : x ≤ 325
  · apply hit ({163} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h326 : x ≤ 400
  · apply hit ({317} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    subst p
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
private theorem interval2 (x : ℕ) (lo : 11 ≤ x) (hi : x ≤ 400) : 2 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=2) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 2 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h11 : x ≤ 13
  · apply hit ({7,11} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h14 : x ≤ 21
  · apply hit ({11,13} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h22 : x ≤ 33
  · apply hit ({17,19} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h34 : x ≤ 57
  · apply hit ({29,31} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h58 : x ≤ 93
  · apply hit ({47,53} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h94 : x ≤ 165
  · apply hit ({83,89} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h166 : x ≤ 313
  · apply hit ({157,163} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h314 : x ≤ 400
  · apply hit ({311,313} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
private theorem interval3 (x : ℕ) (lo : 17 ≤ x) (hi : x ≤ 400) : 3 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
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
  by_cases h134 : x ≤ 225
  · apply hit ({113,127,131} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h226 : x ≤ 397
  · apply hit ({199,211,223} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h398 : x ≤ 400
  · apply hit ({383,389,397} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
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
private theorem interval5 (x : ℕ) (lo : 41 ≤ x) (hi : x ≤ 400) : 5 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=5) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 5 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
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
private theorem interval6 (x : ℕ) (lo : 47 ≤ x) (hi : x ≤ 400) : 6 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=6) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 6 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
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
  by_cases h334 : x ≤ 400
  · apply hit ({293,307,311,313,317,331} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
private theorem interval7 (x : ℕ) (lo : 59 ≤ x) (hi : x ≤ 400) : 7 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=7) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 7 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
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
  by_cases h278 : x ≤ 400
  · apply hit ({241,251,257,263,269,271,277} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
private theorem interval8 (x : ℕ) (lo : 67 ≤ x) (hi : x ≤ 400) : 8 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=8) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 8 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h67 : x ≤ 73
  · apply hit ({37,41,43,47,53,59,61,67} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h74 : x ≤ 85
  · apply hit ({43,47,53,59,61,67,71,73} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h86 : x ≤ 105
  · apply hit ({53,59,61,67,71,73,79,83} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h106 : x ≤ 141
  · apply hit ({71,73,79,83,89,97,101,103} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h142 : x ≤ 205
  · apply hit ({103,107,109,113,127,131,137,139} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h206 : x ≤ 333
  · apply hit ({167,173,179,181,191,193,197,199} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h334 : x ≤ 400
  · apply hit ({281,283,293,307,311,313,317,331} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
private theorem interval9 (x : ℕ) (lo : 71 ≤ x) (hi : x ≤ 400) : 9 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=9) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 9 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h71 : x ≤ 73
  · apply hit ({37,41,43,47,53,59,61,67,71} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h74 : x ≤ 81
  · apply hit ({41,43,47,53,59,61,67,71,73} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h82 : x ≤ 85
  · apply hit ({43,47,53,59,61,67,71,73,79} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h86 : x ≤ 93
  · apply hit ({47,53,59,61,67,71,73,79,83} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h94 : x ≤ 105
  · apply hit ({53,59,61,67,71,73,79,83,89} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h106 : x ≤ 133
  · apply hit ({67,71,73,79,83,89,97,101,103} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h134 : x ≤ 177
  · apply hit ({89,97,101,103,107,109,113,127,131} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h178 : x ≤ 261
  · apply hit ({131,137,139,149,151,157,163,167,173} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h262 : x ≤ 400
  · apply hit ({211,223,227,229,233,239,241,251,257} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega
private theorem interval10 (x : ℕ) (lo : 97 ≤ x) (hi : x ≤ 400) : 10 ≤ Nat.primeCounting x - Nat.primeCounting (x/2) := by
  rw [halfCount]
  let hit (S : Finset ℕ) (hs : S.card=10) (inc : ∀ p∈S,x/2+1≤p ∧ p≤x ∧ Nat.Prime p) : 10 ≤ ((Finset.Icc (x/2+1) x).filter Nat.Prime).card := hs.ge.trans <| Finset.card_le_card (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(inc p hp).1,(inc p hp).2.1⟩,(inc p hp).2.2⟩)
  by_cases h97 : x ≤ 105
  · apply hit ({53,59,61,67,71,73,79,83,89,97} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h106 : x ≤ 121
  · apply hit ({61,67,71,73,79,83,89,97,101,103} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h122 : x ≤ 145
  · apply hit ({73,79,83,89,97,101,103,107,109,113} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h146 : x ≤ 193
  · apply hit ({97,101,103,107,109,113,127,131,137,139} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h194 : x ≤ 297
  · apply hit ({149,151,157,163,167,173,179,181,191,193} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  by_cases h298 : x ≤ 400
  · apply hit ({241,251,257,263,269,271,277,281,283,293} : Finset ℕ) (by decide)
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by omega,by omega,by norm_num⟩
  omega

theorem target_bound : target_pred (11/7) := by
  intro n R p hn
  obtain ⟨lo,hi,hR,hp,prime,count,good,minimal⟩ := hn
  simp only [countFromTwo] at count minimal
  interval_cases n
  · have hr : R ≤ 2 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 2 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval1 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 3 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 2 by omega)
      have hval : Nat.primeCounting 2 = 1 := by decide
      omega
    have h1 : (R:ℝ) ≤ 2 := by exact_mod_cast hr
    have h2 : (3:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 11 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 11 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval2 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 7 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 6 by omega)
      have hval : Nat.primeCounting 6 = 3 := by decide
      omega
    have h1 : (R:ℝ) ≤ 11 := by exact_mod_cast hr
    have h2 : (7:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 17 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 17 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval3 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 13 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 12 by omega)
      have hval : Nat.primeCounting 12 = 5 := by decide
      omega
    have h1 : (R:ℝ) ≤ 17 := by exact_mod_cast hr
    have h2 : (13:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 29 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 29 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval4 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 19 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 18 by omega)
      have hval : Nat.primeCounting 18 = 7 := by decide
      omega
    have h1 : (R:ℝ) ≤ 29 := by exact_mod_cast hr
    have h2 : (19:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 41 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 41 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval5 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 29 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 28 by omega)
      have hval : Nat.primeCounting 28 = 9 := by decide
      omega
    have h1 : (R:ℝ) ≤ 41 := by exact_mod_cast hr
    have h2 : (29:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 47 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 47 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval6 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 37 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 36 by omega)
      have hval : Nat.primeCounting 36 = 11 := by decide
      omega
    have h1 : (R:ℝ) ≤ 47 := by exact_mod_cast hr
    have h2 : (37:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 59 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 59 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval7 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 43 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 42 by omega)
      have hval : Nat.primeCounting 42 = 13 := by decide
      omega
    have h1 : (R:ℝ) ≤ 59 := by exact_mod_cast hr
    have h2 : (43:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 67 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 67 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval8 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 53 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 52 by omega)
      have hval : Nat.primeCounting 52 = 15 := by decide
      omega
    have h1 : (R:ℝ) ≤ 67 := by exact_mod_cast hr
    have h2 : (53:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 71 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 71 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval9 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 61 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 60 by omega)
      have hval : Nat.primeCounting 60 = 17 := by decide
      omega
    have h1 : (R:ℝ) ≤ 71 := by exact_mod_cast hr
    have h2 : (61:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
  · have hr : R ≤ 97 := by
      by_contra! h
      obtain ⟨x,hx,hbad⟩ := minimal 97 ⟨by decide,h⟩
      exact (Nat.not_lt_of_ge (interval10 x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)) hbad
    have hp0 : 71 ≤ p := by
      by_contra! small
      have hc := Nat.monotone_primeCounting (show p ≤ 70 by omega)
      have hval : Nat.primeCounting 70 = 19 := by decide
      omega
    have h1 : (R:ℝ) ≤ 97 := by exact_mod_cast hr
    have h2 : (71:ℝ) ≤ p := by exact_mod_cast hp0
    linarith
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
