import Goldbach.Basic

namespace Goldbach

/-- The choices in Lemma 2.1, for natural-number input. -/
def evenRho (n : ℕ) : ℕ := if n % 6 = 4 then 5 else 1
def oddRho (N : ℕ) : ℕ := if N % 6 = 5 then 5 else 1
def evenLength (n : ℕ) : ℕ := (n - 5 - evenRho n) / 6
def oddLength (N : ℕ) : ℕ := (N - 5 - 2 * oddRho N) / 12

theorem coprime_six_of_mod {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) :
    m.Coprime 6 := by
  rcases h with h | h <;>
    simp [Nat.Coprime, Nat.gcd_comm m 6, Nat.gcd_rec 6 m, h]

/-- Integer-cleared form of X >= (n - 15)/6, with no truncated subtraction. -/
theorem evenLength_lower (n : ℕ) : n ≤ 6 * evenLength n + 15 := by
  unfold evenLength evenRho
  split <;> omega

/-- Integer-cleared form of X >= (N - 26)/12. -/
theorem oddLength_lower (N : ℕ) : N ≤ 12 * oddLength N + 26 := by
  unfold oddLength oddRho
  split <;> omega

theorem even_wheel {n k : ℕ} (hn : 28 ≤ n) (he : n % 2 = 0)
    (hk : 1 ≤ k) (hX : k ≤ evenLength n) :
    let a := 6 * k + evenRho n
    let b := n - a
    a + b = n ∧ 7 ≤ a ∧ 5 ≤ b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      (a * b).Coprime 6 := by
  dsimp only
  have hmods : (6 * k + evenRho n) % 6 = 1 ∨ (6 * k + evenRho n) % 6 = 5 := by
    unfold evenRho; split <;> omega
  have hbmods : (n - (6 * k + evenRho n)) % 6 = 1 ∨
      (n - (6 * k + evenRho n)) % 6 = 5 := by
    unfold evenLength evenRho at *
    split at hX <;> split <;> omega
  have ha := coprime_six_of_mod hmods
  have hb := coprime_six_of_mod hbmods
  refine ⟨?_, ?_, ?_, ?_, ?_, ha.mul hb⟩ <;>
    unfold evenLength evenRho at * <;> split at hX <;> split <;> omega

theorem odd_wheel {N k : ℕ} (hN : 27 ≤ N) (ho : N % 2 = 1)
    (hk : 1 ≤ k) (hX : k ≤ oddLength N) :
    let α := 6 * k + oddRho N
    let a := 2 * α
    let b := N - a
    a + b = N ∧ 7 ≤ α ∧ 5 ≤ b ∧ a % 4 = 2 ∧ b % 2 = 1 ∧
      (α * b).Coprime 6 := by
  dsimp only
  have hmods : (6 * k + oddRho N) % 6 = 1 ∨ (6 * k + oddRho N) % 6 = 5 := by
    unfold oddRho; split <;> omega
  have hbmods : (N - 2 * (6 * k + oddRho N)) % 6 = 1 ∨
      (N - 2 * (6 * k + oddRho N)) % 6 = 5 := by
    unfold oddLength oddRho at *
    split at hX <;> split <;> omega
  have ha := coprime_six_of_mod hmods
  have hb := coprime_six_of_mod hbmods
  refine ⟨?_, ?_, ?_, ?_, ?_, ha.mul hb⟩ <;>
    unfold oddLength oddRho at * <;> split at hX <;> split <;> omega

/-- The odd bucket has exactly one factor 2, independent of a sieve. -/
theorem exactly_one_two {a : ℕ} (ha : a % 4 = 2) : 2 ∣ a ∧ ¬ 4 ∣ a := by omega

end Goldbach
