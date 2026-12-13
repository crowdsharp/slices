import ErdosTernary2nDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Group.Nat.Defs

open scoped Classical

namespace ErdosTernary2nDag.ExceptionsAndPrefixShard100

private theorem no_higher_digit (a : ℕ) (ha : a ≤ 256)
    (hlow : ∀ k : ℕ, k < 6 → (a / 3^k) % 3 ≠ 2) : ¬ Specs.HasTernaryDigitTwo a := by
  rintro ⟨k, hk⟩
  by_cases h : k < 6
  · exact hlow k h hk
  · have hpow : 729 ≤ 3^k := Nat.pow_le_pow_right (show 0 < (3 : ℕ) by decide) (show 6 ≤ k by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by omega : a < 729) hpow)] at hk
    contradiction

private theorem shard9 (n : ℕ) (hl : 9 ≤ n) (hu : n ≤ 22) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private theorem shard23 (n : ℕ) (hl : 23 ≤ n) (hu : n ≤ 36) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩

private theorem shard37 (n : ℕ) (hl : 37 ≤ n) (hu : n ≤ 50) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩

private theorem shard51 (n : ℕ) (hl : 51 ≤ n) (hu : n ≤ 64) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

private theorem shard65 (n : ℕ) (hl : 65 ≤ n) (hu : n ≤ 78) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by decide⟩

private theorem shard79 (n : ℕ) (hl : 79 ≤ n) (hu : n ≤ 92) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩

private theorem shard93 (n : ℕ) (hl : 93 ≤ n) (hu : n ≤ 100) :
    Specs.HasTernaryDigitTwo (2^n) := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩


theorem exceptions_and_prefix_100_ternary_ok : ErdosTernary2nDag.Specs.ExceptionsAndPrefixShard100Spec := by
  refine ⟨?_, ?_⟩
  · refine ⟨no_higher_digit _ (by decide) ?_, no_higher_digit _ (by decide) ?_,
      no_higher_digit _ (by decide) ?_⟩ <;> intro k hk <;> interval_cases k <;> decide
  · intro n hl hu
    by_cases h0_6 : n ≤ 64
    · by_cases h0_3 : n ≤ 36
      · by_cases h0_1 : n ≤ 22
        · exact shard9 n (by omega) (by omega)
        · exact shard23 n (by omega) (by omega)
      · by_cases h2_3 : n ≤ 50
        · exact shard37 n (by omega) (by omega)
        · exact shard51 n (by omega) (by omega)
    · by_cases h4_6 : n ≤ 92
      · by_cases h4_5 : n ≤ 78
        · exact shard65 n (by omega) (by omega)
        · exact shard79 n (by omega) (by omega)
      · exact shard93 n (by omega) (by omega)

end ErdosTernary2nDag.ExceptionsAndPrefixShard100
