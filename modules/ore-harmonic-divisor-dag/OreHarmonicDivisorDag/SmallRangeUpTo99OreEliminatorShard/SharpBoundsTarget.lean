import OreHarmonicDivisorDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace OreHarmonicDivisorDag.SmallRangeUpTo99OreEliminatorShard

private theorem check2 (n : ℕ) (ha : 2 ≤ n) (hb : n ≤ 11) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check12 (n : ℕ) (ha : 12 ≤ n) (hb : n ≤ 21) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check22 (n : ℕ) (ha : 22 ≤ n) (hb : n ≤ 31) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check32 (n : ℕ) (ha : 32 ≤ n) (hb : n ≤ 41) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check42 (n : ℕ) (ha : 42 ≤ n) (hb : n ≤ 51) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check52 (n : ℕ) (ha : 52 ≤ n) (hb : n ≤ 61) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check62 (n : ℕ) (ha : 62 ≤ n) (hb : n ≤ 71) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check72 (n : ℕ) (ha : 72 ≤ n) (hb : n ≤ 81) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check82 (n : ℕ) (ha : 82 ≤ n) (hb : n ≤ 91) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide

private theorem check92 (n : ℕ) (ha : 92 ≤ n) (hb : n ≤ 99) :
    (Specs.divSum n) ∣ (n * Specs.divCount n) → 2 ∣ n := by
  interval_cases n <;> decide
theorem n_le99_ore_even_ok : OreHarmonicDivisorDag.Specs.SmallRangeUpTo99OreEliminatorShardSpec := by
  intro n hn hN
  by_cases h11 : n ≤ 11
  · exact check2 n (by omega) h11
  by_cases h21 : n ≤ 21
  · exact check12 n (by omega) h21
  by_cases h31 : n ≤ 31
  · exact check22 n (by omega) h31
  by_cases h41 : n ≤ 41
  · exact check32 n (by omega) h41
  by_cases h51 : n ≤ 51
  · exact check42 n (by omega) h51
  by_cases h61 : n ≤ 61
  · exact check52 n (by omega) h61
  by_cases h71 : n ≤ 71
  · exact check62 n (by omega) h71
  by_cases h81 : n ≤ 81
  · exact check72 n (by omega) h81
  by_cases h91 : n ≤ 91
  · exact check82 n (by omega) h91
  exact check92 n (by omega) hN

end OreHarmonicDivisorDag.SmallRangeUpTo99OreEliminatorShard
