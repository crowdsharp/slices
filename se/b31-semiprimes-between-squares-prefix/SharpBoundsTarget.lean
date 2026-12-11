import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Verified prefix `[1, C]` where every `(n², (n+1)²)` contains a `P₂` number (`1 < m`, `Ω(m) ≤ 2`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C →
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 1200000 in
private theorem squares1 (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 25) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2)]
    decide
  · refine ⟨5, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5)]
    decide
  · refine ⟨11, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 11)]
    decide
  · refine ⟨17, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 17)]
    decide
  · refine ⟨29, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 29)]
    decide
  · refine ⟨37, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 37)]
    decide
  · refine ⟨53, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 53)]
    decide
  · refine ⟨67, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 67)]
    decide
  · refine ⟨83, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 83)]
    decide
  · refine ⟨101, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 101)]
    decide
  · refine ⟨127, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 127)]
    decide
  · refine ⟨149, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 149)]
    decide
  · refine ⟨173, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 173)]
    decide
  · refine ⟨197, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 197)]
    decide
  · refine ⟨227, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 227)]
    decide
  · refine ⟨257, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 257)]
    decide
  · refine ⟨293, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 293)]
    decide
  · refine ⟨331, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 331)]
    decide
  · refine ⟨367, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 367)]
    decide
  · refine ⟨401, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 401)]
    decide
  · refine ⟨443, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 443)]
    decide
  · refine ⟨487, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 487)]
    decide
  · refine ⟨541, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 541)]
    decide
  · refine ⟨577, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 577)]
    decide
  · refine ⟨631, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 631)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares26 (n : ℕ) (hn : 26 ≤ n) (hu : n ≤ 50) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨677, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 677)]
    decide
  · refine ⟨733, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 733)]
    decide
  · refine ⟨787, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 787)]
    decide
  · refine ⟨853, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 853)]
    decide
  · refine ⟨907, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 907)]
    decide
  · refine ⟨967, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 967)]
    decide
  · refine ⟨1031, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1031)]
    decide
  · refine ⟨1091, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1091)]
    decide
  · refine ⟨1163, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1163)]
    decide
  · refine ⟨1229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1229)]
    decide
  · refine ⟨1297, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1297)]
    decide
  · refine ⟨1373, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1373)]
    decide
  · refine ⟨1447, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1447)]
    decide
  · refine ⟨1523, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1523)]
    decide
  · refine ⟨1601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1601)]
    decide
  · refine ⟨1693, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1693)]
    decide
  · refine ⟨1777, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1777)]
    decide
  · refine ⟨1861, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1861)]
    decide
  · refine ⟨1949, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 1949)]
    decide
  · refine ⟨2027, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2027)]
    decide
  · refine ⟨2129, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2129)]
    decide
  · refine ⟨2213, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2213)]
    decide
  · refine ⟨2309, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2309)]
    decide
  · refine ⟨2411, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2411)]
    decide
  · refine ⟨2503, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2503)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares51 (n : ℕ) (hn : 51 ≤ n) (hu : n ≤ 75) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨2609, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2609)]
    decide
  · refine ⟨2707, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2707)]
    decide
  · refine ⟨2819, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2819)]
    decide
  · refine ⟨2917, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 2917)]
    decide
  · refine ⟨3037, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3037)]
    decide
  · refine ⟨3137, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3137)]
    decide
  · refine ⟨3251, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3251)]
    decide
  · refine ⟨3371, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3371)]
    decide
  · refine ⟨3491, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3491)]
    decide
  · refine ⟨3607, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3607)]
    decide
  · refine ⟨3727, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3727)]
    decide
  · refine ⟨3847, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3847)]
    decide
  · refine ⟨3989, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 3989)]
    decide
  · refine ⟨4099, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4099)]
    decide
  · refine ⟨4229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4229)]
    decide
  · refine ⟨4357, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4357)]
    decide
  · refine ⟨4493, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4493)]
    decide
  · refine ⟨4637, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4637)]
    decide
  · refine ⟨4783, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4783)]
    decide
  · refine ⟨4903, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 4903)]
    decide
  · refine ⟨5051, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5051)]
    decide
  · refine ⟨5189, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5189)]
    decide
  · refine ⟨5333, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5333)]
    decide
  · refine ⟨5477, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5477)]
    decide
  · refine ⟨5639, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5639)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares76 (n : ℕ) (hn : 76 ≤ n) (hu : n ≤ 100) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨5779, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5779)]
    decide
  · refine ⟨5939, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 5939)]
    decide
  · refine ⟨6089, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6089)]
    decide
  · refine ⟨6247, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6247)]
    decide
  · refine ⟨6421, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6421)]
    decide
  · refine ⟨6563, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6563)]
    decide
  · refine ⟨6733, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6733)]
    decide
  · refine ⟨6899, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6899)]
    decide
  · refine ⟨7057, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7057)]
    decide
  · refine ⟨7229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7229)]
    decide
  · refine ⟨7411, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7411)]
    decide
  · refine ⟨7573, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7573)]
    decide
  · refine ⟨7753, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7753)]
    decide
  · refine ⟨7927, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7927)]
    decide
  · refine ⟨8101, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 8101)]
    decide
  · refine ⟨8287, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 8287)]
    decide
  · refine ⟨8467, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 8467)]
    decide
  · refine ⟨8663, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 8663)]
    decide
  · refine ⟨8837, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 8837)]
    decide
  · refine ⟨9029, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 9029)]
    decide
  · refine ⟨9221, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 9221)]
    decide
  · refine ⟨9413, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 9413)]
    decide
  · refine ⟨9613, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 9613)]
    decide
  · refine ⟨9803, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 9803)]
    decide
  · refine ⟨10007, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 10007)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares101 (n : ℕ) (hn : 101 ≤ n) (hu : n ≤ 125) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨10211, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 10211)]
    decide
  · refine ⟨10427, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 10427)]
    decide
  · refine ⟨10613, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 10613)]
    decide
  · refine ⟨10831, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 10831)]
    decide
  · refine ⟨11027, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 11027)]
    decide
  · refine ⟨11239, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 11239)]
    decide
  · refine ⟨11467, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 11467)]
    decide
  · refine ⟨11677, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 11677)]
    decide
  · refine ⟨11887, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 11887)]
    decide
  · refine ⟨12101, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 12101)]
    decide
  · refine ⟨12323, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 12323)]
    decide
  · refine ⟨12547, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 12547)]
    decide
  · refine ⟨12781, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 12781)]
    decide
  · refine ⟨13001, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13001)]
    decide
  · refine ⟨13229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13229)]
    decide
  · refine ⟨13457, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13457)]
    decide
  · refine ⟨13691, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13691)]
    decide
  · refine ⟨13931, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13931)]
    decide
  · refine ⟨14173, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 14173)]
    decide
  · refine ⟨14401, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 14401)]
    decide
  · refine ⟨14653, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 14653)]
    decide
  · refine ⟨14887, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 14887)]
    decide
  · refine ⟨15131, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 15131)]
    decide
  · refine ⟨15377, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 15377)]
    decide
  · refine ⟨15629, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 15629)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares126 (n : ℕ) (hn : 126 ≤ n) (hu : n ≤ 150) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨15877, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 15877)]
    decide
  · refine ⟨16139, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 16139)]
    decide
  · refine ⟨16411, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 16411)]
    decide
  · refine ⟨16649, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 16649)]
    decide
  · refine ⟨16901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 16901)]
    decide
  · refine ⟨17167, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 17167)]
    decide
  · refine ⟨17431, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 17431)]
    decide
  · refine ⟨17707, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 17707)]
    decide
  · refine ⟨17957, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 17957)]
    decide
  · refine ⟨18229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 18229)]
    decide
  · refine ⟨18503, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 18503)]
    decide
  · refine ⟨18773, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 18773)]
    decide
  · refine ⟨19051, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 19051)]
    decide
  · refine ⟨19333, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 19333)]
    decide
  · refine ⟨19603, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 19603)]
    decide
  · refine ⟨19889, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 19889)]
    decide
  · refine ⟨20173, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 20173)]
    decide
  · refine ⟨20477, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 20477)]
    decide
  · refine ⟨20743, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 20743)]
    decide
  · refine ⟨21031, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 21031)]
    decide
  · refine ⟨21317, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 21317)]
    decide
  · refine ⟨21611, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 21611)]
    decide
  · refine ⟨21911, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 21911)]
    decide
  · refine ⟨22229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 22229)]
    decide
  · refine ⟨22501, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 22501)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares151 (n : ℕ) (hn : 151 ≤ n) (hu : n ≤ 175) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨22807, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 22807)]
    decide
  · refine ⟨23117, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 23117)]
    decide
  · refine ⟨23417, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 23417)]
    decide
  · refine ⟨23719, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 23719)]
    decide
  · refine ⟨24029, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 24029)]
    decide
  · refine ⟨24337, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 24337)]
    decide
  · refine ⟨24659, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 24659)]
    decide
  · refine ⟨24967, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 24967)]
    decide
  · refine ⟨25301, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 25301)]
    decide
  · refine ⟨25601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 25601)]
    decide
  · refine ⟨25931, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 25931)]
    decide
  · refine ⟨26249, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 26249)]
    decide
  · refine ⟨26573, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 26573)]
    decide
  · refine ⟨26903, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 26903)]
    decide
  · refine ⟨27239, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 27239)]
    decide
  · refine ⟨27581, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 27581)]
    decide
  · refine ⟨27893, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 27893)]
    decide
  · refine ⟨28229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 28229)]
    decide
  · refine ⟨28571, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 28571)]
    decide
  · refine ⟨28901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 28901)]
    decide
  · refine ⟨29243, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 29243)]
    decide
  · refine ⟨29587, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 29587)]
    decide
  · refine ⟨29947, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 29947)]
    decide
  · refine ⟨30293, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 30293)]
    decide
  · refine ⟨30631, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 30631)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares176 (n : ℕ) (hn : 176 ≤ n) (hu : n ≤ 200) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨30977, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 30977)]
    decide
  · refine ⟨31333, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 31333)]
    decide
  · refine ⟨31687, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 31687)]
    decide
  · refine ⟨32051, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 32051)]
    decide
  · refine ⟨32401, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 32401)]
    decide
  · refine ⟨32771, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 32771)]
    decide
  · refine ⟨33149, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 33149)]
    decide
  · refine ⟨33493, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 33493)]
    decide
  · refine ⟨33857, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 33857)]
    decide
  · refine ⟨34231, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 34231)]
    decide
  · refine ⟨34603, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 34603)]
    decide
  · refine ⟨34981, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 34981)]
    decide
  · refine ⟨35353, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 35353)]
    decide
  · refine ⟨35729, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 35729)]
    decide
  · refine ⟨36107, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 36107)]
    decide
  · refine ⟨36493, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 36493)]
    decide
  · refine ⟨36871, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 36871)]
    decide
  · refine ⟨37253, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 37253)]
    decide
  · refine ⟨37643, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 37643)]
    decide
  · refine ⟨38039, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 38039)]
    decide
  · refine ⟨38431, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 38431)]
    decide
  · refine ⟨38821, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 38821)]
    decide
  · refine ⟨39209, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 39209)]
    decide
  · refine ⟨39607, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 39607)]
    decide
  · refine ⟨40009, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 40009)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares201 (n : ℕ) (hn : 201 ≤ n) (hu : n ≤ 225) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨40423, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 40423)]
    decide
  · refine ⟨40813, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 40813)]
    decide
  · refine ⟨41213, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 41213)]
    decide
  · refine ⟨41617, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 41617)]
    decide
  · refine ⟨42043, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 42043)]
    decide
  · refine ⟨42437, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 42437)]
    decide
  · refine ⟨42853, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 42853)]
    decide
  · refine ⟨43271, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 43271)]
    decide
  · refine ⟨43691, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 43691)]
    decide
  · refine ⟨44101, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 44101)]
    decide
  · refine ⟨44531, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 44531)]
    decide
  · refine ⟨44953, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 44953)]
    decide
  · refine ⟨45377, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 45377)]
    decide
  · refine ⟨45817, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 45817)]
    decide
  · refine ⟨46229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 46229)]
    decide
  · refine ⟨46663, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 46663)]
    decide
  · refine ⟨47093, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 47093)]
    decide
  · refine ⟨47527, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 47527)]
    decide
  · refine ⟨47963, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 47963)]
    decide
  · refine ⟨48407, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 48407)]
    decide
  · refine ⟨48847, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 48847)]
    decide
  · refine ⟨49297, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 49297)]
    decide
  · refine ⟨49739, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 49739)]
    decide
  · refine ⟨50177, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 50177)]
    decide
  · refine ⟨50627, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 50627)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares226 (n : ℕ) (hn : 226 ≤ n) (hu : n ≤ 250) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨51109, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 51109)]
    decide
  · refine ⟨51539, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 51539)]
    decide
  · refine ⟨51991, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 51991)]
    decide
  · refine ⟨52453, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 52453)]
    decide
  · refine ⟨52901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 52901)]
    decide
  · refine ⟨53377, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 53377)]
    decide
  · refine ⟨53831, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 53831)]
    decide
  · refine ⟨54293, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 54293)]
    decide
  · refine ⟨54767, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 54767)]
    decide
  · refine ⟨55229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 55229)]
    decide
  · refine ⟨55697, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 55697)]
    decide
  · refine ⟨56171, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 56171)]
    decide
  · refine ⟨56659, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 56659)]
    decide
  · refine ⟨57131, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 57131)]
    decide
  · refine ⟨57601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 57601)]
    decide
  · refine ⟨58099, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 58099)]
    decide
  · refine ⟨58567, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 58567)]
    decide
  · refine ⟨59051, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 59051)]
    decide
  · refine ⟨59539, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 59539)]
    decide
  · refine ⟨60029, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 60029)]
    decide
  · refine ⟨60521, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 60521)]
    decide
  · refine ⟨61027, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 61027)]
    decide
  · refine ⟨61507, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 61507)]
    decide
  · refine ⟨62003, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 62003)]
    decide
  · refine ⟨62501, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 62501)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares251 (n : ℕ) (hn : 251 ≤ n) (hu : n ≤ 275) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨63029, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 63029)]
    decide
  · refine ⟨63521, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 63521)]
    decide
  · refine ⟨64013, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 64013)]
    decide
  · refine ⟨64553, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 64553)]
    decide
  · refine ⟨65027, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 65027)]
    decide
  · refine ⟨65537, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 65537)]
    decide
  · refine ⟨66067, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 66067)]
    decide
  · refine ⟨66569, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 66569)]
    decide
  · refine ⟨67103, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 67103)]
    decide
  · refine ⟨67601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 67601)]
    decide
  · refine ⟨68141, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 68141)]
    decide
  · refine ⟨68659, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 68659)]
    decide
  · refine ⟨69191, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 69191)]
    decide
  · refine ⟨69697, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 69697)]
    decide
  · refine ⟨70229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 70229)]
    decide
  · refine ⟨70769, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 70769)]
    decide
  · refine ⟨71293, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 71293)]
    decide
  · refine ⟨71837, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 71837)]
    decide
  · refine ⟨72367, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 72367)]
    decide
  · refine ⟨72901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 72901)]
    decide
  · refine ⟨73453, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 73453)]
    decide
  · refine ⟨73999, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 73999)]
    decide
  · refine ⟨74531, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 74531)]
    decide
  · refine ⟨75079, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 75079)]
    decide
  · refine ⟨75629, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 75629)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares276 (n : ℕ) (hn : 276 ≤ n) (hu : n ≤ 300) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨76207, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 76207)]
    decide
  · refine ⟨76733, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 76733)]
    decide
  · refine ⟨77291, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 77291)]
    decide
  · refine ⟨77849, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 77849)]
    decide
  · refine ⟨78401, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 78401)]
    decide
  · refine ⟨78977, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 78977)]
    decide
  · refine ⟨79531, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 79531)]
    decide
  · refine ⟨80107, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 80107)]
    decide
  · refine ⟨80657, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 80657)]
    decide
  · refine ⟨81233, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 81233)]
    decide
  · refine ⟨81799, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 81799)]
    decide
  · refine ⟨82373, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 82373)]
    decide
  · refine ⟨82963, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 82963)]
    decide
  · refine ⟨83537, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 83537)]
    decide
  · refine ⟨84121, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 84121)]
    decide
  · refine ⟨84691, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 84691)]
    decide
  · refine ⟨85297, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 85297)]
    decide
  · refine ⟨85853, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 85853)]
    decide
  · refine ⟨86441, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 86441)]
    decide
  · refine ⟨87037, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 87037)]
    decide
  · refine ⟨87623, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 87623)]
    decide
  · refine ⟨88211, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 88211)]
    decide
  · refine ⟨88807, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 88807)]
    decide
  · refine ⟨89413, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 89413)]
    decide
  · refine ⟨90001, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 90001)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares301 (n : ℕ) (hn : 301 ≤ n) (hu : n ≤ 325) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨90617, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 90617)]
    decide
  · refine ⟨91229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 91229)]
    decide
  · refine ⟨91811, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 91811)]
    decide
  · refine ⟨92419, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 92419)]
    decide
  · refine ⟨93047, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 93047)]
    decide
  · refine ⟨93637, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 93637)]
    decide
  · refine ⟨94253, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 94253)]
    decide
  · refine ⟨94873, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 94873)]
    decide
  · refine ⟨95483, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 95483)]
    decide
  · refine ⟨96137, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 96137)]
    decide
  · refine ⟨96731, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 96731)]
    decide
  · refine ⟨97367, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 97367)]
    decide
  · refine ⟨97973, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 97973)]
    decide
  · refine ⟨98597, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 98597)]
    decide
  · refine ⟨99233, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 99233)]
    decide
  · refine ⟨99859, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 99859)]
    decide
  · refine ⟨100493, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 100493)]
    decide
  · refine ⟨101141, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 101141)]
    decide
  · refine ⟨101771, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 101771)]
    decide
  · refine ⟨102407, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 102407)]
    decide
  · refine ⟨103043, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 103043)]
    decide
  · refine ⟨103687, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 103687)]
    decide
  · refine ⟨104347, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 104347)]
    decide
  · refine ⟨104987, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 104987)]
    decide
  · refine ⟨105649, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 105649)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares326 (n : ℕ) (hn : 326 ≤ n) (hu : n ≤ 350) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨106277, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 106277)]
    decide
  · refine ⟨106937, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 106937)]
    decide
  · refine ⟨107599, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 107599)]
    decide
  · refine ⟨108247, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 108247)]
    decide
  · refine ⟨108907, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 108907)]
    decide
  · refine ⟨109567, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 109567)]
    decide
  · refine ⟨110233, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 110233)]
    decide
  · refine ⟨110899, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 110899)]
    decide
  · refine ⟨111577, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 111577)]
    decide
  · refine ⟨112237, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 112237)]
    decide
  · refine ⟨112901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 112901)]
    decide
  · refine ⟨113591, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 113591)]
    decide
  · refine ⟨114259, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 114259)]
    decide
  · refine ⟨114941, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 114941)]
    decide
  · refine ⟨115601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 115601)]
    decide
  · refine ⟨116293, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 116293)]
    decide
  · refine ⟨116969, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 116969)]
    decide
  · refine ⟨117659, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 117659)]
    decide
  · refine ⟨118343, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 118343)]
    decide
  · refine ⟨119027, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 119027)]
    decide
  · refine ⟨119723, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 119723)]
    decide
  · refine ⟨120413, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 120413)]
    decide
  · refine ⟨121123, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 121123)]
    decide
  · refine ⟨121843, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 121843)]
    decide
  · refine ⟨122501, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 122501)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares351 (n : ℕ) (hn : 351 ≤ n) (hu : n ≤ 375) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨123203, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 123203)]
    decide
  · refine ⟨123911, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 123911)]
    decide
  · refine ⟨124633, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 124633)]
    decide
  · refine ⟨125329, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 125329)]
    decide
  · refine ⟨126031, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 126031)]
    decide
  · refine ⟨126739, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 126739)]
    decide
  · refine ⟨127453, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 127453)]
    decide
  · refine ⟨128173, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 128173)]
    decide
  · refine ⟨128903, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 128903)]
    decide
  · refine ⟨129607, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 129607)]
    decide
  · refine ⟨130337, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 130337)]
    decide
  · refine ⟨131059, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 131059)]
    decide
  · refine ⟨131771, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 131771)]
    decide
  · refine ⟨132499, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 132499)]
    decide
  · refine ⟨133241, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 133241)]
    decide
  · refine ⟨133963, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 133963)]
    decide
  · refine ⟨134699, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 134699)]
    decide
  · refine ⟨135427, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 135427)]
    decide
  · refine ⟨136163, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 136163)]
    decide
  · refine ⟨136943, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 136943)]
    decide
  · refine ⟨137653, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 137653)]
    decide
  · refine ⟨138389, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 138389)]
    decide
  · refine ⟨139133, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 139133)]
    decide
  · refine ⟨139883, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 139883)]
    decide
  · refine ⟨140627, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 140627)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares376 (n : ℕ) (hn : 376 ≤ n) (hu : n ≤ 400) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨141397, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 141397)]
    decide
  · refine ⟨142151, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 142151)]
    decide
  · refine ⟨142897, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 142897)]
    decide
  · refine ⟨143651, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 143651)]
    decide
  · refine ⟨144407, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 144407)]
    decide
  · refine ⟨145177, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 145177)]
    decide
  · refine ⟨145931, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 145931)]
    decide
  · refine ⟨146701, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 146701)]
    decide
  · refine ⟨147457, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 147457)]
    decide
  · refine ⟨148229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 148229)]
    decide
  · refine ⟨148997, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 148997)]
    decide
  · refine ⟨149771, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 149771)]
    decide
  · refine ⟨150551, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 150551)]
    decide
  · refine ⟨151337, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 151337)]
    decide
  · refine ⟨152111, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 152111)]
    decide
  · refine ⟨152897, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 152897)]
    decide
  · refine ⟨153689, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 153689)]
    decide
  · refine ⟨154459, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 154459)]
    decide
  · refine ⟨155251, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 155251)]
    decide
  · refine ⟨156041, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 156041)]
    decide
  · refine ⟨156817, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 156817)]
    decide
  · refine ⟨157627, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 157627)]
    decide
  · refine ⟨158407, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 158407)]
    decide
  · refine ⟨159209, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 159209)]
    decide
  · refine ⟨160001, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 160001)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares401 (n : ℕ) (hn : 401 ≤ n) (hu : n ≤ 425) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨160807, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 160807)]
    decide
  · refine ⟨161611, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 161611)]
    decide
  · refine ⟨162413, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 162413)]
    decide
  · refine ⟨163223, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 163223)]
    decide
  · refine ⟨164039, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 164039)]
    decide
  · refine ⟨164837, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 164837)]
    decide
  · refine ⟨165653, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 165653)]
    decide
  · refine ⟨166471, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 166471)]
    decide
  · refine ⟨167309, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 167309)]
    decide
  · refine ⟨168109, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 168109)]
    decide
  · refine ⟨168937, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 168937)]
    decide
  · refine ⟨169751, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 169751)]
    decide
  · refine ⟨170579, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 170579)]
    decide
  · refine ⟨171401, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 171401)]
    decide
  · refine ⟨172243, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 172243)]
    decide
  · refine ⟨173059, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 173059)]
    decide
  · refine ⟨173891, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 173891)]
    decide
  · refine ⟨174737, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 174737)]
    decide
  · refine ⟨175573, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 175573)]
    decide
  · refine ⟨176401, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 176401)]
    decide
  · refine ⟨177257, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 177257)]
    decide
  · refine ⟨178091, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 178091)]
    decide
  · refine ⟨178931, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 178931)]
    decide
  · refine ⟨179779, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 179779)]
    decide
  · refine ⟨180629, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 180629)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares426 (n : ℕ) (hn : 426 ≤ n) (hu : n ≤ 450) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨181499, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 181499)]
    decide
  · refine ⟨182333, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 182333)]
    decide
  · refine ⟨183191, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 183191)]
    decide
  · refine ⟨184043, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 184043)]
    decide
  · refine ⟨184901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 184901)]
    decide
  · refine ⟨185767, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 185767)]
    decide
  · refine ⟨186629, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 186629)]
    decide
  · refine ⟨187507, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 187507)]
    decide
  · refine ⟨188359, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 188359)]
    decide
  · refine ⟨189229, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 189229)]
    decide
  · refine ⟨190097, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 190097)]
    decide
  · refine ⟨190979, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 190979)]
    decide
  · refine ⟨191861, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 191861)]
    decide
  · refine ⟨192737, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 192737)]
    decide
  · refine ⟨193601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 193601)]
    decide
  · refine ⟨194483, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 194483)]
    decide
  · refine ⟨195389, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 195389)]
    decide
  · refine ⟨196271, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 196271)]
    decide
  · refine ⟨197137, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 197137)]
    decide
  · refine ⟨198031, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 198031)]
    decide
  · refine ⟨198929, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 198929)]
    decide
  · refine ⟨199811, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 199811)]
    decide
  · refine ⟨200713, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 200713)]
    decide
  · refine ⟨201611, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 201611)]
    decide
  · refine ⟨202519, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 202519)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares451 (n : ℕ) (hn : 451 ≤ n) (hu : n ≤ 475) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨203417, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 203417)]
    decide
  · refine ⟨204311, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 204311)]
    decide
  · refine ⟨205211, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 205211)]
    decide
  · refine ⟨206123, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 206123)]
    decide
  · refine ⟨207029, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 207029)]
    decide
  · refine ⟨207941, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 207941)]
    decide
  · refine ⟨208877, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 208877)]
    decide
  · refine ⟨209767, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 209767)]
    decide
  · refine ⟨210709, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 210709)]
    decide
  · refine ⟨211619, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 211619)]
    decide
  · refine ⟨212557, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 212557)]
    decide
  · refine ⟨213449, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 213449)]
    decide
  · refine ⟨214373, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 214373)]
    decide
  · refine ⟨215297, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 215297)]
    decide
  · refine ⟨216233, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 216233)]
    decide
  · refine ⟨217157, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 217157)]
    decide
  · refine ⟨218107, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 218107)]
    decide
  · refine ⟨219031, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 219031)]
    decide
  · refine ⟨219971, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 219971)]
    decide
  · refine ⟨220901, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 220901)]
    decide
  · refine ⟨221849, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 221849)]
    decide
  · refine ⟨222787, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 222787)]
    decide
  · refine ⟨223747, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 223747)]
    decide
  · refine ⟨224677, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 224677)]
    decide
  · refine ⟨225629, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 225629)]
    decide

set_option maxHeartbeats 1200000 in
private theorem squares476 (n : ℕ) (hn : 476 ≤ n) (hu : n ≤ 500) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · refine ⟨226601, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 226601)]
    decide
  · refine ⟨227531, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 227531)]
    decide
  · refine ⟨228509, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 228509)]
    decide
  · refine ⟨229459, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 229459)]
    decide
  · refine ⟨230431, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 230431)]
    decide
  · refine ⟨231367, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 231367)]
    decide
  · refine ⟨232333, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 232333)]
    decide
  · refine ⟨233293, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 233293)]
    decide
  · refine ⟨234259, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 234259)]
    decide
  · refine ⟨235231, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 235231)]
    decide
  · refine ⟨236207, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 236207)]
    decide
  · refine ⟨237173, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 237173)]
    decide
  · refine ⟨238151, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 238151)]
    decide
  · refine ⟨239137, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 239137)]
    decide
  · refine ⟨240101, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 240101)]
    decide
  · refine ⟨241093, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 241093)]
    decide
  · refine ⟨242069, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 242069)]
    decide
  · refine ⟨243073, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 243073)]
    decide
  · refine ⟨244043, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 244043)]
    decide
  · refine ⟨245029, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 245029)]
    decide
  · refine ⟨246017, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 246017)]
    decide
  · refine ⟨247031, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 247031)]
    decide
  · refine ⟨248021, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 248021)]
    decide
  · refine ⟨249017, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 249017)]
    decide
  · refine ⟨250007, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 250007)]
    decide

private theorem squareWindow (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 500) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  by_cases hb : n ≤ 25
  · exact squares1 n (by omega) (by omega)
  by_cases hb : n ≤ 50
  · exact squares26 n (by omega) (by omega)
  by_cases hb : n ≤ 75
  · exact squares51 n (by omega) (by omega)
  by_cases hb : n ≤ 100
  · exact squares76 n (by omega) (by omega)
  by_cases hb : n ≤ 125
  · exact squares101 n (by omega) (by omega)
  by_cases hb : n ≤ 150
  · exact squares126 n (by omega) (by omega)
  by_cases hb : n ≤ 175
  · exact squares151 n (by omega) (by omega)
  by_cases hb : n ≤ 200
  · exact squares176 n (by omega) (by omega)
  by_cases hb : n ≤ 225
  · exact squares201 n (by omega) (by omega)
  by_cases hb : n ≤ 250
  · exact squares226 n (by omega) (by omega)
  by_cases hb : n ≤ 275
  · exact squares251 n (by omega) (by omega)
  by_cases hb : n ≤ 300
  · exact squares276 n (by omega) (by omega)
  by_cases hb : n ≤ 325
  · exact squares301 n (by omega) (by omega)
  by_cases hb : n ≤ 350
  · exact squares326 n (by omega) (by omega)
  by_cases hb : n ≤ 375
  · exact squares351 n (by omega) (by omega)
  by_cases hb : n ≤ 400
  · exact squares376 n (by omega) (by omega)
  by_cases hb : n ≤ 425
  · exact squares401 n (by omega) (by omega)
  by_cases hb : n ≤ 450
  · exact squares426 n (by omega) (by omega)
  by_cases hb : n ≤ 475
  · exact squares451 n (by omega) (by omega)
  exact squares476 n (by omega) (by omega)

theorem target_bound : target_pred (500 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hu
  exact squareWindow n hn (by exact_mod_cast hu)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
