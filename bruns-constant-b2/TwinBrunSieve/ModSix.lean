import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.IntervalCases

namespace TwinBrunSieve
open scoped BigOperators

theorem twinPrime_mod_six {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime) (h3 : 3 < p) :
    p % 6 = 5 := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hn3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hn32 : ¬ 3 ∣ p+2 := by
    intro h
    rcases hp2.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hn : p % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn3
  have hn2 : (p+2) % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn32
  have hm2 : p % 6 % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] using ho
  have hm3 : p % 6 % 3 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using hn
  have hm32 : (p % 6+2) % 3 ≠ 0 := by
    have he : (p % 6+2) % 3 = (p+2) % 3 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), ← Nat.add_mod]
    rwa [he]
  have hlt := Nat.mod_lt p (by decide : 0 < 6)
  interval_cases h : p % 6 <;> norm_num [h] at *

/-- Exact floor endpoints; no integer-length +1 is introduced. -/
theorem modSix_span_lt (x y : ℝ) :
    ((⌊(x+y+1)/6⌋ : ℤ) : ℝ) - ((⌊(x+1)/6⌋ : ℤ)+1 : ℝ) < y/6 := by
  have hu := Int.floor_le ((x+y+1)/6)
  have hl := Int.lt_floor_add_one ((x+1)/6)
  linarith

theorem modSix_floor_membership (x y : ℝ) (t : ℤ) :
    x < 6*(t : ℝ)-1 ∧ 6*(t : ℝ)-1 ≤ x+y ↔
      ⌊(x+1)/6⌋+1 ≤ t ∧ t ≤ ⌊(x+y+1)/6⌋ := by
  rw [Int.add_one_le_iff, Int.floor_lt, Int.le_floor]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : Nat.Coprime 6 p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rw [show (6 : ℕ) = 2*3 by decide] at h
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by norm_num : 0 < (2 : ℕ)) h
    omega
  · have := Nat.le_of_dvd (by norm_num : 0 < (3 : ℕ)) h
    omega

end TwinBrunSieve
