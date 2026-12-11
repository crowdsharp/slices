import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SharpBounds

/-- Linnik's constant explicit small-modulus check (`q ∈ [2, 20]`, `a` coprime to `q`):
    there exists a prime `p ≡ a [MOD q]` with `p ≤ 2 * q^C` (`C = 5`, verified down to `C = 2` on small `q`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ q a : ℕ, 2 ≤ q → q ≤ 20 → a < q → Nat.Coprime a q →
    ∃ p : ℕ, Nat.Prime p ∧ p % q = a ∧ (p : ℝ) ≤ 2 * ((q : ℝ) ^ C)

end SharpBounds

namespace SharpBounds

private theorem power_certificate (p q : ℕ) (hq : 0 ≤ (q:ℝ))
    (h : (p:ℝ)^20 ≤ 2^20*(q:ℝ)^31) : (p:ℝ) ≤ 2*(q:ℝ)^(31/20:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hq,
    show (31/20:ℝ)*(20:ℕ) = (31:ℕ) by norm_num, Real.rpow_natCast]
  exact h

set_option maxHeartbeats 1400000 in
theorem target_bound : target_pred (31/20) := by
  refine ⟨by norm_num,?_⟩
  intro q a hq hmax ha hcop
  interval_cases q
  · have ha' : a < 2 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 2) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 2 (by norm_num) (by norm_num)⟩
  · have ha' : a < 3 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 3) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 3 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 3 (by norm_num) (by norm_num)⟩
  · have ha' : a < 4 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 4) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 4 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 4) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 4 (by norm_num) (by norm_num)⟩
  · have ha' : a < 5 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 5) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 5 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 5 (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by decide, power_certificate 3 5 (by norm_num) (by norm_num)⟩
    · exact ⟨19, by norm_num, by decide, power_certificate 19 5 (by norm_num) (by norm_num)⟩
  · have ha' : a < 6 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 6) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 6 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 6) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 3 6) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 4 6) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 6 (by norm_num) (by norm_num)⟩
  · have ha' : a < 7 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 7) hcop)
    · exact ⟨29, by norm_num, by decide, power_certificate 29 7 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 7 (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by decide, power_certificate 3 7 (by norm_num) (by norm_num)⟩
    · exact ⟨11, by norm_num, by decide, power_certificate 11 7 (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by decide, power_certificate 5 7 (by norm_num) (by norm_num)⟩
    · exact ⟨13, by norm_num, by decide, power_certificate 13 7 (by norm_num) (by norm_num)⟩
  · have ha' : a < 8 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 8) hcop)
    · exact ⟨17, by norm_num, by decide, power_certificate 17 8 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 8) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 8 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 4 8) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 8 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 6 8) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 8 (by norm_num) (by norm_num)⟩
  · have ha' : a < 9 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 9) hcop)
    · exact ⟨19, by norm_num, by decide, power_certificate 19 9 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 9 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 3 9) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 9 (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by decide, power_certificate 5 9 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 6 9) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 9 (by norm_num) (by norm_num)⟩
    · exact ⟨17, by norm_num, by decide, power_certificate 17 9 (by norm_num) (by norm_num)⟩
  · have ha' : a < 10 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 10) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 10 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 10) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 10 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 4 10) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 5 10) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 6 10) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 10 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 8 10) hcop)
    · exact ⟨19, by norm_num, by decide, power_certificate 19 10 (by norm_num) (by norm_num)⟩
  · have ha' : a < 11 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 11) hcop)
    · exact ⟨23, by norm_num, by decide, power_certificate 23 11 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 11 (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by decide, power_certificate 3 11 (by norm_num) (by norm_num)⟩
    · exact ⟨37, by norm_num, by decide, power_certificate 37 11 (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by decide, power_certificate 5 11 (by norm_num) (by norm_num)⟩
    · exact ⟨17, by norm_num, by decide, power_certificate 17 11 (by norm_num) (by norm_num)⟩
    · exact ⟨7, by norm_num, by decide, power_certificate 7 11 (by norm_num) (by norm_num)⟩
    · exact ⟨19, by norm_num, by decide, power_certificate 19 11 (by norm_num) (by norm_num)⟩
    · exact ⟨31, by norm_num, by decide, power_certificate 31 11 (by norm_num) (by norm_num)⟩
    · exact ⟨43, by norm_num, by decide, power_certificate 43 11 (by norm_num) (by norm_num)⟩
  · have ha' : a < 12 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 12) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 12 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 12) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 3 12) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 4 12) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 12 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 6 12) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 12 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 8 12) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 9 12) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 10 12) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 12 (by norm_num) (by norm_num)⟩
  · have ha' : a < 13 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 13) hcop)
    · exact ⟨53, by norm_num, by decide, power_certificate 53 13 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 13 (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by decide, power_certificate 3 13 (by norm_num) (by norm_num)⟩
    · exact ⟨17, by norm_num, by decide, power_certificate 17 13 (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by decide, power_certificate 5 13 (by norm_num) (by norm_num)⟩
    · exact ⟨19, by norm_num, by decide, power_certificate 19 13 (by norm_num) (by norm_num)⟩
    · exact ⟨7, by norm_num, by decide, power_certificate 7 13 (by norm_num) (by norm_num)⟩
    · exact ⟨47, by norm_num, by decide, power_certificate 47 13 (by norm_num) (by norm_num)⟩
    · exact ⟨61, by norm_num, by decide, power_certificate 61 13 (by norm_num) (by norm_num)⟩
    · exact ⟨23, by norm_num, by decide, power_certificate 23 13 (by norm_num) (by norm_num)⟩
    · exact ⟨11, by norm_num, by decide, power_certificate 11 13 (by norm_num) (by norm_num)⟩
    · exact ⟨103, by norm_num, by decide, power_certificate 103 13 (by norm_num) (by norm_num)⟩
  · have ha' : a < 14 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 14) hcop)
    · exact ⟨29, by norm_num, by decide, power_certificate 29 14 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 14) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 14 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 4 14) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 14 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 6 14) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 7 14) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 8 14) hcop)
    · exact ⟨23, by norm_num, by decide, power_certificate 23 14 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 10 14) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 14 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 12 14) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 14 (by norm_num) (by norm_num)⟩
  · have ha' : a < 15 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 15) hcop)
    · exact ⟨31, by norm_num, by decide, power_certificate 31 15 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 15 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 3 15) hcop)
    · exact ⟨19, by norm_num, by decide, power_certificate 19 15 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 5 15) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 6 15) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 15 (by norm_num) (by norm_num)⟩
    · exact ⟨23, by norm_num, by decide, power_certificate 23 15 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 9 15) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 10 15) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 15 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 12 15) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 15 (by norm_num) (by norm_num)⟩
    · exact ⟨29, by norm_num, by decide, power_certificate 29 15 (by norm_num) (by norm_num)⟩
  · have ha' : a < 16 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 16) hcop)
    · exact ⟨17, by norm_num, by decide, power_certificate 17 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 16) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 4 16) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 6 16) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 8 16) hcop)
    · exact ⟨41, by norm_num, by decide, power_certificate 41 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 10 16) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 12 16) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 16 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 14 16) hcop)
    · exact ⟨31, by norm_num, by decide, power_certificate 31 16 (by norm_num) (by norm_num)⟩
  · have ha' : a < 17 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 17) hcop)
    · exact ⟨103, by norm_num, by decide, power_certificate 103 17 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 17 (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by decide, power_certificate 3 17 (by norm_num) (by norm_num)⟩
    · exact ⟨89, by norm_num, by decide, power_certificate 89 17 (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by decide, power_certificate 5 17 (by norm_num) (by norm_num)⟩
    · exact ⟨23, by norm_num, by decide, power_certificate 23 17 (by norm_num) (by norm_num)⟩
    · exact ⟨7, by norm_num, by decide, power_certificate 7 17 (by norm_num) (by norm_num)⟩
    · exact ⟨59, by norm_num, by decide, power_certificate 59 17 (by norm_num) (by norm_num)⟩
    · exact ⟨43, by norm_num, by decide, power_certificate 43 17 (by norm_num) (by norm_num)⟩
    · exact ⟨61, by norm_num, by decide, power_certificate 61 17 (by norm_num) (by norm_num)⟩
    · exact ⟨11, by norm_num, by decide, power_certificate 11 17 (by norm_num) (by norm_num)⟩
    · exact ⟨29, by norm_num, by decide, power_certificate 29 17 (by norm_num) (by norm_num)⟩
    · exact ⟨13, by norm_num, by decide, power_certificate 13 17 (by norm_num) (by norm_num)⟩
    · exact ⟨31, by norm_num, by decide, power_certificate 31 17 (by norm_num) (by norm_num)⟩
    · exact ⟨83, by norm_num, by decide, power_certificate 83 17 (by norm_num) (by norm_num)⟩
    · exact ⟨67, by norm_num, by decide, power_certificate 67 17 (by norm_num) (by norm_num)⟩
  · have ha' : a < 18 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 18) hcop)
    · exact ⟨19, by norm_num, by decide, power_certificate 19 18 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 18) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 3 18) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 4 18) hcop)
    · exact ⟨5, by norm_num, by decide, power_certificate 5 18 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 6 18) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 18 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 8 18) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 9 18) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 10 18) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 18 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 12 18) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 18 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 14 18) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 15 18) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 16 18) hcop)
    · exact ⟨17, by norm_num, by decide, power_certificate 17 18 (by norm_num) (by norm_num)⟩
  · have ha' : a < 19 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 19) hcop)
    · exact ⟨191, by norm_num, by decide, power_certificate 191 19 (by norm_num) (by norm_num)⟩
    · exact ⟨2, by norm_num, by decide, power_certificate 2 19 (by norm_num) (by norm_num)⟩
    · exact ⟨3, by norm_num, by decide, power_certificate 3 19 (by norm_num) (by norm_num)⟩
    · exact ⟨23, by norm_num, by decide, power_certificate 23 19 (by norm_num) (by norm_num)⟩
    · exact ⟨5, by norm_num, by decide, power_certificate 5 19 (by norm_num) (by norm_num)⟩
    · exact ⟨101, by norm_num, by decide, power_certificate 101 19 (by norm_num) (by norm_num)⟩
    · exact ⟨7, by norm_num, by decide, power_certificate 7 19 (by norm_num) (by norm_num)⟩
    · exact ⟨103, by norm_num, by decide, power_certificate 103 19 (by norm_num) (by norm_num)⟩
    · exact ⟨47, by norm_num, by decide, power_certificate 47 19 (by norm_num) (by norm_num)⟩
    · exact ⟨29, by norm_num, by decide, power_certificate 29 19 (by norm_num) (by norm_num)⟩
    · exact ⟨11, by norm_num, by decide, power_certificate 11 19 (by norm_num) (by norm_num)⟩
    · exact ⟨31, by norm_num, by decide, power_certificate 31 19 (by norm_num) (by norm_num)⟩
    · exact ⟨13, by norm_num, by decide, power_certificate 13 19 (by norm_num) (by norm_num)⟩
    · exact ⟨71, by norm_num, by decide, power_certificate 71 19 (by norm_num) (by norm_num)⟩
    · exact ⟨53, by norm_num, by decide, power_certificate 53 19 (by norm_num) (by norm_num)⟩
    · exact ⟨73, by norm_num, by decide, power_certificate 73 19 (by norm_num) (by norm_num)⟩
    · exact ⟨17, by norm_num, by decide, power_certificate 17 19 (by norm_num) (by norm_num)⟩
    · exact ⟨37, by norm_num, by decide, power_certificate 37 19 (by norm_num) (by norm_num)⟩
  · have ha' : a < 20 := ha
    interval_cases a
    · exact False.elim ((by decide : ¬Nat.Coprime 0 20) hcop)
    · exact ⟨41, by norm_num, by decide, power_certificate 41 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 2 20) hcop)
    · exact ⟨3, by norm_num, by decide, power_certificate 3 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 4 20) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 5 20) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 6 20) hcop)
    · exact ⟨7, by norm_num, by decide, power_certificate 7 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 8 20) hcop)
    · exact ⟨29, by norm_num, by decide, power_certificate 29 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 10 20) hcop)
    · exact ⟨11, by norm_num, by decide, power_certificate 11 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 12 20) hcop)
    · exact ⟨13, by norm_num, by decide, power_certificate 13 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 14 20) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 15 20) hcop)
    · exact False.elim ((by decide : ¬Nat.Coprime 16 20) hcop)
    · exact ⟨17, by norm_num, by decide, power_certificate 17 20 (by norm_num) (by norm_num)⟩
    · exact False.elim ((by decide : ¬Nat.Coprime 18 20) hcop)
    · exact ⟨19, by norm_num, by decide, power_certificate 19 20 (by norm_num) (by norm_num)⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
