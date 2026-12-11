import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Exact Count of Exponents 1 ≤ n ≤ 30 with gcd(2^n − 1, 3^n − 1) = 1 (C = 16 of 30) (`ailon-rudnick-coprime-count-le-30`):
    Exact number of positive integers n ≤ 30 for which 2^n − 1 and 3^n − 1 are coprime. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 30).filter (fun n => Nat.Coprime (2 ^ n - 1) (3 ^ n - 1))).card : ℝ) ∧
  (((Finset.Icc 1 30).filter (fun n => Nat.Coprime (2 ^ n - 1) (3 ^ n - 1))).card : ℝ) ≤ 16

end SharpBounds

namespace SharpBounds
private theorem coprimeTable :
    ((Finset.Icc 1 30).filter (fun n => Nat.Coprime (2 ^ n - 1) (3 ^ n - 1))) =
      {1,2,3,5,7,9,13,14,15,17,19,21,25,26,27,29} := by
  ext n
  simp only [Finset.mem_filter,Finset.mem_Icc]
  by_cases h : 1 ≤ n ∧ n ≤ 30
  · rcases h with ⟨hl,hu⟩
    interval_cases n <;> norm_num [Nat.coprime_iff_gcd_eq_one]
  · simp [h]
    omega

private theorem coprimeCount :
    ((Finset.Icc 1 30).filter (fun n => Nat.Coprime (2 ^ n - 1) (3 ^ n - 1))).card = 16 := by
  rw [coprimeTable]
  decide

theorem target_bound : target_prop (16) := by
  unfold target_prop
  rw [coprimeCount]
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
