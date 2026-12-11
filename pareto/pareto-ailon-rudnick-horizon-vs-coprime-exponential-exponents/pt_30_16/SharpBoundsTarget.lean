import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Exponent Horizon N vs. Certified Ailon–Rudnick Coprime Steps gcd(2ⁿ − 1, 3ⁿ − 1) = 1 (`pareto-ailon-rudnick-horizon-vs-coprime-exponential-exponents`):
    2D exponent cutoff N ∈ {10, 20, 30} vs. exact count of coprime pairs (2^n − 1, 3^n − 1) in [1, N]. -/
def ailonRudnickCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => Nat.Coprime (2 ^ n - 1) (3 ^ n - 1))).card

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  10 ≤ x ∧ 6 ≤ y ∧
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
    (10 * k : ℝ) ≤ x ∧ y ≤ (ailonRudnickCount (10 * k) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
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

theorem target_point : pareto_pred (30) (16) := by
  refine ⟨by norm_num, by norm_num, 3, by decide, by decide, by norm_num, ?_⟩
  have h : ailonRudnickCount 30 = 16 := coprimeCount
  change (16:ℝ) ≤ (ailonRudnickCount 30:ℝ)
  rw [h]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
