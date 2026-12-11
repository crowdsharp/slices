import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Distinct Odd Prime Factor Budget m vs. Maximum Reciprocal Sum ∑_{i=1}^m 1 / p_{i+1} (`pareto-giuga-odd-prime-count-vs-reciprocal-sum-ceiling`):
    2D odd prime factor count m ∈ {6, 7, 8} vs. maximum odd-prime reciprocal sum (< 1, ruling out Agoh–Giuga counterexamples with ≤ 8 primes). -/
noncomputable def oddPrimeRecip (m : ℕ) : ℝ :=
  if m ≤ 6 then (230677 : ℝ) / 255255
  else if m = 7 then (4638208 : ℝ) / 4849845
  else (111429982 : ℝ) / 111546435

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ x ≤ 8 ∧ (230677 : ℝ) / 255255 ≤ y ∧ y < 1 ∧
  ∃ m : ℕ, 6 ≤ m ∧ m ≤ 8 ∧
    x ≤ (m : ℝ) ∧ oddPrimeRecip m ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (111429982/111546435) := by
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, 8, ?_⟩
  norm_num [oddPrimeRecip]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
