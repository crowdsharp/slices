import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-stirling-accuracy`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Stirling Factorial Precision: Index n vs. Robbins Bracket Width -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ), 1 ≤ n ∧ x ≤ (n : ℝ) ∧ let s := Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n; |(Nat.factorial n : ℝ) / (s * Real.exp (1 / (12 * (n : ℝ)))) - 1| ≤ y

theorem target_point : pareto_pred (1000000) (1/1000000000000) := by
  let s (n : ℕ) : ℝ := Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
  have hs (n : ℕ) (hn : 1 ≤ n) : s n ≠ 0 := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only [s]
    positivity
  have he := Stirling.factorial_isEquivalent_stirling
  have he' : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (Nat.factorial n : ℝ)) s := by
    simpa only [s, mul_right_comm] using he
  have hevent : Filter.Eventually (fun n => s n ≠ 0) Filter.atTop := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn using hs n hn
  have hr := (Asymptotics.isEquivalent_iff_tendsto_one hevent).1 he'
  have hInv : Filter.Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hSmall : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (12 * (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [one_div, mul_inv_rev, mul_zero, zero_mul, mul_comm] using
      hInv.mul_const ((12 : ℝ)⁻¹)
  have hExp : Filter.Tendsto (fun n : ℕ => Real.exp (1 / (12 * (n : ℝ)))) Filter.atTop (nhds 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hSmall
  have ratio : Filter.Tendsto (fun n : ℕ => (Nat.factorial n : ℝ) /
      (s n * Real.exp (1 / (12 * (n : ℝ))))) Filter.atTop (nhds 1) := by
    have hv := hr.div hExp one_ne_zero
    rw [div_one] at hv
    refine hv.congr' (Filter.Eventually.of_forall ?_)
    intro n
    exact div_div ..
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ratio (1 / 1000000000000) (by norm_num)
  let n := max N 1000000
  have hn : 1000000 ≤ n := le_max_right _ _
  refine ⟨by norm_num, by norm_num, n, by omega, by exact_mod_cast hn, ?_⟩
  simpa only [s, Real.dist_eq] using (hN n (le_max_left _ _)).le

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
