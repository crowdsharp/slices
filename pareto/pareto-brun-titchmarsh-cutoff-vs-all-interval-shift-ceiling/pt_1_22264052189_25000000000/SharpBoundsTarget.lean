import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-brun-titchmarsh-cutoff-vs-all-interval-shift-ceiling`) -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Interval Cutoff Y₀ vs. Exact Prime-Cluster Brun–Titchmarsh Shift Ceiling on All y > Y₀ (`pareto-brun-titchmarsh-cutoff-vs-all-interval-shift-ceiling`):
    2D interval-length threshold Y₀ ∈ {1, 10, 50} vs. exact prime-cluster upper ceiling on all-(y > Y₀) Brun–Titchmarsh shift C. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ (1 : ℝ) / 2 ≤ y ∧
  ((1 ≤ x ∧ y ≤ (5 : ℝ) / 2 - Real.log 5) ∨
   (10 ≤ x ∧ y ≤ (11 : ℝ) / 3 - Real.log 11) ∨
   (50 ≤ x ∧ y ≤ (51 : ℝ) / 8 - Real.log 51))

private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem bracketFive_scaled : (223143551314/1000000000000:ℝ) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (223143551315/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem bracketFive : (1609437912432/1000000000000:ℝ) ≤ Real.log (5/1) ∧
    Real.log (5/1) ≤ (1609437912437/1000000000000:ℝ) := by
  rw [show (5/1:ℝ) = 2^2*(5/4) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [bracketFive_scaled.1,log_two_bounds.1]
  · linarith only [bracketFive_scaled.2,log_two_bounds.2]

theorem target_point : pareto_pred (1) (0.89056208756) := by
  refine ⟨le_rfl, by norm_num, Or.inl ⟨le_rfl, ?_⟩⟩
  have h := bracketFive.2
  norm_num at h
  linarith only [h]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
