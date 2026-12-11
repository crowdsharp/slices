import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b66_lll_lovasz_reduction_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b66_lll_lovasz_reduction_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b66-lll-lovasz-reduction`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b66-lll-lovasz-reduction/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- LLL δ = 3/4 Lovász Inequality Reduction -/
noncomputable def lem_b66_lll_lovasz_reduction_spec : Prop :=
  ∀ mu b1 b2s : ℝ, 0 ≤ b1 → 0 ≤ b2s → |mu| ≤ (1 : ℝ)/2 → (3 : ℝ)/4 * b1 ≤ mu^2 * b1 + b2s → b1 ≤ 2 * b2s

theorem target_lemma : lem_b66_lll_lovasz_reduction_spec := by
  intro mu b1 b2s h1 _ habs h
  obtain ⟨hl, hu⟩ := abs_le.mp habs
  have hl' : 0 ≤ mu + 1 / 2 := by linarith
  have hu' : 0 ≤ 1 / 2 - mu := by linarith
  have hmu : mu ^ 2 ≤ (1 : ℝ) / 4 := by
    nlinarith [mul_nonneg hl' hu']
  linarith [mul_le_mul_of_nonneg_right hmu h1]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
