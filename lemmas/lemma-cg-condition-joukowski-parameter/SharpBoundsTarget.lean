/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_cg_condition_joukowski_parameter/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Condition-Number Joukowski Parameter Identity (r = (√κ + 1)/(√κ − 1) ⟹ (r + r⁻¹)/2 = (κ + 1)/(κ − 1)) (`lemma-cg-condition-joukowski-parameter`): Proves the exact rational mapping between spectral condition number κ > 1 and the Chebyshev–Joukowski growth ratio r = (√κ + 1)/(√κ − 1). -/
def lemma_cg_condition_joukowski_parameter_spec : Prop :=
  ∀ κ : ℝ, 1 < κ →
    let r : ℝ := (Real.sqrt κ + 1) / (Real.sqrt κ - 1)
    (r + 1 / r) / 2 = (κ + 1) / (κ - 1)

theorem target_lemma : lemma_cg_condition_joukowski_parameter_spec := by
  intro κ hk
  let t := Real.sqrt κ
  have ht : t^2=κ := Real.sq_sqrt (by linarith)
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have ht1 : 1<t := by nlinarith only [ht,ht0,hk,mul_nonneg ht0 (show 0 ≤ t from ht0)]
  change (((t+1)/(t-1)) + 1/((t+1)/(t-1)))/2 = (κ+1)/(κ-1)
  have a : t-1 ≠ 0 := by linarith
  have b : t+1 ≠ 0 := by linarith
  have d : κ-1 ≠ 0 := by linarith
  field_simp [a,b,d]
  linear_combination -4 * ht

#print axioms target_lemma

end CrowdSharp.Lemmas
