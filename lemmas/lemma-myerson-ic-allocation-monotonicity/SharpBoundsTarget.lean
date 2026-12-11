/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_myerson_ic_allocation_monotonicity/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Myerson Incentive-Compatibility Monotonicity Lemma (Truthful (x, p) & u < v ⟹ x(u) ≤ x(v)) (`lemma-myerson-ic-allocation-monotonicity`): Proves the fundamental Characterization Step 1 of Myerson (1981): adding the two incentive-compatibility inequalities between types u < v cancels the transfers p(u), p(v) and forces (v − u)(x(v) − x(u)) ≥ 0, hence x(u) ≤ x(v). -/
def lemma_myerson_ic_allocation_monotonicity_spec : Prop :=
  ∀ (x p : ℝ → ℝ) (u v : ℝ),
    u < v →
    v * x u - p u ≤ v * x v - p v →
    u * x v - p v ≤ u * x u - p u →
    x u ≤ x v

theorem target_lemma : lemma_myerson_ic_allocation_monotonicity_spec := by
  intro x p u v huv hv hu
  by_contra! h
  have hm := mul_pos (sub_pos.mpr huv) (sub_pos.mpr h)
  linarith only [hv,hu,show 0 < v*x u-v*x v-u*x u+u*x v by nlinarith only [hm]]

#print axioms target_lemma

end CrowdSharp.Lemmas
