/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_sophie_germain_both_factors_gt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_sophie_germain_both_factors_gt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-sophie-germain-both-factors-gt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-sophie-germain-both-factors-gt-one/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sophie Germain Strict Proper-Factor Lemma (b ≥ 2 ⟹ a² − 2ab + 2b² ≥ 4 > 1) (`lemma-sophie-germain-both-factors-gt-one`): Proves over ℤ (and hence ℕ) that whenever b ≥ 2, the smaller Sophie Germain factor (a − b)² + b² is at least 4 > 1, making a⁴ + 4 b⁴ strictly composite. -/
def lemma_sophie_germain_both_factors_gt_one_spec : Prop :=
  ∀ (a b : ℤ), 2 ≤ b → 4 ≤ (a - b) ^ 2 + b ^ 2 ∧ 4 ≤ (a + b) ^ 2 + b ^ 2



theorem target_lemma : lemma_sophie_germain_both_factors_gt_one_spec := by
  intro a b hb
  constructor <;> nlinarith [sq_nonneg (a-b), sq_nonneg (a+b), sq_nonneg (b-2)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
