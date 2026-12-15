/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-fujita-linear-vs-angehrn-siu-quadratic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-fujita-linear-vs-angehrn-siu-quadratic/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Fujita Conjecture Threshold n + 1 Lies Below or Equals Angehrn–Siu ½(n² + n + 2) for All Dimensions n ≥ 1 (Equality at n = 1!)
CrowdSharp Stage 0 structural lemma `lemma-ag-fujita-linear-vs-angehrn-siu-quadratic` feeding `summit-fujita-ample-basepoint-freeness`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-fujita-linear-vs-angehrn-siu-quadratic`. -/
def lemma_statement : Prop :=
  ∀ n : ℝ, 1 ≤ n → n + 1 ≤ ((1 : ℝ) / 2) * (n ^ 2 + n + 2)

theorem target_lemma : lemma_statement := by
  intro n hn
  nlinarith only [mul_nonneg (by linarith : 0 ≤ n) (sub_nonneg.mpr hn)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
