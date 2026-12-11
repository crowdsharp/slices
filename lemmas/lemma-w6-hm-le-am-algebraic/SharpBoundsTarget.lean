/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hm_le_am_algebraic_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hm_le_am_algebraic_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hm-le-am-algebraic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hm-le-am-algebraic/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Algebraic HM ≤ AM Gap ((a + b)² − 4 a b = (a − b)² ≥ 0) (`lemma-w6-hm-le-am-algebraic`):
    Certifies the exact squared-difference identity proving 4ab ≤ (a+b)². -/
def lemma_w6_hm_le_am_algebraic_spec : Prop :=
  ∀ (a b : ℝ), 4 * a * b ≤ (a + b) ^ 2



theorem target_lemma : lemma_w6_hm_le_am_algebraic_spec  := by
  intro a b
  nlinarith [sq_nonneg (a-b)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
