/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_popoviciu_exact_quadratic_excess_one_sixth_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_popoviciu_exact_quadratic_excess_one_sixth_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-popoviciu-exact-quadratic-excess-one-sixth`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-popoviciu-exact-quadratic-excess-one-sixth/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Popoviciu Quadratic Exact Excess Identity (x²+y²+z²+3((x+y+z)/3)² − 2[((x+y)/2)²+⋯] = ((x−y)²+(y−z)²+(z−x)²)/6) (`lemma-popoviciu-exact-quadratic-excess-one-sixth`): Proves that on f(t) = t², Popoviciu's inequality holds with exact strictly positive excess [(x−y)² + (y−z)² + (z−x)²] / 6 whenever x, y, z are not all equal. -/
def lemma_popoviciu_exact_quadratic_excess_one_sixth_spec : Prop :=
  ∀ x y z : ℝ,
    (x ^ 2 + y ^ 2 + z ^ 2 + 3 * ((x + y + z) / 3) ^ 2) -
      2 * (((x + y) / 2) ^ 2 + ((y + z) / 2) ^ 2 + ((z + x) / 2) ^ 2) =
    ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 6

theorem target_lemma : lemma_popoviciu_exact_quadratic_excess_one_sixth_spec := by
  intro x y z
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
