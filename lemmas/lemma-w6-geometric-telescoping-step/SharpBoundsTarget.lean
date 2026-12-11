/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_geometric_telescoping_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_geometric_telescoping_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-geometric-telescoping-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-geometric-telescoping-step/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Geometric Series Inductive Step ((1 − r^{n+1}) + (1 − r) r^{n+1} = 1 − r^{n+2}) (`lemma-w6-geometric-telescoping-step`):
    Certifies the single-step algebraic cancellation powering the finite geometric series identity. -/
def lemma_w6_geometric_telescoping_step_spec : Prop :=
  ∀ (n : ℕ) (r : ℝ), (1 - r ^ (n + 1)) + (1 - r) * r ^ (n + 1) = 1 - r ^ (n + 2)



theorem target_lemma : lemma_w6_geometric_telescoping_step_spec  := by
  intro n r
  rw [show n + 2 = (n + 1) + 1 by rfl, pow_succ r (n + 1)]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
