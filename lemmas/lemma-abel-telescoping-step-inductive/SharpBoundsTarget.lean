/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_abel_telescoping_step_inductive_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_abel_telescoping_step_inductive_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-abel-telescoping-step-inductive`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-abel-telescoping-step-inductive/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Abel Partial-Summation Inductive Step (A_n b_n + a_{n+1} b_{n+1} = A_{n+1} b_{n+1} − A_n (b_{n+1} − b_n)) (`lemma-abel-telescoping-step-inductive`): Proves the single-step algebraic ring identity advancing Abel summation by parts from n to n + 1. -/
def lemma_abel_telescoping_step_inductive_spec : Prop :=
  ∀ (An An1 bn bn1 : ℝ),
    An * bn + (An1 - An) * bn1 = An1 * bn1 - An * (bn1 - bn)



theorem target_lemma : lemma_abel_telescoping_step_inductive_spec := by
  intro An An1 bn bn1
  ring

end CrowdSharp.Lemmas



#print axioms CrowdSharp.Lemmas.target_lemma
