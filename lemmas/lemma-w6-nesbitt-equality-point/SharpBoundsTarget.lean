/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_nesbitt_equality_point_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_nesbitt_equality_point_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-nesbitt-equality-point`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-nesbitt-equality-point/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Nesbitt Equality Witness at a = b = c = 1 (1/2 + 1/2 + 1/2 = 3/2) (`lemma-w6-nesbitt-equality-point`):
    Verifies that Nesbitt's lower bound 3/2 is sharp at the symmetric diagonal a = b = c. -/
def lemma_w6_nesbitt_equality_point_spec : Prop :=
  (1 : ℝ) / (1 + 1) + 1 / (1 + 1) + 1 / (1 + 1) = (3 : ℝ) / 2



theorem target_lemma : lemma_w6_nesbitt_equality_point_spec  := by
  norm_num [lemma_w6_nesbitt_equality_point_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
