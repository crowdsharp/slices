/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_pentagonal_first_four_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_pentagonal_first_four_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-pentagonal-first-four`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-pentagonal-first-four/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — First Four Generalized Pentagonal Numbers Are 1, 2, 5, 7 (`lemma-w7-pentagonal-first-four`):
    Verifies the first four recurrence offsets of Euler's partition recurrence p(n) = p(n−1) + p(n−2) − p(n−5) − p(n−7) + ⋯. -/
def lemma_w7_pentagonal_first_four_spec : Prop :=
  (1 * (3 * 1 - 1) / 2 = 1) ∧ ((-1 : ℤ) * (3 * (-1) - 1) / 2 = 2) ∧
  (2 * (3 * 2 - 1) / 2 = 5) ∧ ((-2 : ℤ) * (3 * (-2) - 1) / 2 = 7)

theorem target_lemma : lemma_w7_pentagonal_first_four_spec  := by
  norm_num [lemma_w7_pentagonal_first_four_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
