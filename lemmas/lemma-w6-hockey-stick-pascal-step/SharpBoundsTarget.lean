/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hockey_stick_pascal_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hockey_stick_pascal_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hockey-stick-pascal-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hockey-stick-pascal-step/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Pascal Recurrence Step (C(n, r + 1) + C(n, r) = C(n + 1, r + 1)) (`lemma-w6-hockey-stick-pascal-step`):
    Certifies the single Pascal-triangle step advancing the Hockey-Stick identity from n − 1 to n. -/
def lemma_w6_hockey_stick_pascal_step_spec : Prop :=
  ∀ n r : ℕ, Nat.choose n (r + 1) + Nat.choose n r = Nat.choose (n + 1) (r + 1)

theorem target_lemma : lemma_w6_hockey_stick_pascal_step_spec := by
  intro n r
  rw [Nat.choose_succ_succ]
  exact Nat.add_comm _ _

#print axioms target_lemma

end CrowdSharp.Lemmas
