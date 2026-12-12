/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_pascal_ramsey_recurrence : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_pascal_ramsey_recurrence := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-pascal-ramsey-recurrence`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-pascal-ramsey-recurrence/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

/-!
# Erdős–Szekeres Pascal Identity: C(s + t − 2, s − 1) = C(s + t − 3, s − 2) + C(s + t − 3, s − 1)
CrowdSharp Structural Lemma `lemma-exgr-pascal-ramsey-recurrence` (Extremal & Ramsey Graph Theory — `summit-campos-griffiths-ramsey-exponential`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-pascal-ramsey-recurrence`. -/
def exgr_pascal_ramsey_recurrence : Prop :=
  ∀ a b : ℕ, Nat.choose (a + b + 2) (a + 1) = Nat.choose (a + b + 1) a + Nat.choose (a + b + 1) (a + 1)

theorem target_lemma : exgr_pascal_ramsey_recurrence := by
  intro a b
  exact Nat.choose_succ_succ (a + b + 1) a

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
