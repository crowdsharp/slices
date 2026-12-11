import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-hdg-e8-kissing-240-roots/ -/



/-!
# E₈ Root System Kissing Number Decomposition: 112 + 128 = 240
CrowdSharp Structural Lemma `lemma-hdg-e8-kissing-240-roots` (`summit-kissing-numbers-exact`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-hdg-e8-kissing-240-roots`. -/
def hdg_e8_kissing_240_roots : Prop :=
  4 * Nat.choose 8 2 + 2 ^ 7 = 240

theorem target_lemma : hdg_e8_kissing_240_roots := by
  rfl

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
