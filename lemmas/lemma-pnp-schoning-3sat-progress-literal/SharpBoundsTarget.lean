import Mathlib.Data.Fintype.Pi

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_schoning_3sat_progress_literal : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_schoning_3sat_progress_literal := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-schoning-3sat-progress-literal`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-schoning-3sat-progress-literal/ (exclude .lake/) -/



/-!
# Schöning 3-SAT Random-Walk Progress: Unsatisfied Clause Has ≥ 1 Differing Literal
CrowdSharp Structural Lemma `lemma-pnp-schoning-3sat-progress-literal` (P vs. NP Buildup — `summit-exact-sat-exponential-algos`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-schoning-3sat-progress-literal`. -/
def pnp_schoning_3sat_progress_literal : Prop :=
  ∀ a b c a' b' c' : Bool,
    (a || b || c) = false → (a' || b' || c') = true →
    a ≠ a' ∨ b ≠ b' ∨ c ≠ c'

theorem target_lemma : pnp_schoning_3sat_progress_literal := by
  unfold pnp_schoning_3sat_progress_literal
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
