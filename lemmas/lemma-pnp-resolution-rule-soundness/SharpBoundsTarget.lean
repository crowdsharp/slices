import Mathlib.Data.Bool.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_resolution_rule_soundness : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_resolution_rule_soundness := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-resolution-rule-soundness`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-resolution-rule-soundness/ (exclude .lake/) -/



/-!
# Soundness of the Propositional Resolution Rule
CrowdSharp Structural Lemma `lemma-pnp-resolution-rule-soundness` (P vs. NP Buildup — `summit-cook-reckhow-resolution-cdcl`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-resolution-rule-soundness`. -/
def pnp_resolution_rule_soundness : Prop :=
  ∀ C D x : Bool, (C || x) = true → (D || !x) = true → (C || D) = true

theorem target_lemma : pnp_resolution_rule_soundness := by
  intro C D x
  cases C <;> cases D <;> cases x <;> decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
