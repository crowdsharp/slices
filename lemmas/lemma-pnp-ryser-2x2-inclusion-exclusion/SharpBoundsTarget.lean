import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_ryser_2x2_inclusion_exclusion : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_ryser_2x2_inclusion_exclusion := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-ryser-2x2-inclusion-exclusion`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-ryser-2x2-inclusion-exclusion/ (exclude .lake/) -/



/-!
# Ryser Inclusion-Exclusion Permanent Formula (2×2 Exact Identity)
CrowdSharp Structural Lemma `lemma-pnp-ryser-2x2-inclusion-exclusion` (P vs. NP Buildup — `summit-valiant-vp-vnp-permanent`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-ryser-2x2-inclusion-exclusion`. -/
def pnp_ryser_2x2_inclusion_exclusion : Prop :=
  ∀ a b c d : ℝ, (a + b) * (c + d) - a * c - b * d = a * d + b * c

theorem target_lemma : pnp_ryser_2x2_inclusion_exclusion := by
  intro a b c d
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
