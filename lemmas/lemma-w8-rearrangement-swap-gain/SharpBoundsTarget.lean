import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_rearrangement_swap_gain_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_rearrangement_swap_gain_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-rearrangement-swap-gain`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-rearrangement-swap-gain/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Un-Inverting a Single Pair Gains Exactly (a₂ − a₁)(b₂ − b₁) ≥ 0 (`lemma-w8-rearrangement-swap-gain`):
    Certifies the exact swap gain proving every inversion removal weakly increases the inner product. -/
def lemma_w8_rearrangement_swap_gain_spec : Prop :=
  ∀ (a1 a2 b1 b2 : ℝ), (a1 * b1 + a2 * b2) - (a1 * b2 + a2 * b1) = (a2 - a1) * (b2 - b1)

theorem target_lemma : lemma_w8_rearrangement_swap_gain_spec := by
  unfold lemma_w8_rearrangement_swap_gain_spec
  intro a1 a2 b1 b2
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
