import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_eth_monotone_limit_le_one : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_eth_monotone_limit_le_one := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-eth-monotone-limit-le-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-eth-monotone-limit-le-one/ (exclude .lake/) -/




/-!
# ETH-to-SETH Monotone Sequence Bound: s_3 ≤ s_k ≤ 1
CrowdSharp Structural Lemma `lemma-pnp-eth-monotone-limit-le-one` (P vs. NP Buildup — `summit-fine-grained-seth-apsp-3sum`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-eth-monotone-limit-le-one`. -/
def pnp_eth_monotone_limit_le_one : Prop :=
  ∀ s : ℕ → ℝ, Monotone s → (∀ k, s k ≤ 1) → ∀ k, k ≥ 3 → s 3 ≤ s k ∧ s k ≤ 1

theorem target_lemma : pnp_eth_monotone_limit_le_one := by
  intro s hm hu k hk
  exact ⟨hm hk, hu k⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
