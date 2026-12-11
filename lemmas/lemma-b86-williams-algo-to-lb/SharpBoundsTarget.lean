/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b86_williams_algo_to_lb_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b86_williams_algo_to_lb_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b86-williams-algo-to-lb`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b86-williams-algo-to-lb/ (exclude .lake/) -/

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Ryan Williams Algorithms-to-Circuit-Lower-Bounds Bridge: Bypasses relativization, natural proofs, and algebrization. -/
noncomputable def lemma_b86_williams_algo_to_lb_spec : Prop :=
  ∀ (n : ℕ), 4 ≤ n → 2 ^ n / (n ^ 2) < 2 ^ n

theorem target_lemma : lemma_b86_williams_algo_to_lb_spec := by
  intro n h
  exact Nat.div_lt_self (by positivity) (by nlinarith)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
