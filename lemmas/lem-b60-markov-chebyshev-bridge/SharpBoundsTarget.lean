/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b60_markov_chebyshev_bridge_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b60_markov_chebyshev_bridge_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b60-markov-chebyshev-bridge`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b60-markov-chebyshev-bridge/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Markov-to-Chebyshev Bridge: Squaring Nonnegative Deviations -/
noncomputable def lem_b60_markov_chebyshev_bridge_spec : Prop :=
  ∀ x μ t : ℝ, 0 < t → t ≤ |x - μ| → t ^ 2 ≤ (x - μ) ^ 2

theorem target_lemma : lem_b60_markov_chebyshev_bridge_spec := by
  intro x μ t ht hd
  simpa only [sq_abs] using (sq_le_sq₀ ht.le (abs_nonneg _)).2 hd

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
