/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_erdos_szekeres_binomial_le_pow4 : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_erdos_szekeres_binomial_le_pow4 := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-erdos-szekeres-binomial-le-pow4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-erdos-szekeres-binomial-le-pow4/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Erdős–Szekeres Binomial Bound: ∀ k ≥ 1, C(2k − 2, k − 1) ≤ 4^{k − 1}
CrowdSharp Structural Lemma `lemma-exgr-erdos-szekeres-binomial-le-pow4` (Extremal & Ramsey Graph Theory — `summit-campos-griffiths-ramsey-exponential`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-erdos-szekeres-binomial-le-pow4`. -/
def exgr_erdos_szekeres_binomial_le_pow4 : Prop :=
  ∀ m : ℕ, Nat.choose (2 * m) m ≤ 4 ^ m

theorem target_lemma : exgr_erdos_szekeres_binomial_le_pow4 := by
  intro m
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  exact Nat.choose_le_two_pow (2 * m) m

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
