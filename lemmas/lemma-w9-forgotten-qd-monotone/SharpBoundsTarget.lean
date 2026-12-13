import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_forgotten_qd_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_forgotten_qd_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-forgotten-qd-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-forgotten-qd-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube Forgotten Index Monotonicity F(Q_d) ≤ F(Q_{d+1}). -/
noncomputable def lemma_w9_forgotten_qd_monotone_spec : Prop :=
  ∀ d : ℕ, d ^ 3 * 2 ^ d ≤ (d + 1) ^ 3 * 2 ^ (d + 1)

theorem target_lemma : lemma_w9_forgotten_qd_monotone_spec := by
  intro d
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ d) 3)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
