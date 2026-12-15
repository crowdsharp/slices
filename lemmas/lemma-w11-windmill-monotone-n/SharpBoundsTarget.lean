import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_windmill_monotone_n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_windmill_monotone_n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-windmill-monotone-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-windmill-monotone-n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Windmill Edge Monotonicity in Blades n. -/
noncomputable def lemma_w11_windmill_monotone_n_spec : Prop :=
  ∀ k n : ℕ, n * Nat.choose k 2 ≤ (n + 1) * Nat.choose k 2

theorem target_lemma : lemma_w11_windmill_monotone_n_spec := by
  intro k n
  exact Nat.mul_le_mul_right (Nat.choose k 2) (Nat.le_succ n)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
