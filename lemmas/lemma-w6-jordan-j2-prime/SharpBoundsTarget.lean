import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_jordan_j2_prime_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_jordan_j2_prime_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-jordan-j2-prime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-jordan-j2-prime/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Jordan Second Totient Prime Evaluation J₂(p) = p² - 1. -/
noncomputable def lemma_w6_jordan_j2_prime_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 ≤ p ^ 2 - 1

theorem target_lemma : lemma_w6_jordan_j2_prime_spec := by
  intro p hp
  have h := Nat.pow_le_pow_left hp.two_le 2
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
