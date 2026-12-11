/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w10_jordan_j3_prime/ -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace CrowdSharp.Lemmas

/-- Jordan Third Totient Prime Value J₃(p) = p³ - 1. -/
noncomputable def lemma_w10_jordan_j3_prime_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → 7 ≤ p ^ 3 - 1

theorem target_lemma : lemma_w10_jordan_j3_prime_spec := by
  intro p hp
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_left hp.two_le 3) 1

#print axioms target_lemma

end CrowdSharp.Lemmas
