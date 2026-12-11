/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-postnikov-hensel-weyl-crt/ -/

import Mathlib.Data.Nat.Totient

namespace CrowdSharp.Lemmas

/-- CRT factorization coprimality: splitting q into prime-power and coprime cube-free parts preserves φ(q) = φ(q_cf) φ(q_pow). -/
def bridge_crt_totient_split_spec : Prop :=
  ∀ (q_cf q_pow : ℕ), Nat.Coprime q_cf q_pow →
    Nat.totient (q_cf * q_pow) = Nat.totient q_cf * Nat.totient q_pow

theorem target_lemma : bridge_crt_totient_split_spec := by
  intro q_cf q_pow h
  exact Nat.totient_mul h

#print axioms target_lemma

end CrowdSharp.Lemmas
