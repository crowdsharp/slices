/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_nt_mersenne_2pow_minus1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_nt_mersenne_2pow_minus1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-nt-mersenne-2pow-minus1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-nt-mersenne-2pow-minus1/ (exclude .lake/) -/

import Mathlib.Data.Nat.GCD.Basic

namespace CrowdSharp.Lemmas

/-- Mersenne Divisibility: a ∣ b Implies (2^a - 1) ∣ (2^b - 1). -/
noncomputable def lemma_w2_nt_mersenne_2pow_minus1_spec : Prop :=
  ∀ a b : ℕ, a ∣ b → (2 ^ a - 1) ∣ (2 ^ b - 1)

theorem target_lemma : lemma_w2_nt_mersenne_2pow_minus1_spec := by
  intro a b h
  exact (Nat.pow_sub_one_dvd_pow_sub_one_iff (show 1 < (2 : ℕ) by decide)).2 h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
