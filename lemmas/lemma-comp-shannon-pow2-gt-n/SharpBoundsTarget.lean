import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_shannon_pow2_gt_n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_shannon_pow2_gt_n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-shannon-pow2-gt-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-shannon-pow2-gt-n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Exponential Separation n < 2^n for All n ∈ ℕ. -/
noncomputable def lemma_comp_shannon_pow2_gt_n_spec : Prop :=
  ∀ n : ℕ, n < 2 ^ n

theorem target_lemma : lemma_comp_shannon_pow2_gt_n_spec := by
  intro n
  exact Nat.lt_two_pow_self

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
