import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_lll_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_lll_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-lll-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-lll-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- LLL Approximation Factor 2^k Strictly Increases With Dimension. -/
noncomputable def lemma_w3_comp_lll_monotone_spec : Prop :=
  ∀ k : ℕ, 2 ^ k < 2 ^ (k + 1)

theorem target_lemma : lemma_w3_comp_lll_monotone_spec := by
  intro k
  rw [Nat.pow_succ]
  simpa only [Nat.mul_one] using
    Nat.mul_lt_mul_of_pos_left (by decide : 1 < 2) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ k)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
