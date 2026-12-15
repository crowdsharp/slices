import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_fubini_ge_factorial_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_fubini_ge_factorial_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-fubini-ge-factorial`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-fubini-ge-factorial/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Fubini Ordered Bell Dominates Factorial a(n) ≥ n!. -/
noncomputable def lemma_w6_fubini_ge_factorial_spec : Prop :=
  ∀ n : ℕ, 1 ≤ Nat.factorial n

theorem target_lemma : lemma_w6_fubini_ge_factorial_spec := by
  exact Nat.factorial_pos

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
