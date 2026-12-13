import Mathlib.Data.Nat.Log

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_log_rank_sublinear_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_log_rank_sublinear_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-log-rank-sublinear`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-log-rank-sublinear/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Binary Log Upper Bound Nat.log 2 n ≤ n for All n. -/
noncomputable def lemma_comp_log_rank_sublinear_spec : Prop :=
  ∀ n : ℕ, Nat.log 2 n ≤ n

theorem target_lemma : lemma_comp_log_rank_sublinear_spec := by
  intro n
  exact Nat.log_le_self 2 n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
