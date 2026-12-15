import Mathlib.Algebra.Ring.Parity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_barbell_gt_two_cliques_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_barbell_gt_two_cliques_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-barbell-gt-two-cliques`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-barbell-gt-two-cliques/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Barbell Graph Has Exactly 1 More Edge Than 2K_n. -/
noncomputable def lemma_w12_barbell_gt_two_cliques_spec : Prop :=
  ∀ n : ℕ, 2 * (n * (n - 1) / 2) + 1 = n * (n - 1) + 1

theorem target_lemma : lemma_w12_barbell_gt_two_cliques_spec := by
  intro n
  rw [Nat.mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
