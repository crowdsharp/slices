import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_turan_r2_mantel_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_turan_r2_mantel_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-turan-r2-mantel`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-turan-r2-mantel/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Mantel Triangle-Free Special Case e(T(n, 2)) = ⌊n²/4⌋. -/
noncomputable def lemma_w7_turan_r2_mantel_spec : Prop :=
  ∀ n : ℕ, ((2 - 1) * n ^ 2) / (2 * 2) = n ^ 2 / 4

theorem target_lemma : lemma_w7_turan_r2_mantel_spec := by
  intro n
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
