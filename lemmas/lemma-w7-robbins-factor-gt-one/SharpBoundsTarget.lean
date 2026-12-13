import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_robbins_factor_gt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_robbins_factor_gt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-robbins-factor-gt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-robbins-factor-gt-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Robbins–Stirling Factor Exceeds Unity e^{1/(12n+1)} > 1. -/
noncomputable def lemma_w7_robbins_factor_gt_one_spec : Prop :=
  ∀ n : ℕ, (1 : ℝ) < Real.exp (1 / (12 * (n : ℝ) + 1))

theorem target_lemma : lemma_w7_robbins_factor_gt_one_spec := by
  intro n
  exact Real.one_lt_exp_iff.mpr (by positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
