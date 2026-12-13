import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_comp_ski_rental_lt_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_comp_ski_rental_lt_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-comp-ski-rental-lt-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-comp-ski-rental-lt-2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Randomized Ski-Rental Competitive Ratio e/(e-1) < 2. -/
noncomputable def lemma_w4_comp_ski_rental_lt_2_spec : Prop :=
  Real.exp 1 / (Real.exp 1 - 1) < 2

theorem target_lemma : lemma_w4_comp_ski_rental_lt_2_spec := by
  unfold lemma_w4_comp_ski_rental_lt_2_spec
  have h := Real.exp_one_gt_two
  apply (div_lt_iff₀ (show 0 < Real.exp 1 - 1 by linarith only [h])).2
  linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
