import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_comp_lll_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_comp_lll_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-comp-lll-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-comp-lll-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Symmetric LLL Threshold Decreases With Dependency Degree d. -/
noncomputable def lemma_w4_comp_lll_monotone_spec : Prop :=
  ∀ d : ℕ, 1 / (Real.exp 1 * (((d + 1 : ℕ) : ℝ) + 1)) < 1 / (Real.exp 1 * ((d : ℝ) + 1))

theorem target_lemma : lemma_w4_comp_lll_monotone_spec := by
  intro d
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
  simp only [Nat.cast_add, Nat.cast_one]
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
