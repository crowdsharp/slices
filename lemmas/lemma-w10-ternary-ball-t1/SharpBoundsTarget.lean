import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_ternary_ball_t1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_ternary_ball_t1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-ternary-ball-t1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-ternary-ball-t1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Radius-1 Ternary Ball Identity V₃(n, 1) = 2n + 1. -/
noncomputable def lemma_w10_ternary_ball_t1_spec : Prop :=
  ∀ n : ℕ, ∑ j ∈ Finset.range 2, Nat.choose n j * 2 ^ j = 2 * n + 1

theorem target_lemma : lemma_w10_ternary_ball_t1_spec := by
  intro n
  norm_num [Finset.sum_range_succ, Nat.choose_one_right] <;> omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
