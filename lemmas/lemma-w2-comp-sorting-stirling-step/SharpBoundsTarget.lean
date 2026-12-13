import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_sorting_stirling_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_sorting_stirling_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-sorting-stirling-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-sorting-stirling-step/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Sorting Step Recurrence 2·(n!) ≤ (n+1)! for n ≥ 1. -/
noncomputable def lemma_w2_comp_sorting_stirling_step_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * Nat.factorial n ≤ Nat.factorial (n + 1)

theorem target_lemma : lemma_w2_comp_sorting_stirling_step_spec := by
  intro n hn
  rw [Nat.factorial_succ]
  exact Nat.mul_le_mul_right _ (by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
