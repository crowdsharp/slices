import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_van_lint_wilson_nonneg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_van_lint_wilson_nonneg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-van-lint-wilson-nonneg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-van-lint-wilson-nonneg/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Van Lint–Wilson Log Lower Bound Non-Negativity. -/
noncomputable def lemma_w6_van_lint_wilson_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ ∑ j ∈ Finset.Icc 1 n, Real.log ((Nat.factorial j : ℕ) : ℝ) / (j : ℝ)

theorem target_lemma : lemma_w6_van_lint_wilson_nonneg_spec := by
  intro n
  exact Finset.sum_nonneg (fun j _ => div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos j)) (Nat.cast_nonneg j))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
