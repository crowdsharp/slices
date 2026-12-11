/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w11_log_fact_monotone/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

namespace CrowdSharp.Lemmas

/-- Log-Factorial Monotonicity ln(n!) ≤ ln((n+1)!). -/
noncomputable def lemma_w11_log_fact_monotone_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), Real.log (k : ℝ)

theorem target_lemma : lemma_w11_log_fact_monotone_spec := by
  intro n
  rw [Finset.sum_Icc_succ_top (by omega)]
  exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 by omega)))

#print axioms target_lemma

end CrowdSharp.Lemmas
