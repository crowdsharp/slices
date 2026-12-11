/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w11_log_fact_nonneg/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Log-Factorial Non-Negativity ln(n!) ≥ 0. -/
noncomputable def lemma_w11_log_fact_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ)

theorem target_lemma : lemma_w11_log_fact_nonneg_spec := by
  intro n
  apply Finset.sum_nonneg
  intro k hk
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hk).1)

#print axioms target_lemma

end CrowdSharp.Lemmas
