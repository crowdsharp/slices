/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_harmonic_h2_monotone/ -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Second-Order Harmonic Monotonicity H_n^(2) ≤ H_{n+1}^(2). -/
noncomputable def lemma_w8_harmonic_h2_monotone_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((k : ℝ) ^ 2)

theorem target_lemma : lemma_w8_harmonic_h2_monotone_spec := by
  intro n
  rw [Finset.sum_Icc_succ_top (by omega)]
  exact le_add_of_nonneg_right (div_nonneg zero_le_one (sq_nonneg _))

#print axioms target_lemma

end CrowdSharp.Lemmas
