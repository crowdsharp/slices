/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w10_zeta5_le_zeta3/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Termwise Comparison ζ_N(5) ≤ ζ_N(3). -/
noncomputable def lemma_w10_zeta5_le_zeta3_spec : Prop :=
  ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 5) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 3)

theorem target_lemma : lemma_w10_zeta5_le_zeta3_spec := by
  intro N
  apply Finset.sum_le_sum
  intro n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one h
  exact one_div_le_one_div_of_le (pow_pos h0 _) (pow_le_pow_right₀ h (by decide : 3 ≤ 5))

#print axioms target_lemma

end CrowdSharp.Lemmas
