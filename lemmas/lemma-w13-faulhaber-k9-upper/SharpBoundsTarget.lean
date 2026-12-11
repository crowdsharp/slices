/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_faulhaber_k9_upper/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Faulhaber 9th-Power Sums Trivial Upper n^10 -/
noncomputable def lemma_w13_faulhaber_k9_upper_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 9 ≤ (n : ℝ) ^ 10

theorem target_lemma : lemma_w13_faulhaber_k9_upper_spec := by
  intro n
  calc
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 9) ≤ ∑ k ∈ Finset.Icc 1 n, (n : ℝ) ^ 9 := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      exact pow_le_pow_left₀ (by positivity) hkn _
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_succ, mul_comm]

#print axioms target_lemma

end CrowdSharp.Lemmas
