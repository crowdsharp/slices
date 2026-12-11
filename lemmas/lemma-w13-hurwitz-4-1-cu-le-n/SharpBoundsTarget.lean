/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hurwitz_4_1_cu_le_n/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(3, 1/4) Partial Sum Trivial Upper n -/
noncomputable def lemma_w13_hurwitz_4_1_cu_le_n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3) ≤ (n : ℝ)

theorem target_lemma : lemma_w13_hurwitz_4_1_cu_le_n_spec := by
  intro n
  calc
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3)) ≤
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hbase : (1 : ℝ) ≤ 4 * (k : ℝ) - 3 := by linarith
      have hpow : (1 : ℝ) ≤ (4 * (k : ℝ) - 3) ^ 3 := by
        simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbase 3)
      simpa only [div_one] using
        (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1) hpow)
    _ = _ := by simp

#print axioms target_lemma

end CrowdSharp.Lemmas
