/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_hurwitz_4_1_cu_mono/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(3, 1/4) Partial Sum Monotonicity -/
noncomputable def lemma_w13_hurwitz_4_1_cu_mono_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3) ≤ ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3)

private theorem cube_term_nonneg {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) ≤ (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase : (0 : ℝ) ≤ 4 * (k : ℝ) - 3 := by linarith
  exact div_nonneg (by norm_num) (pow_nonneg hbase _)

theorem target_lemma : lemma_w13_hurwitz_4_1_cu_mono_spec := by
  intro n
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ => cube_term_nonneg (Finset.mem_Icc.mp hk).1)
  intro k hk
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ _)⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
