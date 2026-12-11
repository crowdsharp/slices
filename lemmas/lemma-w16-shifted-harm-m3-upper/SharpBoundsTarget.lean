/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_shifted_harm_m3_upper/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Shifted H (m=3) ≤ n/4 -/
noncomputable def lemma_w16_shifted_harm_m3_upper_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((k + 3) : ℝ)) ≤ (n : ℝ) / (4 : ℝ)

theorem target_lemma : lemma_w16_shifted_harm_m3_upper_spec := by
  intro n
  calc
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((k + 3) : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / 4 := by
      apply Finset.sum_le_sum
      intro k hk
      have h : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

#print axioms target_lemma

end CrowdSharp.Lemmas
