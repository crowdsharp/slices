/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_stirling2_k3_le_kn/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- S(n, 3) ≤ 3^n -/
noncomputable def lemma_w13_stirling2_k3_le_kn_spec : Prop :=
  ∀ n : ℕ, (1 : ℝ) / ((Nat.factorial 3) : ℝ) * ∑ j ∈ Finset.range (3 + 1), ((-1 : ℝ) ^ (3 - j)) * ((Nat.choose 3 j) : ℝ) * ((j : ℝ) ^ n) ≤ (3 : ℝ) ^ n

private theorem stirling_closed_form (n : ℕ) :
    (1 : ℝ) / (Nat.factorial 3 : ℝ) *
      ∑ j ∈ Finset.range (3 + 1),
        (-1 : ℝ) ^ (3 - j) * (Nat.choose 3 j : ℝ) * (j : ℝ) ^ n =
      ((3 : ℝ) ^ n - 3 * (2 : ℝ) ^ n + 3 - (0 : ℝ) ^ n) / 6 := by
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose] <;> ring

theorem target_lemma : lemma_w13_stirling2_k3_le_kn_spec := by
  intro n
  rw [stirling_closed_form]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) n)
  have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ n := by positivity
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ n := by positivity
  linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
