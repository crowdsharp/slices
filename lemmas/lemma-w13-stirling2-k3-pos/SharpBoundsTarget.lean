/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_stirling2_k3_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- S(n, 3) > 0 -/
noncomputable def lemma_w13_stirling2_k3_pos_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 0 < (1 : ℝ) / ((Nat.factorial 3) : ℝ) * ∑ j ∈ Finset.range (3 + 1), ((-1 : ℝ) ^ (3 - j)) * ((Nat.choose 3 j) : ℝ) * ((j : ℝ) ^ n)

private theorem stirling_closed_form (n : ℕ) :
    (1 : ℝ) / (Nat.factorial 3 : ℝ) *
      ∑ j ∈ Finset.range (3 + 1),
        (-1 : ℝ) ^ (3 - j) * (Nat.choose 3 j : ℝ) * (j : ℝ) ^ n =
      ((3 : ℝ) ^ n - 3 * (2 : ℝ) ^ n + 3 - (0 : ℝ) ^ n) / 6 := by
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose] <;> ring

private theorem stirling_value_ge_one (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ (1 : ℝ) / (Nat.factorial 3 : ℝ) *
      ∑ j ∈ Finset.range (3 + 1),
        (-1 : ℝ) ^ (3 - j) * (Nat.choose 3 j : ℝ) * (j : ℝ) ^ n := by
  have hgap : ∀ m : ℕ, 3 ≤ m → (6 : ℝ) ≤ (3 : ℝ) ^ m - 3 * (2 : ℝ) ^ m + 3 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      rw [pow_succ, pow_succ]
      linarith
  rw [stirling_closed_form, zero_pow (by omega)]
  linarith [hgap n hn]

theorem target_lemma : lemma_w13_stirling2_k3_pos_spec := by
  intro n hn
  exact lt_of_lt_of_le (by norm_num) (stirling_value_ge_one n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
