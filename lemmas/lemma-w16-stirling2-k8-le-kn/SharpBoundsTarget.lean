/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_stirling2_k8_le_kn/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Enumerative.Stirling

namespace CrowdSharp.Lemmas

/-- S(n,8) ≤ 8^n -/
noncomputable def lemma_w16_stirling2_k8_le_kn_spec : Prop :=
  ∀ n : ℕ, (1 : ℝ) / ((Nat.factorial 8) : ℝ) * ∑ j ∈ Finset.range (8 + 1), ((-1 : ℝ) ^ (8 - j)) * ((Nat.choose 8 j) : ℝ) * ((j : ℝ) ^ n) ≤ (8 : ℝ) ^ n

private noncomputable def stirling_formula (n k : ℕ) : ℝ :=
  (1 : ℝ) / (Nat.factorial k : ℝ) *
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (j : ℝ) ^ n

private theorem stirling_formula_step_1 (n : ℕ) :
    stirling_formula (n + 1) 1 = (1 : ℝ) * stirling_formula n 1 + stirling_formula n 0 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_2 (n : ℕ) :
    stirling_formula (n + 1) 2 = (2 : ℝ) * stirling_formula n 2 + stirling_formula n 1 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_3 (n : ℕ) :
    stirling_formula (n + 1) 3 = (3 : ℝ) * stirling_formula n 3 + stirling_formula n 2 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_4 (n : ℕ) :
    stirling_formula (n + 1) 4 = (4 : ℝ) * stirling_formula n 4 + stirling_formula n 3 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_5 (n : ℕ) :
    stirling_formula (n + 1) 5 = (5 : ℝ) * stirling_formula n 5 + stirling_formula n 4 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_6 (n : ℕ) :
    stirling_formula (n + 1) 6 = (6 : ℝ) * stirling_formula n 6 + stirling_formula n 5 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_7 (n : ℕ) :
    stirling_formula (n + 1) 7 = (7 : ℝ) * stirling_formula n 7 + stirling_formula n 6 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_step_8 (n : ℕ) :
    stirling_formula (n + 1) 8 = (8 : ℝ) * stirling_formula n 8 + stirling_formula n 7 := by
  norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, pow_succ] <;> ring

private theorem stirling_formula_chart (n : ℕ) :
    stirling_formula n 0 = (Nat.stirlingSecond n 0 : ℝ) ∧
    stirling_formula n 1 = (Nat.stirlingSecond n 1 : ℝ) ∧
    stirling_formula n 2 = (Nat.stirlingSecond n 2 : ℝ) ∧
    stirling_formula n 3 = (Nat.stirlingSecond n 3 : ℝ) ∧
    stirling_formula n 4 = (Nat.stirlingSecond n 4 : ℝ) ∧
    stirling_formula n 5 = (Nat.stirlingSecond n 5 : ℝ) ∧
    stirling_formula n 6 = (Nat.stirlingSecond n 6 : ℝ) ∧
    stirling_formula n 7 = (Nat.stirlingSecond n 7 : ℝ) ∧
    stirling_formula n 8 = (Nat.stirlingSecond n 8 : ℝ) := by
  induction n with
  | zero =>
    norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose, Nat.stirlingSecond]
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [stirling_formula, Finset.sum_range_succ, Nat.factorial, Nat.choose,
        Nat.stirlingSecond_succ_zero, pow_succ]
    · rw [stirling_formula_step_1, h1, h0, Nat.stirlingSecond_succ_succ n 0]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_2, h2, h1, Nat.stirlingSecond_succ_succ n 1]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_3, h3, h2, Nat.stirlingSecond_succ_succ n 2]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_4, h4, h3, Nat.stirlingSecond_succ_succ n 3]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_5, h5, h4, Nat.stirlingSecond_succ_succ n 4]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_6, h6, h5, Nat.stirlingSecond_succ_succ n 5]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_7, h7, h6, Nat.stirlingSecond_succ_succ n 6]
      norm_num [Nat.cast_add, Nat.cast_mul]
    · rw [stirling_formula_step_8, h8, h7, Nat.stirlingSecond_succ_succ n 7]
      norm_num [Nat.cast_add, Nat.cast_mul]

private theorem stirling_formula_spec (n : ℕ) :
    stirling_formula n 8 = (Nat.stirlingSecond n 8 : ℝ) :=
  (stirling_formula_chart n).2.2.2.2.2.2.2.2

theorem target_lemma : lemma_w16_stirling2_k8_le_kn_spec := by
  intro n
  change stirling_formula n 8 ≤ (8 : ℝ) ^ n
  rw [stirling_formula_spec]
  by_cases hn : 8 ≤ n
  · have hterm := Finset.single_le_sum (s := Finset.range (n + 1))
      (f := fun j : ℕ => Nat.stirlingSecond n j * (8 : ℕ).descFactorial j) (a := 8)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [← Nat.pow_eq_sum_stirlingSecond_mul_descFactorial,
      show (8 : ℕ).descFactorial 8 = Nat.factorial 8 by decide] at hterm
    exact_mod_cast (Nat.le_mul_of_pos_right (Nat.stirlingSecond n 8) (Nat.factorial_pos 8)).trans hterm
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < 8)]
    positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
