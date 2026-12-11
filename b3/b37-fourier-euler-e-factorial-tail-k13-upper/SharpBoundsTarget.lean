/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fo/b37-fourier-euler-e-factorial-tail-k13-upper/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Fourier Irrationality Factorial Tail Bound sup_{M≥13} ∑_{k=13}^M 1 / k! ≤ C for Euler's Constant e (`sup_{M >= 13} sum_{k=13}^M 1 / k! <= C  (< 13 / (12 * 13!) = 1.7392e-10; exact 1.72877e-10)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ M : ℕ, 13 ≤ M → ((Finset.Icc 13 M).sum (fun k => (1 : ℝ) / (Nat.factorial k : ℝ))) ≤ C

private theorem factorial_step (m : ℕ) (hm : 16 ≤ m) :
    (1 : ℝ) / ((Nat.factorial (m + 1) : ℕ) : ℝ) +
      1 / (16 * ((Nat.factorial (m + 1) : ℕ) : ℝ)) ≤
      1 / (16 * ((Nat.factorial m : ℕ) : ℝ)) := by
  have hf : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) + 1 := by linarith only [hm']
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  calc
    _ = (17 : ℝ) / (16 * (((m : ℝ) + 1) * Nat.factorial m)) := by
      field_simp [hf.ne', hp.ne'] <;> ring
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm') hf.le])

theorem target_bound : target_pred (1728767 / 10000000000000000) := by
  have hTail : ∀ m : ℕ, 16 ≤ m →
      (∑ k ∈ Finset.Icc 13 m, (1 : ℝ) / (Nat.factorial k : ℝ)) +
      1 / (16 * (Nat.factorial m : ℝ)) ≤ 1728767 / 10000000000000000 := by
    apply Nat.le_induction
    · rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      rw [show Order.succ (16 : ℕ) - 13 = 4 by rfl,
        show Finset.range 4 = ({0, 1, 2, 3} : Finset ℕ) by decide +kernel]
      norm_num [Finset.sum_insert, Nat.factorial]
    · intro m hm ih
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith only [ih, factorial_step m hm]
  intro M _
  let m := max M 16
  have hle : (∑ k ∈ Finset.Icc 13 M, (1 : ℝ) / (Nat.factorial k : ℝ)) ≤
      ∑ k ∈ Finset.Icc 13 m, (1 : ℝ) / (Nat.factorial k : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (le_max_left _ _)⟩
    · intro k _ _
      positivity
  have h := hTail m (le_max_right _ _)
  have hpos : (0 : ℝ) ≤ 1 / (16 * (Nat.factorial m : ℝ)) := by positivity
  linarith only [hle, h, hpos]

#print axioms target_bound

end SharpBounds
