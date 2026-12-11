/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b37-bailey-crandall-ln2-binary-tail-k17-upper/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Bailey–Crandall Binary ln(2) Series Tail sup_{M≥17} ∑_{k=17}^M 1 / (k · 2ᵏ) ≤ C (`sup_{M >= 17} sum_{k=17}^M 1 / (k * 2^k) <= C  (8.52295e-7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ M : ℕ, 17 ≤ M → ((Finset.Icc 17 M).sum (fun k => (1 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k))) ≤ C

private theorem logTwoHi :
    Real.log 2 ≤ (69314718055994530942:ℝ)/100000000000000000000 := by
  have h := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem target_bound : target_pred (852295/1000000000000) := by
  intro M hM
  let f (k : ℕ) : ℝ := 1/((k:ℝ)*2^k)
  have hseries : HasSum (fun k : ℕ => f (k+1)) (Real.log 2) := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x:=1/2) (by norm_num)
    rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,neg_neg] at hs
    convert hs using 1
    funext k
    simp only [f,Nat.cast_add,Nat.cast_one,one_div,mul_inv]
    rw [← inv_pow, div_eq_mul_inv]
    ring
  have hupper : (∑ n ∈ Finset.Icc 1 M, f n) ≤ Real.log 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    have h := hseries.summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)
    rw [hseries.tsum_eq] at h
    simpa only [Nat.add_comm 1] using h
  have hu : Finset.Icc 1 M = Finset.Icc 1 16 ∪ Finset.Icc 17 M := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Icc (1:ℕ) 16) (Finset.Icc 17 M) := by
    apply Finset.disjoint_left.mpr
    intro n h₁ h₂
    have := (Finset.mem_Icc.mp h₁).2
    have := (Finset.mem_Icc.mp h₂).1
    omega
  rw [hu,Finset.sum_union hd] at hupper
  change (∑ n ∈ Finset.Icc 17 M, f n) ≤ _
  have he : (Finset.Icc 1 16 : Finset ℕ) = (Finset.range 17).erase 0 := by decide
  rw [he,Finset.sum_erase_eq_sub (by decide : 0 ∈ Finset.range 17)] at hupper
  have hp : (∑ k ∈ Finset.range 17, f k) - f 0 = (32739453941:ℝ)/47233105920 := by
    norm_num [f,Finset.sum_range_succ]
  rw [hp] at hupper
  linarith only [hupper,logTwoHi]

#print axioms target_bound

end SharpBounds
