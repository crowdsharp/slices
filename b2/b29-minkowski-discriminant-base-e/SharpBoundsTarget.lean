/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (B : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b29-minkowski-discriminant-base-e/ (exclude .lake/) -/

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Root-discriminant lower bound `|d_K|^{1/n} ≥ B - ε` for totally real number fields of sufficiently large degree `n`. -/
def target_pred (B : ℝ) : Prop :=
  1 < B ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (K : Type) [Field K] [NumberField K],
      N₀ ≤ Module.finrank ℚ K →
      NumberField.InfinitePlace.nrComplexPlaces K = 0 →
      B - ε ≤ ((Int.natAbs (NumberField.discr K) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹))

private theorem expLower :
    (738905609/100000000 : ℝ) ≤ Real.exp (2-1/10000000000) := by
  have hE : (2.7182818283 : ℝ)^2 ≤ (Real.exp 1)^2 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
  have hexp : (Real.exp 1)^2 = Real.exp 2 := by
    rw [pow_two,← Real.exp_add]; norm_num
  rw [hexp] at hE
  have htail := Real.add_one_le_exp (-1/10000000000 : ℝ)
  rw [sub_eq_add_neg,Real.exp_add]
  calc
    _ ≤ (2.7182818283 : ℝ)^2 * (1-1/10000000000) := by norm_num
    _ ≤ Real.exp 2 * Real.exp (-(1/10000000000 : ℝ)) := by
      exact mul_le_mul hE (by linarith only [htail]) (by norm_num) (Real.exp_pos _).le

private theorem logBudget (n : ℕ) (hn : 1600000000000000000000 ≤ n) :
    2*(Real.log (n : ℝ)+1) ≤ (n : ℝ)/10000000000 := by
  have hnR : (1600000000000000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  let r := Real.sqrt (n : ℝ)
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hsq : r^2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have h40 : (40000000000 : ℝ) ≤ r :=
    le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hr0.le (by rw [hsq]; norm_num; exact hn)
  have hlog := Real.log_le_sub_one_of_pos hr0
  have hL : Real.log (n : ℝ) ≤ 2*(r-1) := by
    rw [← hsq,Real.log_pow]
    norm_num
    linarith only [hlog]
  have hmul := mul_nonneg hr0.le (sub_nonneg.mpr h40)
  nlinarith only [hL,hmul,hsq]

theorem target_bound : target_pred (738905609/100000000) := by
  refine ⟨by norm_num,?_⟩
  intro ε hε
  refine ⟨1600000000000000000000,by decide,?_⟩
  intro K _ _ hN hReal
  let n := Module.finrank ℚ K
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1≤n from le_trans (by decide) hN)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
  have hF : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have ht := NumberField.abs_discr_ge' K
  rw [hReal] at ht
  have htR : (n : ℝ)^(2*n) / (n.factorial : ℝ)^2 ≤ ((NumberField.discr K).natAbs : ℝ) := by
    have hab : ((|NumberField.discr K| : ℤ) : ℝ) = ((NumberField.discr K).natAbs : ℝ) := by
      rw [← Int.natCast_natAbs]
      norm_num
    simpa only [n,mul_zero,pow_zero,one_mul,hab] using ht
  have hp := Real.rpow_le_rpow (by positivity) htR (inv_nonneg.mpr hn0.le)
  have hS := Real.sum_log_le hn1
  rw [Real.sum_log_eq_log_factorial, Nat.floor_natCast] at hS
  have hB := logBudget n hN
  have hlogs : (2-1/10000000000 : ℝ) ≤
      Real.log ((n : ℝ)^(2*n)/(n.factorial : ℝ)^2)*(n : ℝ)⁻¹ := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,← div_eq_mul_inv]
    apply (le_div_iff₀ hn0).2
    push_cast
    linarith only [hS,hB]
  have hE := Real.exp_le_exp.2 hlogs
  rw [← Real.rpow_def_of_pos (by positivity)] at hE
  exact (sub_le_self _ hε.le).trans (expLower.trans (hE.trans hp))

#print axioms target_bound

end SharpBounds
