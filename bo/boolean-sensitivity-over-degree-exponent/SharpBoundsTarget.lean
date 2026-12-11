/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BooleanSensitivityOverDegreeExponent (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BooleanSensitivityOverDegreeExponent (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bo/boolean-sensitivity-over-degree-exponent/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Boolean Sensitivity-over-Degree Separation Exponent (sup_{deg(f) ≥ 2} log s(f) / log deg(f) ≥ C) (`boolean-sensitivity-over-degree-exponent`):
    Certified exponent C > 0 realized by an explicit Boolean function f : {0, 1}ⁿ → {0, 1} of multilinear degree d ≥ 2 with zero-input sensitivity s(f, 0ⁿ) ≥ d^C. -/
def BooleanSensitivityOverDegreeExponent (C : ℝ) : Prop :=
  0 < C ∧
  ∃ (n : ℕ) (f : Finset (Fin n) → ℤ),
    2 ≤ n ∧
    (∀ S : Finset (Fin n),
      let val : ℤ := ∑ T ∈ S.powerset, f T
      val = 0 ∨ val = 1) ∧
    2 ≤ Finset.sup (Finset.univ.filter (fun T : Finset (Fin n) => f T ≠ 0)) Finset.card ∧
    ((Finset.sup (Finset.univ.filter (fun T : Finset (Fin n) => f T ≠ 0)) Finset.card : ℕ) : ℝ) ^ C ≤
      ((Finset.univ.filter (fun i : Fin n => f {i} ≠ 0)).card : ℝ)

-- Kushilevitz witness and finite checks from the accepted CrowdSharp slice (#30719, albenweeks).
private def chosen_triples : Finset (Finset (Fin 6)) :=
  {{0,1,2}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,5}, {1,2,5}, {1,3,4}, {1,4,5}, {2,3,4}, {2,3,5}}

private def kushilevitz_coeff (T : Finset (Fin 6)) : ℤ :=
  if T.card = 1 then 1 else if T.card = 2 then -1 else if T ∈ chosen_triples then 1 else 0

set_option maxRecDepth 2048 in
private theorem kushilevitz_boolean : ∀ S : Finset (Fin 6),
    (∑ T ∈ S.powerset, kushilevitz_coeff T) = 0 ∨ (∑ T ∈ S.powerset, kushilevitz_coeff T) = 1 := by decide


-- Use the odd Taylor series at 1/3 and 1/2. Its nonnegative remainder
-- gives the lower bound for log 2, and Mathlib's tail bound gives the upper bound for log 3.
private theorem log_two_lower : (693147180559945309417 / 1000000000000000000000 : ℝ) ≤ Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 24
  rw [show (1 + 1 / 3) / (1 - 1 / 3) = (2 : ℝ) by norm_num] at h
  calc
    _ ≤ 2 * (∑ i ∈ Finset.range 24, ((1 / 3 : ℝ) ^ (2 * i + 1)) / (2 * i + 1)) := by
      norm_num [Finset.sum_range_succ]
    _ ≤ 2 * (1 / 2 * Real.log 2) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

private theorem log_three_upper : Real.log 3 ≤ (1098612288668109691396 / 1000000000000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := 1 / 2) (by norm_num) (by norm_num) 36
  rw [show (1 + 1 / 2) / (1 - 1 / 2) = (3 : ℝ) by norm_num] at h
  calc
    _ = 2 * (1 / 2 * Real.log 3) := by ring
    _ ≤ 2 * ((∑ i ∈ Finset.range 36, ((1 / 2 : ℝ) ^ (2 * i + 1)) / (2 * i + 1)) +
        (1 / 2 : ℝ) ^ (2 * 36 + 1) / (1 - (1 / 2 : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ _ := by norm_num [Finset.sum_range_succ]

theorem target_bound : BooleanSensitivityOverDegreeExponent (1630929753571457437/1000000000000000000) := by
  refine ⟨by norm_num, 6, kushilevitz_coeff, by decide, kushilevitz_boolean, by decide, ?_⟩
  have hd : (Finset.univ.filter (fun T : Finset (Fin 6) => kushilevitz_coeff T ≠ 0)).sup Finset.card = 3 := by decide
  have hs : (Finset.univ.filter (fun i : Fin 6 => kushilevitz_coeff {i} ≠ 0)).card = 6 := by decide
  rw [hd, hs]
  change (3 : ℝ) ^ (1630929753571457437 / 1000000000000000000 : ℝ) ≤ 6
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_log (by norm_num : (0 : ℝ) < 6)]
  refine Real.exp_le_exp.mpr ?_
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  let c : ℝ := 1630929753571457437 / 1000000000000000000
  change Real.log 3 * c ≤ Real.log 2 + Real.log 3
  have hscale : 0 ≤ c - 1 := by norm_num [c]
  have hrat : (c - 1) * (1098612288668109691396 / 1000000000000000000000) ≤
      693147180559945309417 / 1000000000000000000000 := by norm_num [c]
  calc
    Real.log 3 * c = (c - 1) * Real.log 3 + Real.log 3 := by ring
    _ ≤ (c - 1) * (1098612288668109691396 / 1000000000000000000000) + Real.log 3 :=
      add_le_add (mul_le_mul_of_nonneg_left log_three_upper hscale) le_rfl
    _ ≤ Real.log 2 + Real.log 3 := add_le_add (hrat.trans log_two_lower) le_rfl


end SharpBounds
