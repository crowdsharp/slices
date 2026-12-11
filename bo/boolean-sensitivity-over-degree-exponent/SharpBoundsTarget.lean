import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BooleanSensitivityOverDegreeExponent (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BooleanSensitivityOverDegreeExponent (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/boolean-sensitivity-over-degree-exponent/ (exclude .lake/) -/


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

private def chosen_triples : Finset (Finset (Fin 6)) :=
  {{0,1,2}, {0,1,3}, {0,2,4}, {0,3,5}, {0,4,5}, {1,2,5}, {1,3,4}, {1,4,5}, {2,3,4}, {2,3,5}}

private def kushilevitz_coeff (T : Finset (Fin 6)) : ℤ :=
  if T.card = 1 then 1 else if T.card = 2 then -1 else if T ∈ chosen_triples then 1 else 0

set_option maxRecDepth 2048 in
private theorem kushilevitz_boolean : ∀ S : Finset (Fin 6),
    (∑ T ∈ S.powerset, kushilevitz_coeff T) = 0 ∨ (∑ T ∈ S.powerset, kushilevitz_coeff T) = 1 := by decide

theorem target_bound : BooleanSensitivityOverDegreeExponent (1630929752/1000000000) := by
  refine ⟨by norm_num, 6, kushilevitz_coeff, by decide, kushilevitz_boolean, by decide, ?_⟩
  have hd : (Finset.univ.filter (fun T : Finset (Fin 6) => kushilevitz_coeff T ≠ 0)).sup Finset.card = 3 := by decide
  have hs : (Finset.univ.filter (fun i : Fin 6 => kushilevitz_coeff {i} ≠ 0)).card = 6 := by decide
  rw [hd, hs]
  norm_num only [Nat.cast_ofNat]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), ← Real.exp_log (by norm_num : (0 : ℝ) < 6)]
  refine Real.exp_le_exp.mpr ?_
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
