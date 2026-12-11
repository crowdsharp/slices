import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Kissing Number Growth Frontier: Dimension d vs. (log_2 τ_d) / d -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (d M : ℕ) (v : Fin M → Fin d → ℝ), 2 ≤ d ∧ 2 ≤ M ∧ x ≤ (d : ℝ) ∧ y ≤ Real.log (M : ℝ) / ((d : ℝ) * Real.log 2) ∧ (∀ i, (∑ k, (v i k) ^ 2) = 1) ∧ (∀ i j, i ≠ j → (∑ k, v i k * v j k) ≤ (1 : ℝ) / 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def roots : List (List ℤ) := [[-1, -1, 0, 0, 0],
   [-1, 1, 0, 0, 0],
   [1, -1, 0, 0, 0],
   [1, 1, 0, 0, 0],
   [-1, 0, -1, 0, 0],
   [-1, 0, 1, 0, 0],
   [1, 0, -1, 0, 0],
   [1, 0, 1, 0, 0],
   [-1, 0, 0, -1, 0],
   [-1, 0, 0, 1, 0],
   [1, 0, 0, -1, 0],
   [1, 0, 0, 1, 0],
   [-1, 0, 0, 0, -1],
   [-1, 0, 0, 0, 1],
   [1, 0, 0, 0, -1],
   [1, 0, 0, 0, 1],
   [0, -1, -1, 0, 0],
   [0, -1, 1, 0, 0],
   [0, 1, -1, 0, 0],
   [0, 1, 1, 0, 0],
   [0, -1, 0, -1, 0],
   [0, -1, 0, 1, 0],
   [0, 1, 0, -1, 0],
   [0, 1, 0, 1, 0],
   [0, -1, 0, 0, -1],
   [0, -1, 0, 0, 1],
   [0, 1, 0, 0, -1],
   [0, 1, 0, 0, 1],
   [0, 0, -1, -1, 0],
   [0, 0, -1, 1, 0],
   [0, 0, 1, -1, 0],
   [0, 0, 1, 1, 0],
   [0, 0, -1, 0, -1],
   [0, 0, -1, 0, 1],
   [0, 0, 1, 0, -1],
   [0, 0, 1, 0, 1],
   [0, 0, 0, -1, -1],
   [0, 0, 0, -1, 1],
   [0, 0, 0, 1, -1],
   [0, 0, 0, 1, 1]]

private def coord (i k : ℕ) : ℤ := ((roots[i]?).getD [])[k]?.getD 0

private def dot (i j : ℕ) : ℤ :=
  coord i 0 * coord j 0 + coord i 1 * coord j 1 + coord i 2 * coord j 2 +
    coord i 3 * coord j 3 + coord i 4 * coord j 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem checked :
    (List.range 40).all (fun i => decide (dot i i = 2) &&
      (List.range 40).all (fun j => (i == j) || decide (dot i j ≤ 1))) = true := rfl

private theorem rowCheck {i : ℕ} (hi : i < 40) :
    decide (dot i i = 2) = true ∧
      (List.range 40).all (fun j => (i == j) || decide (dot i j ≤ 1)) = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked i (List.mem_range.mpr hi))

private noncomputable def vector (i : Fin 40) (k : Fin 5) : ℝ :=
  (coord i k : ℝ) / Real.sqrt 2

private theorem inner (i j : Fin 40) :
    (∑ k : Fin 5, vector i k * vector j k) = (dot i j : ℝ) / 2 := by
  have hsum : (∑ k : Fin 5, coord i k * coord j k) = dot i j := by
    simp [dot, Fin.sum_univ_succ] <;> ring
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [vector, div_mul_div_comm, ← Int.cast_mul, hs]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Int.cast_sum, hsum]

theorem target_point : pareto_pred 5 (17/16 : ℝ) := by
  refine ⟨by norm_num, by norm_num, 5, 40, vector, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_⟩
  · have hp : (2 : ℝ)^85 ≤ 40^16 := by norm_num
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num only [Nat.cast_ofNat]
    apply (le_div_iff₀ (mul_pos (by norm_num) hbase)).2
    linarith
  · intro i
    simpa only [pow_two, inner, of_decide_eq_true (rowCheck i.isLt).1, Int.cast_ofNat] using
      (show (2 / 2 : ℝ) = 1 by norm_num)
  · intro i j h
    have hij : (i : ℕ) ≠ (j : ℕ) := fun he => h (Fin.ext he)
    have row := List.all_eq_true.mp (rowCheck i.isLt).2 j (List.mem_range.mpr j.isLt)
    have hd : dot i j ≤ 1 := by simpa [hij] using row
    rw [inner]
    have hcast : (dot i j : ℝ) ≤ 1 := by exact_mod_cast hd
    linarith

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
