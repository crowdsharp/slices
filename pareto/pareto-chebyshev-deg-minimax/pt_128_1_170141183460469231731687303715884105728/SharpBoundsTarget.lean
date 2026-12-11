import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Chebyshev Monic Degree d vs. Uniform Deviation 2^(1-d) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ ∃ (d : ℕ) (c : Fin d → ℝ), 1 ≤ d ∧ x ≤ (d : ℝ) ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, |t ^ d + ∑ k : Fin d, c k * t ^ k.1| ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

open Polynomial Polynomial.Chebyshev

theorem target_point : pareto_pred (128) (1 / 170141183460469231731687303715884105728) := by
  let P := Polynomial.C (1 / 170141183460469231731687303715884105728 : ℝ) * Polynomial.Chebyshev.T ℝ 128
  have hdeg : (Polynomial.Chebyshev.T ℝ 128).natDegree = 128 := by simp
  have hcoeff : (Polynomial.Chebyshev.T ℝ 128).coeff 128 = (170141183460469231731687303715884105728 : ℝ) := by
    calc
      _ = (Polynomial.Chebyshev.T ℝ 128).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hdeg]
      _ = _ := by norm_num [Polynomial.Chebyshev.leadingCoeff_T]
  have hLead : P.coeff 128 = 1 := by
    change (Polynomial.C (1 / 170141183460469231731687303715884105728 : ℝ) * Polynomial.Chebyshev.T ℝ 128).coeff 128 = 1
    rw [Polynomial.coeff_C_mul, hcoeff]
    norm_num
  have hPdeg : P.natDegree < 128 + 1 := by
    have h := Polynomial.natDegree_mul_le (p := Polynomial.C (1 / 170141183460469231731687303715884105728 : ℝ))
      (q := Polynomial.Chebyshev.T ℝ 128)
    exact Nat.lt_succ_of_le (by simpa [P, hdeg] using h)
  refine ⟨by norm_num, by norm_num, 128, (fun k => P.coeff k.val), by decide, le_rfl, ?_⟩
  intro t ht
  have he := Polynomial.eval_eq_sum_range' (p := P) hPdeg t
  rw [Finset.sum_range_succ, hLead, one_mul, ← Fin.sum_univ_eq_sum_range] at he
  change |t ^ 128 + ∑ k : Fin 128, P.coeff k * t ^ k.val| ≤ _
  rw [add_comm, ← he]
  have ha := Polynomial.Chebyshev.abs_eval_T_real_le_one (n := (128 : ℤ)) (abs_le.mpr ht)
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, abs_mul]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 170141183460469231731687303715884105728)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 1 / 170141183460469231731687303715884105728)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
