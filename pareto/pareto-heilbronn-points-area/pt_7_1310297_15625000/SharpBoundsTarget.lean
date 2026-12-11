import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Heilbronn Triangle Frontier: Points n vs. Min Triangle Area Δ(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ) (P : Fin n → ℝ × ℝ), 3 ≤ n ∧ x ≤ (n : ℝ) ∧ (∀ i, (P i).1 ∈ Set.Icc 0 1 ∧ (P i).2 ∈ Set.Icc 0 1) ∧ ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → 2 * y ≤ |((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P k).1 - (P i).1) * ((P j).2 - (P i).2)|

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

/-- Rational approximations to the seven-point coordinates in Table 8 of arXiv:2603.11107v3. -/
private def grid : Fin 7 → ℤ × ℤ := ![(0, 1351913615), (7127422624, 0), (10000000000, 1808272922), (10000000000, 10000000000), (0, 10000000000), (1939365665, 4925871474), (7127422624, 5838590090)]

private def determinant (i j k : Fin 7) : ℤ :=
  ((grid j).1 - (grid i).1)*((grid k).2 - (grid i).2) -
  ((grid k).1 - (grid i).1)*((grid j).2 - (grid i).2)

private theorem grid_bounds : ∀ i, 0 ≤ (grid i).1 ∧ (grid i).1 ≤ 10000000000 ∧
    0 ≤ (grid i).2 ∧ (grid i).2 ≤ 10000000000 := by decide

private theorem grid_area : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
    16771801795880971141 ≤ |determinant i j k| := by decide

theorem target_point : pareto_pred (7) (1310297/15625000) := by
  let P (i : Fin 7) : ℝ × ℝ := (((grid i).1:ℝ)/10000000000, ((grid i).2:ℝ)/10000000000)
  refine ⟨by norm_num, by norm_num, 7, P, by decide, by norm_num, ?_, ?_⟩
  · intro i
    obtain ⟨ha,hb,hc,hd⟩ := grid_bounds i
    exact ⟨⟨div_nonneg (by exact_mod_cast ha) (by norm_num),
        (div_le_iff₀ (by norm_num)).mpr (by simpa using (show ((grid i).1:ℝ) ≤ 10000000000 by exact_mod_cast hb))⟩,
      ⟨div_nonneg (by exact_mod_cast hc) (by norm_num),
        (div_le_iff₀ (by norm_num)).mpr (by simpa using (show ((grid i).2:ℝ) ≤ 10000000000 by exact_mod_cast hd))⟩⟩
  · intro i j k hij hik hjk
    have h := grid_area i j k hij hik hjk
    have h' : (16771801795880971141 : ℝ) ≤ |(determinant i j k : ℝ)| := by exact_mod_cast h
    have he : ((P j).1-(P i).1)*((P k).2-(P i).2) -
        ((P k).1-(P i).1)*((P j).2-(P i).2) = (determinant i j k : ℝ)/(10000000000:ℝ)^2 := by
      simp only [P, determinant, Int.cast_sub, Int.cast_mul]
      ring
    rw [he, abs_div, abs_of_nonneg (by positivity : 0 ≤ (10000000000:ℝ)^2)]
    apply (le_div_iff₀ (by positivity)).mpr
    exact le_trans (by norm_num) h'

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
