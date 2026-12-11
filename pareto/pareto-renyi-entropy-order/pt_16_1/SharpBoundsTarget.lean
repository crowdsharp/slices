import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Rényi Entropy Hierarchy: Order α vs. Normalized Entropy H_α / log n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ ∀ (n : ℕ) (p : Fin n → ℝ), 1 ≤ n → (∀ i, 0 < p i) → (∑ i, p i) = 1 → (1 / (1 - (x + 1))) * Real.log (∑ i, (p i) ^ (x + 1)) ≤ y * (-(∑ i, p i * Real.log (p i)))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (16 : ℝ) (1 : ℝ) := by
  refine ⟨by norm_num,le_rfl,?_⟩
  intro n p hn hp hmass
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := p) (p := fun i => (p i)^(16 : ℝ))
    (fun i _ => (hp i).le) hmass
    (fun i _ => Real.rpow_pos_of_pos (hp i) _)
  have hmul (i : Fin n) : p i * p i ^ (16:ℝ) = p i ^ ((16:ℝ)+1) := by
    rw [Real.rpow_add (hp i), Real.rpow_one, mul_comm]
  have hlog (i : Fin n) : p i * Real.log (p i ^ (16:ℝ)) = (16:ℝ)*(p i*Real.log (p i)) := by
    rw [Real.log_rpow (hp i)]
    ring
  simp_rw [smul_eq_mul, hlog, hmul, ← Finset.mul_sum] at hJ
  have hform : (1 / (1 - ((16 : ℝ) + 1))) =
      -(1/16 : ℝ) := by norm_num
  rw [hform, one_mul]
  calc
    _ ≤ -(1/16:ℝ) * (16 * ∑ i, p i * Real.log (p i)) :=
      mul_le_mul_of_nonpos_left hJ (by norm_num)
    _ = _ := by ring

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
