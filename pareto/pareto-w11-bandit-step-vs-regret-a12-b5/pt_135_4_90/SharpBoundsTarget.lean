import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-bandit-step-vs-regret-a12-b5`): Learning-rate aggressiveness `eta` (minimize step size for stability)
    vs. total exploration-plus-variance regret bound `reg_c` (minimize regret) in `12/eta + 5 * eta ≤ reg_c`? -/
-- Monotone Pareto trade-off: variance budget `v_cap` (maximize tolerated variance) vs regret ceiling `reg_c` (minimize)!
def pareto_pred (v_cap reg_c : ℝ) : Prop :=
  0 < v_cap ∧ 0 < reg_c ∧ ∃ η : ℝ,
    0 < η ∧ ∀ v : ℝ, 0 ≤ v → v ≤ v_cap → ((12 : ℝ) / η + (5 : ℝ) * v * η) ≤ reg_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (135/4) (90) := by
  refine ⟨by norm_num, by norm_num, (4/15 : ℝ), by norm_num, ?_⟩
  intro v _ hv
  nlinarith only [hv]

theorem lower_bound_for_any_valid_regret (C : ℝ) (h : pareto_pred (135/4) C) : (90 : ℝ) ≤ C := by
  obtain ⟨_, _, η, hη, hbound⟩ := h
  have hv := hbound (135/4 : ℝ) (by norm_num) le_rfl
  have hm := (div_le_iff₀ hη).mp (le_sub_iff_add_le.mpr hv)
  apply le_of_mul_le_mul_right _ hη
  nlinarith only [hm, sq_nonneg (η - (4/15 : ℝ))]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_regret
