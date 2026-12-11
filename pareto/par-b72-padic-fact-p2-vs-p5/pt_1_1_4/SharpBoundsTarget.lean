import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Legendre p-Adic Factorial Slope Frontier: v₂(n!)/n (c₁) vs. v₅(n!)/n (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ n : ℕ, 1 ≤ n →
    (padicValNat 2 (Nat.factorial n) : ℝ) ≤ c1 * (n : ℝ) ∧
    (padicValNat 5 (Nat.factorial n) : ℝ) ≤ c2 * (n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (1) (1/4) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n hn
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : 1 * padicValNat 2 n.factorial < n := by
    rw [Nat.padicValNat_def]
    exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero 2 (Nat.ne_of_gt hn)
  have h5 : 4 * padicValNat 5 n.factorial < n := by
    rw [Nat.padicValNat_def]
    exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero 5 (Nat.ne_of_gt hn)
  have h2R : (1:ℝ) * (padicValNat 2 n.factorial : ℝ) < n := by exact_mod_cast h2
  have h5R : (4:ℝ) * (padicValNat 5 n.factorial : ℝ) < n := by exact_mod_cast h5
  exact ⟨by linarith, by linarith⟩

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
