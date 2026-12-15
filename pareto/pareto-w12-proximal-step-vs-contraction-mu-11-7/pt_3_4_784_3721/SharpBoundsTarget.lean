import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-proximal-step-vs-contraction-mu-11-7`): Proximal step size `gamma` (smaller requires milder implicit subproblem conditioning)
    vs. squared resolvent contraction factor `rho_c` (smaller converges faster) at monotonicity μ = `11/7`. -/
def pareto_pred (gamma rho_c : ℝ) : Prop :=
  0 < gamma ∧ 0 < rho_c ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((11 : ℝ) / (7 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ rho_c * (∑ i : Fin d, ((u i + gamma * gu i) - (v i + gamma * gv i)) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (3/4 : ℝ) (784/3721 : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d u v gu gv h
  let a (i : Fin d) := u i - v i
  let b (i : Fin d) := gu i - gv i
  change (11/7 : ℝ) * (∑ i, a i ^ 2) ≤ ∑ i, b i * a i at h
  have expand :
      (∑ i : Fin d, ((u i + (3/4 : ℝ) * gu i) - (v i + (3/4 : ℝ) * gv i)) ^ 2) =
        (1 + (3/4 : ℝ) * (11/7 : ℝ)) ^ 2 * (∑ i, a i ^ 2) +
        (2 * (3/4 : ℝ) * (1 + (3/4 : ℝ) * (11/7 : ℝ))) *
          ((∑ i, b i * a i) - (11/7 : ℝ) * (∑ i, a i ^ 2)) +
        (3/4 : ℝ) ^ 2 * (∑ i, (b i - (11/7 : ℝ) * a i) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [a, b]
    ring
  have remainder : 0 ≤ ∑ i : Fin d, (b i - (11/7 : ℝ) * a i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  change (∑ i, a i ^ 2) ≤ _
  rw [expand]
  linarith only [h, remainder]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
