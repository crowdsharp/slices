import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-proximal-step-vs-contraction-mu-18-5`): Proximal step size `gamma` (smaller requires milder implicit subproblem conditioning)
    vs. squared resolvent contraction factor `rho_c` (smaller converges faster) at monotonicity μ = `18/5`. -/
def pareto_pred (gamma rho_c : ℝ) : Prop :=
  0 < gamma ∧ 0 < rho_c ∧ ∀ (d : ℕ) (u v gu gv : Fin d → ℝ),
    ((18 : ℝ) / (5 : ℝ)) * (∑ i : Fin d, (u i - v i) ^ 2) ≤ (∑ i : Fin d, (gu i - gv i) * (u i - v i)) →
    (∑ i : Fin d, (u i - v i) ^ 2) ≤ rho_c * (∑ i : Fin d, ((u i + gamma * gu i) - (v i + gamma * gv i)) ^ 2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem squared_resolvent {d : ℕ} {g : ℝ} (hg : 0 ≤ g) (u v gu gv : Fin d → ℝ)
    (h : g * (∑ i, (u i - v i)^2) ≤ ∑ i, (gu i - gv i) * (u i - v i)) :
    (∑ i, (u i - v i)^2) ≤ 1 / (1+g)^2 * (∑ i, ((u i + gu i) - (v i + gv i))^2) := by
  let a (i : Fin d) := u i - v i
  let b (i : Fin d) := gu i - gv i
  change g * (∑ i, a i^2) ≤ ∑ i, b i * a i at h
  have he :
      (∑ i : Fin d, ((u i + gu i) - (v i + gv i))^2) =
        (1+g)^2 * (∑ i, a i^2) +
        (2*(1+g)) * ((∑ i, b i * a i) - g * (∑ i, a i^2)) +
        (∑ i, (b i - g*a i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a, b]
    ring
  have hcross := mul_nonneg (show 0 ≤ 2*(1+g) by positivity) (sub_nonneg.mpr h)
  have hrest : 0 ≤ ∑ i : Fin d, (b i - g*a i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have ht : (1+g)^2 * (∑ i, a i^2) ≤
      (∑ i : Fin d, ((u i + gu i) - (v i + gv i))^2) := by
    rw [he]
    linarith only [hcross,hrest]
  have hp : 0 < (1+g)^2 := by positivity
  change (∑ i, a i^2) ≤ 1 / (1+g)^2 * _
  rw [div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ hp).2 (by simpa only [mul_comm] using ht)

theorem target_point : pareto_pred (3/4) (100/1369) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro d u v gu gv h
  have hm : (27/10 : ℝ) * (∑ i, (u i - v i)^2) ≤
      ∑ i, ((3/4 : ℝ) * gu i - (3/4 : ℝ) * gv i) * (u i - v i) := by
    have weighted := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3/4)
    convert weighted using 1
    · ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hb := squared_resolvent (g := (27/10 : ℝ)) (by norm_num) u v
    (fun i => (3/4 : ℝ) * gu i) (fun i => (3/4 : ℝ) * gv i) hm
  norm_num at hb ⊢
  exact hb

theorem lower_bound_for_any_valid_contraction (C : ℝ) (h : pareto_pred (3/4) C) : (100/1369 : ℝ) ≤ C := by
  have hv := h.2.2 1 (fun _ => 1) (fun _ => 0) (fun _ => (18 / 5 : ℝ)) (fun _ => 0) (by
    norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at hv
  linarith only [hv]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_contraction
