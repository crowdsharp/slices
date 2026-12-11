import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-zeta-even-odd-values`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Riemann Zeta Special Values: s vs. ζ(s) - 1 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (s : ℕ), 2 ≤ s ∧ x ≤ (s : ℝ) ∧ (∑' n : ℕ, (1 : ℝ) / (((n + 2 : ℕ) : ℝ) ^ s)) ≤ y

theorem target_point : pareto_pred (32) (1/1073741824) := by
  refine ⟨by norm_num, by norm_num, 32, by decide, by norm_num, ?_⟩
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro m
  have h2 : (∑ i ∈ Finset.range m, (1 : ℝ) / (((i + 2 : ℕ) : ℝ) ^ 2)) ≤ 1 := by
    let F (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
    calc
      _ ≤ ∑ i ∈ Finset.range m, (F (i + 1) - F i) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have h1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
        have h2 : (0 : ℝ) < (i : ℝ) + 2 := by linarith
        have h3 : (i : ℝ) + 1 + 1 = (i : ℝ) + 2 := by ring
        rw [h3]
        field_simp
        nlinarith
      _ = F m - F 0 := Finset.sum_range_sub F m
      _ ≤ 1 := by
        have h : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
        norm_num [F]
        linarith
  calc
    _ ≤ ∑ i ∈ Finset.range m, ((1 : ℝ) / 1073741824) *
        (1 / (((i + 2 : ℕ) : ℝ) ^ 2)) := by
      apply Finset.sum_le_sum
      intro i _
      let x : ℝ := ((i + 2 : ℕ) : ℝ)
      have hx : (2 : ℝ) ≤ x := by
        dsimp only [x]
        exact_mod_cast (show 2 ≤ i + 2 by omega)
      have xpos : 0 < x := by linarith
      have hp : (1073741824 : ℝ) ≤ x ^ 30 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx (30 : ℕ)
        norm_num at h
        exact h
      change 1 / x ^ (32 : ℕ) ≤ (1 / 1073741824) * (1 / x ^ (2 : ℕ))
      rw [div_mul_div_comm, one_mul]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      rw [show (32 : ℕ) = 30 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = ((1 : ℝ) / 1073741824) * ∑ i ∈ Finset.range m,
        1 / (((i + 2 : ℕ) : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 1073741824)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
