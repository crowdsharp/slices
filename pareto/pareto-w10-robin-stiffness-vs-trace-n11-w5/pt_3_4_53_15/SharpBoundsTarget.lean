import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-robin-stiffness-vs-trace-n11-w5`): Robin boundary spring stiffness `kap` vs. discrete H¹ trace constant `tr_c`
    on an `11`-element mesh with interior diffusivity `5`. -/
def pareto_pred (kap tr_c : ℝ) : Prop :=
  0 < kap ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 11) ^ 2 ≤ tr_c * (kap * (u 0) ^ 2 + (5 : ℝ) * (∑ j ∈ Finset.range 11, (u (j + 1) - u j) ^ 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem telescopes (a m : ℕ) (u : ℕ → ℝ) :
    (∑ j ∈ Finset.range m, (u (a+j+1) - u (a+j))) = u (a+m) - u a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem one_arm (m : ℕ) (k v : ℝ) (hk : 0 < k) (D : ℕ → ℝ) :
    (v + ∑ j ∈ Finset.range m, D j)^2 ≤
      ((m : ℝ)+1/k) * (k*v^2 + ∑ j ∈ Finset.range m, (D j)^2) := by
  let f : ℕ → ℝ | 0 => v | j+1 => D j
  let g : ℕ → ℝ | 0 => 1/k | _+1 => 1
  have hg (j : ℕ) (hj : j ∈ Finset.range (m+1)) : 0 < g j := by
    cases j <;> simp [g, hk]
  have h := Finset.sq_sum_div_le_sum_sq_div (Finset.range (m+1)) f hg
  have hf : (∑ j ∈ Finset.range (m+1), f j) = v + ∑ j ∈ Finset.range m, D j := by
    rw [Finset.sum_range_succ']
    simp [f, add_comm]
  have hsum : (∑ j ∈ Finset.range (m+1), g j) = (m : ℝ)+1/k := by
    rw [Finset.sum_range_succ']
    simp [g]
  have he : (∑ j ∈ Finset.range (m+1), (f j)^2 / g j) =
      k*v^2 + ∑ j ∈ Finset.range m, (D j)^2 := by
    rw [Finset.sum_range_succ']
    simp [f, g, one_div, div_inv_eq_mul, mul_comm, add_comm]
  rw [hf, hsum, he] at h
  exact (div_le_iff₀ (by positivity)).mp h |>.trans_eq (mul_comm ..)


theorem target_point : pareto_pred (3/4) (53/15) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  have hb := one_arm 11 (3/20 : ℝ) (u 0) (by norm_num) (fun j => u (j+1)-u j)
  have ht := telescopes 0 11 u
  simp only [Nat.zero_add] at ht
  rw [ht, show u 0 + (u 11 - u 0) = u 11 by ring] at hb
  norm_num at hb
  nlinarith only [hb]

theorem lower_bound_for_any_valid_trace_constant (C : ℝ) (h : pareto_pred (3/4) C) : (53/15 : ℝ) ≤ C := by
  let u (j : ℕ) : ℝ := (4/3 : ℝ) + (j : ℝ) / 5
  have hw := h.2.2 u
  have hd (j : ℕ) : u (j+1) - u j = (1 / 5 : ℝ) := by
    dsimp [u]
    push_cast
    ring
  simp only [hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hw
  norm_num [u] at hw
  linarith only [hw]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_trace_constant
