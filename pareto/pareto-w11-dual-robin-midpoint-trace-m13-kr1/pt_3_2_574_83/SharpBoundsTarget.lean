import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m13-kr1`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 26]` with right stiffness `1`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 13) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (1 : ℝ) * (u 26) ^ 2 + (∑ j ∈ Finset.range 26, (u (j + 1) - u j) ^ 2))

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

theorem two_ended_robin_bound (m : ℕ) (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (u : ℕ → ℝ) :
    let L : ℝ := (m : ℝ)+1/k
    let R : ℝ := (m : ℝ)+1/t
    (u m)^2 ≤ (L*R/(L+R)) *
      (k*(u 0)^2 + t*(u (m+m))^2 + ∑ j ∈ Finset.range (m+m), (u (j+1)-u j)^2) := by
  let L : ℝ := (m : ℝ)+1/k
  let R : ℝ := (m : ℝ)+1/t
  let El := k*(u 0)^2 + ∑ j ∈ Finset.range m, (u (j+1)-u j)^2
  let Er := t*(u (m+m))^2 + ∑ j ∈ Finset.range m, (u (m+j+1)-u (m+j))^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hleft := one_arm m k (u 0) hk (fun j => u (j+1)-u j)
  have htel := telescopes 0 m u
  simp only [Nat.zero_add] at htel
  rw [htel, show u 0 + (u m - u 0) = u m by ring] at hleft
  have hright := one_arm m t (u (m+m)) ht (fun j => -(u (m+j+1)-u (m+j)))
  simp only [Finset.sum_neg_distrib, neg_sq] at hright
  rw [telescopes m m u, show u (m+m) + -(u (m+m)-u m) = u m by ring] at hright
  have hl : (u m)^2 / L ≤ El := (div_le_iff₀ hL).2 (by simpa only [mul_comm] using hleft)
  have hr : (u m)^2 / R ≤ Er := (div_le_iff₀ hR).2 (by rw [mul_comm Er]; exact hright)
  have hcoef : 0 ≤ L*R/(L+R) := by positivity
  calc
    (u m)^2 = (L*R/(L+R)) * ((u m)^2/L + (u m)^2/R) := by
      field_simp [hL.ne', hR.ne', (add_pos hL hR).ne'] <;> ring
    _ ≤ (L*R/(L+R)) * (El+Er) := mul_le_mul_of_nonneg_left (add_le_add hl hr) hcoef
    _ = _ := by
      simp only [El, Er, Finset.sum_range_add]
      ring

theorem target_point : pareto_pred (3/2) (574/83) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  have h := two_ended_robin_bound 13 (3/2 : ℝ) 1 (by norm_num) (by norm_num) u
  norm_num at h
  simpa only [one_mul] using h

theorem lower_bound_for_any_valid_trace_constant (C : ℝ)
    (h : pareto_pred (3/2) C) : (574/83 : ℝ) ≤ C := by
  let u (n : ℕ) : ℝ :=
    if n ≤ 13 then (1 + (3/2 : ℝ) * n)/(1 + (3/2 : ℝ) * 13)
    else (1 + (1 : ℝ) * ((26 - n : ℕ) : ℝ))/(1 + 1 * 13)
  have hw := h.2.2 u
  norm_num [u, Finset.sum_range_succ] at hw
  linarith only [hw]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_trace_constant
