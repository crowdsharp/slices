import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-friedrichs-robin-mesh-n18-kap-3-2` — Numerical PDEs · Robin-Boundary Friedrichs Constants):
    Discrete Friedrichs–Robin Trace Constant on 18-Cell Mesh (Robin Stiffness κ₀ = 3/2).
    Exact discrete Robin-boundary trace constant 1/κ₀ + N = 56/3 on an 18-element mesh with boundary penalty κ₀ = 3/2, halving the Cauchy split 2(1/κ₀ + N) = 112/3. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u : ℕ → ℝ,
    (u 18) ^ 2 ≤ C * (((3 : ℝ) / (2 : ℝ)) * (u 0) ^ 2 + (∑ j ∈ Finset.range 18, (u (j + 1) - u j) ^ 2))

end SharpBounds

namespace SharpBounds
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

theorem target_bound : target_pred (56/3 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro u
  have h := one_arm 18 (3 / 2 : ℝ) (u 0) (by norm_num) (fun j => u (j+1) - u j)
  have ht := telescopes 0 18 u
  simp only [Nat.zero_add] at ht
  rw [ht, show u 0 + (u 18 - u 0) = u 18 by ring] at h
  norm_num at h
  exact h

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (56/3 : ℝ) ≤ C := by
  let u (j : ℕ) : ℝ := 2 / 3 + (j : ℝ)
  have hd (j : ℕ) : u (j+1) - u j = 1 := by
    simp only [u, Nat.cast_succ]
    ring
  have hw := h.2 u
  simp only [hd, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hw
  norm_num [u] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
