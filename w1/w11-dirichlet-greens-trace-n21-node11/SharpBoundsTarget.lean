import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-dirichlet-greens-trace-n21-node11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-dirichlet-greens-trace-n21-node11` — Spectral PDEs & Finite Elements · Discrete Green's Functions):
    Discrete Dirichlet Green's Diagonal Trace Constant G_21(11, 11) on [0, 21].
    Exact parallel-resistance Dirichlet Green's value k(N−k)/N = 110/21 at node 11 on [0, 21], strictly below one-sided cantilever resistance k = 11. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u : ℕ → ℝ,
    u 0 = 0 → u 21 = 0 →
    (u 11) ^ 2 ≤ C * (∑ j ∈ Finset.range 21, (u (j + 1) - u j) ^ 2)

theorem target_bound : target_pred (110/21) := by
  refine ⟨by norm_num, ?_⟩
  intro u h0 hN
  let d (j : ℕ) : ℝ := u (j+1)-u j
  have hL := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 11) (fun _ : ℕ => (1 : ℝ)) d
  simp only [d, one_mul, one_pow, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at hL
  have hR := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 11 21) (fun _ : ℕ => (1 : ℝ)) d
  simp only [d, one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hR
  rw [Finset.sum_Ico_sub u (by decide : 11 ≤ 21)] at hR
  norm_num only [h0, hN, sub_zero, zero_sub, neg_pow, even_two, Even.neg_pow,
    Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one] at hL hR
  change (u 11)^2 ≤ (110/21 : ℝ)*(∑ j ∈ Finset.range 21, (d j)^2)
  rw [← Finset.sum_range_add_sum_Ico (fun j => (d j)^2) (by decide : 11 ≤ 21)]
  dsimp only [d]
  nlinarith only [hL,hR]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
