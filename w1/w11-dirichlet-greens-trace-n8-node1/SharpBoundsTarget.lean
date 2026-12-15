import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-dirichlet-greens-trace-n8-node1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-dirichlet-greens-trace-n8-node1` — Spectral PDEs & Finite Elements · Discrete Green's Functions):
    Discrete Dirichlet Green's Diagonal Trace Constant G_8(1, 1) on [0, 8].
    Exact parallel-resistance Dirichlet Green's value k(N−k)/N = 7/8 at node 1 on [0, 8], strictly below one-sided cantilever resistance k = 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u : ℕ → ℝ,
    u 0 = 0 → u 8 = 0 →
    (u 1) ^ 2 ≤ C * (∑ j ∈ Finset.range 8, (u (j + 1) - u j) ^ 2)

theorem target_bound : target_pred (7/8) := by
  refine ⟨by norm_num, ?_⟩
  intro u h0 hN
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [h0, hN]
  have hEnergy : 0 ≤ (1 : ℝ) * (((u 2 - u 1) - (u 3 - u 2)) ^ 2 + ((u 2 - u 1) - (u 4 - u 3)) ^ 2 + ((u 2 - u 1) - (u 5 - u 4)) ^ 2 + ((u 2 - u 1) - (u 6 - u 5)) ^ 2 + ((u 2 - u 1) - (u 7 - u 6)) ^ 2 + ((u 2 - u 1) - (0 - u 7)) ^ 2 + ((u 3 - u 2) - (u 4 - u 3)) ^ 2 + ((u 3 - u 2) - (u 5 - u 4)) ^ 2 + ((u 3 - u 2) - (u 6 - u 5)) ^ 2 + ((u 3 - u 2) - (u 7 - u 6)) ^ 2 + ((u 3 - u 2) - (0 - u 7)) ^ 2 + ((u 4 - u 3) - (u 5 - u 4)) ^ 2 + ((u 4 - u 3) - (u 6 - u 5)) ^ 2 + ((u 4 - u 3) - (u 7 - u 6)) ^ 2 + ((u 4 - u 3) - (0 - u 7)) ^ 2 + ((u 5 - u 4) - (u 6 - u 5)) ^ 2 + ((u 5 - u 4) - (u 7 - u 6)) ^ 2 + ((u 5 - u 4) - (0 - u 7)) ^ 2 + ((u 6 - u 5) - (u 7 - u 6)) ^ 2 + ((u 6 - u 5) - (0 - u 7)) ^ 2 + ((u 7 - u 6) - (0 - u 7)) ^ 2) := by positivity
  linear_combination (1 / (8 : ℝ)) * hEnergy

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
