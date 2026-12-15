import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-poincare-path-resistance-b1-n19/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-poincare-path-resistance-b1-n19` — Markov Chains & Spectral Theory · Path Poincaré Constants):
    Rayleigh–Thomson Discrete Poincaré Path-Resistance Constant (Length n = 19, Conductance Slope b = 1).
    Exact Dirichlet-form Poincaré constant for a birth-death chain of length 19 with linearly growing conductances w_k = 1 + 1k: Rayleigh–Thomson effective resistance ∑ 1/(1+1k) = 275295799/77597520 vs. Diaconis–Stroock bottleneck bound n/w_min = 19. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f : ℕ → ℝ,
    f 0 = 0 →
    (f 19) ^ 2 ≤ C * (∑ k ∈ Finset.range 19, ((1 : ℝ) + (1 : ℝ) * (k : ℝ)) * (f (k + 1) - f k) ^ 2)

theorem target_bound : target_pred (275295799/77597520) := by
  refine ⟨by norm_num, ?_⟩
  intro f hzero
  let r (j : ℕ) : ℝ := 1 / (1 + 1 * (j : ℝ))
  have hr : ∀ j ∈ Finset.range 19, 0 < r j := by
    intro j _
    dsimp [r]
    positivity
  have htotal : (∑ j ∈ Finset.range 19, r j) = (275295799/77597520 : ℝ) := by
    norm_num [r, Finset.sum_range_succ]
  have hc := Finset.sq_sum_div_le_sum_sq_div (Finset.range 19)
    (fun j => f (j + 1) - f j) hr
  rw [Finset.sum_range_sub, hzero, sub_zero, htotal] at hc
  have hp : (0 : ℝ) < (275295799/77597520 : ℝ) := by norm_num
  have he := (div_le_iff₀ hp).mp hc
  simpa only [r, one_div, div_inv_eq_mul, mul_comm] using he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
