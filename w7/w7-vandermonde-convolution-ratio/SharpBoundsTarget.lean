/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-vandermonde-convolution-ratio/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Chu–Vandermonde Convolution Ratio (∑ C(m,k)C(n,r−k) / C(m+n,r) = C = 1) (`w7-vandermonde-convolution-ratio`):
    Exact coefficient C = 1 in Vandermonde's binomial convolution identity. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 1 ∧ ∀ (m n r : ℕ), C * (Nat.choose (m + n) r : ℝ) ≤ ((Finset.range (r + 1)).sum (fun k => Nat.choose m k * Nat.choose n (r - k)) : ℝ)

theorem target_bound : target_pred 1 := by
  refine ⟨le_rfl, ?_⟩
  intro m n r
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, one_mul]
  simp only [Nat.cast_sum, Nat.cast_mul]
  exact le_rfl

#print axioms target_bound

end SharpBounds
