import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GaussLegendre3PtCenterWeightBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GaussLegendre3PtCenterWeightBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/gauss-legendre-3pt-center-weight/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Point Gauss–Legendre Midpoint Weight w₀ = 8/9 (Nodes −√(3/5), 0, +√(3/5) Integrate All Quintics) (`gauss-legendre-3pt-center-weight`):
    Exact center weight C = 8/9 of the unique 3-point degree-5 quadrature rule on [−1, 1]. -/
def GaussLegendre3PtCenterWeightBound (C : ℝ) : Prop :=
  0 < C ∧
  ∃ (x1 w1 w0 : ℝ),
    0 < x1 ∧ C ≤ w0 ∧
    (∀ k ∈ ({0, 2, 4} : Finset ℕ),
      2 * w1 * (x1 ^ k) + (if k = 0 then w0 else 0) = 2 / ((k + 1 : ℕ) : ℝ))

theorem target_bound : GaussLegendre3PtCenterWeightBound (8/9) := by
  refine ⟨by norm_num, Real.sqrt (3 / 5), 5 / 9, 8 / 9, Real.sqrt_pos.2 (by norm_num), le_rfl, ?_⟩
  have hsq : Real.sqrt (3 / 5) ^ 2 = (3 / 5 : ℝ) := Real.sq_sqrt (by norm_num)
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · norm_num
  · rw [hsq]
    norm_num
  · have hpow : Real.sqrt (3 / 5) ^ 4 = ((3 / 5 : ℝ) ^ 2) := by
      calc
        Real.sqrt (3 / 5) ^ 4 = (Real.sqrt (3 / 5) ^ 2) ^ 2 := pow_mul (Real.sqrt (3 / 5)) 2 2
        _ = _ := congrArg (fun x : ℝ => x ^ 2) hsq
    rw [hpow]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
