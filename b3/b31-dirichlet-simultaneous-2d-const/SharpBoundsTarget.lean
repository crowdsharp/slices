import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Fin.VecNotation

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b31-dirichlet-simultaneous-2d-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet 2D simultaneous approximation constant `C` (`C = 1` exact via pigeonhole). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (α β : ℝ) (N : ℕ), 1 ≤ N →
    ∃ (q : ℕ) (p₁ p₂ : ℤ), 1 ≤ q ∧ q ≤ N ^ 2 ∧
      |(q : ℝ) * α - (p₁ : ℝ)| ≤ C / (N : ℝ) ∧
      |(q : ℝ) * β - (p₂ : ℝ)| ≤ C / (N : ℝ)

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro α β N hN
  let x : Fin 2 → ℝ := ![α,β]
  obtain ⟨j,q,hq,hqN,h⟩ := Real.exists_pi_nat_abs_mul_sub_lt x (by omega : 0 < N)
  refine ⟨q,j 0,j 1,by omega,hqN,?_,?_⟩
  · exact (h 0).le
  · exact (h 1).le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
