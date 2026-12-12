import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Fin.VecNotation

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under di/b53-dirichlet-2d-simultaneous/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2D Simultaneous Dirichlet Approximation:
    for all `α, β : ℝ` and `Q ≥ 1`, there exist `1 ≤ q ≤ Q²` and `p1, p2 : ℤ` with
    `|q α - p1| ≤ C / Q` and `|q β - p2| ≤ C / Q` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (α β : ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (q : ℕ) (p1 p2 : ℤ), 1 ≤ q ∧ q ≤ Q ^ 2 ∧
      |(q : ℝ) * α - (p1 : ℝ)| ≤ C / (Q : ℝ) ∧
      |(q : ℝ) * β - (p2 : ℝ)| ≤ C / (Q : ℝ)

theorem target_bound : target_pred (1) := by
  intro α β Q hQ
  obtain ⟨p,q,hq,hqQ,h⟩ := Real.exists_pi_nat_abs_mul_sub_lt ![α, β]
    (show 0 < Q by omega)
  exact ⟨q,p 0,p 1,hq,hqQ,(h 0).le,(h 1).le⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
