import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under di/b53-dirichlet-approx-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Dirichlet's Approximation Theorem:
    for all `α : ℝ` and `Q ≥ 1`, there exist `1 ≤ q ≤ Q` and `p : ℤ` with `|q α - p| ≤ C / Q` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (α : ℝ) (Q : ℕ), 1 ≤ Q →
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ Q ∧ |(q : ℝ) * α - (p : ℝ)| ≤ C / (Q : ℝ)

theorem target_bound : target_pred (1) := by
  intro α Q hQ
  obtain ⟨p,j,hj,hjQ,h⟩ := Real.exists_int_int_abs_mul_sub_le α
    (show 0 < Q by omega)
  have hq : 0 < (Q:ℝ) := by positivity
  refine ⟨j.toNat,p,?_,?_,?_⟩
  · omega
  · omega
  · have hcast : (j.toNat:ℝ) = (j:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hj.le
    rw [hcast]
    exact h.trans (one_div_le_one_div_of_le hq (by exact le_add_of_nonneg_right zero_le_one))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
