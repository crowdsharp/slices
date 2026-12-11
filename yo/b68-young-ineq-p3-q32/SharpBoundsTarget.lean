import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under yo/b68-young-ineq-p3-q32/ (exclude .lake/) -/


namespace SharpBounds

/-- Young's inequality at `p = 3, q = 3/2`: `a * b ≤ C * (a^3 / 3 + (2/3) * b^(3/2))` for `a, b ≥ 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a * b ≤ C * (a ^ 3 / 3 + (2 : ℝ) / 3 * (b ^ ((3 : ℝ) / 2)))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, fun a b ha hb => ?_⟩
  have hc : Real.HolderConjugate 3 (3/2) := by rw [Real.holderConjugate_iff]; norm_num
  have h := Real.young_inequality_of_nonneg ha hb hc
  have hcube : a ^ (3 : ℝ) = a ^ (3 : ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast a 3
  rw [hcube, div_eq_inv_mul (b ^ (3/2 : ℝ)), show ((3/2 : ℝ)⁻¹) = 2/3 by norm_num] at h
  simpa only [one_mul] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
