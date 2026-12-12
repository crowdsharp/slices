import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under yo/b68-young-ineq-p4-q43/ (exclude .lake/) -/


namespace SharpBounds

/-- Young's inequality at `p = 4, q = 4/3`: `a * b ≤ C * (a^4 / 4 + (3/4) * b^(4/3))` for `a, b ≥ 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a * b ≤ C * (a ^ 4 / 4 + (3 : ℝ) / 4 * (b ^ ((4 : ℝ) / 3)))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro a b ha hb
  have hp : (4 : ℝ).HolderConjugate (4 / 3) := Real.holderConjugate_iff.mpr (by norm_num)
  have h := Real.young_inequality_of_nonneg ha hb hp
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rw [one_mul]
  convert h using 1 <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
