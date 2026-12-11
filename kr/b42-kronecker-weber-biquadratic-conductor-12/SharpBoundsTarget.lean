import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kr/b42-kronecker-weber-biquadratic-conductor-12/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Cyclotomic Conductor m ≤ C Embedding ℚ(i, √3) (4 ∣ m, 3 ∣ m, φ(m) = 4) (`min{m >= 1 : 4 | m and 3 | m and phi(m) = 4} <= C  (24 -> sharp 12, Q(i, sqrt(3)) = Q(zeta_12))`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ 4 ∣ m ∧ 3 ∣ m ∧ Nat.totient m = 4 ∧ (m : ℝ) ≤ C

theorem target_bound : target_pred (12) := by
  exact ⟨12, by decide, by decide, by decide, by decide, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
