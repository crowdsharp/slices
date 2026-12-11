import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ka/b74-kantorovich-inequality-kappa4/ (exclude .lake/) -/


namespace SharpBounds

/-- Kantorovich inequality constant at `M/m = 4`: `(M + m)^2 / (4 * M * m) ≤ C` (`25/16`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m M : ℝ, 0 < m → M = 4 * m → (M + m) ^ 2 / (4 * M * m) ≤ C

theorem target_bound : target_pred (25/16) := by
  intro m M hm h
  subst M
  apply le_of_eq
  field_simp [hm.ne']
  <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
