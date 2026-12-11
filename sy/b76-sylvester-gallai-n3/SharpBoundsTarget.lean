import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sy/b76-sylvester-gallai-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimum ordinary lines for `n = 3` non-collinear points (`C(3, 2) = 3 ≥ C`; general floor `1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → C ≤ ((Nat.choose 3 2 / 3 : ℕ) : ℝ)

theorem target_bound : target_pred (1) := by
  intro _ _
  have h : (1:ℕ) ≤ Nat.choose 3 2/3 := by decide
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
