import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hi/b66-hilbert-poly-p2-quadrics/ (exclude .lake/) -/


namespace SharpBounds

/-- Hilbert polynomial of `ℙ²`: `choose (d + 2) 2 ≥ C * (d + 1) * (d + 2)` for all `d : ℕ` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, C * (((d : ℝ) + 1) * ((d : ℝ) + 2)) ≤ (Nat.choose (d + 2) 2 : ℝ)

theorem target_bound : target_pred (1/2) := by
  intro d
  have h := Nat.add_one_mul_choose_eq (d + 1) 1
  rw [Nat.choose_one_right] at h
  have hc := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at hc
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
