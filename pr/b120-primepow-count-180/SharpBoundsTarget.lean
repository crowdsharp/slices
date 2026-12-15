import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b120-primepow-count-180/ (exclude .lake/) -/


namespace SharpBounds

/-- Prime-Power Counting Function Π₀(180) ≥ C (Exact 55) (Exact count of prime powers up to N = 180). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter IsPrimePow (Finset.Icc 1 180)).card : ℝ)

theorem target_bound : target_pred (55) := by
  have hcount : (Finset.filter IsPrimePow (Finset.Icc (1 : ℕ) 180)).card = 55 := by
    decide +kernel
  simp only [target_pred, hcount, Nat.cast_ofNat, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
