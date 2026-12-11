import Mathlib.NumberTheory.FLT.Four
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24BealFltN4DescentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24BealFltN4DescentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b24-beal-flt-n4-descent/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Fermat's right-triangle theorem — `x⁴ + y⁴ = z²` has no
    positive integer solutions (`C = 0` solutions). -/
def B24BealFltN4DescentBound (C : ℝ) : Prop :=
  C = 0 ∧ ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z → x ^ 4 + y ^ 4 ≠ z ^ 2

theorem target_bound : B24BealFltN4DescentBound (0) := by
  refine ⟨rfl, ?_⟩
  intro x y z hx hy _ h
  have hx' : (x:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hy' : (y:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hy)
  exact not_fermat_42 (c := (z:ℤ)) hx' hy' (by exact_mod_cast h)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
