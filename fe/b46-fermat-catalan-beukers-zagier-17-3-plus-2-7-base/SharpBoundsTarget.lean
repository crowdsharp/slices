import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b46-fermat-catalan-beukers-zagier-17-3-plus-2-7-base/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Odd Base x ≤ C Among the 5 Large Zagier–Beukers Hyperbolic Fermat–Catalan Solutions (17³ + 2⁷ = 71²) (`min{x >= 10 odd : exists y, z >= 2, p,q,r >= 2, 1/p+1/q+1/r < 1, gcd(x,y)=1, x^p + y^q = z^r} <= C  (43 -> 17)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x ∈ Finset.Icc 10 50, x % 2 = 1 ∧ (∃ y ∈ Finset.Icc 2 10, ∃ z ∈ Finset.Icc 50 100, Nat.gcd x y = 1 ∧ x ^ 3 + y ^ 7 = z ^ 2) ∧ ((x : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (17) := by
  refine ⟨17, by decide, by decide, ⟨2, by decide, 71, by decide, by decide, by decide⟩, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
