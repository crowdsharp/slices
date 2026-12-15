import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-sieve-euler-prod-k1-z41/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-sieve-euler-prod-k1-z41` — Sieve Theory · Prewheeled Euler Products):
    Prewheeled 1-Tuple Prime Sieve Euler Product W_1(41) Over Primes 2 ≤ p ≤ 41.
    Exact prewheeled 1-tuple sieve density ∏_{2≤p≤41} (1 − 1/p) = 19110297600/131710070791 (≈ 0.145094), sharpening the prior-prime cutoff W_1(40). -/
def target_pred (C : ℝ) : Prop :=
  (∏ p ∈ (Finset.Icc 2 41).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) ≤ C

theorem target_bound : target_pred (19110297600/131710070791) := by
  unfold target_pred
  have hprimes : (Finset.Icc 2 41).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} := by decide +kernel
  rw [hprimes]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
