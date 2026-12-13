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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-sieve-euler-prod-k1-z13/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-sieve-euler-prod-k1-z13` — Sieve Theory · Prewheeled Euler Products):
    Prewheeled 1-Tuple Prime Sieve Euler Product W_1(13) Over Primes 2 ≤ p ≤ 13.
    Exact prewheeled 1-tuple sieve density ∏_{2≤p≤13} (1 − 1/p) = 192/1001 (≈ 0.191808), sharpening the prior-prime cutoff W_1(12). -/
def target_pred (C : ℝ) : Prop :=
  (∏ p ∈ (Finset.Icc 2 13).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) ≤ C

theorem target_bound : target_pred (192/1001) := by
  unfold target_pred
  have hprimes : (Finset.Icc 2 13).filter Nat.Prime = {2, 3, 5, 7, 11, 13} := by decide +kernel
  rw [hprimes]
  norm_num [Finset.prod_insert, Finset.prod_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
