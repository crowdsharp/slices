import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ag/b39-agoh-giuga-power-sum-hits-le-100-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Integers 2 ≤ n ≤ 100 Satisfying Giuga's Congruence ∑_{a=1}^{n−1} a^{n−1} ≡ −1 (mod n): ≤ C (`|{2 <= n <= 100 : (sum_{a=1}^{n-1} a^(n-1) + 1) % n = 0}| <= C  (exact count = pi(100) = 25 primes)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 2 100).filter (fun n => (((Finset.Icc 1 (n - 1)).sum (fun a => a ^ (n - 1) % n)) + 1) % n = 0)).card : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (25) := by
  have hcount : ((Finset.Icc 2 100).filter (fun n : ℕ =>
      (((Finset.Icc 1 (n - 1)).sum (fun a => a ^ (n - 1) % n)) + 1) % n = 0)).card = 25 := by
    decide +kernel
  unfold target_pred
  rw [hcount]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
