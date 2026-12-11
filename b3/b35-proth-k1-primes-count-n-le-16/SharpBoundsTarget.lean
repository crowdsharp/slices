import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b35-proth-k1-primes-count-n-le-16/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Count of Exponents 1 ≤ n ≤ 16 for Which the k = 1 Proth Number 2^n + 1 Is Prime (`#{1 <= n <= 16 : Prime (2^n + 1)} = C = 5  (n in {1, 2, 4, 8, 16})`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 16).filter (fun n => Nat.Prime (2 ^ n + 1))).card : ℝ) = C

theorem target_bound : target_pred (5) := by
  unfold target_pred
  classical
  have h : ((Finset.Icc 1 16).filter (fun n => Nat.Prime (2^n+1))) =
      ({1,2,4,8,16} : Finset ℕ) := by
    ext n
    by_cases hn : n ≤ 16
    · interval_cases n <;> norm_num [Finset.mem_Icc,Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton]
    · simp only [Finset.mem_Icc,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
      omega
  rw [h,show ({1,2,4,8,16}:Finset ℕ).card = 5 by decide]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
