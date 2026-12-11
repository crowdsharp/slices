/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b38-liouville-summatory-peak-le-100-lower/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Basic

namespace SharpBounds

/-- Peak Liouville Summatory Magnitude max_{1≤N≤100} |∑_{n=1}^N λ(n)| ≥ C (`max_{1 <= N <= 100} |sum_{n=1}^N (-1)^(Omega(n))| >= C  (exact peak = 10 at N = 80: L(80) = -10)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ N ≤ 100 ∧ C ≤ |(((Finset.Icc 1 N).sum (fun n => (-1 : ℝ) ^ (Nat.factorization n).sum (fun _ e => e))))|

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 10 := by
  refine ⟨80, by decide, by decide, ?_⟩
  have h : (∑ n ∈ Finset.Icc 1 80, (-1 : ℤ) ^ (Nat.factorization n).sum (fun _ e => e)) = -10 := by
    decide +kernel
  have hr : (∑ n ∈ Finset.Icc 1 80, (-1 : ℝ) ^ (Nat.factorization n).sum (fun _ e => e)) = -10 := by
    exact_mod_cast h
  rw [hr]
  norm_num

#print axioms target_bound

end SharpBounds
