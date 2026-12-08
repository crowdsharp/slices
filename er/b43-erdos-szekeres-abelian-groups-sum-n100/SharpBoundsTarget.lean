/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/er/b43-erdos-szekeres-abelian-groups-sum-n100/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Count ∑_{n=1}^{100} a(n) ≤ C of Non-Isomorphic Finite Abelian Groups of Order ≤ 100 (`sum_{n=1..100} a(n) <= C  (230 -> sharp 185, vs asymptotic prod_{k>=2} zeta(k) * 100 = 229.49)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 100).sum (fun n => (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).prod (fun p => if p ^ 6 ∣ n then 11 else if p ^ 5 ∣ n then 7 else if p ^ 4 ∣ n then 5 else if p ^ 3 ∣ n then 3 else if p ^ 2 ∣ n then 2 else 1)))) : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4000 in
theorem count_exact : (((Finset.Icc 1 100).sum (fun n => (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).prod (fun p => if p ^ 6 ∣ n then 11 else if p ^ 5 ∣ n then 7 else if p ^ 4 ∣ n then 5 else if p ^ 3 ∣ n then 3 else if p ^ 2 ∣ n then 2 else 1)))) : ℕ) = 185 := by decide +kernel

theorem target_bound : target_pred 185 := by
  unfold target_pred
  rw [count_exact]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound
