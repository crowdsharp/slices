module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/av/b35-average-distinct-prime-factors-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Empirical Mean (1/100) ∑_{n=1}^{100} ω(n) = C of Distinct Prime Factors on [1, 100] (`(1 / 100) * sum_{n=1}^{100} omega(n) = C = 171/100`). -/
def target_pred (C : ℝ) : Prop :=
  ((Finset.Icc 1 100).sum (fun n => (n.primeFactors.card : ℝ))) / 100 = C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (171 / 100) := by
  unfold target_pred
  rw [show Finset.Icc (1:ℕ) 100 = Finset.Ico 1 101 by decide, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat, List.toFinset_cons,
      List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
