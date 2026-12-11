module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b44-ramanujan-divisor-fourth-moment-n60-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Ramanujan Fourth-Moment Divisor Prefix ∑_{n=1}^{60} d(n)² / n² ≥ C (Approaching 5π⁴ / 72) (`sum_{n=1}^{60} d(n)^2 / n^2 >= C  (11/2 -> sharp 5.8425244...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.Icc 1 60).sum (fun n => (((Nat.divisors n).card ^ 2 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)))

theorem target_bound : target_pred (2804587 / 480030) := by
  unfold target_pred
  rw [show Finset.Icc (1:ℕ) 60 = Finset.Ico 1 61 by decide, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, Nat.divisors_ofNat, Finset.card_insert_of_notMem,
    Finset.card_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
