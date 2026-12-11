/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b171-big-omega-sum-n150/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Prime Multiplicity ∑_{n≤150} Ω(n) (N = 150). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 150, (Nat.primeFactorsList n).length : ℕ) : ℝ)

private theorem split_count (a b : ℕ) (h : a ≤ b) :
    (∑ n ∈ Finset.Icc 1 b, (Nat.primeFactorsList n).length) =
      (∑ n ∈ Finset.Icc 1 a, (Nat.primeFactorsList n).length) +
      (∑ n ∈ Finset.Icc (a + 1) b, (Nat.primeFactorsList n).length) := by
  have hleft : (Finset.Icc 1 b).filter (fun n => n ≤ a) = Finset.Icc 1 a := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hright : (Finset.Icc 1 b).filter (fun n => ¬ n ≤ a) = Finset.Icc (a + 1) b := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← hleft, ← hright, Finset.sum_filter_add_sum_filter_not]

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 373 := by
  unfold target_pred
  have h0 : (∑ j ∈ Finset.Icc 1 40, (Nat.primeFactorsList j).length) = 84 := by
    decide +kernel
  have h1 : (∑ j ∈ Finset.Icc 41 80, (Nat.primeFactorsList j).length) = 101 := by
    decide +kernel
  have h2 : (∑ j ∈ Finset.Icc 81 120, (Nat.primeFactorsList j).length) = 106 := by
    decide +kernel
  have h3 : (∑ j ∈ Finset.Icc 121 150, (Nat.primeFactorsList j).length) = 82 := by
    decide +kernel
  rw [split_count 120 150 (by decide),
    split_count 80 120 (by decide),
    split_count 40 80 (by decide),
    h0,
    h1,
    h2,
    h3]
  <;> norm_num

#print axioms target_bound

end SharpBounds
