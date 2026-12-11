/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b161-summatory-omega-n150/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Distinct Prime Divisors ∑_{n≤150} ω(n) (N = 150). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ n ∈ Finset.Icc 1 150, n.primeFactors.card : ℕ) : ℝ)

private theorem split_distinct (a b : ℕ) (h : a ≤ b) :
    (∑ n ∈ Finset.Icc 1 b, n.primeFactors.card) =
      (∑ n ∈ Finset.Icc 1 a, n.primeFactors.card) +
      (∑ n ∈ Finset.Icc (a + 1) b, n.primeFactors.card) := by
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
theorem target_bound : target_pred 269 := by
  unfold target_pred
  have h0 : (∑ k ∈ Finset.Icc 1 40, k.primeFactors.card) = 60 := by
    decide +kernel
  have h1 : (∑ k ∈ Finset.Icc 41 80, k.primeFactors.card) = 73 := by
    decide +kernel
  have h2 : (∑ k ∈ Finset.Icc 81 120, k.primeFactors.card) = 78 := by
    decide +kernel
  have h3 : (∑ k ∈ Finset.Icc 121 150, k.primeFactors.card) = 58 := by
    decide +kernel
  rw [split_distinct 120 150 (by decide),
    split_distinct 80 120 (by decide),
    split_distinct 40 80 (by decide),
    h0,
    h1,
    h2,
    h3] <;> norm_num

#print axioms target_bound

end SharpBounds
