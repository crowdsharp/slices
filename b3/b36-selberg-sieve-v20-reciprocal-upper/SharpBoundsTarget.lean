/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b36-selberg-sieve-v20-reciprocal-upper/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Selberg Sieve Sifting Denominator Reciprocal 1 / V(20) ≤ C Across Squarefree d ≤ 20 (`1 / sum_{d <= 20, mu(d)^2 = 1} (1 / phi(d)) <= C  (720 / 3067 = 0.234757...)`). -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C * (((Finset.Icc 1 20).filter Squarefree).sum (fun d => (1 : ℝ) / (Nat.totient d : ℝ)))

theorem target_bound : target_pred (720/3067) := by
  unfold target_pred
  have hswap : (Finset.Icc 1 20).filter Squarefree = (Finset.Icc 1 20).filter (fun d => d.minSqFac = none) := by
    ext d
    simp only [Finset.mem_filter, Nat.squarefree_iff_minSqFac]
  have hfilter : (Finset.Icc 1 20).filter (fun d => d.minSqFac = none) = ({1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19} : Finset ℕ)  := by decide +kernel
  have h1 : Nat.totient 1 = 1 := by decide
  have h2 : Nat.totient 2 = 1 := by decide
  have h3 : Nat.totient 3 = 2 := by decide
  have h5 : Nat.totient 5 = 4 := by decide
  have h6 : Nat.totient 6 = 2 := by decide
  have h7 : Nat.totient 7 = 6 := by decide
  have h10 : Nat.totient 10 = 4 := by decide
  have h11 : Nat.totient 11 = 10 := by decide
  have h13 : Nat.totient 13 = 12 := by decide
  have h14 : Nat.totient 14 = 6 := by decide
  have h15 : Nat.totient 15 = 8 := by decide
  have h17 : Nat.totient 17 = 16 := by decide
  have h19 : Nat.totient 19 = 18 := by decide
  rw [hswap, hfilter]
  norm_num [Finset.sum_insert, h1, h2, h3, h5, h6, h7, h10, h11, h13, h14, h15, h17, h19]

#print axioms target_bound

end SharpBounds
