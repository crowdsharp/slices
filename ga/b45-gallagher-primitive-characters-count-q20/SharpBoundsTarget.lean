/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b45-gallagher-primitive-characters-count-q20/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factors

open Classical

namespace SharpBounds

/-- Gallagher Multiplicative Large-Sieve Spectral Dimension ∑_{q=1}^{20} φ*(q) ≥ C (Exact 80 Primitive Characters) (`sum_{q=1}^{20} sum_{d | q} mu(q / d) * phi(d) >= C  (64 -> sharp 80)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 20).sum (fun q => ((Nat.divisors q).filter (fun d => Squarefree (q / d))).sum (fun d => ((-1 : ℤ) ^ ((q / d).primeFactors.card)) * (Nat.totient d : ℤ)))) : ℤ) : ℝ)

theorem target_bound : target_pred 80 := by
  unfold target_pred
  have hswap (q : ℕ) :
      q.divisors.filter (fun d => Squarefree (q / d)) =
        q.divisors.filter (fun d => (q / d).minSqFac = none) := by
    ext d
    simp only [Finset.mem_filter, Nat.squarefree_iff_minSqFac]
  simp only [hswap]
  have h : (Finset.Icc 1 20).sum (fun q => ((Nat.divisors q).filter (fun d => (q / d).minSqFac = none)).sum
      (fun d => (-1 : ℤ) ^ (q / d).primeFactors.card * (Nat.totient d : ℤ))) = 80 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
