/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b40-selberg-lambda2-wheel30-sum-j100/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Wheeled Selberg Sieve Denominator V₃₀(100) = ∑_{d≤100, μ²(d)=1, gcd(d,30)=1} 1/φ(d) ≥ C (`sum_{1 <= d <= 100, Squarefree(d), gcd(d, 30) = 1} 1 / phi(d) >= C  (7/4 = 1.75 -> sharp 1.85470058...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter (fun d => Squarefree d ∧ Nat.Coprime d 30)).sum (fun d => (1 : ℝ) / (Nat.totient d : ℝ)))

theorem target_bound : target_pred (73110552811/39419059680) := by
  unfold target_pred
  have hswap : (Finset.Icc 1 100).filter (fun d => Squarefree d ∧ Nat.Coprime d 30) = (Finset.Icc 1 100).filter (fun d => d.minSqFac = none ∧ Nat.Coprime d 30) := by
    ext d
    simp only [Finset.mem_filter, Nat.squarefree_iff_minSqFac]
  have hfilter : (Finset.Icc 1 100).filter (fun d => d.minSqFac = none ∧ Nat.Coprime d 30) = ({1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 77, 79, 83, 89, 91, 97} : Finset ℕ)  := by decide +kernel
  have h1 : Nat.totient 1 = 1 := by decide
  have h7 : Nat.totient 7 = 6 := by decide
  have h11 : Nat.totient 11 = 10 := by decide
  have h13 : Nat.totient 13 = 12 := by decide
  have h17 : Nat.totient 17 = 16 := by decide
  have h19 : Nat.totient 19 = 18 := by decide
  have h23 : Nat.totient 23 = 22 := by decide
  have h29 : Nat.totient 29 = 28 := by decide
  have h31 : Nat.totient 31 = 30 := by decide
  have h37 : Nat.totient 37 = 36 := by decide
  have h41 : Nat.totient 41 = 40 := by decide
  have h43 : Nat.totient 43 = 42 := by decide
  have h47 : Nat.totient 47 = 46 := by decide
  have h53 : Nat.totient 53 = 52 := by decide
  have h59 : Nat.totient 59 = 58 := by decide
  have h61 : Nat.totient 61 = 60 := by decide
  have h67 : Nat.totient 67 = 66 := by decide
  have h71 : Nat.totient 71 = 70 := by decide
  have h73 : Nat.totient 73 = 72 := by decide
  have h77 : Nat.totient 77 = 60 := by decide
  have h79 : Nat.totient 79 = 78 := by decide
  have h83 : Nat.totient 83 = 82 := by decide
  have h89 : Nat.totient 89 = 88 := by decide
  have h91 : Nat.totient 91 = 72 := by decide
  have h97 : Nat.totient 97 = 96 := by decide
  rw [hswap, hfilter]
  norm_num [Finset.sum_insert, h1, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67, h71, h73, h77, h79, h83, h89, h91, h97]

#print axioms target_bound

end SharpBounds
