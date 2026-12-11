/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b43-euler-artanh-third-ln2-tail-k7/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SharpBounds

/-- Ternary Hyperbolic Spigot Remainder ln 2 − ∑_{k=0}^{7} 2 / ((2k + 1) · 3^{2k+1}) ≤ C (`ln(2) - sum_{k=0..7} 2 / ((2*k + 1) * 3^(2*k + 1)) <= C  (10^-7 -> sharp 2.75567e-9)`). -/
def target_pred (C : ℝ) : Prop :=
  Real.log 2 - ((Finset.Icc 0 7).sum (fun k => (2 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * k + 1)))) ≤ C

private theorem logTwoHi :
    Real.log 2 ≤ (69314718055994530942:ℝ)/100000000000000000000 := by
  have h := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem target_bound : target_pred (1011704/1000000000000000) := by
  unfold target_pred
  rw [show (Finset.Icc 0 7 : Finset ℕ) = Finset.range 8 by decide]
  norm_num [Finset.sum_range_succ]
  linarith only [logTwoHi]

#print axioms target_bound

end SharpBounds
