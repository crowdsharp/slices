import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Nonzero Strong Giuga Power-Sum Remainder (1 + ∑_{k=1}^{29} k²⁹) mod 30 ≥ C (Eliminating n = 30) (`(1 + sum_{k=1..29} k^29) mod 30 >= C  (1 -> sharp 16 != 0)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 30
  C ≤ (((1 + (Finset.Icc 1 (n - 1)).sum (fun k => k ^ (n - 1))) % n : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (16 : ℝ) := by
  have hs : Finset.Icc 1 29 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29} : Finset ℕ) := by
    decide +kernel
  have h : (1 + (Finset.Icc 1 29).sum (fun k => k^29)) % 30 = 16 := by
    norm_num [hs, Finset.sum_insert]
  simp only [target_pred,show (30:ℕ)-1 = 29 by decide,h,Nat.cast_ofNat,le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
