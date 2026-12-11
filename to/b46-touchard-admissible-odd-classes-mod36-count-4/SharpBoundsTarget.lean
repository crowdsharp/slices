import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Touchard Admissible Odd Residue Classes Modulo 36 (r ≡ 1 mod 12 or r ≡ 9 mod 36): Count ≤ C (Exact 4 of 18) (`|{1 <= r <= 35 odd : r % 12 = 1 or r % 36 = 9}| <= C  (9 -> sharp 4: {1, 9, 13, 25})`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 35).filter (fun r => r % 2 = 1 ∧ (r % 12 = 1 ∨ r % 36 = 9))).card : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4 : ℝ) := by
  unfold target_pred
  have hi : ((Finset.Icc 1 35).filter (fun r => r % 2 = 1 ∧ (r % 12 = 1 ∨ r % 36 = 9))).card = 4 := by
    decide +kernel
  simp only [hi,Nat.cast_ofNat,le_refl]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
