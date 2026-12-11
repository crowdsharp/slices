import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Maximum Covered Count in [1, 16] Using One Residue Class Modulo Each Prime p ∈ {5, 7, 11, 13} (`max_{a5, a7, a11, a13} |{1 <= x <= 16 : exists p in {5,7,11,13}, x == a_p (mod p)}| >= C  (8 -> sharp 10)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a5 a7 a11 a13 : ℕ, a5 < 5 ∧ a7 < 7 ∧ a11 < 11 ∧ a13 < 13 ∧ C ≤ ((((Finset.Icc 1 16).filter (fun x => x % 5 = a5 ∨ x % 7 = a7 ∨ x % 11 = a11 ∨ x % 13 = a13)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (10 : ℝ) := by
  refine ⟨4, 1, 2, 3, by decide, by decide, by decide, by decide, ?_⟩
  have h : ((Finset.Icc 1 16).filter
    (fun x => x % 5 = 4 ∨ x % 7 = 1 ∨ x % 11 = 2 ∨ x % 13 = 3)).card = 10 := by
    decide +kernel
  simp [h]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
