import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

local instance : DecidablePred (fun p : ℕ => Nat.Prime p ∧ ∃ m ∈ Finset.Icc (90 : ℕ) 96, m % p = 0) := fun p => inferInstance

namespace SharpBounds

/-- Distinct Prime Supply ω(∏_{m=90}^{96} m) ≥ C Across the First Length-7 Composite Chasm [90, 96] (Exact 9 Primes) (`|{p prime : exists m in [90, 96], p | m}| >= C  (7 -> sharp 9: {2,3,5,7,13,19,23,31,47})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 96).filter (fun p => Nat.Prime p ∧ ∃ m ∈ Finset.Icc 90 96, m % p = 0)).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 9 := by
  unfold target_pred
  exact_mod_cast (show 9 ≤ ((Finset.Icc 2 96).filter (fun p => Nat.Prime p ∧ ∃ m ∈ Finset.Icc 90 96, m % p = 0)).card by decide +kernel)
end SharpBounds
#print axioms SharpBounds.target_bound
