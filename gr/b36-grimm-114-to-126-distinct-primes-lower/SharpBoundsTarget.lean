import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

local instance : DecidablePred (fun p : ℕ => Nat.Prime p ∧ ∃ m ∈ Finset.Icc (114 : ℕ) 126, p ∣ m) := fun p => inferInstance

namespace SharpBounds

/-- Distinct Prime Divisor Supply Across the Maximal Composite Run [114, 126]: ω(∏_{m=114}^{126} m) ≥ C (`|{p prime : exists m in [114, 126], p | m}| >= C  (exact count = 14 primes > 13 composites)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 126).filter (fun p => Nat.Prime p ∧ ∃ m ∈ Finset.Icc 114 126, p ∣ m)).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
theorem target_bound : target_pred 14 := by
  unfold target_pred
  exact_mod_cast (show 14 ≤ ((Finset.Icc 2 126).filter (fun p => Nat.Prime p ∧ ∃ m ∈ Finset.Icc 114 126, p ∣ m)).card by decide +kernel)
end SharpBounds
#print axioms SharpBounds.target_bound
