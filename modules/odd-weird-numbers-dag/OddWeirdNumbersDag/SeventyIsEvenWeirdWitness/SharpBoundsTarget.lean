import OddWeirdNumbersDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace OddWeirdNumbersDag.SeventyIsEvenWeirdWitness


theorem seventy_even_weird_ok : OddWeirdNumbersDag.Specs.SeventyIsEvenWeirdWitnessSpec := by
  refine ⟨by decide, ?_⟩
  unfold OddWeirdNumbersDag.Specs.IsWeirdNumber
  have h : Nat.properDivisors 70 = {1, 2, 5, 7, 10, 14, 35} := by decide
  rw [h]
  let D : Finset ℕ := {1, 2, 5, 7, 10, 14, 35}
  change 70 < (∑ d ∈ D, d) ∧ ∀ S ∈ D.powerset, (∑ d ∈ S, d) ≠ 70
  have hD : (∑ d ∈ D, d) = 74 := by decide
  refine ⟨by omega, ?_⟩
  intro S hS hsum
  have hsplit : (∑ d ∈ D \ S, d) + (∑ d ∈ S, d) = ∑ d ∈ D, d :=
    Finset.sum_sdiff (Finset.mem_powerset.mp hS)
  have hfour : (∑ d ∈ D \ S, d) = 4 := by omega
  have hsub : D \ S ⊆ ({1, 2} : Finset ℕ) := by
    intro d hd
    have hdD := (Finset.mem_sdiff.mp hd).1
    have hle : d ≤ (∑ x ∈ D \ S, x) :=
      Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hdD ⊢
    omega
  have hle : (∑ d ∈ D \ S, d) ≤ ∑ d ∈ ({1, 2} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => Nat.zero_le d)
  have hthree : (∑ d ∈ ({1, 2} : Finset ℕ), d) = 3 := by decide
  omega

end OddWeirdNumbersDag.SeventyIsEvenWeirdWitness
