import SauerShelahVcDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SauerShelahVcDag.PascalBinomialPrefixSumAdapter


theorem pascal_prefix_sum_ok : SauerShelahVcDag.Specs.PascalBinomialPrefixSumAdapterSpec := by
  intro n d
  rw [show d + 2 = (d + 1) + 1 by rfl, Finset.sum_range_succ' (fun k => (n + 1).choose k)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun k => n.choose k)]
  simp only [Nat.choose_zero_right, Nat.succ_eq_add_one]
  omega

end SauerShelahVcDag.PascalBinomialPrefixSumAdapter
