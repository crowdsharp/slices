import BellmanPolicyErrorDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BellmanPolicyErrorDag.PolicyDifferenceRecursiveBoundAdapter


theorem policy_diff_rec_bound_ok : BellmanPolicyErrorDag.Specs.PolicyDifferenceRecursiveBoundAdapterSpec := by
  classical
  intro S γ b K Δ hS hγ hγ1 hK hstep s
  let t₀ : Fin S := ⟨0, hS⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ Δ ⟨t₀, Finset.mem_univ _⟩
  have hm : (∑ u : Fin S, K t u * Δ u) ≤ Δ t := by
    calc
      _ ≤ ∑ u : Fin S, K t u * Δ t :=
        Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (ht u hu) ((hK t).1 u))
      _ = _ := by rw [← Finset.sum_mul, (hK t).2, one_mul]
  apply (ht s (Finset.mem_univ _)).trans
  apply (le_div_iff₀ (sub_pos.mpr hγ1)).mpr
  have h := mul_le_mul_of_nonneg_left hm hγ
  linarith only [h, hstep t]

end BellmanPolicyErrorDag.PolicyDifferenceRecursiveBoundAdapter
