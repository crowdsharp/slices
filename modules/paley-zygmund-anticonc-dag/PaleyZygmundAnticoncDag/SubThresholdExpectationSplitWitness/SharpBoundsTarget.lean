import PaleyZygmundAnticoncDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace PaleyZygmundAnticoncDag.SubThresholdExpectationSplitWitness


theorem sub_thresh_exp_split_ok : PaleyZygmundAnticoncDag.Specs.SubThresholdExpectationSplitWitnessSpec := by
  classical
  intro n p Z θ h hsum hθ hθ1 μ
  let above (i : Fin n) := θ * μ < Z i
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (h i).2
  have hmass : (∑ i ∈ Finset.univ.filter (fun i => ¬ above i), p i) ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => (h i).1)
  have hless : (∑ i ∈ Finset.univ.filter (fun i => ¬ above i), p i * Z i) ≤ θ * μ := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ above i), p i * (θ * μ) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (le_of_not_gt (Finset.mem_filter.mp hi).2) (h i).1
      _ = (∑ i ∈ Finset.univ.filter (fun i => ¬ above i), p i) * (θ * μ) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass (mul_nonneg hθ hμ)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ above (fun i => p i * Z i)
  change (1 - θ) * μ ≤ ∑ i ∈ Finset.univ.filter above, p i * Z i
  change (∑ i ∈ Finset.univ.filter above, p i * Z i) +
    (∑ i ∈ Finset.univ.filter (fun i => ¬ above i), p i * Z i) = μ at hsplit
  linarith only [hsplit, hless]

end PaleyZygmundAnticoncDag.SubThresholdExpectationSplitWitness
