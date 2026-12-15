import MaxflowMincutDualityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

open scoped Classical

namespace MaxflowMincutDualityDag.CutNetFluxConservationWitness


theorem cut_net_flux_ok : MaxflowMincutDualityDag.Specs.CutNetFluxConservationWitnessSpec := by
  intro n s t f S hs ht hc
  let C := Finset.univ \ S
  let net (u : Fin n) := (∑ v, f u v) - ∑ v, f v u
  have hnet : (∑ u ∈ S, net u) = net s := by
    rw [Finset.sum_eq_single_of_mem s hs]
    intro u hu hne
    exact sub_eq_zero.mpr (hc u hne (fun he => ht (he ▸ hu)))
  have hsplit (g : Fin n → ℝ) : (∑ v, g v) =
      (∑ v ∈ S, g v) + ∑ v ∈ C, g v := by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ S)).symm
  have hout : (∑ u ∈ S, ∑ v, f u v) =
      (∑ u ∈ S, ∑ v ∈ S, f u v) + ∑ u ∈ S, ∑ v ∈ C, f u v := by
    simp_rw [fun u => hsplit (f u), Finset.sum_add_distrib]
  have hin : (∑ u ∈ S, ∑ v, f v u) =
      (∑ u ∈ S, ∑ v ∈ S, f v u) + ∑ u ∈ S, ∑ v ∈ C, f v u := by
    simp_rw [fun u => hsplit (fun v => f v u), Finset.sum_add_distrib]
  have hinter : (∑ u ∈ S, ∑ v ∈ S, f v u) = ∑ u ∈ S, ∑ v ∈ S, f u v := Finset.sum_comm
  have hcross : (∑ u ∈ S, ∑ v ∈ C, f v u) = ∑ u ∈ C, ∑ v ∈ S, f u v := Finset.sum_comm
  change net s = (∑ u ∈ S, ∑ v ∈ C, f u v) - (∑ u ∈ C, ∑ v ∈ S, f u v)
  rw [← hnet]
  simp only [net, Finset.sum_sub_distrib, hout, hin, hinter, hcross]
  linarith

end MaxflowMincutDualityDag.CutNetFluxConservationWitness
