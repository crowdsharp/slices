import RaoBlackwellDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace RaoBlackwellDag.FiberTowerExpectationWitness

theorem fiber_tower_expectation_ok : Specs.FiberTowerExpectationWitnessSpec := by
  classical
  intro Om Sig _ _ p delta S hp
  let F (s : Sig) := (Finset.univ : Finset Om).filter (fun y => S y = s)
  let mass (s : Sig) := (F s).sum p
  let num (s : Sig) := (F s).sum (fun y => delta y * p y)
  let mean (s : Sig) := if mass s = 0 then 0 else num s / mass s
  have hbalance (s : Sig) :
      (∑ y ∈ F s, Specs.fiberCondMean p delta S y * p y) =
        ∑ y ∈ F s, delta y * p y := by
    have hmean (y : Om) (hy : y ∈ F s) : Specs.fiberCondMean p delta S y = mean s := by
      have hyS : S y = s := (Finset.mem_filter.mp hy).2
      simp [Specs.fiberCondMean, hyS, mean, mass, num, F]
    calc
      _ = ∑ y ∈ F s, mean s * p y := Finset.sum_congr rfl fun y hy => by rw [hmean y hy]
      _ = mean s * mass s := (Finset.mul_sum _ _ _).symm
      _ = _ := by
        change mean s * mass s = num s
        by_cases hz : mass s = 0
        · have hzero (y : Om) (hy : y ∈ F s) : p y = 0 := by
            have hh : p y ≤ mass s := Finset.single_le_sum (fun j _ => hp j) hy
            linarith [hp y]
          have hn : num s = 0 := Finset.sum_eq_zero fun y hy => by rw [hzero y hy, mul_zero]
          simp [hz, hn]
        · simp [mean, hz]
  let T := (Finset.univ : Finset Om).image S
  have hmaps : ∀ x ∈ (Finset.univ : Finset Om), S x ∈ T := fun x hx => Finset.mem_image.mpr ⟨x,hx,rfl⟩
  calc
    _ = ∑ s ∈ T, ∑ y ∈ F s, Specs.fiberCondMean p delta S y * p y :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ s ∈ T, ∑ y ∈ F s, delta y * p y :=
      Finset.sum_congr rfl fun s _ => hbalance s
    _ = _ := Finset.sum_fiberwise_of_maps_to hmaps _

#print axioms fiber_tower_expectation_ok

end RaoBlackwellDag.FiberTowerExpectationWitness
