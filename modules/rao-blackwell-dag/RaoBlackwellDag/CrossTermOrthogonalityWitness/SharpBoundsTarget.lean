import RaoBlackwellDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace RaoBlackwellDag.CrossTermOrthogonalityWitness


theorem cross_term_orthogonality_ok : RaoBlackwellDag.Specs.CrossTermOrthogonalityWitnessSpec := by
  classical
  intro Ω Cod _ _ p δ S μ hp
  let F (s : Cod) := Finset.univ.filter (fun z : Ω => S z = s)
  let mass (s : Cod) := (F s).sum p
  let moment (s : Cod) := (F s).sum (fun z => δ z * p z)
  let E (s : Cod) := if mass s = 0 then 0 else moment s / mass s
  have he (x : Ω) : Specs.fiberCondMean p δ S x = E (S x) := rfl
  have hres (s : Cod) : ∑ z ∈ F s, (δ z - E s) * p z = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change moment s - E s * mass s = 0
    by_cases h : mass s = 0
    · have hp0 (z : Ω) (hz : z ∈ F s) : p z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp h z hz
      have hm : moment s = 0 := Finset.sum_eq_zero (fun z hz => by rw [hp0 z hz, mul_zero])
      simp [h, hm]
    · simp [E, h]
  let U : Finset Cod := Finset.univ.image S
  simp only [he, mul_assoc]
  rw [← Finset.sum_fiberwise_of_maps_to (t := U) (g := S)
    (fun x _ => Finset.mem_image_of_mem S (Finset.mem_univ x))
    (fun x => (E (S x) - μ) * ((δ x - E (S x)) * p x))]
  apply Finset.sum_eq_zero
  intro s _
  calc
    _ = ∑ x ∈ F s, (E s - μ) * ((δ x - E s) * p x) :=
      Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
    _ = 0 := by rw [← Finset.mul_sum, hres, mul_zero]

end RaoBlackwellDag.CrossTermOrthogonalityWitness
