import Mathlib.Order.Filter.AtTopBot.Archimedean
import BunyakovskyPolynomialDag.Specs
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations

open scoped Classical

namespace BunyakovskyPolynomialDag.PositiveLeadingAsymptoticTwoFloorAdapter

open Filter
theorem pos_leading_two_floor_bunyakovsky_ok : BunyakovskyPolynomialDag.Specs.PositiveLeadingAsymptoticTwoFloorAdapterSpec := by
  intro P hdeg hlead
  let Q : Polynomial ℝ := P.map (Int.castRingHom ℝ)
  have hi : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hi P
  have hQl : Q.leadingCoeff = (P.leadingCoeff : ℝ) :=
    Polynomial.leadingCoeff_map_of_injective hi P
  have hQpos : 0 < Q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hQlPos : 0 ≤ Q.leadingCoeff := by
    rw [hQl]
    exact_mod_cast hlead.le
  have ht := (Q.tendsto_atTop_of_leadingCoeff_nonneg hQpos hQlPos).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (2 : ℝ))
  refine ⟨N₀, fun n hn => ?_⟩
  have h : (2 : ℝ) ≤ Q.eval (n : ℝ) := hN₀ n hn
  change (2 : ℝ) ≤ (P.map (Int.castRingHom ℝ)).eval ((Int.castRingHom ℝ) (n : ℤ)) at h
  rw [Polynomial.eval_map_apply] at h
  change (2 : ℝ) ≤ (↑(P.eval (↑n : ℤ)) : ℝ) at h
  exact_mod_cast h

end BunyakovskyPolynomialDag.PositiveLeadingAsymptoticTwoFloorAdapter
