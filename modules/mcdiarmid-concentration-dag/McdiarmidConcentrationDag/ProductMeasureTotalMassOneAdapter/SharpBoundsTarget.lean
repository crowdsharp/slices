import McdiarmidConcentrationDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace McdiarmidConcentrationDag.ProductMeasureTotalMassOneAdapter

theorem product_measure_mass_one_ok : Specs.ProductMeasureTotalMassOneAdapterSpec := by
  classical
  intro n k p hp hnorm
  refine ⟨fun x => Finset.prod_nonneg fun i _ => hp i (x i), ?_⟩
  simpa only [Fintype.piFinset_univ, hnorm, Finset.prod_const_one] using
    (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (k i)))) p).symm

#print axioms product_measure_mass_one_ok
end McdiarmidConcentrationDag.ProductMeasureTotalMassOneAdapter
