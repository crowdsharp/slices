import CramerRaoFisherDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CramerRaoFisherDag.PositiveWeightCauchySchwarzLagrangeWitness


theorem pos_weight_cs_cr_ok : CramerRaoFisherDag.Specs.PositiveWeightCauchySchwarzLagrangeWitnessSpec := by
  intro Ω _ p A B hp
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => mul_nonneg (sq_nonneg (A x)) (hp x).le)
    (fun x _ => mul_nonneg (sq_nonneg (B x)) (hp x).le)
    (fun x _ => le_of_eq (by ring))

end CramerRaoFisherDag.PositiveWeightCauchySchwarzLagrangeWitness
