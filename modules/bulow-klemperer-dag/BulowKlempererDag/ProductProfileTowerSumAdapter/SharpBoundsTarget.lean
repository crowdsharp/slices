import BulowKlempererDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace BulowKlempererDag.ProductProfileTowerSumAdapter


theorem product_profile_tower_sum_ok : BulowKlempererDag.Specs.ProductProfileTowerSumAdapterSpec := by
  classical
  intro N m p G
  let value (prof : Fin (N + 1) → Fin m) := (∏ i : Fin (N + 1), p (prof i)) * G prof
  change (∑ prof : Fin (N + 1) → Fin m, value prof) = _
  calc
    _ = ∑ q : Fin m × (Fin N → Fin m), value (Fin.snoc q.2 q.1) :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (N + 1) => Fin m)) _ _
        (fun _ => rfl)).symm
    _ = ∑ prof : Fin N → Fin m, ∑ t : Fin m, value (Fin.snoc prof t) :=
      Fintype.sum_prod_type_right _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro prof _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [value, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]

end BulowKlempererDag.ProductProfileTowerSumAdapter
