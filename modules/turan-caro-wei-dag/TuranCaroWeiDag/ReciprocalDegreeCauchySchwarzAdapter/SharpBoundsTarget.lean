import TuranCaroWeiDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace TuranCaroWeiDag.ReciprocalDegreeCauchySchwarzAdapter


theorem recip_deg_cs_ok : TuranCaroWeiDag.Specs.ReciprocalDegreeCauchySchwarzAdapterSpec := by
  intro n deg
  let d (u : Fin n) : ℝ := (deg u : ℝ) + 1
  have hd (u : Fin n) : 0 < d u := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (Finset.univ : Finset (Fin n)) (r := fun _ => (1 : ℝ))
    (f := d) (g := fun u => 1 / d u)
    (fun u _ => (hd u).le) (fun u _ => div_nonneg zero_le_one (hd u).le)
    (fun u _ => by
      rw [one_pow, mul_one_div_cancel (hd u).ne'])
  simpa [d] using h

end TuranCaroWeiDag.ReciprocalDegreeCauchySchwarzAdapter
