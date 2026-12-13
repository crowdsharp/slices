import UlamSequenceDensityDag.Specs
import Mathlib.Topology.Order.OrderClosed

namespace UlamSequenceDensityDag.StrictMonoDensityAtMostOneAdapter

open UlamSequenceDensityDag.Specs

theorem ulam_density_le1_ok : StrictMonoDensityAtMostOneAdapterSpec := by
  intro u δ hu hlim
  have lower (k : ℕ) : k + 1 ≤ u k := by
    induction k with
    | zero => simp [hu.1]
    | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hu.2.2.1 (Nat.lt_succ_self k)))
  apply le_of_tendsto' hlim
  intro k
  have hpos : (0 : ℝ) < (u k : ℝ) := Nat.cast_pos.mpr (by have := lower k; omega)
  rw [div_le_iff₀ hpos, one_mul]
  exact Nat.cast_le.mpr (by have := lower k; omega)

#print axioms ulam_density_le1_ok

end UlamSequenceDensityDag.StrictMonoDensityAtMostOneAdapter
