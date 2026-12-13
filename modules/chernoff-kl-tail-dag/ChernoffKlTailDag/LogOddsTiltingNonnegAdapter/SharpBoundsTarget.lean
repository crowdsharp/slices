import ChernoffKlTailDag.Specs
import Mathlib.Tactic.Linarith

namespace ChernoffKlTailDag.LogOddsTiltingNonnegAdapter

theorem log_odds_tilting_ok : Specs.LogOddsTiltingNonnegAdapterSpec := by
  intro p a hp hpa ha
  have hden : 0 < p * (1 - a) := mul_pos hp (sub_pos.mpr ha)
  have hr : 1 ≤ (a * (1 - p)) / (p * (1 - a)) :=
    (le_div_iff₀ hden).2 (by nlinarith only [hpa])
  exact ⟨Real.log_nonneg hr, Real.exp_log (zero_lt_one.trans_le hr)⟩

end ChernoffKlTailDag.LogOddsTiltingNonnegAdapter

#print axioms ChernoffKlTailDag.LogOddsTiltingNonnegAdapter.log_odds_tilting_ok
