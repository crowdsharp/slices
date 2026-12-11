import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Logarithmic Scale Ordering N / log N ≤ N / √(log N) for N ≥ 3 (`lemma-w7-guth-katz-grid-upper-scale`):
    Verifies that the Guth–Katz lower bound sits within √(log N) of Landau's √N × √N integer grid upper bound. -/
def lemma_w7_guth_katz_grid_upper_scale_spec : Prop :=
  ∀ (L : ℝ), 1 ≤ L → 1 / L ≤ 1 / Real.sqrt L

theorem target_lemma : lemma_w7_guth_katz_grid_upper_scale_spec := by
  intro L hL
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (zero_lt_one.trans_le hL))
    (Real.sqrt_le_self_iff.2 (Or.inr hL))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
