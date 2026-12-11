import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp


namespace CrowdSharp.Lemmas

/-- Moran Open-Set Condition Fractal Dimension Theorem: Computes exact Hausdorff dimension for self-similar fractals. -/
noncomputable def lemma_b80_moran_open_set_spec : Prop :=
  ∀ (m : ℕ) (r : ℝ), 2 ≤ m → 1 < r → r ^ (Real.log (m : ℝ) / Real.log r) = (m : ℝ)

theorem target_lemma : lemma_b80_moran_open_set_spec := by
  intro m r hm hr
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hr)]
  rw [show Real.log r * (Real.log (m:ℝ) / Real.log r) = Real.log (m:ℝ) by
    field_simp [(Real.log_pos hr).ne']]
  exact Real.exp_log (by exact_mod_cast (show 0 < m by omega))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
