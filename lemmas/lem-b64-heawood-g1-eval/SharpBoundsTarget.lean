import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Heawood Torus Evaluation: χ_H(1) = ⌊(7 + √(1 + 48·1)) / 2⌋ = 7 and monotonicity for g ≥ 1. -/
noncomputable def lem_b64_heawood_g1_eval_spec : Prop :=
  (7 + Real.sqrt (1 + 48 * (1 : ℝ))) / 2 = 7 ∧
  ∀ (g : ℝ), 1 ≤ g → (7 : ℝ) ≤ (7 + Real.sqrt (1 + 48 * g)) / 2

theorem target_lemma : lem_b64_heawood_g1_eval_spec := by
  constructor
  · rw [show (1:ℝ)+48*1 = (7:ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 7)]
    norm_num
  · intro g hg
    have h : (7:ℝ) ≤ Real.sqrt (1+48*g) :=
      (Real.le_sqrt (by norm_num) (by linarith only [hg])).2 (by linarith only [hg])
    linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
