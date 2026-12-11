import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum


/-!
# Classical Self-Similar Fractal Dimension Ordering: 0 < Cantor (< 1) < Koch (< 3/2) < Sierpiński (< 2) < Menger (< 3)
CrowdSharp Structural Lemma `lemma-harm-self-similar-dimension-ordering` (Harmonic Analysis & Kakeya — `summit-fractals-hausdorff-moran`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-self-similar-dimension-ordering`. -/
def harm_self_similar_dimension_ordering : Prop :=
  (0 : ℝ) < 63092 / 100000 ∧ (63092 : ℝ) / 100000 < 1 ∧
  (1 : ℝ) < 126185 / 100000 ∧ (126185 : ℝ) / 100000 < 158496 / 100000 ∧
  (158496 : ℝ) / 100000 < 189278 / 100000 ∧ (189278 : ℝ) / 100000 < 2 ∧
  (2 : ℝ) < 272683 / 100000 ∧ (272683 : ℝ) / 100000 < 3

theorem target_lemma : harm_self_similar_dimension_ordering := by
  norm_num [harm_self_similar_dimension_ordering]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
