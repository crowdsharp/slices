import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Stein's Bochner–Riesz Critical Smoothing Index at p = 1: (d − 1)/2 = 1/2 (d = 2) and 1 (d = 3)
CrowdSharp Structural Lemma `lemma-harm-stein-bochner-critical-index` (Harmonic Analysis & Kakeya — `summit-bochner-riesz-multiplier-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-stein-bochner-critical-index`. -/
def harm_stein_bochner_critical_index : Prop :=
  ((2 : ℝ) - 1) / 2 = 1 / 2 ∧ ((3 : ℝ) - 1) / 2 = 1

theorem target_lemma : harm_stein_bochner_critical_index := by
  norm_num [harm_stein_bochner_critical_index]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
