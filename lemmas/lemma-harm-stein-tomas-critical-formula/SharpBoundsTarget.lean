import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Stein–Tomas / Bourgain–Demeter Critical Exponent Formula 2(d + 1)/(d − 1): d = 2 ↦ 6, d = 3 ↦ 4, d = 4 ↦ 10/3
CrowdSharp Structural Lemma `lemma-harm-stein-tomas-critical-formula` (Harmonic Analysis & Kakeya — `summit-kakeya-decoupling-restriction-harmonic`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-stein-tomas-critical-formula`. -/
def harm_stein_tomas_critical_formula : Prop :=
  (2 * ((2 : ℝ) + 1)) / (2 - 1) = 6 ∧
  (2 * ((3 : ℝ) + 1)) / (3 - 1) = 4 ∧
  (2 * ((4 : ℝ) + 1)) / (4 - 1) = (10 : ℝ) / 3

theorem target_lemma : harm_stein_tomas_critical_formula := by
  norm_num [harm_stein_tomas_critical_formula]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
