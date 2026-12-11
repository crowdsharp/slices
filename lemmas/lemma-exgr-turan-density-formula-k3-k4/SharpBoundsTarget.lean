import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Turán Edge-Density Formula Check: (1/2)(1 − 1/2) = 1/4 (Mantel) and (1/2)(1 − 1/3) = 1/3 (K₄-Free)
CrowdSharp Structural Lemma `lemma-exgr-turan-density-formula-k3-k4` (Extremal & Ramsey Graph Theory — `summit-ramsey-turan-extremal-graph-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-turan-density-formula-k3-k4`. -/
def exgr_turan_density_formula_k3_k4 : Prop :=
  ((1 : ℝ) / 2) * (1 - (1 : ℝ) / 2) = (1 : ℝ) / 4 ∧
  ((1 : ℝ) / 2) * (1 - (1 : ℝ) / 3) = (1 : ℝ) / 3

theorem target_lemma : exgr_turan_density_formula_k3_k4 := by
  norm_num [exgr_turan_density_formula_k3_k4]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
