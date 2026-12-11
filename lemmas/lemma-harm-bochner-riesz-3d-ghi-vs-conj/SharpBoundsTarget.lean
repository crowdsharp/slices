import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# 3D Bochner–Riesz Exponent Gap: Conjectured 2·3/(3−1) = 3 < 13/4 (Guth–Hickman–Iliopoulou 2019)
CrowdSharp Structural Lemma `lemma-harm-bochner-riesz-3d-ghi-vs-conj` (Harmonic Analysis & Kakeya — `summit-bochner-riesz-multiplier-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-harm-bochner-riesz-3d-ghi-vs-conj`. -/
def harm_bochner_riesz_3d_ghi_vs_conj : Prop :=
  (2 * (3 : ℝ)) / (3 - 1) = 3 ∧ (3 : ℝ) < 13 / 4

theorem target_lemma : harm_bochner_riesz_3d_ghi_vs_conj := by
  norm_num [harm_bochner_riesz_3d_ghi_vs_conj]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
