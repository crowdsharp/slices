import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Reduced Hexagonal Lattice Height Bound: |x| ≤ 1/2 ∧ x² + y² ≥ 1 → y ≥ √3/2 -/
noncomputable def lem_b64_loewner_height_lower_spec : Prop :=
  ∀ x y : ℝ, -((1 : ℝ)/2) ≤ x → x ≤ (1 : ℝ)/2 → 1 ≤ x^2 + y^2 → 0 < y → Real.sqrt 3 / 2 ≤ y

theorem target_lemma : lem_b64_loewner_height_lower_spec := by
  intro x y hx hx' h hy
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  by_contra! hbad
  have bad := mul_self_lt_mul_self hy.le (show y < Real.sqrt 3/2 by linarith)
  nlinarith only [bad,mul_nonneg (show 0≤x+1/2 by linarith) (sub_nonneg.mpr hx'),h,hy,hs,Real.sqrt_nonneg 3,sq_nonneg (y-Real.sqrt 3/2)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
