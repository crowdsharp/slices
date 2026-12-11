import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- 2×2 PSD Cross-Determinant AM-GM: a d' + a' d - 2 b b' ≥ 2 √(det A · det B) -/
noncomputable def lemma_minkowski_det_2x2_cross_spec : Prop :=
  ∀ a b d a' b' d' : ℝ,
    0 ≤ a → 0 ≤ d → b ^ 2 ≤ a * d →
    0 ≤ a' → 0 ≤ d' → b' ^ 2 ≤ a' * d' →
    2 * Real.sqrt ((a * d - b ^ 2) * (a' * d' - b' ^ 2)) ≤ a * d' + a' * d - 2 * b * b'

theorem target_lemma : lemma_minkowski_det_2x2_cross_spec := by
  intro a b d a' b' d' ha hd hba ha' hd' hba'
  let u := Real.sqrt (a*d-b^2)
  let v := Real.sqrt (a'*d'-b'^2)
  have hu : u^2 = a*d-b^2 := Real.sq_sqrt (by linarith)
  have hv : v^2 = a'*d'-b'^2 := Real.sq_sqrt (by linarith)
  have hab : (b*b' + u*v)^2 ≤ (a*d)*(a'*d') := by
    rw [show a*d = b^2+u^2 by linarith, show a'*d' = b'^2+v^2 by linarith]
    nlinarith only [sq_nonneg (b*v-b'*u)]
  have hn : 0 ≤ a*d' + a'*d := add_nonneg (mul_nonneg ha hd') (mul_nonneg ha' hd)
  have hs : (2*(b*b'+u*v))^2 ≤ (a*d'+a'*d)^2 := by
    nlinarith only [hab, sq_nonneg (a*d'-a'*d)]
  rw [Real.sqrt_mul (sub_nonneg.mpr hba)]
  change 2*(u*v) ≤ _
  by_contra! h
  have ht : a*d'+a'*d < 2*(b*b'+u*v) := by linarith
  nlinarith only [hs, mul_self_lt_mul_self hn ht]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
