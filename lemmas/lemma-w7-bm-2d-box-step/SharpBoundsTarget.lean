import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — 2D Box Base Case of Brunn–Minkowski (√(ab) + √(cd) ≤ √((a+c)(b+d))) (`lemma-w7-bm-2d-box-step`):
    Certifies the exact 2D single-box Brunn–Minkowski inequality via Cauchy–Schwarz. -/
def lemma_w7_bm_2d_box_step_spec : Prop :=
  ∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    (Real.sqrt (a * b) + Real.sqrt (c * d)) ^ 2 ≤ (a + c) * (b + d)

theorem target_lemma : lemma_w7_bm_2d_box_step_spec := by
  intro a b c d ha hb hc hd
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sq_sqrt (mul_nonneg hc hd)
  have hs : (Real.sqrt (a*b)*Real.sqrt (c*d))^2 = (a*b)*(c*d) := by rw [mul_pow,h1,h2]
  have h : 2*(Real.sqrt (a*b)*Real.sqrt (c*d)) ≤ a*d+b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hs]
    nlinarith only [sq_nonneg (a*d-b*c)]
  nlinarith only [h1,h2,h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
