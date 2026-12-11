/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_aczel_three_dim_lorentz_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_aczel_three_dim_lorentz_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-aczel-three-dim-lorentz`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-aczel-three-dim-lorentz/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — 3D Minkowski Aczél Inequality (a₀² ≥ a₁² + a₂², b₀² ≥ b₁² + b₂²) (`lemma-w8-aczel-three-dim-lorentz`):
    Certifies Aczél's reversed Cauchy–Schwarz inequality in (2+1)-dimensional Minkowski space. -/
def lemma_w8_aczel_three_dim_lorentz_spec : Prop :=
  ∀ (a0 a1 a2 b0 b1 b2 : ℝ), a1 ^ 2 + a2 ^ 2 ≤ a0 ^ 2 → b1 ^ 2 + b2 ^ 2 ≤ b0 ^ 2 →
    (a0 ^ 2 - a1 ^ 2 - a2 ^ 2) * (b0 ^ 2 - b1 ^ 2 - b2 ^ 2) ≤ (a0 * b0 - a1 * b1 - a2 * b2) ^ 2



theorem target_lemma : lemma_w8_aczel_three_dim_lorentz_spec  := by
  intro a0 a1 a2 b0 b1 b2 ha _
  by_cases hz : a0 = 0
  · have ha1 : a1 = 0 := by nlinarith only [ha, sq_nonneg a2, sq_nonneg a1, hz]
    have ha2 : a2 = 0 := by nlinarith only [ha, sq_nonneg a1, sq_nonneg a2, hz]
    simp [hz, ha1, ha2]
  · let x := a0*b1-b0*a1
    let y := a0*b2-b0*a2
    have hxy : (a1*y-a2*x)^2 ≤ (a1^2+a2^2)*(x^2+y^2) := by
      nlinarith only [sq_nonneg (a1*x+a2*y)]
    have hcross : (a1*b2-a2*b1)^2*a0^2 ≤ (x^2+y^2)*a0^2 := by
      calc
        _ = (a1*y-a2*x)^2 := by dsimp [x,y]; ring
        _ ≤ (a1^2+a2^2)*(x^2+y^2) := hxy
        _ ≤ _ := by simpa only [mul_comm] using
          mul_le_mul_of_nonneg_right ha (add_nonneg (sq_nonneg x) (sq_nonneg y))
    have h := le_of_mul_le_mul_right hcross (sq_pos_of_ne_zero hz)
    dsimp [x,y] at h
    nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
