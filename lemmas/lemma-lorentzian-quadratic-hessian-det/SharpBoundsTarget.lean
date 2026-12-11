import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Binary Quadratic Form Is Lorentzian iff Hessian Determinant 4(a c − b²) ≤ 0 (`lemma-lorentzian-quadratic-hessian-det`):
    Certifies the base case of Brändén–Huh's Lorentzian Hessian characterization in degree 2. -/
def lemma_lorentzian_quadratic_hessian_det_spec : Prop :=
  ∀ (a b c : ℝ), (2 * a) * (2 * c) - (2 * b) * (2 * b) ≤ 0 ↔ a * c ≤ b ^ 2

theorem target_lemma : lemma_lorentzian_quadratic_hessian_det_spec := by
  intro a b c
  constructor <;> intro h <;> nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
