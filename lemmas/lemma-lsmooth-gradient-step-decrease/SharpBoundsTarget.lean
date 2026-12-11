import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- L-Smooth Quadratic Upper-Bound Gradient Step Decrease (f(x − (1/L)g) ≤ f(x) − ‖g‖₂² / (2L)) (`lemma-lsmooth-gradient-step-decrease`): Minimizing the L-smooth quadratic model over step y = x − (1/L)g yields the exact gradient descent step progress −‖g‖₂²/(2L). -/
def lemma_lsmooth_gradient_step_decrease_spec : Prop :=
  ∀ (d : ℕ) (L fx fy : ℝ) (x y g : Fin d → ℝ),
    0 < L →
    (∀ j : Fin d, y j = x j - (1 / L) * g j) →
    fy ≤ fx + (∑ j : Fin d, g j * (y j - x j)) + (L / 2) * (∑ j : Fin d, (y j - x j) ^ 2) →
    fy ≤ fx - (1 / (2 * L)) * (∑ j : Fin d, (g j) ^ 2)

theorem target_lemma : lemma_lsmooth_gradient_step_decrease_spec := by
  intro d L fx fy x y g hL ys model
  have h (j) : y j-x j = -(1/L)*g j := by rw [ys]; ring
  simp_rw [h] at model
  have a (j) : g j * (-(1/L)*g j) = -(1/L) * (g j)^2 := by ring
  have b (j) : (-(1/L)*g j)^2 = (1/L)^2 * (g j)^2 := by ring
  simp_rw [a,b] at model
  rw [← Finset.mul_sum,← Finset.mul_sum] at model
  apply model.trans_eq
  field_simp [hL.ne']
  <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
