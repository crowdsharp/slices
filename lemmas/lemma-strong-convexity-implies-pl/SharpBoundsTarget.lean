import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- μ-Strong Convexity Implies μ-Polyak–Łojasiewicz Gradient Dominance (`lemma-strong-convexity-implies-pl`): Minimizing the μ-strongly convex quadratic lower bound at y = x − (1/μ)g yields f* ≥ f(x) − ‖g‖₂²/(2μ), immediately establishing the μ-PL condition. -/
def lemma_strong_convexity_implies_pl_spec : Prop :=
  ∀ (d : ℕ) (μ fx f_star : ℝ) (x x_star g : Fin d → ℝ),
    0 < μ →
    f_star ≥ fx + (∑ j : Fin d, g j * (x_star j - x j)) + (μ / 2) * (∑ j : Fin d, (x_star j - x j) ^ 2) →
    2 * μ * (fx - f_star) ≤ ∑ j : Fin d, (g j) ^ 2

theorem target_lemma : lemma_strong_convexity_implies_pl_spec := by
  intro d μ f z x y g hp h
  have sq (j : Fin d) : 0 ≤ (g j)^2 + (2*μ)*(g j*(y j-x j)) + μ^2*(y j-x j)^2 := by
    nlinarith only [sq_nonneg (g j+μ*(y j-x j))]
  have hh := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => sq j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left h hp.le]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
