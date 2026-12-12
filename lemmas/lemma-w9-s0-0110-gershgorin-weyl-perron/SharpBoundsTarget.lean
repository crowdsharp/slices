import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0110-gershgorin-weyl-perron`) feeding `summit-gershgorin-weyl-perron` (Gershgorin, Weyl, Hoffman–Wielandt & Perron–Frobenius):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (37, 4)) -/
def w9_s0_0110_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((37 : ℝ) * u i + (4 : ℝ) * v i) ^ 2 + ((37 : ℝ) * u i - (4 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((1369 : ℝ) * (u i) ^ 2 + (16 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0110_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
