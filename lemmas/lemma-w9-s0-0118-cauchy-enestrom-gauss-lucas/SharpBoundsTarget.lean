import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0118-cauchy-enestrom-gauss-lucas`) feeding `summit-cauchy-enestrom-gauss-lucas` (Cauchy, Fujiwara, Eneström–Kakeya, Gauss–Lucas & Samuelson):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (8, 5)) -/
def w9_s0_0118_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((8 : ℝ) * u i + (5 : ℝ) * v i) ^ 2 + ((8 : ℝ) * u i - (5 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((64 : ℝ) * (u i) ^ 2 + (25 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0118_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
