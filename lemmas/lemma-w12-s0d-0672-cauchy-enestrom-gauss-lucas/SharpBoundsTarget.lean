import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0672-cauchy-enestrom-gauss-lucas`) feeding `summit-cauchy-enestrom-gauss-lucas` (Cauchy, Fujiwara, Eneström–Kakeya, Gauss–Lucas & Samuelson):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (17, 18)) -/
def w12_s0d_0672_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((17 : ℝ) * u i + (18 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((17 : ℝ) * u i - (18 : ℝ) * v i) ^ 2) =
      (578 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (648 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0672_spec := by
  intro n u v
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
