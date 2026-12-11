import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0786-sos-hilbert17-motzkin-planted-clique`) feeding `summit-sos-hilbert17-motzkin-planted-clique` (Sum-of-Squares (SOS), Hilbert's 17th Problem, Motzkin & Planted Clique Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (8/29, 21/29)) -/
def w12_s0d_0786_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((8 : ℝ) / (29 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (29 : ℝ)) * (v i) ^ 2 -
      (((8 : ℝ) / (29 : ℝ)) * u i + ((21 : ℝ) / (29 : ℝ)) * v i) ^ 2)) =
      ((168 : ℝ) / (841 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0786_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
