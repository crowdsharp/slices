import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0533-w13-wheel-zagreb1-asymp`) feeding `summit-w13-wheel-zagreb1-asymp` (Wheel Graph W_n First Zagreb Index M₁(W_n) Asymptotic Horizon Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 42/14) -/
def w10_s0b_0533_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((42 : ℝ) / (14 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((84 : ℝ) / (14 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas








private theorem pairEnergy (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i)^2) - (∑ i : Fin n, x i)^2) := by
  have inner (i : Fin n) : (∑ j : Fin n, (x i-x j)^2) =
      (n : ℝ)*(x i)^2+(∑ j : Fin n, (x j)^2)-(2*x i)*(∑ j : Fin n, x j) := by
    calc
      _ = ∑ j : Fin n, ((x i)^2+(x j)^2-(2*x i)*x j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [nsmul_eq_mul]
  simp_rw [inner]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

theorem target_lemma : w10_s0b_0533_spec := by
  intro n x
  rw [pairEnergy]
  ring







end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
