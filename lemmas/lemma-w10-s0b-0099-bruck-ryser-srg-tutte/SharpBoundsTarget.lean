import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0099-bruck-ryser-srg-tutte`) feeding `summit-bruck-ryser-srg-tutte` (Bruck–Ryser Obstruction, Moore Graphs & Tutte Polynomials Summit):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 18/4) -/
def w10_s0b_0099_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((18 : ℝ) / (4 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((36 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0099_spec := by
  intro n x
  have hq (a b : ℝ) : (a-b)^2 = a^2+b^2-2*a*b := by ring
  have cross : (∑ i : Fin n, ∑ j : Fin n, 2*x i*x j) = 2*(∑ i : Fin n, x i)^2 := by
    calc
      _ = ∑ i : Fin n, (2*x i)*(∑ j : Fin n, x j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = (∑ i : Fin n, 2*x i)*(∑ j : Fin n, x j) := by rw [Finset.sum_mul]
      _ = _ := by rw [← Finset.mul_sum]; ring
  simp_rw [hq,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [cross]
  simp [Finset.sum_const,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
