import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-122-2-random-regular-graph-alon-friedm`) feeding `summit-w10-random-regular-graph-alon-friedman-ramanujan-frontier` (Random d-Regular Graph Non-Asymptotic Second-Eigenvalue Tail Constant Frontier):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 21/24) -/
def w10_new_122_2_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((21 : ℝ) / (24 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((42 : ℝ) / (24 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas


private theorem pairEnergy (n : ℕ) (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (x i - x j)^2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i)^2) - (∑ i : Fin n, x i)^2) := by
  have inner (i : Fin n) : (∑ j : Fin n, (x i-x j)^2) =
      (n : ℝ)*(x i)^2+(∑ j : Fin n, (x j)^2)-(2*x i)*(∑ j : Fin n, x j) := by
    calc
      _ = ∑ j : Fin n, ((x i)^2+(x j)^2-(2*x i)*x j) := by
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [nsmul_eq_mul]
  simp_rw [inner]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

theorem target_lemma : w10_new_122_2_spec := by
  intro n x
  rw [pairEnergy]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
