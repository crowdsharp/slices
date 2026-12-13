import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0957-w7-kbonacci-growth-rates`) feeding `summit-w7-kbonacci-growth-rates` (k-Bonacci Perron–Frobenius Growth Constants r_k → 2 Summit):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 15/25) -/
def w12_s0d_0957_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((15 : ℝ) / (25 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((30 : ℝ) / (25 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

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

theorem target_lemma : w12_s0d_0957_spec := by
  intro n x
  rw [pairEnergy]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
