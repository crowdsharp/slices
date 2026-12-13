import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0467-w6-stirling-second-kind`) feeding `summit-w6-stirling-second-kind` (Stirling Numbers of the Second Kind S(n, k) Set-Partition Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 38, Offset 12) -/
def w11_s0c_0467_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((38 : ℝ) * M i j + (12 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((38 : ℝ) * M i j + (12 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w11_s0c_0467_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ij : Fin r × Fin c => (38 : ℝ)*M ij.1 ij.2 + 12) (fun _ => (1 : ℝ))
  simpa [Fintype.sum_prod_type, Fintype.card_prod, nsmul_eq_mul, mul_comm, mul_assoc,
    mul_left_comm] using h
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
