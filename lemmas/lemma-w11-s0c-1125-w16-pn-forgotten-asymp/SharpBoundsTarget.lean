import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1125-w16-pn-forgotten-asymp`) feeding `summit-w16-pn-forgotten-asymp` (Path Graph P_n Forgotten Index F(P_n) Asymptotic Horizon Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 8, Offset 28) -/
def w11_s0c_1125_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((8 : ℝ) * M i j + (28 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((8 : ℝ) * M i j + (28 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas





theorem target_lemma : w11_s0c_1125_spec := by
  intro r c M
  let f : Fin r × Fin c → ℝ := fun ij => 8 * M ij.1 ij.2 + 28
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  have h' : (∑ ij : Fin r × Fin c, f ij)^2 ≤
      (r : ℝ)*(c : ℝ)*(∑ ij : Fin r × Fin c, (f ij)^2) := by
    simpa [nsmul_eq_mul, Nat.cast_mul, mul_comm] using h
  simpa only [Fintype.sum_prod_type, f] using h'




end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
