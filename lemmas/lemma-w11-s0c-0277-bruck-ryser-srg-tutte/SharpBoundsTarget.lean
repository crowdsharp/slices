import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0277-bruck-ryser-srg-tutte`) feeding `summit-bruck-ryser-srg-tutte` (Bruck–Ryser Obstruction, Moore Graphs & Tutte Polynomials Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 20, Offset 8) -/
def w11_s0c_0277_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((20 : ℝ) * M i j + (8 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((20 : ℝ) * M i j + (8 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0277_spec := by
  intro r c M
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : Fin r × Fin c => (20:ℝ)*M i.1 i.2+8)
  simpa [Fintype.sum_prod_type, Nat.cast_mul] using h
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
