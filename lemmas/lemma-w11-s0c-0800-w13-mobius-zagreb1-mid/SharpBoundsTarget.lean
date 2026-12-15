import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0800-w13-mobius-zagreb1-mid`) feeding `summit-w13-mobius-zagreb1-mid` (Möbius Ladder M_n First Zagreb Index M₁(M_n) Mid-Scale Envelope Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 27, Offset 20) -/
def w11_s0c_0800_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((27 : ℝ) * M i j + (20 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((27 : ℝ) * M i j + (20 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
private theorem finite_square_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i)^2 ≤ (n : ℝ)*(∑ i, (x i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

theorem target_lemma : w11_s0c_0800_spec := by
  intro r c M
  let z (i : Fin r) (j : Fin c) := (27 : ℝ)*M i j + 20
  have hrow : (∑ i : Fin r, (∑ j : Fin c, z i j)^2) ≤
      (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, (z i j)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => finite_square_sum (z i))
  exact (finite_square_sum (fun i => ∑ j, z i j)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg r))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
