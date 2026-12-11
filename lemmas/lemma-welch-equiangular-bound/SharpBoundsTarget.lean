import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Welch / Rankin Second-Moment Bound on Spherical Codes -/
noncomputable def lemma_welch_equiangular_bound_spec : Prop :=
  ∀ (d M : ℕ) (v : Fin M → Fin d → ℝ),
    1 ≤ d →
    (∀ i : Fin M, (∑ k : Fin d, (v i k) ^ 2) = 1) →
    ((M : ℝ) ^ 2) / (d : ℝ) ≤
      ∑ i : Fin M, ∑ j : Fin M, (∑ k : Fin d, v i k * v j k) ^ 2

theorem target_lemma : lemma_welch_equiangular_bound_spec := by
  classical
  intro d M v hd hv
  let A : Matrix (Fin M) (Fin d) ℝ := Matrix.of v
  let S := A.transpose * A
  let G := A * A.transpose
  have symG (i j : Fin M) : G i j = G j i := by simp [G,Matrix.mul_apply,mul_comm]
  have symS (i j : Fin d) : S i j = S j i := by simp [S,Matrix.mul_apply,mul_comm]
  have tr : ∑ k, S k k = (M:ℝ) := by
    change S.trace = _
    rw [show S.trace = G.trace from Matrix.trace_mul_comm _ _]
    have diag (i : Fin M) : G i i = 1 := by simpa [G,A,Matrix.mul_apply,sq] using hv i
    simp [Matrix.trace, Matrix.diag, diag]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun k => S k k)
  rw [tr] at hcs
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  have diagLe : ∑ k, S k k ^ 2 ≤ (S*S).trace := by
    apply Finset.sum_le_sum
    intro k _
    change S k k ^ 2 ≤ ∑ j, S k j * S j k
    have each (j : Fin d) : S k j * S j k = S k j ^ 2 := by rw [← symS k j, sq]
    simp_rw [each]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (S k i)) (Finset.mem_univ k)
  have swap : (S*S).trace = (G*G).trace := by
    dsimp [S,G]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm A.transpose]
    simp only [Matrix.mul_assoc]
  rw [swap] at diagLe
  have geom : (G*G).trace = ∑ i, ∑ j, (∑ k, v i k*v j k)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, G i j * G j i) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [← symG i j, ← sq]
    rfl
  rw [geom] at diagLe
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < d by omega))).2
  simpa [mul_comm] using hcs.trans (mul_le_mul_of_nonneg_left diagLe (Nat.cast_nonneg d))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
