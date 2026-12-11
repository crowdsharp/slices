import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec for equiangular lines in `ℝ^3` (`N(3) ≥ C`):
    existence of `M` unit vectors (`C ≤ M`) and common angle cosine `α ∈ [0, 1)` such that
    `|⟨v_i, v_j⟩| = α` for all `i ≠ j`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 3 → ℝ) (α : ℝ),
    C ≤ (M : ℝ) ∧ 0 ≤ α ∧ α < 1 ∧
    (∀ i : Fin M, (∑ k : Fin 3, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → |∑ k : Fin 3, v i k * v j k| = α)

end SharpBounds

namespace SharpBounds
private theorem normalized {N d : ℕ} (w : Fin N → Fin d → ℝ) (L : ℝ) (h : 0 < L) (i j : Fin N) :
    (∑ k, (w i k / Real.sqrt L) * (w j k / Real.sqrt L)) = (∑ k, w i k * w j k) / L := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt h.le]

theorem target_bound : target_pred (6) := by
  let t : ℝ := (1+Real.sqrt 5)/2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t^2 = t+1 := by dsimp [t]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  let L := t + 2
  have hgap : t < L := by dsimp [L]; linarith
  have hL : 0 < L := ht.trans hgap
  let w : Fin 6 → Fin 3 → ℝ := ![![0, 1, t], ![0, 1, -t], ![1, t, 0], ![1, -t, 0], ![t, 0, 1], ![-t, 0, 1]]
  have diag (i : Fin 6) : (∑ k, w i k * w i k) = L := by
    fin_cases i <;> norm_num [w,L,Fin.sum_univ_succ] <;> nlinarith only [ht2]
  have pair (i j : Fin 6) (h : i ≠ j) : |∑ k, w i k * w j k| = t := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | (norm_num [w,Fin.sum_univ_succ,abs_of_pos ht,abs_of_neg (neg_neg_of_pos ht)] <;> first | (rw [show 1 + -(t*t) = -t by nlinarith only [ht2], abs_neg, abs_of_pos ht]) | (apply (abs_eq (le_of_lt ht)).2; first | left; nlinarith only [ht2] | right; nlinarith only [ht2]))
  have pos : (0:ℝ) < L := by positivity
  let v (i : Fin 6) (k : Fin 3) := w i k / Real.sqrt L
  refine ⟨6,v,t/L, by norm_num, by positivity, (div_lt_one pos).2 (by linarith), ?_, ?_⟩
  · intro i
    simp only [v,sq,normalized w L pos, diag, div_self pos.ne']
  · intro i j hij
    simp only [v,normalized w L pos,abs_div,abs_of_pos pos]
    rw [pair i j hij]
end SharpBounds

#print axioms SharpBounds.target_bound
