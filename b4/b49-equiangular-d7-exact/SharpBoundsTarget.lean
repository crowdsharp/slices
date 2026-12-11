import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec for equiangular lines in `ℝ^7` (`N(7) ≥ C`):
    existence of `M` unit vectors (`C ≤ M`) and common angle cosine `α ∈ [0, 1)` such that
    `|⟨v_i, v_j⟩| = α` for all `i ≠ j`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 7 → ℝ) (α : ℝ),
    C ≤ (M : ℝ) ∧ 0 ≤ α ∧ α < 1 ∧
    (∀ i : Fin M, (∑ k : Fin 7, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → |∑ k : Fin 7, v i k * v j k| = α)

end SharpBounds

namespace SharpBounds
private def Z : Fin 28 → Fin (7+1) → ℤ := ![![3, 3, -1, -1, -1, -1, -1, -1], ![3, -1, 3, -1, -1, -1, -1, -1], ![3, -1, -1, 3, -1, -1, -1, -1], ![3, -1, -1, -1, 3, -1, -1, -1], ![3, -1, -1, -1, -1, 3, -1, -1], ![3, -1, -1, -1, -1, -1, 3, -1], ![3, -1, -1, -1, -1, -1, -1, 3], ![-1, 3, 3, -1, -1, -1, -1, -1], ![-1, 3, -1, 3, -1, -1, -1, -1], ![-1, 3, -1, -1, 3, -1, -1, -1], ![-1, 3, -1, -1, -1, 3, -1, -1], ![-1, 3, -1, -1, -1, -1, 3, -1], ![-1, 3, -1, -1, -1, -1, -1, 3], ![-1, -1, 3, 3, -1, -1, -1, -1], ![-1, -1, 3, -1, 3, -1, -1, -1], ![-1, -1, 3, -1, -1, 3, -1, -1], ![-1, -1, 3, -1, -1, -1, 3, -1], ![-1, -1, 3, -1, -1, -1, -1, 3], ![-1, -1, -1, 3, 3, -1, -1, -1], ![-1, -1, -1, 3, -1, 3, -1, -1], ![-1, -1, -1, 3, -1, -1, 3, -1], ![-1, -1, -1, 3, -1, -1, -1, 3], ![-1, -1, -1, -1, 3, 3, -1, -1], ![-1, -1, -1, -1, 3, -1, 3, -1], ![-1, -1, -1, -1, 3, -1, -1, 3], ![-1, -1, -1, -1, -1, 3, 3, -1], ![-1, -1, -1, -1, -1, 3, -1, 3], ![-1, -1, -1, -1, -1, -1, 3, 3]]

private theorem projected_dot {n N : ℕ} (z : Fin N → Fin (n+1) → ℤ) (t : ℝ)
    (ht : (n:ℝ)*t^2 - 2*t = 1) (hz : ∀ i, ∑ k, z i k = 0) (i j : Fin N) :
    (∑ k : Fin n, ((z i k.castSucc : ℝ) + t * z i (Fin.last n)) *
        ((z j k.castSucc : ℝ) + t * z j (Fin.last n))) =
      ((∑ k, z i k * z j k : ℤ) : ℝ) := by
  have zer (r : Fin N) : ∑ k : Fin n, (z r k.castSucc : ℝ) = - (z r (Fin.last n) : ℝ) := by
    have h := hz r
    rw [Fin.sum_univ_castSucc] at h
    exact_mod_cast (eq_neg_of_add_eq_zero_left h)
  push_cast
  rw [Fin.sum_univ_castSucc]
  simp only [add_mul,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,zer]
  nlinarith only [congrArg (fun q : ℝ => q * (z i (Fin.last n) : ℝ) * z j (Fin.last n)) ht]

private theorem normalized {N d : ℕ} (w : Fin N → Fin d → ℝ) (L : ℝ) (h : 0 < L) (i j : Fin N) :
    (∑ k, (w i k / Real.sqrt L) * (w j k / Real.sqrt L)) = (∑ k, w i k * w j k) / L := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt h.le]

theorem target_bound : target_pred (28) := by
  let t := (1+Real.sqrt 8)/7
  have ht : (7:ℝ)*t^2-2*t = 1 := by dsimp [t]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have zero : ∀ i, ∑ k, Z i k = 0 := by decide
  let w (i : Fin 28) (k : Fin 7) : ℝ := (Z i k.castSucc : ℝ) + t*Z i (Fin.last 7)
  have dot (i j : Fin 28) : ∑ k, w i k * w j k = ((∑ k, Z i k * Z j k : ℤ) : ℝ) := projected_dot (n:=7) Z t (by exact ht) zero i j
  have hz : ∀ i, ∑ k, Z i k * Z i k = 24 := by decide
  have hp : ∀ i j, i ≠ j → (∑ k, Z i k * Z j k = 8 ∨ ∑ k, Z i k * Z j k = -8) := by decide
  have diag (i) : ∑ k, w i k * w i k = 24 := by rw [dot,hz]; norm_num
  have pair (i j) (hij : i ≠ j) : |∑ k, w i k * w j k| = 8 := by
    rw [dot]; rcases hp i j hij with h | h <;> rw [h] <;> norm_num
  have pos : (0:ℝ) < 24 := by positivity
  let v (i : Fin 28) (k : Fin 7) := w i k / Real.sqrt 24
  refine ⟨28,v,8/24, by norm_num, by positivity, (div_lt_one pos).2 (by norm_num), ?_, ?_⟩
  · intro i
    simp only [v,sq,normalized w 24 pos, diag, div_self pos.ne']
  · intro i j hij
    simp only [v,normalized w 24 pos,abs_div,abs_of_pos pos]
    rw [pair i j hij]
end SharpBounds

#print axioms SharpBounds.target_bound
