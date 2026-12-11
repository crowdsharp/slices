import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Google PageRank α = 17/20 Damped Walk L¹ Contraction Factor (‖Gᵀ(p − q)‖₁ ≤ C · ‖p − q‖₁) (`pagerank-damping-contraction-factor`):
    Exact sharp L1 contraction rate C = 17/20 = 0.85 for 85%-damped PageRank operators. -/
def PagerankDampingContractionFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (v p q : Fin n → ℝ),
    2 ≤ n →
    (∀ i j : Fin n, 0 ≤ P i j) →
    (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
    (∑ i : Fin n, p i = 1) → (∑ i : Fin n, q i = 1) →
    (∑ j : Fin n, |∑ i : Fin n, ((17 / 20 : ℝ) * P i j + (3 / 20 : ℝ) * v j) * (p i - q i)|) ≤
      C * (∑ i : Fin n, |p i - q i|)

end SharpBounds

namespace SharpBounds
theorem target_bound : PagerankDampingContractionFactorBound (17/20) := by
  intro n P v p q _ hP hr hp hq
  let d i := p i-q i
  have hd : ∑ i,d i=0 := by simp [d,Finset.sum_sub_distrib,hp,hq]
  have he j : (∑ i, ((17/20:ℝ)*P i j+(3/20:ℝ)*v j)*d i) =
      (17/20:ℝ)*∑ i,P i j*d i := by
    simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,hd,mul_zero,add_zero]
  change (∑ j, |∑ i, ((17/20:ℝ)*P i j+(3/20:ℝ)*v j)*d i|) ≤ (17/20:ℝ)*∑ i,|d i|
  simp only [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤17/20),←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ∑ j,∑ i, |P i j*d i| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [abs_mul,abs_of_nonneg (hP _ _),←Finset.sum_mul,hr,one_mul]
end SharpBounds

#print axioms SharpBounds.target_bound
