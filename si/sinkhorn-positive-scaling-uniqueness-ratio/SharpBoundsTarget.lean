import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Sinkhorn Positive Doubly-Stochastic Scaling Rigidity Ratio (max_i u_i / min_k u_k ≤ C = 1) (`sinkhorn-positive-scaling-uniqueness-ratio`):
    Exact sharp ratio C = 1 proving projective uniqueness of Sinkhorn diagonal scalings on positive matrices. -/
def SinkhornPositiveScalingUniquenessRatioBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → ℝ) (u v : Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 < M i j) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    (∀ i : Fin n, 0 < u i ∧ 0 < v i) →
    (∀ i : Fin n, ∑ j : Fin n, u i * M i j * v j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, u i * M i j * v j = 1) →
    ∀ i k : Fin n, u i ≤ C * u k

end SharpBounds

namespace SharpBounds
theorem target_bound : SinkhornPositiveScalingUniquenessRatioBound (1) := by
  intro n M u v hn hM hrow hcol huv hrow' hcol' i k
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨p,_,hmin⟩ := Finset.univ.exists_min_image u ⟨z,Finset.mem_univ _⟩
  have hv (j : Fin n) : u p * v j ≤ 1 := by
    calc
      u p * v j = ∑ t, M t j * (u p * v j) := by rw [← Finset.sum_mul, hcol, one_mul]
      _ ≤ ∑ t, u t * M t j * v j := by
        apply Finset.sum_le_sum
        intro t _
        calc
          M t j * (u p * v j) = u p * M t j * v j := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmin t (Finset.mem_univ _)) (hM t j).le) (huv j).2.le
      _ = 1 := hcol' j
  have zero : ∑ j, (M p j - u p * M p j * v j) = 0 := by
    rw [Finset.sum_sub_distrib,hrow,hrow',sub_self]
  have nonneg (j : Fin n) : 0 ≤ M p j - u p * M p j * v j := by
    nlinarith only [mul_nonneg (hM p j).le (sub_nonneg.mpr (hv j))]
  have equal (j : Fin n) : v j = 1 / u p := by
    apply (eq_div_iff (huv p).1.ne').mpr
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => nonneg t)).mp zero j (Finset.mem_univ _)
    have prod : M p j * (1 - v j * u p) = 0 := by nlinarith only [hj]
    linarith [(mul_eq_zero.mp prod).resolve_left (hM p j).ne']
  have same (t : Fin n) : u t = u p := by
    have ht := hrow' t
    simp only [equal, ← Finset.sum_mul, ← Finset.mul_sum, hrow, mul_one] at ht
    rw [one_div, ← div_eq_mul_inv] at ht
    simpa using (div_eq_iff (huv p).1.ne').mp ht
  rw [same i,same k,one_mul]
end SharpBounds

#print axioms SharpBounds.target_bound
