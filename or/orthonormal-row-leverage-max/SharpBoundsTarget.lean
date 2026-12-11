import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Orthonormal Frame Maximum Single-Row Leverage Ceiling (‖U_{i,:}‖₂² ≤ C) (`orthonormal-row-leverage-max`):
    Exact sharp upper bound C = 1 on row leverage scores of any orthonormal k-frame. -/
def OrthonormalRowLeverageMaxBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (U : Fin n → Fin k → ℝ),
    1 ≤ k → k ≤ n →
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    ∀ i : Fin n, (∑ r : Fin k, (U i r) ^ 2) ≤ C

end SharpBounds

namespace SharpBounds


/-- Orthonormal k-Frame Row Leverage Bounds (0 ≤ p_i ≤ 1 and ∑_i p_i = k) (`lemma-orthonormal-frame-row-leverage-bounds`): For any n × k matrix U with orthonormal columns (Uᵀ U = I_k), row leverage scores p_i = ∑_r U_{i,r}² satisfy 0 ≤ p_i ≤ 1 (Bessel's inequality) and sum to k. -/
def lemma_orthonormal_frame_row_leverage_bounds_spec : Prop :=
  ∀ (n k : ℕ) (U : Fin n → Fin k → ℝ),
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    (∀ i : Fin n, (∑ r : Fin k, (U i r) ^ 2) ≤ 1) ∧
    (∑ i : Fin n, ∑ r : Fin k, (U i r) ^ 2) = (k : ℝ)


private theorem frameEnergy {n k : ℕ} (U : Fin n → Fin k → ℝ) (v : Fin k → ℝ)
    (h : ∀ r s : Fin k,(∑ i,U i r*U i s)=if r=s then 1 else 0) :
    (∑ i,(∑ r,U i r*v r)^2) = ∑ r,(v r)^2 := by
  classical
  let g (i : Fin n) := ∑ r,U i r*v r
  have normal (r : Fin k) : (∑ i,U i r*g i)=v r := by
    calc
      _ = ∑ i,∑ s,(U i r*U i s)*v s := by simp only [g,Finset.mul_sum,mul_assoc]
      _ = ∑ s,∑ i,(U i r*U i s)*v s := Finset.sum_comm
      _ = ∑ s,(if r=s then (1:ℝ) else 0)*v s := by simp only [←Finset.sum_mul,h]
      _ = _ := by simp [ite_mul]
  calc
    _ = ∑ i,∑ r,(U i r*g i)*v r := by
      apply Finset.sum_congr rfl; intro i _
      rw [pow_two]
      change (∑ r,U i r*v r)*g i = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ r,∑ i,(U i r*g i)*v r := Finset.sum_comm
    _ = _ := by simp only [←Finset.sum_mul,normal,pow_two]

private theorem leverage : lemma_orthonormal_frame_row_leverage_bounds_spec := by
  intro n k U h
  constructor
  · intro i
    let l := ∑ r,(U i r)^2
    have same : (∑ r,U i r*U i r) = l := by simp [l,pow_two]
    have he := frameEnergy U (U i) h
    have hle := Finset.single_le_sum (f:=fun t : Fin n => (∑ r,U t r*U i r)^2) (fun t _ => sq_nonneg _) (Finset.mem_univ i)
    rw [same,he] at hle
    change l^2 ≤ l at hle
    change l ≤ 1
    by_contra! hc
    nlinarith [mul_pos (sub_pos.mpr hc) (lt_trans zero_lt_one hc)]
  · rw [Finset.sum_comm]
    simp [pow_two,h]


theorem target_bound : OrthonormalRowLeverageMaxBound (1) := by
  intro n k U _ _ h
  exact (leverage n k U h).1
end SharpBounds

#print axioms SharpBounds.target_bound
