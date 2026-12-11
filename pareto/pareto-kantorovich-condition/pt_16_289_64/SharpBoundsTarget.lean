import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Kantorovich Condition Number κ vs. Distortion (κ+1)²/(4κ) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 < x ∧ 1 ≤ y ∧ ∀ (n : ℕ) (v p : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, 1 ≤ v i ∧ v i ≤ x) → (∑ i, p i * v i) * (∑ i, p i / v i) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem weightedBound {n : ℕ} (lam w : Fin n → ℝ) {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (h : ∀ i, m ≤ lam i ∧ lam i ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i * lam i) * (∑ i, w i / lam i) ≤ (1/4) * ((M+m)^2/(m*M)) := by
  have hD := mul_pos hm (hm.trans_le hmM)
  let A := ∑ i, w i * lam i
  let B := ∑ i, w i / lam i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hm.le.trans (h i).1)
  have chord (i : Fin n) : w i / lam i * (m*M) ≤ w i * (M+m) - w i * lam i := by
    have hpos := hm.trans_le (h i).1
    have hsec : m*M ≤ (M+m-lam i) * lam i := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (h i).1) (sub_nonneg.mpr (h i).2)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hsec (hw i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => chord i)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at hsum
  change B * (m*M) ≤ M + m - A at hsum
  change A*B ≤ 1/4*((M+m)^2/(m*M))
  rw [← mul_div_assoc, le_div_iff₀ hD]
  nlinarith [sq_nonneg (2*A-(M+m)), mul_le_mul_of_nonneg_left hsum hA]

theorem target_point : pareto_pred (16) (289 / 64) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n v p hp hsum hv
  have h := weightedBound v p (m := 1) (M := 16) (by norm_num) (by norm_num) hv hp hsum
  norm_num at h ⊢
  exact h

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
