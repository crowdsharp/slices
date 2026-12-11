import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Line-Search Steepest-Descent Single-Step Contraction Rate at Condition Number κ = 9 (1 − 1/K(9) ≤ C = 16/25) (`steepest-descent-kappa9-contraction-cap`):
    Exact sharp steepest-descent single-step contraction ceiling C = 16/25 at condition number kappa = 9. -/
def SteepestDescentKappa9ContractionCapBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (lam w : Fin n → ℝ) (m : ℝ),
    1 ≤ n → 0 < m →
    (∀ i : Fin n, m ≤ lam i ∧ lam i ≤ 9 * m) →
    (∀ i : Fin n, 0 ≤ w i) → (∑ i : Fin n, w i = 1) →
    1 - (1 / ((∑ i : Fin n, w i * lam i) * (∑ i : Fin n, w i / lam i))) ≤ C

end SharpBounds

namespace SharpBounds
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
theorem target_bound : SteepestDescentKappa9ContractionCapBound (16/25) := by
  intro n lam w m _ hm h hw hs
  have hu := weightedBound lam w hm (by linarith : m ≤ 9*m) h hw hs
  have he : (1/4 : ℝ)*((9*m+m)^2/(m*(9*m))) = 25/9 := by
    field_simp
    <;> ring
  rw [he] at hu
  obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
    by_contra! hz
    have he' (i : Fin n) : w i = 0 := le_antisymm (hz i) (hw i)
    simp [he'] at hs
  have ha : 0 < ∑ i, w i * lam i := Finset.sum_pos'
    (fun i _ => mul_nonneg (hw i) (hm.le.trans (h i).1))
    ⟨j,Finset.mem_univ _,mul_pos hj (hm.trans_le (h j).1)⟩
  have hb : 0 < ∑ i, w i / lam i := Finset.sum_pos'
    (fun i _ => div_nonneg (hw i) (hm.le.trans (h i).1))
    ⟨j,Finset.mem_univ _,div_pos hj (hm.trans_le (h j).1)⟩
  have hc : (9/25 : ℝ) ≤ 1 / ((∑ i, w i * lam i) * ∑ i, w i / lam i) := by
    apply (le_div_iff₀ (mul_pos ha hb)).mpr
    linarith
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
