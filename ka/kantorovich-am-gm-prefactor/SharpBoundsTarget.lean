import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kantorovich Reversed Cauchy–Schwarz Universal Prefactor ((∑ w_i λ_i)(∑ w_i / λ_i) ≤ C · (M + m)² / (m M), C = 1/4) (`kantorovich-am-gm-prefactor`):
    Exact sharp constant C = 1/4 in Kantorovich's Inequality. -/
def KantorovichAmGmPrefactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (lam w : Fin n → ℝ) (m M : ℝ),
    1 ≤ n → 0 < m → m ≤ M →
    (∀ i : Fin n, m ≤ lam i ∧ lam i ≤ M) →
    (∀ i : Fin n, 0 ≤ w i) → (∑ i : Fin n, w i = 1) →
    (∑ i : Fin n, w i * lam i) * (∑ i : Fin n, w i / lam i) ≤ C * (((M + m) ^ 2) / (m * M))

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
theorem target_bound : KantorovichAmGmPrefactorBound (1/4) := by
  intro n lam w m M _ hm hmM h hw hs
  exact weightedBound lam w hm hmM h hw hs
end SharpBounds

#print axioms SharpBounds.target_bound
