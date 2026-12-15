import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-cassels-reverse-cauchy-1-2` — Matrix Analysis · Cassels–Kantorovich Conditioning):
    Cassels Weighted Multiplicative Reverse Cauchy–Schwarz Constant on Ratio Cone [1, 2].
    J. W. S. Cassels's (1951) exact weighted multiplicative reverse Cauchy–Schwarz constant (p+q)²/(4pq) = 9/8 for ratio cone [1, 2], sharpening the uncoupled ratio bound (p/q)² = 4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ y i ∧ (1 : ℝ) * y i ≤ x i ∧ x i ≤ (2 : ℝ) * y i) →
    (∑ i : Fin n, w i * (x i) ^ 2) * (∑ i : Fin n, w i * (y i) ^ 2) ≤
      C * (∑ i : Fin n, w i * x i * y i) ^ 2

end SharpBounds

namespace SharpBounds
/- @donor: weighted-cassels-ratio-cone | Cassels reverse Cauchy inequality for a positive ratio interval -/
theorem weighted_cassels {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (w x y : Fin n → ℝ)
    (h : ∀ i, 0 ≤ w i ∧ 0 ≤ y i ∧ p * y i ≤ x i ∧ x i ≤ q * y i) :
    (∑ i, w i * (x i)^2) * (∑ i, w i * (y i)^2) ≤
      (p+q)^2 / (4*p*q) * (∑ i, w i * x i * y i)^2 := by
  let A := ∑ i, w i * (x i)^2
  let B := ∑ i, w i * (y i)^2
  let T := ∑ i, w i * x i * y i
  have hterm (i : Fin n) :
      w i * (x i)^2 + (p*q) * (w i * (y i)^2) ≤ (p+q) * (w i * x i * y i) := by
    obtain ⟨hw, _, hxlo, hxhi⟩ := h i
    have g := mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hxlo) (sub_nonneg.mpr hxhi))
    nlinarith only [g]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change A + p*q*B ≤ (p+q)*T at hsum
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (sq_nonneg _)
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (sq_nonneg _)
  have hnon : 0 ≤ A + p*q*B := add_nonneg ha (mul_nonneg (mul_pos hp hq).le hb)
  have hsq := pow_le_pow_left₀ hnon hsum 2
  change A*B ≤ (p+q)^2 / (4*p*q) * T^2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 4*p*q)).2
  calc
    A*B*(4*p*q) ≤ (A+p*q*B)^2 := by nlinarith only [sq_nonneg (A-p*q*B)]
    _ ≤ ((p+q)*T)^2 := hsq
    _ = (p+q)^2*T^2 := by ring

example (w x y : Fin 1 → ℝ)
    (h : ∀ i, 0 ≤ w i ∧ 0 ≤ y i ∧ x i = y i) :
    (∑ i, w i * (x i)^2) * (∑ i, w i * (y i)^2) ≤ (∑ i, w i * x i * y i)^2 := by
  have hb := weighted_cassels (p := 1) (q := 1) (by norm_num) (by norm_num) w x y (by
    intro i
    obtain ⟨hw, hy, hxy⟩ := h i
    simp [hxy, hw, hy])
  norm_num at hb ⊢
  exact hb

/- @end_donor -/

theorem target_bound : target_pred (9/8 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x y h
  have hc := weighted_cassels (p := 1) (q := 2) (by norm_num) (by norm_num) w x y h
  norm_num at hc ⊢
  exact hc

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (9/8 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![2, 1]
  let x : Fin 2 → ℝ := ![1, 2]
  let y : Fin 2 → ℝ := ![1, 1]
  have hw := h.2 2 w x y (by
    intro i
    fin_cases i <;> norm_num [w, x, y])
  norm_num [w, x, y, Fin.sum_univ_two] at hw
  linarith only [hw]
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
