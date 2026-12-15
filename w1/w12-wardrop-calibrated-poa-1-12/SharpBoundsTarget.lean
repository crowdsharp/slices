import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-wardrop-calibrated-poa-1-12` — Algorithmic Game Theory · Network Routing Equilibria):
    Calibrated Wardrop Affine Congestion Price of Anarchy at Congestion-to-Free-Flow Ratio 12/1.
    Exact calibrated Wardrop Price of Anarchy 4(p+q)/(3p+4q) = 13/10 when congestion delay b_e x_e is at most (12/1) times free-flow delay a_e, strictly sharpening Roughgarden & Tardos's uncalibrated 4/3 bound. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (a b x y : Fin n → ℝ),
    (∀ e : Fin n, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ x e ∧ 0 ≤ y e ∧ (1 : ℝ) * b e * x e ≤ (12 : ℝ) * a e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ (∑ e : Fin n, (a e + b e * x e) * y e) →
    (∑ e : Fin n, (a e + b e * x e) * x e) ≤ C * (∑ e : Fin n, (a e + b e * y e) * y e)

end SharpBounds

namespace SharpBounds

/- @donor: Calibrated Wardrop inequality for affine congestion costs -/
private theorem calibrated_cost_comparison
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (n : ℕ) (a b x y : Fin n → ℝ)
    (h : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ x i ∧ 0 ≤ y i ∧ p * b i * x i ≤ q * a i)
    (hVI : (∑ i, (a i + b i * x i) * x i) ≤ (∑ i, (a i + b i * x i) * y i)) :
    (∑ i, (a i + b i * x i) * x i) ≤
      (4 * (p + q) / (4 * p + 3 * q)) * (∑ i, (a i + b i * y i) * y i) := by
  have edge_bound (i : Fin n) :
      (4 * (p + q)) * ((a i + b i * x i) * y i) ≤
        (4 * (p + q)) * ((a i + b i * y i) * y i) + q * ((a i + b i * x i) * x i) := by
    obtain ⟨_, hb, hx, _, hcal⟩ := h i
    have hs := mul_nonneg (show 0 ≤ 4 * (p + q) * b i by positivity) (sq_nonneg (y i - x i / 2))
    have hl := mul_nonneg hx (sub_nonneg.mpr hcal)
    nlinarith only [hs, hl]
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun i _ => edge_bound i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  have weighted_vi := mul_le_mul_of_nonneg_left hVI (show 0 ≤ 4 * (p + q) by positivity)
  have balance :
      (4 * p + 3 * q) * (∑ i, (a i + b i * x i) * x i) ≤
        (4 * (p + q)) * (∑ i, (a i + b i * y i) * y i) := by
    nlinarith only [summed, weighted_vi]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < 4 * p + 3 * q by positivity)).2
  rw [mul_comm]
  exact balance
/- @end_donor -/

theorem target_bound : target_pred (13 / 10) := by
  refine ⟨by norm_num, ?_⟩
  intro n a b x y h hVI
  have hc := calibrated_cost_comparison (1) (12) (by norm_num) (by norm_num)
    n a b x y h hVI
  convert hc using 1 <;> ring

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (13 / 10 : ℝ) ≤ C := by
  let a : Fin 2 → ℝ := ![1, 13]
  let b : Fin 2 → ℝ := ![12, 0]
  let x : Fin 2 → ℝ := ![1, 0]
  let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw := h.2 2 a b x y (by
    intro i
    fin_cases i <;> norm_num [a, b, x, y]) (by
      norm_num [a, b, x, y, Fin.sum_univ_two])
  norm_num [a, b, x, y, Fin.sum_univ_two] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
