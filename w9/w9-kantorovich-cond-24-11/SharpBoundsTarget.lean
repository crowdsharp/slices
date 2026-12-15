import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-kantorovich-cond-24-11` — Matrix Analysis · Kantorovich Conditioning):
    Kantorovich Reverse Cauchy–Schwarz Constant on Spectral Interval [11, 24] (κ = 24/11).
    Dimension-free Kantorovich (1948) reverse Cauchy–Schwarz constant for positive spectra in [11, 24] (condition ratio κ = 24/11): sharp value (p+q)²/(4pq) = 1225/1056 vs. elementary ratio bound 24/11. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (11 : ℝ) ≤ x i ∧ x i ≤ (24 : ℝ)) →
    (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤ C * (∑ i : Fin n, w i) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1225/1056 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x h
  have xpos (i : Fin n) : 0 < x i :=
    lt_of_lt_of_le (by norm_num) (h i).2.1
  have hi (i : Fin n) :
      w i*x i + (264 : ℝ)*(w i/x i) ≤ (35 : ℝ)*w i := by
    obtain ⟨hw, hlo, hhi⟩ := h i
    apply le_of_mul_le_mul_right ?_ (xpos i)
    have hz := mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ (xpos i).ne']
    nlinarith only [hz]
  let A : ℝ := ∑ i, w i*x i
  let B : ℝ := ∑ i, w i/x i
  let m : ℝ := ∑ i, w i
  have hm : A + (264 : ℝ)*B ≤ (35 : ℝ)*m := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, A,B,m] using hs
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (h i).1 (xpos i).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg (h i).1 (xpos i).le
  have hpos : 0 ≤ A + (264 : ℝ)*B :=
    add_nonneg hA (mul_nonneg (by norm_num) hB)
  have hsq := pow_le_pow_left₀ hpos hm 2
  change A * B ≤ (1225/1056 : ℝ) * m^2
  nlinarith only [hsq, sq_nonneg (A - (264 : ℝ)*B)]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) :
    (1225/1056 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![1,1]
  let x : Fin 2 → ℝ := ![24,11]
  have h := hc.2 2 w x (by intro i; fin_cases i <;> norm_num [w,x])
  norm_num [w,x,Fin.sum_univ_two] at h
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
