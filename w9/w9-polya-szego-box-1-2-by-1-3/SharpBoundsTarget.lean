import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-polya-szego-box-1-2-by-1-3` — Analysis & Inequalities · Pólya–Szegő Duality):
    Pólya–Szegő Reverse Bilinear Cauchy–Schwarz Constant on [1, 2] × [1, 3].
    Pólya–Szegő (1925) reverse Cauchy–Schwarz constant for sequences u_i ∈ [1, 2] and v_i ∈ [1, 3]: sharp constant (1 + AB)²/(4AB) = 49/24 vs. naive ratio bound AB = 6. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, (1 : ℝ) ≤ u i ∧ u i ≤ (2 : ℝ) ∧ (1 : ℝ) ≤ v i ∧ v i ≤ (3 : ℝ)) →
    (∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, (v i) ^ 2) ≤ C * (∑ i : Fin n, u i * v i) ^ 2

end SharpBounds

namespace SharpBounds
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
    _ = (p+q)^2*T^2 := mul_pow _ _ _

theorem target_bound : target_pred (49/24 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n u v h
  have hw := weighted_cassels (p := 1 / 3) (q := 2) (by norm_num) (by norm_num)
    (fun _ => 1) u v (by
      intro i
      obtain ⟨hu, hu', hv, hv'⟩ := h i
      refine ⟨zero_le_one, zero_le_one.trans hv, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by norm_num : 0 < (3 : ℝ))]
        exact hv'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu zero_le_three)
      · exact hu'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv zero_le_two))
  simpa only [one_mul, show ((1/3 : ℝ) + 2)^2 / (4*(1/3)*2) = 49/24 by norm_num] using hw

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (49/24 : ℝ) ≤ C := by
  let u : Fin (3+2) → ℝ := Fin.append (fun _ : Fin 3 => 2) (fun _ : Fin 2 => 1)
  let v : Fin (3+2) → ℝ := Fin.append (fun _ : Fin 3 => 1) (fun _ : Fin 2 => 3)
  have hw := h.2 (3+2) u v (by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · norm_num [u, v, Fin.append_left]
    · norm_num [u, v, Fin.append_right])
  norm_num [Fin.sum_univ_add, u, v, Fin.sum_const, nsmul_eq_mul] at hw
  have bound := (div_le_iff₀ (by norm_num : (0 : ℝ) < 144)).2 hw
  norm_num at bound
  exact bound

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
