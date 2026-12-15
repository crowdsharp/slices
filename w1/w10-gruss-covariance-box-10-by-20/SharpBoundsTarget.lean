import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- @donor: gruss-weighted-box-covariance | Sharp weighted covariance bound on two intervals. -/
private theorem centered_identity {n : ℕ} (w x : Fin n → ℝ)
    (hw : (∑ i, w i) = 1) (c : ℝ) :
    (∑ i, w i * (x i-c)^2) =
      (∑ i, w i*(x i)^2) - (∑ i, w i*x i)^2 + ((∑ i, w i*x i)-c)^2 := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*c)*(w i*x i) + c^2*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
      ring

private theorem box_centered_variance {n : ℕ} (w x : Fin n → ℝ) (A : ℝ)
    (hw : (∑ i, w i) = 1) (hn : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ A) :
    (∑ i, w i * (x i - (∑ j, w j * x j))^2) ≤ (A/2)^2 := by
  have hterm (i : Fin n) : w i * (x i - A/2)^2 ≤ (A/2)^2 * w i := by
    obtain ⟨hlo, hhi⟩ := hx i
    have h := mul_nonneg (hn i) (mul_nonneg hlo (sub_nonneg.mpr hhi))
    nlinarith only [h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [← Finset.mul_sum, hw, mul_one, centered_identity w x hw (A/2)] at hsum
  rw [centered_identity w x hw (∑ i, w i*x i)]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans hsum

theorem weighted_box_covariance {n : ℕ} (w u v : Fin n → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : (∑ i, w i) = 1) (hn : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ A) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ B) :
    |(∑ i, w i * u i * v i) - (∑ i, w i * u i) * (∑ i, w i * v i)| ≤ A*B/4 := by
  let mu := ∑ i, w i*u i
  let mv := ∑ i, w i*v i
  have hcov : (∑ i, w i * (u i-mu) * (v i-mv)) = (∑ i, w i * u i * v i)-mu*mv := by
    calc
      _ = ∑ i, (w i*u i*v i - mu*(w i*v i) - mv*(w i*u i) + (mu*mv)*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
        dsimp [mu,mv]
        ring
  have hu0 (i : Fin n) : 0 ≤ w i*(u i-mu)^2 := mul_nonneg (hn i) (sq_nonneg _)
  have hv0 (i : Fin n) : 0 ≤ w i*(v i-mv)^2 := mul_nonneg (hn i) (sq_nonneg _)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun i => w i*(u i-mu)*(v i-mv)) Finset.univ
    (fun i _ => hu0 i) (fun i _ => hv0 i) (fun i _ => le_of_eq (by ring))
  rw [hcov] at hcs
  have hproduct := mul_le_mul (box_centered_variance w u A hw hn hu)
    (box_centered_variance w v B hw hn hv) (Finset.sum_nonneg fun i _ => hv0 i) (sq_nonneg (A/2))
  change |(∑ i, w i * u i * v i)-mu*mv| ≤ A*B/4
  apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg (mul_nonneg hA hB) (by norm_num))).mp
  rw [sq_abs]
  exact hcs.trans (hproduct.trans_eq (by ring))

example (w u v : Fin 1 → ℝ) (hw : (∑ i, w i) = 1) (hn : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    |(∑ i, w i*u i*v i) - (∑ i, w i*u i)*(∑ i, w i*v i)| ≤ 1*1/4 :=
  weighted_box_covariance w u v 1 1 (by norm_num) (by norm_num) hw hn hu hv
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-gruss-covariance-box-10-by-20` — Probability & Numerical Integration · Grüss Bounds):
    Grüss Exact Discrete Covariance Ceiling on Box [0, 10] × [0, 20].
    Gerhard Grüss's (1935) exact covariance upper bound AB/4 = 50 for arbitrary probability measures on [0, 10] × [0, 20], 4× sharper than the uncentered product bound 200. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ (10 : ℝ) ∧ 0 ≤ v i ∧ v i ≤ (20 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    |(∑ i : Fin n, w i * u i * v i) - (∑ i : Fin n, w i * u i) * (∑ i : Fin n, w i * v i)| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (50 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n w u v h hw
  have hbox := weighted_box_covariance w u v 10 20 (by norm_num) (by norm_num) hw
    (fun i => (h i).1) (fun i => ⟨(h i).2.1, (h i).2.2.1⟩) (fun i => (h i).2.2.2)
  norm_num at hbox ⊢
  exact hbox

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (50 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![1/2, 1/2]
  let u : Fin 2 → ℝ := ![0, 10]
  let v : Fin 2 → ℝ := ![0, 20]
  have hx := h.2 2 w u v (by intro i; fin_cases i <;> norm_num [w,u,v]) (by norm_num [w, Fin.sum_univ_two])
  norm_num [w,u,v,Fin.sum_univ_two] at hx
  exact hx

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
