import Goldbach.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
noncomputable section
namespace Goldbach

/-- Local density numerator; only primes at least 5 will be used in the sieve. -/
def nu (M p : ℕ) : ℕ := if p ∣ M then 1 else 2

theorem nu_bounds (M p : ℕ) : 1 ≤ nu M p ∧ nu M p ≤ 2 := by
  unfold nu; split <;> omega

/-- The root calculation works in any field, hence in ZMod p for prime p. -/
theorem local_roots {K : Type*} [Field K] (M c x : K) (hc : c ≠ 0) :
    x * (M - c * x) = 0 ↔ x = 0 ∨ x = M / c := by
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      apply (eq_div_iff hc).2
      simpa only [mul_comm] using (sub_eq_zero.mp h).symm
  · rintro (h | h)
    · exact Or.inl h
    · right
      apply sub_eq_zero.mpr
      have hh := (eq_div_iff hc).mp h
      simpa only [mul_comm] using hh.symm

theorem local_root_finset {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (M c : K) (hc : c ≠ 0) :
    Finset.univ.filter (fun x : K => x * (M - c * x) = 0) = {0, M / c} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, local_roots M c x hc]

/-- Exact one-root/two-root dichotomy, with no asymptotic approximation. -/
theorem local_root_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (M c : K) (hc : c ≠ 0) :
    (Finset.univ.filter (fun x : K => x * (M - c * x) = 0)).card =
      if M = 0 then 1 else 2 := by
  rw [local_root_finset M c hc]
  by_cases hM : M = 0
  · simp [hM]
  · have h : M / c ≠ 0 := div_ne_zero hM hc
    simp [hM, h, Ne.symm h]

/-- Lemma 2.2's exact one-prime algebraic identity, for all real A and B. -/
theorem dominance_identity {q : ℝ} (hq : 2 < q) (A B : ℝ) :
    (1 - 1 / q) * (A + B / (q - 1)) -
      (1 - 2 / q) * (A + 2 * B / (q - 2)) = (A - B) / q := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  field_simp
  ring

theorem dominance_step {q A B : ℝ} (hq : 2 < q) (hAB : B ≤ A) :
    (1 - 2 / q) * (A + 2 * B / (q - 2)) ≤
      (1 - 1 / q) * (A + B / (q - 1)) := by
  have h := dominance_identity hq A B
  have : 0 ≤ (A - B) / q := div_nonneg (sub_nonneg.mpr hAB) (by linarith)
  linarith

theorem local_h_bounds {q : ℝ} (hq : 2 < q) :
    0 ≤ 1 / (q - 1) ∧ 1 / (q - 1) ≤ 2 / (q - 2) := by
  constructor
  · exact div_nonneg (by norm_num) (by linarith)
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith

theorem local_v_bounds {q : ℝ} (hq : 2 < q) :
    0 ≤ 1 - 2 / q ∧ 1 - 2 / q ≤ 1 - 1 / q := by
  have hpos : 0 < q := by linarith
  constructor
  · have h := (div_le_one hpos).2 (le_of_lt hq)
    linarith
  · have h : 1 / q ≤ 2 / q := div_le_div_of_nonneg_right (by norm_num) hpos.le
    linarith

/-- Elementary part of the product comparison V_M >= V_0. -/
theorem finite_product_dominance {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p) (hfg : ∀ p ∈ S, f p ≤ g p) :
    (∏ p ∈ S, f p) ≤ ∏ p ∈ S, g p := Finset.prod_le_prod hf hfg

/-- Summing nonnegative weights over a smaller support gives A >= B. -/
theorem truncated_sum_dominance {ι : Type*} [DecidableEq ι]
    (S T : Finset ι) (hST : S ⊆ T) (h : ι → ℝ) (hh : ∀ i ∈ T, 0 ≤ h i) :
    (∑ i ∈ S, h i) ≤ ∑ i ∈ T, h i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hST
  intro i hi _
  exact hh i hi

def wheelFactor (p : ℝ) : ℝ := (p - 2) * (p ^ 2 / (p ^ 2 + 2)) ^ 2

theorem wheelFactor_three : wheelFactor 3 = 81 / 121 ∧ wheelFactor 3 < 1 := by
  norm_num [wheelFactor]

theorem wheelFactor_ge_five {p : ℝ} (hp : 5 ≤ p) : 625 / 243 ≤ wheelFactor p := by
  have hp2 : 25 ≤ p ^ 2 := by nlinarith
  have hden : 0 < p ^ 2 + 2 := by positivity
  have hfrac : (25 : ℝ) / 27 ≤ p ^ 2 / (p ^ 2 + 2) := by
    apply (div_le_div_iff₀ (by norm_num) hden).2
    nlinarith
  have hfrac0 : 0 ≤ p ^ 2 / (p ^ 2 + 2) := by positivity
  have hsq : (25 / 27 : ℝ) ^ 2 ≤ (p ^ 2 / (p ^ 2 + 2)) ^ 2 := by nlinarith
  unfold wheelFactor
  nlinarith [sq_nonneg (p ^ 2 / (p ^ 2 + 2)),
    mul_nonneg (show 0 ≤ p - 5 by linarith) (sq_nonneg (p ^ 2 / (p ^ 2 + 2)))]

theorem wheelFactor_gt_one {p : ℝ} (hp : 5 ≤ p) : 1 < wheelFactor p := by
  linarith [wheelFactor_ge_five hp]

/-- Euler-factor polynomial used before the Q6 envelope estimate. -/
theorem Q6_euler_factor {p : ℝ} (hp : 2 < p) (X : ℝ) :
    (1-X)^2 * (1 + (2*(p+1)/(p-2))*X) =
      1 + (6/(p-2))*X - ((3*p+6)/(p-2))*X^2 + ((2*p+2)/(p-2))*X^3 := by
  have hp0 : p-2 ≠ 0 := by linarith
  field_simp
  ring

/-- Elementary support restriction in Lemma 5.1. -/
theorem no_two_large_factors {z W p q : ℕ} (hp : z ≤ p) (hq : z ≤ q)
    (hW : W < z*z) : ¬ p*q ≤ W := by nlinarith

/-- The cofactor level is below z^2 for v <= 7 and positive level loss. -/
theorem cofactor_level_exponent {v δ t₁ t₂ t₃ : ℝ}
    (hv : 0 < v) (hv7 : v ≤ 7) (hδ : 0 < δ)
    (h₁ : 1 ≤ v*t₁) (h₂ : 1 ≤ v*t₂) (h₃ : 1 ≤ v*t₃) :
    v*(1-δ-t₁-t₂-t₃)/2 < 2 := by
  have hδv : 0 < v*δ := mul_pos hv hδ
  nlinarith

end Goldbach
