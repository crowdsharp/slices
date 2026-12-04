import Oppermann.WeightedIntegral

/-! Removing a strictly positive perturbation from a finite partial-summation bound.
This proves the limiting step for a weight that is zero at an endpoint; the
positive-weight partial-summation estimates remain explicit inputs. -/
namespace Oppermann
open scoped BigOperators

theorem le_of_all_positive_perturbations {a b c d : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a + ε*c ≤ b + ε*d) : a ≤ b := by
  by_contra hn
  have hab : 0 < a-b := by linarith
  by_cases hdc : d ≤ c
  · have h1 := h 1 zero_lt_one
    nlinarith
  · have hdc' : 0 < d-c := by linarith
    have hden : 0 < 2*(d-c) := by positivity
    have hε : 0 < (a-b)/(2*(d-c)) := div_pos hab hden
    have heq : (a-b)/(2*(d-c)) * (2*(d-c)) = a-b := div_mul_cancel₀ _ hden.ne'
    have hh := h _ hε
    nlinarith

theorem finite_sum_le_of_positive_perturbations {S : Finset ℕ} {c φ : ℕ → ℝ} {B C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∑ p ∈ S, c p * (φ p + ε) ≤ B + ε*C) :
    ∑ p ∈ S, c p * φ p ≤ B := by
  apply le_of_all_positive_perturbations (c := ∑ p ∈ S, c p) (d := C)
  intro ε hε
  have hh := h ε hε
  have he : (∑ p ∈ S, c p * (φ p + ε)) =
      (∑ p ∈ S, c p * φ p) + ε * (∑ p ∈ S, c p) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rwa [he] at hh

/-- A positive-weight estimate for every phi+epsilon implies the unperturbed
integral bound. The proof handles the finite sum, integral, and endpoint term.
For a nonnegative phi, every perturbed weight is strictly positive. -/
theorem partialSummation_zero_endpoint_limit {S : Finset ℕ}
    {c : ℕ → ℝ} {φ g : ℝ → ℝ} {z y E M : ℝ}
    (hφg : IntervalIntegrable (fun t => φ t * g t) MeasureTheory.volume z y)
    (hg : IntervalIntegrable g MeasureTheory.volume z y)
    (hpositive : ∀ ε : ℝ, 0 < ε →
      (∑ p ∈ S, c p * (φ p + ε)) ≤
        (∫ t in z..y, (φ t + ε) * g t) + E*(M+ε)) :
    (∑ p ∈ S, c p * φ p) ≤ (∫ t in z..y, φ t * g t) + E*M := by
  apply finite_sum_le_of_positive_perturbations (C := (∫ t in z..y, g t) + E)
  intro ε hε
  have hh := hpositive ε hε
  have he : (∫ t in z..y, (φ t + ε) * g t) =
      (∫ t in z..y, φ t * g t) + ε * (∫ t in z..y, g t) := by
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add hφg (hg.const_mul ε), intervalIntegral.integral_const_mul]
  rw [he] at hh
  convert hh using 1
  ring

end Oppermann
