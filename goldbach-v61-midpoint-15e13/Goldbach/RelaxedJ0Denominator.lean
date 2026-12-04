import Goldbach.BuchstabDenominators
import Goldbach.BuchstabDominance

/-! Unconditional restricted-denominator certificates from the proved
unrestricted J0 envelopes. Small cutoffs keep the exact rational step sum. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def j0HybridLower (W : ℝ) : ℝ := if W < 200 then J0Inclusive W else j0Lower W
def j0HybridUpper (W : ℝ) : ℝ := if W < 200 then J0Inclusive W else j0Upper W

theorem j0Hybrid_bounds {W : ℝ} (hW : 1 ≤ W) :
    j0HybridLower W ≤ J0Inclusive W ∧ J0Inclusive W ≤ j0HybridUpper W := by
  unfold j0HybridLower j0HybridUpper
  split_ifs
  · exact ⟨le_rfl,le_rfl⟩
  · exact J0Inclusive_numerical_bounds hW

theorem j0Hybrid_refines_numerical {W : ℝ} (hW : 1 ≤ W) :
    j0Lower W ≤ j0HybridLower W ∧ j0HybridUpper W ≤ j0Upper W := by
  unfold j0HybridLower j0HybridUpper
  split_ifs
  · exact J0Inclusive_numerical_bounds hW
  · exact ⟨le_rfl,le_rfl⟩

theorem j0Hybrid_exact {W : ℝ} (hW : W < 200) :
    j0HybridLower W = J0Inclusive W ∧ j0HybridUpper W = J0Inclusive W := by
  simp [j0HybridLower,j0HybridUpper,hW]

theorem missingPrimes_cofactor_ge_one {P : Finset ℕ} {W : ℝ} (hW : 0 ≤ W)
    {q : ℕ} (hq : q ∈ missingPrimes P W) : 1 ≤ W/(q : ℝ) := by
  have h := (mem_missingPrimes hW).mp hq
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast h.2.1
  exact (one_le_div (by linarith)).mpr h.2.2.1

/-- Positive by construction; every nontrivial claim that it bounds J is
proved below, rather than hidden in the definition. -/
def relaxedJ0Lower (P : Finset ℕ) (W : ℝ) : ℝ :=
  max 1 (j0HybridLower W -
    ∑ q ∈ missingPrimes P W, LogDP.jWeight q*j0HybridUpper (W/q))

def relaxedJ0PolynomialLower (P : Finset ℕ) (W : ℝ) : ℝ :=
  max 1 (j0Lower W - ∑ q ∈ missingPrimes P W, LogDP.jWeight q*j0Upper (W/q))

def relaxedNormalizedJLower (P : Finset ℕ) (W : ℝ) : ℝ :=
  LogDP.sieveDensity P * relaxedJ0Lower P W

theorem one_le_relaxedJ0Lower (P : Finset ℕ) (W : ℝ) : 1 ≤ relaxedJ0Lower P W :=
  le_max_left _ _

theorem relaxedJ0Lower_pos (P : Finset ℕ) (W : ℝ) : 0 < relaxedJ0Lower P W :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (one_le_relaxedJ0Lower P W)

/-- A direct lower bound with no prime-coverage or prime-distribution premise. -/
theorem relaxedJ0Lower_le_J {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    relaxedJ0Lower P W ≤ J P W := by
  apply max_le (one_le_J hP hW)
  apply le_trans _ (J0Inclusive_relaxed_lower hP (by linarith))
  apply sub_le_sub (j0Hybrid_bounds hW).1
  apply Finset.sum_le_sum
  intro q hq
  have hq5 := ((mem_missingPrimes (by linarith : 0 ≤ W)).mp hq).2.1
  exact mul_le_mul_of_nonneg_left
    (j0Hybrid_bounds (missingPrimes_cofactor_ge_one (by linarith) hq)).2
    (LogDP.jWeight_nonneg (by omega))

theorem relaxedJ0Lower_ge_polynomial (P : Finset ℕ) {W : ℝ} (hW : 1 ≤ W) :
    relaxedJ0PolynomialLower P W ≤ relaxedJ0Lower P W := by
  apply max_le_max le_rfl
  apply sub_le_sub (j0Hybrid_refines_numerical hW).1
  apply Finset.sum_le_sum
  intro q hq
  have hq5 := ((mem_missingPrimes (by linarith : 0 ≤ W)).mp hq).2.1
  exact mul_le_mul_of_nonneg_left
    (j0Hybrid_refines_numerical (missingPrimes_cofactor_ge_one (by linarith) hq)).2
    (LogDP.jWeight_nonneg (by omega))

theorem relaxedNormalizedJLower_pos {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) (W : ℝ) : 0 < relaxedNormalizedJLower P W :=
  mul_pos (LogDP.sieveDensity_pos (fun p hp => by have := hP p hp; omega))
    (relaxedJ0Lower_pos P W)

theorem relaxedNormalizedJLower_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    relaxedNormalizedJLower P W ≤ LogDP.normalizedJ P W := by
  have h := mul_le_mul_of_nonneg_left (relaxedJ0Lower_le_J hP hW)
    (LogDP.sieveDensity_pos (fun p hp => by have := (hP p hp).2; omega)).le
  simpa only [relaxedNormalizedJLower, LogDP.normalizedJ, LogDP.jWeight, J,
    supportSum_eq_divisorSum (fun p hp => (hP p hp).1)] using h

theorem relaxedNormalizedJLower_le_one {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    relaxedNormalizedJLower P W ≤ 1 :=
  (relaxedNormalizedJLower_le hP hW).trans
    (LogDP.normalizedJ_bounds (fun p hp => by have := (hP p hp).2; omega) W).2

theorem sieveDensity_le_relaxedNormalizedJLower {P : Finset ℕ}
    (hP : ∀ p ∈ P, 3 ≤ p) (W : ℝ) :
    LogDP.sieveDensity P ≤ relaxedNormalizedJLower P W := by
  have h := mul_le_mul_of_nonneg_left (one_le_relaxedJ0Lower P W) (LogDP.sieveDensity_pos hP).le
  simpa only [mul_one] using h

/-- Below both 200 and the first removed-prime square, the certificate
is the exact restricted sum, not merely a polynomial approximation. -/
theorem relaxedJ0Lower_rough_exact (z : ℕ) {W : ℝ}
    (hW : 1 ≤ W) (hsmall : W < 200) (hcut : W < (z : ℝ)^2) :
    relaxedJ0Lower (roughPrimes z) W = J (roughPrimes z) W := by
  have hW0 : 0 ≤ W := by linarith
  have hs : (∑ q ∈ missingPrimes (roughPrimes z) W, LogDP.jWeight q*j0HybridUpper (W/q)) =
      ∑ q ∈ missingPrimes (roughPrimes z) W, LogDP.jWeight q*J0Inclusive (W/q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast ((mem_missingPrimes hW0).mp hq).2.1
    rw [(j0Hybrid_exact ((div_le_self hW0 (by linarith : (1 : ℝ) ≤ q)).trans_lt hsmall)).2]
  unfold relaxedJ0Lower
  rw [(j0Hybrid_exact hsmall).1, hs, ← J_roughPrimes_relaxed_exact_below_square z hW0 hcut]
  exact max_eq_right (one_le_J (roughPrimes_valid z) hW)

theorem relaxedNormalizedJLower_rough_exact (z : ℕ) {W : ℝ}
    (hW : 1 ≤ W) (hsmall : W < 200) (hcut : W < (z : ℝ)^2) :
    relaxedNormalizedJLower (roughPrimes z) W = LogDP.normalizedJ (roughPrimes z) W := by
  unfold relaxedNormalizedJLower LogDP.normalizedJ
  rw [relaxedJ0Lower_rough_exact z hW hsmall hcut,
    supportSum_eq_divisorSum (roughPrimes_prime z)]
  rfl

end ArithmeticSupports
end Goldbach
