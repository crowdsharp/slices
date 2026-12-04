import Goldbach.SharpOverlap
import Goldbach.SquareTruncation

/-! Propagate the proved correction into lower bounds and reciprocal bounds.
These are conditional certificate interfaces, not imported numerical data. -/
noncomputable section
namespace Goldbach
namespace LogDP

theorem scaled_interval_from_error {X Y E σ L U : ℝ} (hσ : 0 ≤ σ)
    (he : |X-Y| ≤ E) (hL : L ≤ σ*Y) (hU : σ*Y ≤ U) :
    L-σ*E ≤ σ*X ∧ σ*X ≤ U+σ*E := by
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hσ
  have hhi := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hσ
  constructor <;> nlinarith

theorem inverse_from_approximation {X Y E L : ℝ}
    (he : |X-Y| ≤ E) (hL : L ≤ Y) (hpos : E < L) :
    0 < X ∧ 1/X ≤ 1/(L-E) := by
  have hlo := (abs_le.mp he).1
  have hX : L-E ≤ X := by linarith
  have hLE : 0 < L-E := by linarith
  exact ⟨hLE.trans_le hX, one_div_le_one_div_of_le hLE hX⟩

/-- A normalized lower bound and a normalized reduced-cutoff envelope give a
safe reciprocal, using only the rational error 4*A/(z-7). -/
theorem corrected_j_inverse_rational {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {W σ A L : ℝ} (hW : 0 ≤ W) (hσ : 0 ≤ σ)
    (hA : σ*supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) (W/(z : ℝ)^2) ≤ A)
    (hL : L ≤ σ*unrestrictedIE P B (fun p => 2/((p : ℝ)-2)) W)
    (hbudget : A*(4/((z : ℝ)-7)) < L) :
    0 < σ*supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W ∧
    1/(σ*supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W) ≤
      1/(L-A*(4/((z : ℝ)-7))) := by
  have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
  have hδ : 0 ≤ 4/((z : ℝ)-7) := div_nonneg (by norm_num) (by linarith)
  have he := sharp_j_overlap_rational hB hP hz hBz hW (le_refl
    (supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) (W/(z : ℝ)^2)))
  have hscaled := mul_le_mul_of_nonneg_left he hσ
  have hupper := mul_le_mul_of_nonneg_right hA hδ
  apply inverse_from_approximation (Y := σ*unrestrictedIE P B (fun p => 2/((p : ℝ)-2)) W) _ hL hbudget
  rw [← mul_sub, abs_mul, abs_of_nonneg hσ]
  nlinarith

/-- Below z^4 the exact sign removes the need to subtract any overlap budget. -/
theorem corrected_j_inverse_below_fourth {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z W σ L : ℝ} (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^4) (hσ : 0 ≤ σ)
    (hL : L ≤ σ*unrestrictedIE P B (fun p => 2/((p : ℝ)-2)) W) (hL0 : 0 < L) :
    0 < σ*supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W ∧
      1/(σ*supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W) ≤ 1/L := by
  have hh : ∀ p ∈ P, 0 ≤ 2/((p : ℝ)-2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP p hp
    exact div_nonneg (by norm_num) (by linarith)
  have he := unrestrictedIE_lower_below_fourth hB
    (fun p hp => le_trans (by norm_num : 1 ≤ 3) (hP p hp)) hz hBz hcut hh
  have hlo := hL.trans (mul_le_mul_of_nonneg_left he hσ)
  exact ⟨hL0.trans_le hlo, one_div_le_one_div_of_le hL0 hlo⟩

end LogDP
namespace ArithmeticSupports

/-- Exact square correction stated in arithmetic divisor sums. -/
theorem divisor_square_correction {P B : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hB : B ⊆ P) (h : ℕ → ℝ) (W : ℝ) :
    (∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, h p) *
      divisorSum P h (W/(primeProduct d : ℝ))) =
    ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, h p)^2 *
      divisorSum (P \ B) h (W/(primeProduct d : ℝ)^2) := by
  have he := LogDP.unrestrictedIE_square_identity hB (fun p hp => (hP p hp).pos) h W
  unfold LogDP.unrestrictedIE LogDP.dilationSum at he
  simp_rw [supportSum_eq_divisorSum hP,
    supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1),
    Finset.prod_neg, Finset.prod_pow] at he
  simpa only [primeProduct, Nat.cast_prod] using he

/-- Rational correction for the actual J divisor sums. -/
theorem divisor_j_overlap_rational {P B : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hP3 : ∀ p ∈ P, 3 ≤ p) (hB : B ⊆ P)
    {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p) {W A : ℝ} (hW : 0 ≤ W)
    (hA : J (P \ B) (W/(z : ℝ)^2) ≤ A) :
    |J (P \ B) W -
      ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, 2/((p : ℝ)-2)) *
        J P (W/(primeProduct d : ℝ))| ≤ A*(4/((z : ℝ)-7)) := by
  have hA' : LogDP.supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) (W/(z : ℝ)^2) ≤ A := by
    rw [supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)]
    exact hA
  have he := LogDP.sharp_j_overlap_rational hB hP3 hz hBz hW hA'
  unfold LogDP.unrestrictedIE at he
  rw [supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)] at he
  simp_rw [supportSum_eq_divisorSum hP] at he
  simpa only [J, primeProduct, Nat.cast_prod] using he

end ArithmeticSupports
end Goldbach
