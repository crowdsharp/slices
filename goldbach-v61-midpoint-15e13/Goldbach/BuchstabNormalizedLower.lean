import Goldbach.BuchstabDominance

/-! A finite normalized lower sieve with an M-independent main coefficient.
The CRT remainder remains explicit; positivity is a separate obligation. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

def buchstabBaselineLoss (P Q : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, (2/q)*(LogDP.sieveDensity (buchstabPrefix P Q q)/LogDP.sieveDensity (P ∪ Q))*
    (1/LogDP.normalizedJ (buchstabPrefix P Q q) (W q)-1)

theorem buchstabBaselineLoss_nonneg {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) : 0 ≤ buchstabBaselineLoss P Q W := by
  apply Finset.sum_nonneg
  intro q hq
  exact (buchstab_normalized_summand_dominance 1 (buchstabPrefix_subset P Q q)
    hP q (hW q hq)).1.trans
    (buchstab_normalized_summand_dominance 1 (buchstabPrefix_subset P Q q)
      hP q (hW q hq)).2

theorem buchstab_summand_normalization (M : ℕ) {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, 5 ≤ p)
    (q : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    ((nu M q : ℝ)/q)*(1/divisorSum S (goldbachH M) W-goldbachDensity M S) =
      goldbachDensity M T * (((nu M q : ℝ)/q)*(goldbachDensity M S/goldbachDensity M T)*
        (1/(goldbachDensity M S*divisorSum S (goldbachH M) W)-1)) := by
  have hS0 := (goldbachDensity_pos M (fun p hp => (hS p hp).2)).ne'
  have hT0 := (goldbachDensity_pos M hT).ne'
  have hJ0 := (goldbach_divisorJ_pos M (fun p hp => (hS p hp).1) hW).ne'
  by_cases hq : q = 0
  · simp [hq]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp [hS0, hT0, hJ0, hq0]
  ring

theorem buchstabMainLoss_nonneg (M : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) : 0 ≤ buchstabMainLoss M P Q W := by
  apply Finset.sum_nonneg
  intro q hq
  rw [buchstab_summand_normalization M
    (fun p hp => hP p (buchstabPrefix_subset P Q q hp)) (fun p hp => (hP p hp).2) q (hW q hq)]
  exact mul_nonneg (goldbachDensity_pos M (fun p hp => (hP p hp).2)).le
    (buchstab_normalized_summand_dominance M (buchstabPrefix_subset P Q q) hP q (hW q hq)).1

theorem buchstabMainLoss_le_baseline (M : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) :
    buchstabMainLoss M P Q W ≤ goldbachDensity M (P ∪ Q)*buchstabBaselineLoss P Q W := by
  unfold buchstabMainLoss buchstabBaselineLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  rw [buchstab_summand_normalization M
    (fun p hp => hP p (buchstabPrefix_subset P Q q hp)) (fun p hp => (hP p hp).2) q (hW q hq)]
  exact mul_le_mul_of_nonneg_left
    (buchstab_normalized_summand_dominance M (buchstabPrefix_subset P Q q) hP q (hW q hq)).2
    (goldbachDensity_pos M (fun p hp => (hP p hp).2)).le

theorem buchstab_normalized_lower_le_selberg (M L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) :
    (L : ℝ)*goldbachDensity M (P ∪ Q)*(1-buchstabBaselineLoss P Q W)-
      buchstabRemainder M P Q W ≤ buchstabSelbergLower M L P Q W := by
  have h := mul_le_mul_of_nonneg_left (buchstabMainLoss_le_baseline M hP W hW)
    (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  unfold buchstabSelbergLower
  nlinarith

theorem buchstab_baseline_lower_le_selberg (M L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, 1 ≤ W q) (hbudget : buchstabBaselineLoss P Q W ≤ 1) :
    (L : ℝ)*LogDP.sieveDensity (P ∪ Q)*(1-buchstabBaselineLoss P Q W)-
      buchstabRemainder M P Q W ≤ buchstabSelbergLower M L P Q W := by
  apply le_trans _ (buchstab_normalized_lower_le_selberg M L hP W hW)
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sieveDensity_le_goldbachDensity M (fun p hp => (hP p hp).2))
      (Nat.cast_nonneg _)) (sub_nonneg.mpr hbudget)

/-- Uniform main coefficient, with the finite remainder still visible. -/
theorem buchstab_baseline_survivor_lower (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (hPQ : Disjoint P Q)
    (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q) (hbudget : buchstabBaselineLoss P Q W ≤ 1)
    (hc : ∀ p ∈ P ∪ Q, c.Coprime p) (hd : ∀ p ∈ P ∪ Q, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    (L : ℝ)*LogDP.sieveDensity (P ∪ Q)*(1-buchstabBaselineLoss P Q W)-
      buchstabRemainder N P Q W ≤
      (survivorCount (Finset.range L) (P ∪ Q) (fun _ => True) (productBad N c d r) : ℝ) :=
  (buchstab_baseline_lower_le_selberg N L hP W hW hbudget).trans
    (buchstab_selberg_lower N c d r L hP hPQ W hW hc hd hw)

theorem buchstabBaselineLoss_empty (P : Finset ℕ) (W : ℕ → ℝ) :
    buchstabBaselineLoss P ∅ W = 0 := by simp [buchstabBaselineLoss]

/-- Full support levels annihilate the loss, as required by exact inclusion-exclusion. -/
theorem buchstabBaselineLoss_full_level {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, (primeProduct (buchstabPrefix P Q q) : ℝ) ≤ W q) :
    buchstabBaselineLoss P Q W = 0 := by
  apply Finset.sum_eq_zero
  intro q hq
  have hS : ∀ p ∈ buchstabPrefix P Q q, p.Prime ∧ 5 ≤ p :=
    fun p hp => hP p (buchstabPrefix_subset P Q q hp)
  have he : LogDP.normalizedJ (buchstabPrefix P Q q) (W q) = 1 := by
    unfold LogDP.normalizedJ
    rw [supportSum_eq_divisorSum (fun p hp => (hS p hp).1),
      divisorSum_full_level (fun p hp => (hS p hp).1) _ (hW q hq)]
    exact LogDP.density_euler_identity (fun p hp => by have := (hS p hp).2; omega)
  rw [he]
  ring

end SelbergCounting
end Goldbach
