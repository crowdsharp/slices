import Goldbach.InPlaceWeightBounds

/-! Final-density normalization is what permits a single R_max factor in
the verifier's squared Selberg remainder. Prefix supports remain explicit. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open LogDP ArithmeticSupports InPlaceDP

theorem density_square_ratio (M : ℕ) {P T : Finset ℕ} (hPT : P ⊆ T)
    (hT : ∀ p ∈ T, 5 ≤ p) {R : ℝ} (hR : goldbachJLoss M P ≤ R) :
    (goldbachDensity M P)^2/goldbachDensity M T ≤ (sieveDensity P)^2*R/sieveDensity T := by
  have hP : ∀ p ∈ P, 5 ≤ p := fun p hp => hT p (hPT hp)
  have hdP := (sieveDensity_pos (fun p hp => by have := hP p hp; omega)).le
  have hdT := sieveDensity_pos (fun p hp => by have := hT p hp; omega)
  have hR0 : 0 ≤ R := by have := (one_le_goldbachJLoss M hP).trans hR; linarith
  have hd : goldbachDensity M P ≤ sieveDensity P*R := by
    rw [← sieveDensity_mul_goldbachJLoss M hP]
    exact mul_le_mul_of_nonneg_left hR hdP
  calc
    _ = goldbachDensity M P*(goldbachDensity M P/goldbachDensity M T) := by ring
    _ ≤ (sieveDensity P*R)*(sieveDensity P/sieveDensity T) :=
      mul_le_mul hd (goldbachDensity_ratio_le_baseline M hPT hT)
        (div_nonneg (goldbachDensity_pos M hP).le (goldbachDensity_pos M hT).le)
        (mul_nonneg hdP hR0)
    _ = _ := by ring

theorem normalized_selberg_remainder (M q : ℕ) {P T : Finset ℕ} (hPT : P ⊆ T)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) {W B U R : ℝ} (hW : 1 ≤ W)
    (hB : 0 < B) (hlower : B ≤ normalizedJ P W) (hupper : Q P W ≤ U)
    (hR : goldbachJLoss M P ≤ R) :
    (nu M q : ℝ)*(goldbachUpsilon M P W)^2/goldbachDensity M T ≤
      (2*(sieveDensity P)^2*R*(U/B)^2)/sieveDensity T := by
  have hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := fun p hp => hT p (hPT hp)
  have hu := upsilon_from_Q_normalized_bounds M hP hW hB hlower hupper
  have hsq : (goldbachUpsilon M P W)^2 ≤ (goldbachDensity M P*(U/B))^2 := by
    have hn := goldbachUpsilon_nonneg M P W
    have he : goldbachDensity M P*U/B = goldbachDensity M P*(U/B) := by ring
    rw [he] at hu
    nlinarith
  have hnu : (nu M q : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M q).2
  have ht := mul_le_mul hnu hsq (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ 2*(goldbachDensity M P*(U/B))^2/goldbachDensity M T :=
      div_le_div_of_nonneg_right ht (goldbachDensity_pos M (fun p hp => (hT p hp).2)).le
    _ = 2*((goldbachDensity M P)^2/goldbachDensity M T)*(U/B)^2 := by ring
    _ ≤ 2*((sieveDensity P)^2*R/sieveDensity T)*(U/B)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (density_square_ratio M hPT (fun p hp => (hT p hp).2) hR) (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

theorem normalized_linear_remainder (M q : ℕ) {P T : Finset ℕ}
    (hT : ∀ p ∈ T, 5 ≤ p) :
    (nu M q : ℝ)*(∏ p ∈ P, (1+(nu M p : ℝ)))/goldbachDensity M T ≤
      (2*(3 : ℝ)^P.card)/sieveDensity T := by
  have hnum : (nu M q : ℝ)*(∏ p ∈ P, (1+(nu M p : ℝ))) ≤ 2*(3 : ℝ)^P.card :=
    mul_le_mul (by exact_mod_cast (nu_bounds M q).2) (euler_root_mass_le_three_pow M P)
      (Finset.prod_nonneg (fun p _ => by positivity)) (by norm_num)
  calc
    _ ≤ (2*(3 : ℝ)^P.card)/goldbachDensity M T :=
      div_le_div_of_nonneg_right hnum (goldbachDensity_pos M hT).le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (sieveDensity_pos (fun p hp => by have := hT p hp; omega)) (sieveDensity_le_goldbachDensity M hT)

end LogGridDP
end Goldbach
