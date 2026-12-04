import Goldbach.GridNormalizedRemainder
import Goldbach.CappedRichertPenalty

/-! Normalized prime-power deletion bounds keep their linear, unsieved and
Selberg branches. The linear branch is valid at every level, not only full level. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open ArithmeticSupports SelbergCounting LogDP InPlaceDP

theorem capped_linear_normalized (M L q k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) (hL : 0 < L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M P L q k W/((L : ℝ)*goldbachDensity M P) ≤
      1/(q^k : ℕ)+(∏ p ∈ P, (1+(nu M p : ℝ)))/((L : ℝ)*goldbachDensity M P) := by
  have hd := goldbachDensity_pos M hP
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hq0 : ((q^k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k (ne_of_gt hq)
  have h : cappedPrimePowerBound M P L q k W ≤
      ((L : ℝ)/(q^k : ℕ))*goldbachDensity M P+∏ p ∈ P, (1+(nu M p : ℝ)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  apply (div_le_div_of_nonneg_right h (mul_pos hl hd).le).trans_eq
  field_simp [hl.ne',hd.ne',hq0]

theorem capped_bare_normalized (M L q k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) (hL : 0 < L) (hq : 0 < q) (W : ℝ) :
    cappedPrimePowerBound M P L q k W/((L : ℝ)*goldbachDensity M P) ≤
      (1/(q^k : ℕ)+1/(L : ℝ))/goldbachDensity M P := by
  have hd := goldbachDensity_pos M hP
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hq0 : ((q^k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k (ne_of_gt hq)
  apply (div_le_div_of_nonneg_right
    (show cappedPrimePowerBound M P L q k W ≤ (L : ℝ)/(q^k : ℕ)+1 from min_le_right _ _)
    (mul_pos hl hd).le).trans_eq
  field_simp [hl.ne',hd.ne',hq0]
  exact Or.inl (by ring)

theorem normalized_inverse_J (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W B : ℝ} (hW : 1 ≤ W)
    (hB : 0 < B) (hBj : B ≤ normalizedJ P W) :
    1/(goldbachDensity M P*divisorSum P (goldbachH M) W) ≤ 1/B := by
  exact one_div_le_one_div_of_le hB
    (hBj.trans (normalizedJ_le_goldbach_normalizedJ M hP (by linarith)))

theorem capped_selberg_normalized (M L q k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hL : 0 < L) (hq : 0 < q)
    {W B E : ℝ} (hW : 1 ≤ W) (hB : 0 < B) (hBj : B ≤ normalizedJ P W)
    (hE : (goldbachUpsilon M P W)^2/((L : ℝ)*goldbachDensity M P) ≤ E) :
    cappedPrimePowerBound M P L q k W/((L : ℝ)*goldbachDensity M P) ≤
      1/((q^k : ℕ)*B)+E := by
  have hd := goldbachDensity_pos M (fun p hp => (hP p hp).2)
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hj := goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW
  have hqR : (0 : ℝ) < (q^k : ℕ) := by exact_mod_cast pow_pos hq k
  have hcap : cappedPrimePowerBound M P L q k W ≤
      ((L : ℝ)/(q^k : ℕ))/divisorSum P (goldbachH M) W+(goldbachUpsilon M P W)^2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  apply (div_le_div_of_nonneg_right hcap (mul_pos hl hd).le).trans
  rw [add_div]
  have hmain : (((L : ℝ)/(q^k : ℕ))/divisorSum P (goldbachH M) W)/
      ((L : ℝ)*goldbachDensity M P) =
      (1/(goldbachDensity M P*divisorSum P (goldbachH M) W))/(q^k : ℕ) := by
    field_simp [hl.ne',hd.ne',hj.ne']
    ring
  have hm := div_le_div_of_nonneg_right (normalized_inverse_J M hP hW hB hBj) hqR.le
  rw [hmain]
  convert add_le_add hm hE using 1
  ring

theorem single_selberg_error_normalized (M L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hL : 0 < L)
    {W B U R : ℝ} (hW : 1 ≤ W) (hB : 0 < B)
    (hBj : B ≤ normalizedJ P W) (hQ : Q P W ≤ U) (hR : goldbachJLoss M P ≤ R) :
    (goldbachUpsilon M P W)^2/((L : ℝ)*goldbachDensity M P) ≤
      (sieveDensity P*R*(U/B)^2)/(L : ℝ) := by
  have hd := goldbachDensity_pos M (fun p hp => (hP p hp).2)
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hu := upsilon_from_Q_normalized_bounds M hP hW hB hBj hQ
  have hn := goldbachUpsilon_nonneg M P W
  have hsq : (goldbachUpsilon M P W)^2 ≤ (goldbachDensity M P*(U/B))^2 := by
    have he : goldbachDensity M P*U/B = goldbachDensity M P*(U/B) := by ring
    rw [he] at hu
    nlinarith
  have hv : goldbachDensity M P ≤ sieveDensity P*R := by
    rw [← sieveDensity_mul_goldbachJLoss M (fun p hp => (hP p hp).2)]
    exact mul_le_mul_of_nonneg_left hR
      (sieveDensity_pos (fun p hp => by have := (hP p hp).2; omega)).le
  calc
    _ ≤ (goldbachDensity M P*(U/B))^2/((L : ℝ)*goldbachDensity M P) :=
      div_le_div_of_nonneg_right hsq (mul_pos hl hd).le
    _ = (goldbachDensity M P*(U/B)^2)/(L : ℝ) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) hl.le

theorem capped_three_way_normalized (M L q k : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hL : 0 < L) (hq : 0 < q)
    {W B E C T : ℝ} (hW : 1 ≤ W) (hB : 0 < B) (hBj : B ≤ normalizedJ P W)
    (hE : (goldbachUpsilon M P W)^2/((L : ℝ)*goldbachDensity M P) ≤ E)
    (hC : (∏ p ∈ P, (1+(nu M p : ℝ)))/((L : ℝ)*goldbachDensity M P) ≤ C)
    (hT : (1/(q^k : ℕ)+1/(L : ℝ))/goldbachDensity M P ≤ T) :
    cappedPrimePowerBound M P L q k W/((L : ℝ)*goldbachDensity M P) ≤
      min (1/((q^k : ℕ)*B)+E) (min (1/(q^k : ℕ)+C) T) := by
  refine le_min (capped_selberg_normalized M L q k hP hL hq hW hB hBj hE) (le_min ?_ ?_)
  · exact (capped_linear_normalized M L q k (fun p hp => (hP p hp).2) hL hq W).trans
      (add_le_add_left hC _)
  · exact (capped_bare_normalized M L q k (fun p hp => (hP p hp).2) hL hq W).trans hT

end LogGridDP
end Goldbach
