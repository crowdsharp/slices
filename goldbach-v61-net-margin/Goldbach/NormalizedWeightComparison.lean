import Goldbach.SelbergCofactorBound
import Goldbach.FullLevelSelberg
import Goldbach.NormalizedJ

/-! Increasing nonnegative local weights decreases the normalized mass of a
downward cutoff. This gives the exact multiplicative loss for one-root primes. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem supportSum_normalized_weights_compare {P : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p) {h k : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) (hhk : ∀ p ∈ P, h p ≤ k p)
    {W : ℝ} (hW : 0 ≤ W) :
    (∏ p ∈ P, (1+h p))*supportSum P k W ≤
      (∏ p ∈ P, (1+k p))*supportSum P h W := by
  induction P using Finset.induction_on generalizing W with
  | empty => simp [supportSum]
  | @insert p P hp ih =>
    have hp1 : 1 ≤ p := hP p (by simp)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hhP : ∀ q ∈ P, 0 ≤ h q := fun q hq => hh q (by simp [hq])
    have hkP : ∀ q ∈ P, 0 ≤ k q :=
      fun q hq => (hhP q hq).trans (hhk q (by simp [hq]))
    have hhp := hh p (by simp)
    have hkp := hhk p (by simp)
    have hpP : ∀ q ∈ P, 1 ≤ q := fun q hq => hP q (by simp [hq])
    have hcP : ∀ q ∈ P, h q ≤ k q := fun q hq => hhk q (by simp [hq])
    have hA := ih hpP hhP hcP hW
    have hB := ih hpP hhP hcP (div_nonneg hW (by linarith : (0 : ℝ) ≤ p))
    have hBA := supportSum_mono_cutoff hhP (div_le_self hW hpR)
    have hlocal : (1+h p)*(supportSum P h W+k p*supportSum P h (W/(p : ℝ))) ≤
        (1+k p)*(supportSum P h W+h p*supportSum P h (W/(p : ℝ))) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkp) (sub_nonneg.mpr hBA)]
    have hK : 0 ≤ ∏ q ∈ P, (1+k q) :=
      Finset.prod_nonneg (fun q hq => by have := hkP q hq; linarith)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      supportSum_insert hp (by omega), supportSum_insert hp (by omega)]
    calc
      _ = (1+h p)*((∏ q ∈ P, (1+h q))*supportSum P k W+
          k p*((∏ q ∈ P, (1+h q))*supportSum P k (W/(p : ℝ)))) := by ring
      _ ≤ (1+h p)*((∏ q ∈ P, (1+k q))*supportSum P h W+
          k p*((∏ q ∈ P, (1+k q))*supportSum P h (W/(p : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hA (mul_le_mul_of_nonneg_left hB (hhp.trans hkp))) (by linarith)
      _ = (∏ q ∈ P, (1+k q))*
          ((1+h p)*(supportSum P h W+k p*supportSum P h (W/(p : ℝ)))) := by ring
      _ ≤ (∏ q ∈ P, (1+k q))*
          ((1+k p)*(supportSum P h W+h p*supportSum P h (W/(p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hlocal hK
      _ = _ := by ring

end LogDP
namespace ArithmeticSupports

theorem divisorSum_normalized_weights_compare {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {h k : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) (hhk : ∀ p ∈ P, h p ≤ k p)
    {W : ℝ} (hW : 0 ≤ W) :
    (∏ p ∈ P, (1+h p))*divisorSum P k W ≤
      (∏ p ∈ P, (1+k p))*divisorSum P h W := by
  rw [← supportSum_eq_divisorSum hP, ← supportSum_eq_divisorSum hP]
  exact LogDP.supportSum_normalized_weights_compare
    (fun p hp => (hP p hp).one_lt.le) hh hhk hW

def goldbachJLossFactor (M p : ℕ) : ℝ :=
  if p ∣ M then ((p : ℝ)-1)/((p : ℝ)-2) else 1
def goldbachJLoss (M : ℕ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, goldbachJLossFactor M p

theorem one_le_goldbachJLossFactor (M : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    1 ≤ goldbachJLossFactor M p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  unfold goldbachJLossFactor
  split_ifs
  · exact (one_le_div (by linarith)).mpr (by linarith)
  · exact le_rfl

theorem goldbachJLossFactor_normalization (M : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    1+2/((p : ℝ)-2) = goldbachJLossFactor M p*(1+goldbachH M p) := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ)-1 ≠ 0 := by linarith
  have h2 : (p : ℝ)-2 ≠ 0 := by linarith
  by_cases hd : p ∣ M
  · simp only [goldbachJLossFactor, goldbachH, if_pos hp, if_pos hd, nu, Nat.cast_one]
    field_simp [h1, h2]
    ring
  · simp [goldbachJLossFactor, goldbachH, hp, hd, nu]

theorem one_le_goldbachJLoss (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) : 1 ≤ goldbachJLoss M P := by
  simpa only [goldbachJLoss, Finset.prod_const_one] using
    Finset.prod_le_prod (s := P) (f := fun _ => (1 : ℝ))
      (fun _ _ => by norm_num) (fun p hp => one_le_goldbachJLossFactor M (hP p hp))

theorem goldbachJLoss_eq_bad_prime_product (M : ℕ) (P : Finset ℕ) :
    goldbachJLoss M P = ∏ p ∈ P.filter (fun p => p ∣ M), ((p : ℝ)-1)/((p : ℝ)-2) := by
  simp only [goldbachJLoss, goldbachJLossFactor, Finset.prod_filter]

theorem goldbachJLoss_eq_one {M : ℕ} {P : Finset ℕ}
    (hcop : ∀ p ∈ P, ¬ p ∣ M) : goldbachJLoss M P = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  simp [goldbachJLossFactor, hcop p hp]

/-- The loss is (p-1)/(p-2) for each one-root prime, not the larger
pointwise weight ratio 2(p-1)/(p-2). The cutoff's downward closure is used. -/
theorem J_le_goldbachJLoss_mul (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    J P W ≤ goldbachJLoss M P*divisorSum P (goldbachH M) W := by
  have h := divisorSum_normalized_weights_compare (fun p hp => (hP p hp).1)
    (fun p _ => goldbachH_nonneg M p)
    (fun p hp => (goldbachH_bounds M (hP p hp).2).2) hW
  have he : (∏ p ∈ P, (1+2/((p : ℝ)-2))) =
      goldbachJLoss M P*(∏ p ∈ P, (1+goldbachH M p)) := by
    simp only [goldbachJLoss, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => goldbachJLossFactor_normalization M (hP p hp).2)
  rw [he] at h
  have hpos : 0 < ∏ p ∈ P, (1+goldbachH M p) :=
    Finset.prod_pos (fun p _ => by have := goldbachH_nonneg M p; linarith)
  apply (mul_le_mul_left hpos).mp
  simpa only [J, mul_assoc, mul_left_comm] using h

theorem sieveDensity_mul_goldbachJLoss (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) :
    LogDP.sieveDensity P*goldbachJLoss M P = goldbachDensity M P := by
  unfold LogDP.sieveDensity goldbachJLoss goldbachDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hP p hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ)-2 ≠ 0 := by linarith
  by_cases hd : p ∣ M
  · simp only [goldbachJLossFactor, if_pos hd, nu, Nat.cast_one]
    field_simp [hp0, hp2]
    ring
  · simp [goldbachJLossFactor, hd, nu]

/-- Every existing finite-support normalized J0 lower certificate now gives a
lower bound for the general-M normalized denominator, without prime coverage. -/
theorem normalizedJ_le_goldbach_normalizedJ (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    LogDP.normalizedJ P W ≤ goldbachDensity M P*divisorSum P (goldbachH M) W := by
  have h := mul_le_mul_of_nonneg_left (J_le_goldbachJLoss_mul M hP hW)
    (LogDP.sieveDensity_pos (fun p hp => by have := (hP p hp).2; omega)).le
  rw [← mul_assoc, sieveDensity_mul_goldbachJLoss M (fun p hp => (hP p hp).2)] at h
  simpa only [LogDP.normalizedJ, LogDP.jWeight,
    supportSum_eq_divisorSum (fun p hp => (hP p hp).1), J] using h

end ArithmeticSupports
end Goldbach
