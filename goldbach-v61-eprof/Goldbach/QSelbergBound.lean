import Goldbach.QNumericalEnvelope

/-! The imported Q envelope applied to the general-M finite Selberg weights.
The local functions are extended by zero outside the eligible primes' range;
those values never enter a prime support consisting of primes at least 5. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem divisorSum_mono_weights {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {h k : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p) (hhk : ∀ p ∈ P, h p ≤ k p) (W : ℝ) :
    divisorSum P h W ≤ divisorSum P k W := by
  rw [← supportSum_eq_divisorSum hP, ← supportSum_eq_divisorSum hP]
  apply Finset.sum_le_sum
  intro d hd
  dsimp only
  split_ifs
  · exact Finset.prod_le_prod (fun p hp => hh p (Finset.mem_powerset.mp hd hp))
      (fun p hp => hhk p (Finset.mem_powerset.mp hd hp))
  · exact le_rfl

theorem selbergQ_eq_divisorSum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) (W : ℕ) :
    selbergQ (sieveSupport P W) h (fun p => (p : ℝ)) =
      divisorSum P (fun p => h p*((p : ℝ)+1)) W := by
  rw [← selbergJ_eq_divisorSum hP]
  simp only [selbergQ, selbergJ, Finset.prod_mul_distrib]

theorem selbergQ_le_Q {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    (hupper : ∀ p ∈ P, h p ≤ 2/((p : ℝ)-2)) (W : ℕ) :
    selbergQ (sieveSupport P W) h (fun p => (p : ℝ)) ≤ Q P W := by
  rw [selbergQ_eq_divisorSum hP]
  apply divisorSum_mono_weights hP
  · intro p hp
    exact mul_nonneg (hh p hp) (by positivity)
  · intro p hp
    convert mul_le_mul_of_nonneg_right (hupper p hp) (by positivity : 0 ≤ (p : ℝ)+1) using 1; ring

def goldbachH (M p : ℕ) : ℝ :=
  if 5 ≤ p then (nu M p : ℝ)/((p : ℝ)-(nu M p : ℝ)) else 0
def goldbachV (M p : ℕ) : ℝ :=
  if 5 ≤ p then 1/(1-(nu M p : ℝ)/(p : ℝ)) else 0

theorem goldbachH_bounds (M : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ goldbachH M p ∧ goldbachH M p ≤ 2/((p : ℝ)-2) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  rw [goldbachH, if_pos hp]
  by_cases hd : p ∣ M
  · simpa only [nu, if_pos hd, Nat.cast_one] using local_h_bounds hpR
  · simp only [nu, if_neg hd, Nat.cast_ofNat]
    exact ⟨div_nonneg (by norm_num) (by linarith), le_rfl⟩

theorem goldbachH_nonneg (M p : ℕ) : 0 ≤ goldbachH M p := by
  by_cases hp : 5 ≤ p
  · exact (goldbachH_bounds M hp).1
  · simp [goldbachH, hp]

theorem goldbachV_nonneg (M p : ℕ) : 0 ≤ goldbachV M p := by
  by_cases hp : 5 ≤ p
  · rw [goldbachV, if_pos hp]
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hnu : (nu M p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M p).2
    exact div_nonneg (by norm_num) (sub_nonneg.mpr
      ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)))
  · simp [goldbachV, hp]

theorem goldbach_local_cancellation (M p : ℕ) :
    goldbachV M p*(nu M p : ℝ) = goldbachH M p*(p : ℝ) := by
  by_cases hp : 5 ≤ p
  · have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hnu : (nu M p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M p).2
    simp only [goldbachV, goldbachH, if_pos hp]
    exact cancellation_local (by linarith) (by linarith)
  · simp [goldbachV, goldbachH, hp]

theorem goldbachJ_pos (M : ℕ) (P : Finset ℕ) {W : ℕ} (hW : 1 ≤ W) :
    0 < selbergJ (sieveSupport P W) (goldbachH M) := by
  apply selbergJ_pos _ _ _ (goldbachH_nonneg M)
  simp [sieveSupport, hW]

theorem goldbach_weight_decay_identity (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℕ) :
    (∑ d ∈ sieveSupport P W,
      |selbergSignedWeight (sieveSupport P W) (goldbachH M) (goldbachV M) d| *
        ∏ p ∈ d, (nu M p : ℝ)) =
      selbergQ (sieveSupport P W) (goldbachH M) (fun p => (p : ℝ)) /
        selbergJ (sieveSupport P W) (goldbachH M) :=
  signed_weight_decay_identity _
    (sieveSupport_downward P W (fun p hp => by have := (hP p hp).2; omega))
    _ _ _ _ (goldbachH_nonneg M) (goldbachV_nonneg M) (goldbach_local_cancellation M)

/-- The manuscript's numerical majorant, with the actual one-root/two-root
local factors and a proved positive denominator. -/
theorem goldbach_weight_decay_bound (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℕ} (hW : 1 ≤ W) :
    (∑ d ∈ sieveSupport P W,
      |selbergSignedWeight (sieveSupport P W) (goldbachH M) (goldbachV M) d| *
        ∏ p ∈ d, (nu M p : ℝ)) ≤
      (W : ℝ)*BQ W / divisorSum P (goldbachH M) W := by
  rw [goldbach_weight_decay_identity M hP, ← selbergJ_eq_divisorSum (fun p hp => (hP p hp).1)]
  apply div_le_div_of_nonneg_right _ (goldbachJ_pos M P hW).le
  exact (selbergQ_le_Q (fun p hp => (hP p hp).1)
    (fun p _ => goldbachH_nonneg M p)
    (fun p hp => (goldbachH_bounds M (hP p hp).2).2) W).trans
      (Q_le_mul_BQ hP (by exact_mod_cast hW))

theorem goldbach_weight_decay_sharp_bound (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℕ} (hW : 1 ≤ W) :
    (∑ d ∈ sieveSupport P W,
      |selbergSignedWeight (sieveSupport P W) (goldbachH M) (goldbachV M) d| *
        ∏ p ∈ d, (nu M p : ℝ)) ≤
      (W : ℝ)*BQSharp W / divisorSum P (goldbachH M) W := by
  rw [goldbach_weight_decay_identity M hP, ← selbergJ_eq_divisorSum (fun p hp => (hP p hp).1)]
  apply div_le_div_of_nonneg_right _ (goldbachJ_pos M P hW).le
  exact (selbergQ_le_Q (fun p hp => (hP p hp).1)
    (fun p _ => goldbachH_nonneg M p)
    (fun p hp => (goldbachH_bounds M (hP p hp).2).2) W).trans
      (Q_le_mul_BQSharp hP (by exact_mod_cast hW))

end ArithmeticSupports
end Goldbach
