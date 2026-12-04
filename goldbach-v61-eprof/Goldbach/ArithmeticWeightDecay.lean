import Goldbach.ArithmeticSelbergWeights

/-! Real-level arithmetic Selberg weight decay, including the Q/J estimates. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem real_selbergQ_eq_divisorSum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) (W : ℝ) :
    selbergQ (realSieveSupport P W) h (fun p => (p : ℝ)) =
      divisorSum P (fun p => h p*((p : ℝ)+1)) W := by
  rw [← real_selbergJ_eq_divisorSum hP]
  simp only [selbergQ, selbergJ, Finset.prod_mul_distrib]

theorem real_selbergQ_le_Q {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    (hupper : ∀ p ∈ P, h p ≤ 2/((p : ℝ)-2)) (W : ℝ) :
    selbergQ (realSieveSupport P W) h (fun p => (p : ℝ)) ≤ Q P W := by
  rw [real_selbergQ_eq_divisorSum hP]
  apply divisorSum_mono_weights hP
  · intro p hp
    exact mul_nonneg (hh p hp) (by positivity)
  · intro p hp
    convert mul_le_mul_of_nonneg_right (hupper p hp) (by positivity : 0 ≤ (p : ℝ)+1) using 1; ring

theorem real_goldbach_weight_decay_identity (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    (∑ d ∈ realSieveSupport P W,
      |selbergSignedWeight (realSieveSupport P W) (goldbachH M) (goldbachV M) d| *
        ∏ p ∈ d, (nu M p : ℝ)) =
      selbergQ (realSieveSupport P W) (goldbachH M) (fun p => (p : ℝ)) /
        divisorSum P (goldbachH M) W := by
  rw [signed_weight_decay_identity _
    (realSieveSupport_downward (fun p hp => by have := (hP p hp).2; omega) W)
    _ _ _ _ (goldbachH_nonneg M) (goldbachV_nonneg M) (goldbach_local_cancellation M),
    real_selbergJ_eq_divisorSum (fun p hp => (hP p hp).1)]

def goldbachUpsilon (M : ℕ) (P : Finset ℕ) (W : ℝ) : ℝ :=
  ∑ n ∈ levelDivisors P W, |goldbachLambda M P W n| * ∏ p ∈ n.primeFactors, (nu M p : ℝ)

theorem goldbachUpsilon_eq_support (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (W : ℝ) :
    goldbachUpsilon M P W = ∑ d ∈ realSieveSupport P W,
      |selbergSignedWeight (realSieveSupport P W) (goldbachH M) (goldbachV M) d| *
        ∏ p ∈ d, (nu M p : ℝ) := by
  rw [goldbachUpsilon, ← sum_realSieveSupport_eq_divisors hP]
  apply Finset.sum_congr rfl
  intro d hd
  have hdP := (mem_realSieveSupport.mp hd).1
  rw [goldbachLambda_primeProduct M hdP hP,
    primeFactors_primeProduct (fun p hp => hP p (hdP hp))]

theorem goldbachUpsilon_identity (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    goldbachUpsilon M P W =
      divisorSum P (fun p => goldbachH M p*((p : ℝ)+1)) W / divisorSum P (goldbachH M) W := by
  rw [goldbachUpsilon_eq_support M (fun p hp => (hP p hp).1),
    real_goldbach_weight_decay_identity M hP,
    real_selbergQ_eq_divisorSum (fun p hp => (hP p hp).1)]

theorem goldbachUpsilon_nonneg (M : ℕ) (P : Finset ℕ) (W : ℝ) :
    0 ≤ goldbachUpsilon M P W := by
  exact Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _)))

theorem goldbachUpsilon_le_Q (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ Q P W / divisorSum P (goldbachH M) W := by
  rw [goldbachUpsilon_eq_support M (fun p hp => (hP p hp).1),
    real_goldbach_weight_decay_identity M hP]
  apply div_le_div_of_nonneg_right _ (goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW).le
  exact real_selbergQ_le_Q (fun p hp => (hP p hp).1)
    (fun p _ => goldbachH_nonneg M p) (fun p hp => (goldbachH_bounds M (hP p hp).2).2) W

theorem goldbachUpsilon_le_global_Q (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ Q6Inclusive W / divisorSum P (goldbachH M) W :=
  (goldbachUpsilon_le_Q M hP hW).trans (div_le_div_of_nonneg_right
    (Q_le_Q6Inclusive hP (by linarith)) (goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW).le)

theorem goldbachUpsilon_numerical_bound (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ W*BQ W / divisorSum P (goldbachH M) W :=
  (goldbachUpsilon_le_Q M hP hW).trans (Q_div_J_bound hP hW
    (goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW))

theorem goldbachUpsilon_sharp_numerical_bound (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ W*BQSharp W / divisorSum P (goldbachH M) W :=
  (goldbachUpsilon_le_Q M hP hW).trans (div_le_div_of_nonneg_right
    (Q_le_mul_BQSharp hP hW) (goldbach_divisorJ_pos M (fun p hp => (hP p hp).1) hW).le)

theorem goldbachUpsilon_le_root_mass (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ ∑ n ∈ levelDivisors P W, ∏ p ∈ n.primeFactors, (nu M p : ℝ) := by
  apply Finset.sum_le_sum
  intro n hn
  have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hn).1).1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (goldbachLambda_abs_le_one M hP hd hW) (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _))

end ArithmeticSupports
end Goldbach
