import TwinJacobsthal.QCoefficientPartialProducts

namespace TwinJacobsthal

/-- Reuse the kernel-verified primality check, restricting to primes at least five. -/
def qLeadingPrimeCheck (n : ℕ) : Bool := decide (5≤n) && twinPrimeCheck n

def qLeadingNumerator (n : ℕ) : ℕ := (n-1)^2*(n^2+2)
def qLeadingDenominator (n : ℕ) : ℕ := n^3*(n-2)

/-- Both endpoints are rounded outward using natural-number division. -/
def qLeadingRoundedStep (n : ℕ) (B : ℕ×ℕ) : ℕ×ℕ :=
  if qLeadingPrimeCheck n then
    (B.1*qLeadingNumerator n/qLeadingDenominator n,
      B.2*qLeadingNumerator n/qLeadingDenominator n+1) else B

def qLeadingRoundedRun (n : ℕ) : ℕ → ℕ×ℕ → ℕ×ℕ
  | 0, B => B
  | k+1, B => qLeadingRoundedRun (n+1) k (qLeadingRoundedStep n B)

noncomputable section

def QLeadingProductBracket (Q n : ℕ) (B : ℕ×ℕ) : Prop :=
  (B.1:ℝ)≤(Q:ℝ)*qLeadingPartialProduct n ∧
    (Q:ℝ)*qLeadingPartialProduct n≤(B.2:ℝ)

theorem qLeadingPrimeCheck_iff (n : ℕ) :
    qLeadingPrimeCheck n=true ↔ n.Prime ∧ 5≤n := by
  simp only [qLeadingPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, twinPrimeCheck_iff]
  constructor
  · rintro ⟨h5,hp,_⟩; exact ⟨hp,h5⟩
  · rintro ⟨hp,h5⟩; exact ⟨h5,hp,by omega⟩

theorem qLeadingPartialProduct_succ (n : ℕ) :
    qLeadingPartialProduct (n+1)=qLeadingPartialProduct n*qLeadingPrimeFactorNat n :=
  Finset.prod_range_succ _ _

theorem qLeadingPrimeFactorNat_ratio {n : ℕ} (h : n.Prime ∧ 5≤n) :
    qLeadingPrimeFactorNat n=(qLeadingNumerator n:ℝ)/(qLeadingDenominator n:ℝ) := by
  rw [qLeadingPrimeFactorNat, if_pos h, qLeadingLocalFactor]
  simp only [qLeadingNumerator, qLeadingDenominator, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_sub (show 2≤n by omega), Nat.cast_sub (show 1≤n by omega),
    Nat.cast_ofNat, Nat.cast_one]

theorem qLeadingRoundedStep_eq (n : ℕ) (B : ℕ×ℕ) :
    qLeadingRoundedStep n B=if n.Prime ∧ 5≤n then
      (B.1*qLeadingNumerator n/qLeadingDenominator n,
        B.2*qLeadingNumerator n/qLeadingDenominator n+1) else B := by
  simp only [qLeadingRoundedStep, qLeadingPrimeCheck_iff]

theorem qLeadingRoundedStep_sound (Q n : ℕ) (B : ℕ×ℕ)
    (hB : QLeadingProductBracket Q n B) :
    QLeadingProductBracket Q (n+1) (qLeadingRoundedStep n B) := by
  by_cases h : n.Prime ∧ 5≤n
  · have hd : 0<qLeadingDenominator n := by
      unfold qLeadingDenominator
      exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
    have hlo := nat_div_real_bounds (B.1*qLeadingNumerator n) (qLeadingDenominator n) hd
    have hhi := nat_div_real_bounds (B.2*qLeadingNumerator n) (qLeadingDenominator n) hd
    have hf := (qLeadingPrimeFactorNat_pos n).le
    rcases hB with ⟨hBl,hBu⟩
    simp only [QLeadingProductBracket, qLeadingRoundedStep_eq, if_pos h, Prod.fst, Prod.snd]
    constructor
    · calc
        _ ≤ ((B.1*qLeadingNumerator n:ℕ):ℝ)/(qLeadingDenominator n:ℝ) := hlo.1
        _ = (B.1:ℝ)*qLeadingPrimeFactorNat n := by
          simp only [qLeadingPrimeFactorNat_ratio h, Nat.cast_mul]; ring
        _ ≤ ((Q:ℝ)*qLeadingPartialProduct n)*qLeadingPrimeFactorNat n := mul_le_mul_of_nonneg_right hBl hf
        _ = _ := by rw [qLeadingPartialProduct_succ]; ring
    · calc
        _ = ((Q:ℝ)*qLeadingPartialProduct n)*qLeadingPrimeFactorNat n := by
          rw [qLeadingPartialProduct_succ]; ring
        _ ≤ (B.2:ℝ)*qLeadingPrimeFactorNat n := mul_le_mul_of_nonneg_right hBu hf
        _ = ((B.2*qLeadingNumerator n:ℕ):ℝ)/(qLeadingDenominator n:ℝ) := by
          simp only [qLeadingPrimeFactorNat_ratio h, Nat.cast_mul]; ring
        _ ≤ _ := hhi.2
  · simpa only [QLeadingProductBracket, qLeadingRoundedStep_eq, if_neg h,
      qLeadingPartialProduct_succ, qLeadingPrimeFactorNat, mul_one] using hB

theorem qLeadingRoundedRun_sound (Q n k : ℕ) (B : ℕ×ℕ)
    (hB : QLeadingProductBracket Q n B) :
    QLeadingProductBracket Q (n+k) (qLeadingRoundedRun n k B) := by
  induction k generalizing n B with
  | zero => simpa only [qLeadingRoundedRun, Nat.add_zero] using hB
  | succ k ih =>
    simpa only [qLeadingRoundedRun, Nat.add_assoc, Nat.add_comm 1 k] using
      ih (n+1) (qLeadingRoundedStep n B) (qLeadingRoundedStep_sound Q n B hB)

theorem qLeadingProductBracket_initial (Q : ℕ) : QLeadingProductBracket Q 0 (Q,Q) := by
  simp [QLeadingProductBracket, qLeadingPartialProduct]

theorem qLeadingProductBracket_divide {Q n : ℕ} {B : ℕ×ℕ} (hQ : 0<Q)
    (hB : QLeadingProductBracket Q n B) :
    (B.1:ℝ)/(Q:ℝ)≤qLeadingPartialProduct n ∧
      qLeadingPartialProduct n≤(B.2:ℝ)/(Q:ℝ) := by
  have hQr : (0:ℝ)<Q := by exact_mod_cast hQ
  exact ⟨(div_le_iff₀ hQr).mpr (by simpa only [mul_comm] using hB.1),
    (le_div_iff₀ hQr).mpr (by simpa only [mul_comm] using hB.2)⟩

end
end TwinJacobsthal
