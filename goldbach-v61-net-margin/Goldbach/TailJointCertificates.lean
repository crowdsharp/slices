import Goldbach.ElementaryDeletionTail
import Goldbach.ImprovedWheelCertificates

/-! Joint count certificates with proved elementary deletion tails.
The Richert budget is retained exactly. No uniform positivity is claimed. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def finiteTailJointLower (N : ℕ) (P : Finset ℕ) (L z : ℕ) (A K : ℝ)
    (Wr : ℕ → ℝ) : ℝ :=
  (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
    2*cappedRichertBudget N P (deletionPrimeWindow N P) L A Wr/K-
    finiteTailProductBudget N P L z

def elementaryJointLower (N : ℕ) (P : Finset ℕ) (L z : ℕ) (A K : ℝ)
    (Wr : ℕ → ℝ) : ℝ :=
  (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
    2*cappedRichertBudget N P (deletionPrimeWindow N P) L A Wr/K-
    elementaryProductBudget N L z

theorem finiteTailJointLower_le_improved {N z : ℕ} (hz : 3 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z)
    (A K : ℝ) (Wr Ws Wc : ℕ → ℝ) :
    finiteTailJointLower N P L z A K Wr ≤ improvedJointLower N P L A K Wr Ws Wc := by
  have h := orderedProductBudget_le_finite_tail (N := N) hz P L hcover Ws Wc
  unfold finiteTailJointLower improvedJointLower
  linarith

theorem elementaryJointLower_le_finite_tail {N z : ℕ} (hN : 0 < N) (hz : 3 ≤ z)
    (P : Finset ℕ) (L : ℕ) (A K : ℝ) (Wr : ℕ → ℝ) :
    elementaryJointLower N P L z A K Wr ≤ finiteTailJointLower N P L z A K Wr := by
  have h := finiteTailProductBudget_le_elementary hN hz L P
  unfold elementaryJointLower finiteTailJointLower
  linarith

theorem elementaryJointLower_le_improved {N z : ℕ} (hN : 0 < N) (hz : 3 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z)
    (A K : ℝ) (Wr Ws Wc : ℕ → ℝ) :
    elementaryJointLower N P L z A K Wr ≤ improvedJointLower N P L A K Wr Ws Wc :=
  (elementaryJointLower_le_finite_tail hN hz P L A K Wr).trans
    (finiteTailJointLower_le_improved hz P L hcover A K Wr Ws Wc)

theorem even_wheel_finite_tail_joint_count_lower {N R ra rb z : ℕ}
    (hN : 28 ≤ N) (heven : N % 2 = 0) (hz : 3 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    finiteTailJointLower N P (evenLength N) z A K Wr ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb : ℝ) :=
  (finiteTailJointLower_le_improved hz P (evenLength N) hcover A K Wr
    (fun _ => 1) (fun _ => 1)).trans
    (even_wheel_improved_joint_count_lower hN heven hP hA hK Wr
      (fun _ => 1) (fun _ => 1) hWr (fun _ _ => le_rfl) (fun _ _ => le_rfl) ht hl hr)

theorem odd_wheel_finite_tail_joint_count_lower {N R ra rb z : ℕ}
    (hN : 27 ≤ N) (hodd : N % 2 = 1) (hz : 3 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    finiteTailJointLower N P (oddLength N) z A K Wr ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb : ℝ) :=
  (finiteTailJointLower_le_improved hz P (oddLength N) hcover A K Wr
    (fun _ => 1) (fun _ => 1)).trans
    (odd_wheel_improved_joint_count_lower hN hodd hP hA hK Wr
      (fun _ => 1) (fun _ => 1) hWr (fun _ _ => le_rfl) (fun _ _ => le_rfl) ht hl hr)

theorem even_wheel_elementary_joint_count_lower {N R ra rb z : ℕ}
    (hN : 28 ≤ N) (heven : N % 2 = 0) (hz : 3 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    elementaryJointLower N P (evenLength N) z A K Wr ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb : ℝ) :=
  (elementaryJointLower_le_finite_tail (by omega) hz P (evenLength N) A K Wr).trans
    (even_wheel_finite_tail_joint_count_lower hN heven hz hP hcover hA hK Wr hWr ht hl hr)

theorem odd_wheel_elementary_joint_count_lower {N R ra rb z : ℕ}
    (hN : 27 ≤ N) (hodd : N % 2 = 1) (hz : 3 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    elementaryJointLower N P (oddLength N) z A K Wr ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb : ℝ) :=
  (elementaryJointLower_le_finite_tail (by omega) hz P (oddLength N) A K Wr).trans
    (odd_wheel_finite_tail_joint_count_lower hN hodd hz hP hcover hA hK Wr hWr ht hl hr)

end SelbergCounting
end Goldbach
