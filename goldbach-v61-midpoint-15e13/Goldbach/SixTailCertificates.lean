import Goldbach.SixTailDeletion
import Goldbach.ImprovedWheelCertificates

/-! Joint count certificates with proved elementary deletion tails.
The Richert budget is retained exactly. No uniform positivity is claimed. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def wheelTailJointLower (N : ℕ) (P : Finset ℕ) (L z : ℕ) (A K : ℝ)
    (Wr : ℕ → ℝ) : ℝ :=
  (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
    2*cappedRichertBudget N P (deletionPrimeWindow N P) L A Wr/K-
    wheelTailProductBudget N P L z

def wheelElementaryJointLower (N : ℕ) (P : Finset ℕ) (L z : ℕ) (A K : ℝ)
    (Wr : ℕ → ℝ) : ℝ :=
  (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
    2*cappedRichertBudget N P (deletionPrimeWindow N P) L A Wr/K-
    wheelElementaryProductBudget N L z

theorem wheelTailJointLower_le_improved {N z : ℕ} (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z)
    (A K : ℝ) (Wr Ws Wc : ℕ → ℝ) :
    wheelTailJointLower N P L z A K Wr ≤ improvedJointLower N P L A K Wr Ws Wc := by
  have h := orderedProductBudget_le_wheel_tail (N := N) hz P L hcover Ws Wc
  unfold wheelTailJointLower improvedJointLower
  linarith

theorem wheelElementaryJointLower_le_residue_tail {N z : ℕ} (hN : 0 < N) (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (A K : ℝ) (Wr : ℕ → ℝ) :
    wheelElementaryJointLower N P L z A K Wr ≤ wheelTailJointLower N P L z A K Wr := by
  have h := wheelTailProductBudget_le_wheel_elementary hN hz L P
  unfold wheelElementaryJointLower wheelTailJointLower
  linarith

theorem wheelElementaryJointLower_le_improved {N z : ℕ} (hN : 0 < N) (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z)
    (A K : ℝ) (Wr Ws Wc : ℕ → ℝ) :
    wheelElementaryJointLower N P L z A K Wr ≤ improvedJointLower N P L A K Wr Ws Wc :=
  (wheelElementaryJointLower_le_residue_tail hN hz P L A K Wr).trans
    (wheelTailJointLower_le_improved hz P L hcover A K Wr Ws Wc)

theorem even_wheel_residue_tail_joint_count_lower {N R ra rb z : ℕ}
    (hN : 28 ≤ N) (heven : N % 2 = 0) (hz : 5 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    wheelTailJointLower N P (evenLength N) z A K Wr ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb : ℝ) :=
  (wheelTailJointLower_le_improved hz P (evenLength N) hcover A K Wr
    (fun _ => 1) (fun _ => 1)).trans
    (even_wheel_improved_joint_count_lower hN heven hP hA hK Wr
      (fun _ => 1) (fun _ => 1) hWr (fun _ _ => le_rfl) (fun _ _ => le_rfl) ht hl hr)

theorem odd_wheel_residue_tail_joint_count_lower {N R ra rb z : ℕ}
    (hN : 27 ≤ N) (hodd : N % 2 = 1) (hz : 5 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    wheelTailJointLower N P (oddLength N) z A K Wr ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb : ℝ) :=
  (wheelTailJointLower_le_improved hz P (oddLength N) hcover A K Wr
    (fun _ => 1) (fun _ => 1)).trans
    (odd_wheel_improved_joint_count_lower hN hodd hP hA hK Wr
      (fun _ => 1) (fun _ => 1) hWr (fun _ _ => le_rfl) (fun _ _ => le_rfl) ht hl hr)

theorem even_wheel_residue_elementary_joint_count_lower {N R ra rb z : ℕ}
    (hN : 28 ≤ N) (heven : N % 2 = 0) (hz : 5 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    wheelElementaryJointLower N P (evenLength N) z A K Wr ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb : ℝ) :=
  (wheelElementaryJointLower_le_residue_tail (by omega) hz P (evenLength N) A K Wr).trans
    (even_wheel_residue_tail_joint_count_lower hN heven hz hP hcover hA hK Wr hWr ht hl hr)

theorem odd_wheel_residue_elementary_joint_count_lower {N R ra rb z : ℕ}
    (hN : 27 ≤ N) (hodd : N % 2 = 1) (hz : 5 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    wheelElementaryJointLower N P (oddLength N) z A K Wr ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb : ℝ) :=
  (wheelElementaryJointLower_le_residue_tail (by omega) hz P (oddLength N) A K Wr).trans
    (odd_wheel_residue_tail_joint_count_lower hN hodd hz hP hcover hA hK Wr hWr ht hl hr)

theorem wheelTailJointLower_ge_previous {z : ℕ} (hz : 5 ≤ z)
    (N L : ℕ) (P : Finset ℕ) (A K : ℝ) (Wr : ℕ → ℝ) :
    finiteTailJointLower N P L z A K Wr ≤ wheelTailJointLower N P L z A K Wr := by
  have h := wheelTailProductBudget_le_previous hz N L P
  unfold finiteTailJointLower wheelTailJointLower
  linarith

theorem wheelElementaryJointLower_ge_previous {z : ℕ} (hz : 5 ≤ z)
    (N L : ℕ) (P : Finset ℕ) (A K : ℝ) (Wr : ℕ → ℝ) :
    elementaryJointLower N P L z A K Wr ≤ wheelElementaryJointLower N P L z A K Wr := by
  have h := wheelElementaryProductBudget_le_previous hz N L
  unfold elementaryJointLower wheelElementaryJointLower
  linarith

end SelbergCounting
end Goldbach
