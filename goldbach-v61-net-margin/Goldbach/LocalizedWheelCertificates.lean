import Goldbach.LocalizedJointSieve

/-! Both manuscript wheels inherit the improved arithmetic joint bound. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem localized_joint_count_lower_uniform (N c r L R ra rb : ℕ) (hc : c=1 ∨ c=2)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr Ws Wc : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (hWs : ∀ q ∈ squarePrimeWindow N P, 1 ≤ Ws q)
    (hWc : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wc q)
    (hwindow : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    localizedJointLower N c P L A K Wr Ws Wc ≤ (cleanJointCount N c 6 r L P R ra rb : ℝ) := by
  have hcaps (t : ℕ) (htL : t < L) := log_caps_of_upper hA (ha t htL) (hb t htL)
    ((Nat.le_mul_of_pos_left _ (by rcases hc with rfl | rfl <;> omega : 1 ≤ c)).trans (hwindow t htL))
    (Nat.sub_le _ _) ht hl hr
  exact localized_joint_count_lower N c r L R ra rb hc hP hA hK Wr Ws Wc hWr hWs hWc
    hwindow ha hb hcop (fun t htL => (hcaps t htL).1)
    (fun t htL => (hcaps t htL).2.1) (fun t htL => (hcaps t htL).2.2)

theorem even_wheel_localized_joint_count_lower {N R ra rb : ℕ} (hN : 28 ≤ N) (heven : N % 2 = 0)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr Ws Wc : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (hWs : ∀ q ∈ squarePrimeWindow N P, 1 ≤ Ws q)
    (hWc : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wc q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    localizedJointLower N 1 P (evenLength N) A K Wr Ws Wc ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb : ℝ) := by
  have hw (t : ℕ) (htL : t < evenLength N) := even_wheel hN heven
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  apply localized_joint_count_lower_uniform N 1 (6+evenRho N) (evenLength N) R ra rb
    (Or.inl rfl) hP hA hK Wr Ws Wc hWr hWs hWc
  · intro t htL
    have h := (hw t htL).1
    omega
  · intro t htL
    have h := (hw t htL).2.1
    omega
  · intro t htL
    have h := (hw t htL).2.2.1
    simpa only [one_mul] using (show 0 < N-(6*t+(6+evenRho N)) by omega)
  · intro t htL
    simpa only [one_mul] using (hw t htL).2.2.2.2.2
  · exact ht
  · exact hl
  · exact hr

theorem odd_wheel_localized_joint_count_lower {N R ra rb : ℕ} (hN : 27 ≤ N) (hodd : N % 2 = 1)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr Ws Wc : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (hWs : ∀ q ∈ squarePrimeWindow N P, 1 ≤ Ws q)
    (hWc : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wc q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    localizedJointLower N 2 P (oddLength N) A K Wr Ws Wc ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb : ℝ) := by
  have hw (t : ℕ) (htL : t < oddLength N) := odd_wheel hN hodd
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply localized_joint_count_lower_uniform N 2 (6+oddRho N) (oddLength N) R ra rb
    (Or.inr rfl) hP hA hK Wr Ws Wc hWr hWs hWc
  · intro t htL
    have h := (hw t htL).1
    omega
  · intro t htL
    have h := (hw t htL).2.1
    omega
  · intro t htL
    have h := (hw t htL).2.2.1
    omega
  · intro t htL
    exact (hw t htL).2.2.2.2.2
  · exact ht
  · exact hl
  · exact hr

theorem even_wheel_localized_tail_joint_count_lower {N R ra rb z : ℕ}
    (hN : 28 ≤ N) (heven : N % 2 = 0) (hz : 5 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    localizedTailJointLower N 1 P (evenLength N) z A K Wr ≤
      (cleanJointCount N 1 6 (6+evenRho N) (evenLength N) P R ra rb : ℝ) :=
  (localizedTailJointLower_le_exact hz 1 P (evenLength N) hcover A K Wr
    (fun _ => 1) (fun _ => 1)).trans
    (even_wheel_localized_joint_count_lower hN heven hP hA hK Wr
      (fun _ => 1) (fun _ => 1) hWr (fun _ _ => le_rfl) (fun _ _ => le_rfl) ht hl hr)

theorem odd_wheel_localized_tail_joint_count_lower {N R ra rb z : ℕ}
    (hN : 27 ≤ N) (hodd : N % 2 = 1) (hz : 5 ≤ z)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hcover : PrimeCutoffCovered P z)
    {A K : ℝ} (hA : 0 < A) (hK : 0 < K) (Wr : ℕ → ℝ)
    (hWr : ∀ q ∈ deletionPrimeWindow N P, 1 ≤ Wr q)
    (ht : K ≤ ((R : ℝ)+1)-2*Real.log N/A)
    (hl : K ≤ ((ra : ℝ)+1)-Real.log N/A)
    (hr : K ≤ ((rb : ℝ)+1)-Real.log N/A) :
    localizedTailJointLower N 2 P (oddLength N) z A K Wr ≤
      (cleanJointCount N 2 6 (6+oddRho N) (oddLength N) P R ra rb : ℝ) :=
  (localizedTailJointLower_le_exact hz 2 P (oddLength N) hcover A K Wr
    (fun _ => 1) (fun _ => 1)).trans
    (odd_wheel_localized_joint_count_lower hN hodd hP hA hK Wr
      (fun _ => 1) (fun _ => 1) hWr (fun _ _ => le_rfl) (fun _ _ => le_rfl) ht hl hr)

end SelbergCounting
end Goldbach
