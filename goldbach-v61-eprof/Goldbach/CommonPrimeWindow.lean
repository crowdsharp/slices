import Goldbach.BoundedTailCertificates

/-! Common primes must fit into both positive components of c*a+b=N. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

theorem common_divisor_scaled_le {N c a b q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hN : c*a+b=N) (hqa : q ∣ a) (hqb : q ∣ b) : (c+1)*q ≤ N := by
  have hqa' := Nat.le_of_dvd ha hqa
  have hqb' := Nat.le_of_dvd hb hqb
  have hc := Nat.mul_le_mul_left c hqa'
  nlinarith

def commonPrimeWindow (N c : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (deletionPrimeWindow N P).filter (fun q => q ∣ N ∧ (c+1)*q ≤ N)

theorem mem_commonPrimeWindow {N c q : ℕ} {P : Finset ℕ} :
    q ∈ commonPrimeWindow N c P ↔ q ∈ deletionPrimeWindow N P ∧ q ∣ N ∧ (c+1)*q ≤ N := by
  simp only [commonPrimeWindow, Finset.mem_filter]

theorem commonPrimeWindow_subset (N c : ℕ) (P : Finset ℕ) :
    commonPrimeWindow N c P ⊆ deletionPrimeWindow N P := Finset.filter_subset _ _

theorem commonPrimeWindow_subset_divisors (N c : ℕ) (P : Finset ℕ) :
    commonPrimeWindow N c P ⊆ (deletionPrimeWindow N P).filter (fun q => q ∣ N) := by
  intro q hq
  exact Finset.mem_filter.mpr ⟨(mem_commonPrimeWindow.mp hq).1,(mem_commonPrimeWindow.mp hq).2.1⟩

theorem commonPrimeWindow_antitone_scale {c d : ℕ} (hcd : c ≤ d) (N : ℕ) (P : Finset ℕ) :
    commonPrimeWindow N d P ⊆ commonPrimeWindow N c P := by
  intro q hq
  obtain ⟨hQ,hd,hb⟩ := mem_commonPrimeWindow.mp hq
  exact mem_commonPrimeWindow.mpr ⟨hQ,hd,(Nat.mul_le_mul_right q (by omega : c+1 ≤ d+1)).trans hb⟩

theorem commonPenalty_eq_commonWindow_left (N c a : ℕ) (P : Finset ℕ)
    (hw : c*a ≤ N) (ha : 0 < a) (hb : 0 < N-c*a) :
    commonPenalty (deletionPrimeWindow N P) a (N-c*a) =
      ∑ q ∈ commonPrimeWindow N c P, if q ∣ a then (1 : ℝ) else 0 := by
  rw [commonPenalty_eq_filtered_left N c a _ hw]
  symm
  apply Finset.sum_subset (commonPrimeWindow_subset_divisors N c P)
  intro q hq hnot
  have hnd : ¬q ∣ a := by
    intro hqa
    have hqN := (Finset.mem_filter.mp hq).2
    have hqb := ((common_factor_iff_divisor_N N c a q hw).mpr ⟨hqN,hqa⟩).2
    have hbound := common_divisor_scaled_le ha hb (Nat.add_sub_of_le hw) hqa hqb
    exact hnot (mem_commonPrimeWindow.mpr ⟨(Finset.mem_filter.mp hq).1,hqN,hbound⟩)
  exact if_neg hnd

theorem commonPrimeWindow_eq_empty_of_prime {N c : ℕ} (hN : N.Prime) (hc : 1 ≤ c)
    (P : Finset ℕ) : commonPrimeWindow N c P = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hQ,hd,hb⟩ := mem_commonPrimeWindow.mp hq
  have hqp := (mem_deletionPrimeWindow.mp hQ).2.1
  have he : q=N := (Nat.prime_dvd_prime_iff_eq hqp hN).mp hd
  subst q
  have hp := hN.two_le
  nlinarith

theorem commonPrimeWindow_eq_empty_of_cutoff {N c z : ℕ} (P : Finset ℕ)
    (hcover : PrimeCutoffCovered P z) (hNz : N < (c+1)*z) : commonPrimeWindow N c P = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hQ,_,hb⟩ := mem_commonPrimeWindow.mp hq
  have hzq := deletionPrimeWindow_ge_cutoff hcover hQ
  have hle := Nat.mul_le_mul_left (c+1) hzq
  omega

theorem commonPrimeWindow_product_log_le (N c : ℕ) (P : Finset ℕ) :
    Real.log (∏ q ∈ commonPrimeWindow N c P, q : ℕ) ≤
      Real.log (∏ q ∈ (deletionPrimeWindow N P).filter (fun q => q ∣ N), q : ℕ) := by
  apply prime_divisor_product_log_le
  · apply Finset.prod_pos
    intro q hq
    exact (mem_deletionPrimeWindow.mp (Finset.mem_filter.mp hq).1).2.1.pos
  · intro q hq
    exact (mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c P hq)).2.1
  · intro q hq
    exact Finset.dvd_prod_of_mem id (commonPrimeWindow_subset_divisors N c P hq)

theorem productSquarePenalty_localized (N c a : ℕ) (P : Finset ℕ)
    (hc : ∀ q ∈ deletionPrimeWindow N P, c.Coprime q)
    (hw : c*a ≤ N) (ha : 0 < a) (hb : 0 < N-c*a) (haN : a ≤ N) :
    productSquarePenalty (deletionPrimeWindow N P) a (N-c*a) =
      squarePenalty ((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)) a (N-c*a)+
      ∑ q ∈ commonPrimeWindow N c P, if q ∣ a then (1 : ℝ) else 0 := by
  rw [productSquarePenalty_canonical N c a (N-c*a) P rfl hc hw ha hb haN (Nat.sub_le _ _),
    commonPenalty_eq_commonWindow_left N c a P hw ha hb]

end SelbergCounting
end Goldbach
