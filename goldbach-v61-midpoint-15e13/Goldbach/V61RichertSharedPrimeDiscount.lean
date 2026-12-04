import Goldbach.ImprovedJointSieve

/-! A deleted pair need not pay its shared prime divisors again in the Richert score. -/
open scoped BigOperators
open Classical
namespace Goldbach.SelbergCounting

noncomputable section

def richertWithoutCommon (A : ℝ) (a b : ℕ) : ℝ :=
  (∑ p ∈ a.primeFactors \ b.primeFactors, richertWeight A p)+
    (∑ p ∈ b.primeFactors \ a.primeFactors, richertWeight A p)

theorem richertWithoutCommon_nonneg (A : ℝ) (a b : ℕ) :
    0 ≤ richertWithoutCommon A a b :=
  add_nonneg (Finset.sum_nonneg (fun p _ => richertWeight_nonneg A p))
    (Finset.sum_nonneg (fun p _ => richertWeight_nonneg A p))

theorem richertWithoutCommon_eq_sub (A : ℝ) (a b : ℕ) :
    richertWithoutCommon A a b = richert A a+richert A b-
      2*(∑ p ∈ a.primeFactors ∩ b.primeFactors, richertWeight A p) := by
  let Q := a.primeFactors ∩ b.primeFactors
  have hA : a.primeFactors \ Q = a.primeFactors \ b.primeFactors := by
    ext p
    simp only [Q,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hB : b.primeFactors \ Q = b.primeFactors \ a.primeFactors := by
    ext p
    simp only [Q,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have h₁ := Finset.sum_sdiff (f := richertWeight A)
    (show Q ⊆ a.primeFactors by exact Finset.inter_subset_left)
  have h₂ := Finset.sum_sdiff (f := richertWeight A)
    (show Q ⊆ b.primeFactors by exact Finset.inter_subset_right)
  rw [hA] at h₁
  rw [hB] at h₂
  change _ + (∑ p ∈ Q, richertWeight A p) = richert A a at h₁
  change _ + (∑ p ∈ Q, richertWeight A p) = richert A b at h₂
  unfold richertWithoutCommon
  change _ = _-2*(∑ p ∈ Q, richertWeight A p)
  linarith only [h₁,h₂]

theorem richertWithoutCommon_eq_of_squarefree (A : ℝ) {a b : ℕ} (hab : Squarefree (a*b)) :
    richertWithoutCommon A a b = richert A a+richert A b := by
  have hc := Nat.coprime_of_squarefree_mul hab
  have h : Disjoint a.primeFactors b.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpA) (Nat.dvd_of_mem_primeFactors hpB)
    rw [hc] at hd
    exact (Nat.prime_of_mem_primeFactors hpA).ne_one (Nat.dvd_one.mp hd)
  rw [richertWithoutCommon_eq_sub,Finset.disjoint_iff_inter_eq_empty.mp h,Finset.sum_empty,mul_zero,sub_zero]

theorem richertWithoutCommon_le_sub_window (A : ℝ) {a b : ℕ} (C : Finset ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hC : ∀ p ∈ C, p.Prime ∧ (p ∣ a → p ∣ b)) :
    richertWithoutCommon A a b ≤ richert A a+richert A b-
      2*(∑ p ∈ C, if p∣a then richertWeight A p else 0) := by
  rw [richertWithoutCommon_eq_sub,← Finset.sum_filter]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => richertWeight_nonneg _ _)
  intro p hp
  obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hp
  have h := hC p hm
  exact Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨h.1,hd,ha⟩,Nat.mem_primeFactors.mpr ⟨h.1,h.2 hd,hb⟩⟩

theorem product_deleted_joint_without_common {ι : Type*} (S : Finset ι) (a b : ι → ℕ)
    (Q : Finset ℕ) (R ra rb : ℕ) (A K : ℝ) (hK : 0 < K)
    (hcover : ∀ i ∈ S, ∀ q, q.Prime → q^2 ∣ a i*b i → q ∈ Q)
    (ht : ∀ i ∈ S, K ≤ ((R : ℝ)+1)-(Real.log (a i)+Real.log (b i))/A)
    (hl : ∀ i ∈ S, K ≤ ((ra : ℝ)+1)-Real.log (a i)/A)
    (hr : ∀ i ∈ S, K ≤ ((rb : ℝ)+1)-Real.log (b i)/A) :
    (∑ i ∈ S, (1-richertWithoutCommon A (a i) (b i)/K-productSquarePenalty Q (a i) (b i))) ≤
      ((S.filter (fun i => cleanJoint (a i) (b i) R ra rb)).card : ℝ) := by
  apply weighted_count_bound
  · intro i hi
    have hn := div_nonneg (richertWithoutCommon_nonneg A (a i) (b i)) hK.le
    have hp := productSquarePenalty_nonneg Q (a i) (b i)
    linarith
  · intro i hi hnot
    by_contra hn
    have hs := lt_of_not_ge hn
    have hn₀ := div_nonneg (richertWithoutCommon_nonneg A (a i) (b i)) hK.le
    have hsq := squarefree_of_productSquarePenalty_lt_one Q (a i) (b i) (hcover i hi)
      (by linarith only [hs,hn₀])
    have hnon := productSquarePenalty_nonneg Q (a i) (b i)
    rw [richertWithoutCommon_eq_of_squarefree A hsq] at hs
    exact hnot ⟨hsq,joint_score_caps hsq.of_mul_left hsq.of_mul_right A K hK
      (ht i hi) (hl i hi) (hr i hi) (by linarith only [hs,hnon])⟩

end
end Goldbach.SelbergCounting