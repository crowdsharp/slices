import Goldbach.V61MidpointCommonResidual
import Goldbach.Rung10JointScore

/-! Use the residual common-prime debit when extracting a centered joint witness. -/
open scoped BigOperators
open Classical
namespace Goldbach.MidpointSift.Rung10Extended

open ArithmeticSupports SelbergCounting LogGridDP ProductCRT
open SourcePower.Rung10 SourcePower.Rung10.Budget

noncomputable section

theorem discounted_joint_count_bound (N r L : ℕ) {K : ℝ} (hK : 0 < K)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6)
    (htot : ∀ t<L, K ≤ ((5 : ℝ)+1)-(Real.log (6*t+r : ℕ)+Real.log (N-1*(6*t+r) : ℕ))/sourceA)
    (hleft : ∀ t<L, K ≤ ((3 : ℝ)+1)-Real.log (6*t+r : ℕ)/sourceA)
    (hright : ∀ t<L, K ≤ ((3 : ℝ)+1)-Real.log (N-1*(6*t+r) : ℕ)/sourceA) :
    let P := primes.toFinset
    let S := survivorSet (Finset.range L) P (productBad N 1 6 r)
    let a := fun t : ℕ => 6*t+r
    let b := fun t : ℕ => N-1*(6*t+r)
    (survivorCount (Finset.range L) P (fun _ => True) (productBad N 1 6 r) : ℝ)-
      (∑ t ∈ S, (richert sourceA (a t)+richert sourceA (b t)))/K-
      (∑ q ∈ (squarePrimeWindow N P).filter (fun q => ¬q ∣ N), 2*cappedPrimePowerBound N P L q 2 1)-
      (∑ q ∈ commonPrimeWindow N 1 P, commonResidualWeight sourceA K q*cappedPrimePowerBound N P L q 1 1) ≤
      (cleanJointCount N 1 6 r L P 5 3 3 : ℝ) := by
  let P := primes.toFinset
  let Q := deletionPrimeWindow N P
  let C := commonPrimeWindow N 1 P
  let Qs := (squarePrimeWindow N P).filter (fun q => ¬q ∣ N)
  let S := survivorSet (Finset.range L) P (productBad N 1 6 r)
  let a (t : ℕ) := 6*t+r
  let b (t : ℕ) := N-1*(6*t+r)
  have htL {t : ℕ} (ht : t ∈ S) : t < L := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  have hqA {t q : ℕ} (ht : t ∈ S) (hp : q.Prime) (hd : q ∣ a t) : q ∈ Q := by
    apply prime_divisor_mem_deletionWindow P (ha t (htL ht))
      (by simpa only [one_mul] using hw t (htL ht))
      (Nat.coprime_mul_iff_left.mp (hcop t (htL ht))).1 _ hp hd
    intro p hpP hpd
    exact (Finset.mem_filter.mp ht).2 p hpP (dvd_mul_of_dvd_left hpd _)
  have hqB {t q : ℕ} (ht : t ∈ S) (hp : q.Prime) (hd : q ∣ b t) : q ∈ Q := by
    apply prime_divisor_mem_deletionWindow P (hb t (htL ht)) (Nat.sub_le _ _)
      (Nat.coprime_mul_iff_left.mp (hcop t (htL ht))).2 _ hp hd
    intro p hpP hpd
    exact (Finset.mem_filter.mp ht).2 p hpP (dvd_mul_of_dvd_right hpd _)
  have hcover : ∀ t ∈ S, ∀ q, q.Prime → q^2 ∣ a t*b t → q ∈ Q := by
    intro t ht q hp hd
    have hd' := (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hd
    rcases hp.dvd_mul.mp hd' with h | h
    · exact hqA ht hp h
    · exact hqB ht hp h
  have hcommon (t : ℕ) (ht : t ∈ S) (q : ℕ) (hq : q ∈ C) :
      q.Prime ∧ (q ∣ a t → q ∣ b t) := by
    have h := mem_commonPrimeWindow.mp hq
    refine ⟨(mem_deletionPrimeWindow.mp h.1).2.1,fun hdiv => ?_⟩
    exact ((common_factor_iff_divisor_N N 1 (a t) q (hw t (htL ht))).mpr ⟨h.2.1,hdiv⟩).2
  have hlocal (t : ℕ) (ht : t ∈ S) :
      productSquarePenalty Q (a t) (b t) =
        squarePenalty Qs (a t) (b t)+(∑ q ∈ C, if q∣a t then (1 : ℝ) else 0) :=
    productSquarePenalty_localized N 1 (a t) P (fun q _ => Nat.coprime_one_left q)
      (hw t (htL ht)) (ha t (htL ht)) (hb t (htL ht))
      (by simpa only [one_mul] using hw t (htL ht))
  have hsquare : (∑ t ∈ S, squarePenalty Qs (a t) (b t)) ≤
      ∑ q ∈ Qs, 2*cappedPrimePowerBound N P L q 2 1 := by
    simpa only [squarePenalty,one_mul] using
      (weighted_deletion_bound (Finset.range L) P Qs (productBad N 1 6 r)
        (fun q t => q^2 ∣ a t ∨ q^2 ∣ b t) (fun _ => 1)
        (fun q => 2*cappedPrimePowerBound N P L q 2 1) (fun _ _ => zero_le_one)
        (fun q hq => by
          have hQ := mem_deletionPrimeWindow.mp
            (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1)
          have hn : ¬q^2 ∣ N := fun h => (Finset.mem_filter.mp hq).2
            ((dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans h)
          simpa only [if_neg hn] using pair_prime_power_capped_bound (k:=2) N 1 6 r L primes_valid
            le_rfl hQ.2.1 (by decide) hQ.2.2.2 (Nat.coprime_one_left q)
            (six_coprime_prime hQ.2.1 hQ.2.2.1) (fun p _ => Nat.coprime_one_left p) wheel_coprime_six hw))
  have hcCost : (∑ t ∈ S, ∑ q ∈ C, if q∣a t then commonResidualWeight sourceA K q else 0) ≤
      ∑ q ∈ C, commonResidualWeight sourceA K q*cappedPrimePowerBound N P L q 1 1 :=
    weighted_deletion_bound (Finset.range L) P C (productBad N 1 6 r)
      (fun q t => q ∣ a t) (commonResidualWeight sourceA K)
      (fun q => cappedPrimePowerBound N P L q 1 1) (fun q _ => commonResidualWeight_nonneg _ _ q)
      (fun q hq => by
        have hQ := mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N 1 P hq)
        simpa only [pow_one] using left_prime_power_capped_bound (k:=1) N 1 6 r L primes_valid
          le_rfl hQ.2.1 (by decide) hQ.2.2.2 (Nat.coprime_one_left q)
          (six_coprime_prime hQ.2.1 hQ.2.2.1) (fun p _ => Nat.coprime_one_left p) wheel_coprime_six hw)
  have hcount := product_deleted_joint_common_residual S a b Q C (fun t => squarePenalty Qs (a t) (b t))
    5 3 3 sourceA K hK (fun t ht => (ha t (htL ht)).ne') (fun t ht => (hb t (htL ht)).ne')
    hcommon hlocal hcover (fun t ht => htot t (htL ht)) (fun t ht => hleft t (htL ht)) (fun t ht => hright t (htL ht))
  simp only [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,nsmul_eq_mul,mul_one,
    survivorSet_card,S] at hcount
  refine (sub_le_sub (sub_le_sub_left hsquare _) hcCost).trans ?_
  simpa only [P,S,a,b,cleanJointCount] using hcount

theorem common_residual_budget_le_undiscounted (N L : ℕ) {K : ℝ} (hK : 0 < K) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset,
      commonResidualWeight sourceA K q*cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  apply div_le_div_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg _)
    (goldbachDensity_pos N (fun p hp => (primes_valid p hp).2)).le)
  apply Finset.sum_le_sum
  intro q hq
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (commonResidualWeight_le_one sourceA hK q) (cappedPrimePowerBound_nonneg N L q 1 primes_valid le_rfl)

end
end Goldbach.MidpointSift.Rung10Extended