import Goldbach.FiniteRichertPenalty

/-! The actual two-component Richert penalty and a finite score lower bound.
Both penalties refer to the same surviving candidates. Positive-weight
prime-factor coverage and nonzero components remain explicit. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

def richertDeletionBudget (N : ℕ) (P Q : Finset ℕ) (L : ℕ) (A : ℝ) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, richertWeight A q*primePowerDeletionBound N P L q 1 (W q)

theorem goldbach_richert_penalty_reindex (N c d r : ℕ) (T P : Finset ℕ) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) {A : ℝ} (hA : 0 < A)
    (ha : ∀ t ∈ survivorSet T P (productBad N c d r), d*t+r ≠ 0)
    (hb : ∀ t ∈ survivorSet T P (productBad N c d r), N-c*(d*t+r) ≠ 0)
    (hcoverLeft : ∀ t ∈ survivorSet T P (productBad N c d r),
      ∀ q ∈ (d*t+r).primeFactors, Real.log q < A → q ∈ P ∪ Q)
    (hcoverRight : ∀ t ∈ survivorSet T P (productBad N c d r),
      ∀ q ∈ (N-c*(d*t+r)).primeFactors, Real.log q < A → q ∈ P ∪ Q) :
    (∑ t ∈ survivorSet T P (productBad N c d r),
      (richert A (d*t+r)+richert A (N-c*(d*t+r)))) =
      ∑ q ∈ Q, richertWeight A q*
        ((survivorCount T P (fun t => q ∣ d*t+r) (productBad N c d r) : ℝ)+
         (survivorCount T P (fun t => q ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ)) := by
  calc
    _ = ∑ t ∈ survivorSet T P (productBad N c d r),
        ((∑ q ∈ Q, if q ∣ d*t+r then richertWeight A q else 0)+
         (∑ q ∈ Q, if q ∣ N-c*(d*t+r) then richertWeight A q else 0)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [richert_left_survivor_eq N c d r T P hQ hA ht (ha t ht) (hcoverLeft t ht),
        richert_right_survivor_eq N c d r T P hQ hA ht (hb t ht) (hcoverRight t ht)]
    _ = _ := by
      rw [Finset.sum_add_distrib,
        weighted_deletion_reindex T P Q (productBad N c d r) (fun q t => q ∣ d*t+r),
        weighted_deletion_reindex T P Q (productBad N c d r) (fun q t => q ∣ N-c*(d*t+r)),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring

theorem goldbach_richert_penalty_bound (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) {A : ℝ} (hA : 0 < A)
    (ha : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r), d*t+r ≠ 0)
    (hb : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r), N-c*(d*t+r) ≠ 0)
    (hcoverLeft : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∀ q ∈ (d*t+r).primeFactors, Real.log q < A → q ∈ P ∪ Q)
    (hcoverRight : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∀ q ∈ (N-c*(d*t+r)).primeFactors, Real.log q < A → q ∈ P ∪ Q) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      (richert A (d*t+r)+richert A (N-c*(d*t+r)))) ≤
      2*richertDeletionBudget N P Q L A W := by
  rw [goldbach_richert_penalty_reindex N c d r (Finset.range L) P hQ hA ha hb hcoverLeft hcoverRight,
    richertDeletionBudget, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hl := left_prime_power_min_bound N c d r L hP (hW q hq) (hQ q hq)
    (by decide : 0 < 1) (fun h => Finset.disjoint_left.mp hQP hq h)
    (hcQ q hq) (hdQ q hq) hcP hdP hwindow
  have hr := right_prime_power_min_bound N c d r L hP (hW q hq) (hQ q hq)
    (by decide : 0 < 1) (fun h => Finset.disjoint_left.mp hQP hq h)
    (hcQ q hq) (hdQ q hq) hcP hdP hwindow
  simp only [pow_one] at hl hr
  have h := mul_le_mul_of_nonneg_left (add_le_add hl hr) (richertWeight_nonneg A q)
  simpa only [mul_add, two_mul] using h

theorem goldbach_richert_score_lower (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) {A K : ℝ} (hA : 0 < A) (hK : 0 < K)
    (ha : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r), d*t+r ≠ 0)
    (hb : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r), N-c*(d*t+r) ≠ 0)
    (hcoverLeft : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∀ q ∈ (d*t+r).primeFactors, Real.log q < A → q ∈ P ∪ Q)
    (hcoverRight : ∀ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      ∀ q ∈ (N-c*(d*t+r)).primeFactors, Real.log q < A → q ∈ P ∪ Q) :
    (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
        (2*richertDeletionBudget N P Q L A W)/K ≤
      ∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
        (1-(richert A (d*t+r)+richert A (N-c*(d*t+r)))/K) := by
  have hpen := goldbach_richert_penalty_bound N c d r L hP hQ hQP W hW
    hcQ hdQ hcP hdP hwindow hA ha hb hcoverLeft hcoverRight
  have hc := (abs_le.mp (scaled_product_linear_discrepancy N c d r L
    (fun p hp => (hP p hp).1) hcP hdP hwindow)).1
  have hbase : (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ))) ≤
      (survivorCount (Finset.range L) P (fun _ => True) (productBad N c d r) : ℝ) := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, survivorSet_card]
  exact sub_le_sub hbase (div_le_div_of_nonneg_right hpen hK.le)

end SelbergCounting
end Goldbach
