import Goldbach.FiniteSquarefreeDeletion

/-! Actual component-square and common-factor deletion budgets.
Common factors are charged only at primes dividing N. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

def squareDeletionBudget (N : ℕ) (P Q : Finset ℕ) (L : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, (if q^2 ∣ N then (1 : ℝ) else 2)*primePowerDeletionBound N P L q 2 (W q)

def commonDeletionBudget (N : ℕ) (P Q : Finset ℕ) (L : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q.filter (fun q => q ∣ N), primePowerDeletionBound N P L q 1 (W q)

theorem common_factor_iff_divisor_N (N c a q : ℕ) (hwindow : c*a ≤ N) :
    (q ∣ a ∧ q ∣ N-c*a) ↔ q ∣ N ∧ q ∣ a := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨?_,ha⟩
    have h := dvd_add hb (dvd_mul_of_dvd_right ha c)
    simpa only [Nat.sub_add_cancel hwindow] using h
  · rintro ⟨hN,ha⟩
    exact ⟨ha,Nat.dvd_sub hN (dvd_mul_of_dvd_right ha c)⟩

theorem commonPenalty_eq_filtered_left (N c a : ℕ) (Q : Finset ℕ)
    (hwindow : c*a ≤ N) :
    commonPenalty Q a (N-c*a) = ∑ q ∈ Q.filter (fun q => q ∣ N),
      if q ∣ a then (1 : ℝ) else 0 := by
  rw [commonPenalty, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [common_factor_iff_divisor_N N c a q hwindow]
  by_cases hN : q ∣ N <;> simp [hN]

theorem square_penalty_sum_bound (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      squarePenalty Q (d*t+r) (N-c*(d*t+r))) ≤ squareDeletionBudget N P Q L W := by
  simpa only [squarePenalty, squareDeletionBudget, one_mul] using
    weighted_pair_prime_power_bound N c d r L 2 hP hQ hQP (by decide) W (fun _ => 1)
      hW (fun _ _ => zero_le_one) hcQ hdQ hcP hdP hwindow

theorem common_penalty_sum_bound (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hQ : ∀ q ∈ Q, q.Prime)
    (hQP : Disjoint Q P) (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hcQ : ∀ q ∈ Q, c.Coprime q) (hdQ : ∀ q ∈ Q, d.Coprime q)
    (hcP : ∀ p ∈ P, c.Coprime p) (hdP : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      commonPenalty Q (d*t+r) (N-c*(d*t+r))) ≤ commonDeletionBudget N P Q L W := by
  have he : (∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
      commonPenalty Q (d*t+r) (N-c*(d*t+r))) =
      ∑ t ∈ survivorSet (Finset.range L) P (productBad N c d r),
        ∑ q ∈ Q.filter (fun q => q ∣ N), if q ∣ d*t+r then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    exact commonPenalty_eq_filtered_left N c (d*t+r) Q
      (hwindow t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))
  rw [he]
  have hd : Disjoint (Q.filter (fun q => q ∣ N)) P :=
    Finset.disjoint_left.mpr (fun q hq hp => Finset.disjoint_left.mp hQP (Finset.mem_filter.mp hq).1 hp)
  simpa only [pow_one, one_mul, commonDeletionBudget] using
    weighted_left_prime_power_bound N c d r L 1 hP
      (fun q hq => hQ q (Finset.mem_filter.mp hq).1) hd (by decide) W (fun _ => 1)
      (fun q hq => hW q (Finset.mem_filter.mp hq).1) (fun _ _ => zero_le_one)
      (fun q hq => hcQ q (Finset.mem_filter.mp hq).1)
      (fun q hq => hdQ q (Finset.mem_filter.mp hq).1) hcP hdP hwindow

end SelbergCounting
end Goldbach
