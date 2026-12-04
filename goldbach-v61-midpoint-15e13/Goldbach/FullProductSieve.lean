import Goldbach.FullInclusionExclusionCounting

/-! Exact full-support Goldbach counting and the linear full-level Selberg
branch, including prime-power conditioned subfamilies. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

theorem scaled_product_linear_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, c.Coprime p)
    (hd : ∀ p ∈ P, d.Coprime p) (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(survivorCount (Finset.range L) P (fun _ => True) (productBad N c d r) : ℝ)-
      (L : ℝ)*goldbachDensity N P| ≤ ∏ p ∈ P, (1+(nu N p : ℝ)) := by
  simpa only [one_mul] using survivorCount_linear_discrepancy N (Finset.range L) P
    (fun _ => True) (productBad N c d r) L 1
    (fun s hs => by
      simpa only [one_mul] using product_intersection_discrepancy N c d r L (P:=s)
        (fun p hp => hP p (hs hp)) (fun p hp => hc p (hs hp))
        (fun p hp => hd p (hs hp)) hwindow)

theorem scaled_product_linear_error_le_three_pow (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, c.Coprime p)
    (hd : ∀ p ∈ P, d.Coprime p) (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(survivorCount (Finset.range L) P (fun _ => True) (productBad N c d r) : ℝ)-
      (L : ℝ)*goldbachDensity N P| ≤ (3 : ℝ)^P.card :=
  (scaled_product_linear_discrepancy N c d r L hP hc hd hwindow).trans
    (euler_root_mass_le_three_pow N P)

theorem left_prime_power_linear_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ)-
      ((L : ℝ)/(q^k : ℕ))*goldbachDensity N P| ≤ ∏ p ∈ P, (1+(nu N p : ℝ)) := by
  simpa only [one_mul] using survivorCount_linear_discrepancy N (Finset.range L) P
    (fun t => q^k ∣ d*t+r) (productBad N c d r) ((L : ℝ)/(q^k : ℕ)) 1
    (fun s hs => by
      simpa only [one_mul] using left_intersection_discrepancy N c d r L (P:=s)
        (fun p hp => hP p (hs hp)) hq hk (fun h => hqP (hs h)) hcq hdq
        (fun p hp => hc p (hs hp)) (fun p hp => hd p (hs hp)) hwindow)

theorem right_prime_power_linear_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(survivorCount (Finset.range L) P (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ)-
      ((L : ℝ)/(q^k : ℕ))*goldbachDensity N P| ≤ ∏ p ∈ P, (1+(nu N p : ℝ)) := by
  simpa only [one_mul] using survivorCount_linear_discrepancy N (Finset.range L) P
    (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) ((L : ℝ)/(q^k : ℕ)) 1
    (fun s hs => by
      simpa only [one_mul] using right_intersection_discrepancy N c d r L (P:=s)
        (fun p hp => hP p (hs hp)) hq hk (fun h => hqP (hs h)) hcq hdq
        (fun p hp => hc p (hs hp)) (fun p hp => hd p (hs hp)) hwindow)

theorem pair_prime_power_linear_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
        (productBad N c d r) : ℝ)-
      ((if q^k ∣ N then (1 : ℝ) else 2)*((L : ℝ)/(q^k : ℕ)))*goldbachDensity N P| ≤
      (if q^k ∣ N then (1 : ℝ) else 2)*(∏ p ∈ P, (1+(nu N p : ℝ))) :=
  survivorCount_linear_discrepancy N (Finset.range L) P
    (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r)) (productBad N c d r)
    ((if q^k ∣ N then (1 : ℝ) else 2)*((L : ℝ)/(q^k : ℕ)))
    (if q^k ∣ N then (1 : ℝ) else 2)
    (fun s hs => pair_intersection_discrepancy N c d r L (P:=s)
        (fun p hp => hP p (hs hp)) hq hk (fun h => hqP (hs h)) hcq hdq
        (fun p hp => hc p (hs hp)) (fun p hp => hd p (hs hp)) hwindow)

theorem goldbachSquareSum_full_level (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W)
    (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop) :
    goldbachSquareSum T C B N P W = (survivorCount T P C B : ℝ) := by
  calc
    _ = squareSum T C B (realSieveSupport P W) (fun s => (-1 : ℝ)^s.card) := by
      unfold goldbachSquareSum squareSum
      apply Finset.sum_congr rfl
      intro t ht
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      rw [selbergSignedWeight, real_goldbach_absWeight_full_level N
        (mem_realSieveSupport.mp hs).1 hP hW, mul_one]
    _ = _ := by
      rw [realSieveSupport_eq_powerset (fun p hp => (hP p hp).1) hW,
        powerset_squareSum_eq_survivor]

theorem goldbachDensity_eq_inv_J_full_level (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    goldbachDensity N P = 1/divisorSum P (goldbachH N) W := by
  have h := goldbachDensity_mul_J_full_level N hP hW
  have hJ : divisorSum P (goldbachH N) W ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    norm_num at h
  exact (eq_div_iff hJ).mpr h

theorem full_level_square_linear_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |goldbachSquareSum (Finset.range L) (fun _ => True) (productBad N c d r) N P W-
      (L : ℝ)/divisorSum P (goldbachH N) W| ≤ goldbachUpsilon N P W := by
  rw [goldbachSquareSum_full_level N hP hW, goldbachUpsilon_full_level N hP hW]
  have h := scaled_product_linear_discrepancy N c d r L (fun p hp => (hP p hp).1) hc hd hwindow
  simpa only [goldbachDensity_eq_inv_J_full_level N hP hW, mul_one_div] using h

end SelbergCounting
end Goldbach
