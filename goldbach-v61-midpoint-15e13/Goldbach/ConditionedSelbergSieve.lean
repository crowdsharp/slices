import Goldbach.GoldbachSelbergSieve

/-! Prime-power conditioned Selberg bounds. The conditioned prime is excluded
from the sieve support, as required for a nontrivial surviving subfamily. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

theorem left_intersection_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(intersectionCount (Finset.range L) (fun t => q^k ∣ d*t+r) (productBad N c d r) P : ℝ)-
      ((L : ℝ)/(q^k : ℕ))*(∏ p ∈ P, (nu N p : ℝ)/p)| ≤ ∏ p ∈ P, (nu N p : ℝ) := by
  have h := (scaledLeftPrimePowerCount_discrepancy P hP hq hk N c d r L hcq hdq hc hd hwindow).le
  rw [Finset.erase_eq_of_not_mem hqP] at h
  have hR := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hR
  have he : intersectionCount (Finset.range L) (fun t => q^k ∣ d*t+r)
      (productBad N c d r) P = scaledLeftPrimePowerCount P N c d r L q k := by
    unfold intersectionCount productBad scaledLeftPrimePowerCount
    congr 1
    ext t
    simp only [Finset.mem_filter]
  rw [he]
  simpa only [Nat.cast_pow] using hR

theorem right_intersection_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(intersectionCount (Finset.range L) (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) P : ℝ)-
      ((L : ℝ)/(q^k : ℕ))*(∏ p ∈ P, (nu N p : ℝ)/p)| ≤ ∏ p ∈ P, (nu N p : ℝ) := by
  have h := (scaledRightPrimePowerCount_discrepancy P hP hq hk N c d r L hcq hdq hc hd hwindow).le
  rw [Finset.erase_eq_of_not_mem hqP] at h
  have hR := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hR
  have he : intersectionCount (Finset.range L) (fun t => q^k ∣ N-c*(d*t+r))
      (productBad N c d r) P = scaledRightPrimePowerCount P N c d r L q k := by
    unfold intersectionCount productBad scaledRightPrimePowerCount
    congr 1
    ext t
    simp only [Finset.mem_filter]
  rw [he]
  simpa only [Nat.cast_pow] using hR

theorem pair_intersection_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(intersectionCount (Finset.range L) (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
        (productBad N c d r) P : ℝ)-
      ((if q^k ∣ N then (1 : ℝ) else 2)*((L : ℝ)/(q^k : ℕ)))*
        (∏ p ∈ P, (nu N p : ℝ)/p)| ≤
      (if q^k ∣ N then (1 : ℝ) else 2)*(∏ p ∈ P, (nu N p : ℝ)) := by
  have h := (pairPrimePowerCount_discrepancy P hP hq hk N c d r L hcq hdq hc hd hwindow).le
  rw [Finset.erase_eq_of_not_mem hqP] at h
  simp only [← mul_assoc] at h
  have hR := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hR
  have he : intersectionCount (Finset.range L) (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) P = pairPrimePowerCount P N c d r L q k := by
    unfold intersectionCount productBad pairPrimePowerCount
    congr 1
    ext t
    simp only [Finset.mem_filter]
  rw [he]
  by_cases hN : q^k ∣ N <;> simpa [hN] using hR

theorem left_prime_power_survivor_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r) (productBad N c d r) : ℝ) ≤
      ((L : ℝ)/(q^k : ℕ))/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2 := by
  refine (goldbach_survivor_bound N hP hW _ _ _ ((L : ℝ)/(q^k : ℕ))
    (E:=1) (by norm_num) ?_).trans_eq ?_
  · intro s hs
    simpa only [one_mul] using left_intersection_discrepancy N c d r L
      (fun p hp => (hP p (hs hp)).1) hq hk (fun h => hqP (hs h)) hcq hdq
      (fun p hp => hc p (hs hp)) (fun p hp => hd p (hs hp)) hwindow
  · ring

theorem right_prime_power_survivor_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ N-c*(d*t+r)) (productBad N c d r) : ℝ) ≤
      ((L : ℝ)/(q^k : ℕ))/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2 := by
  refine (goldbach_survivor_bound N hP hW _ _ _ ((L : ℝ)/(q^k : ℕ))
    (E:=1) (by norm_num) ?_).trans_eq ?_
  · intro s hs
    simpa only [one_mul] using right_intersection_discrepancy N c d r L
      (fun p hp => (hP p (hs hp)).1) hq hk (fun h => hqP (hs h)) hcq hdq
      (fun p hp => hc p (hs hp)) (fun p hp => hd p (hs hp)) hwindow
  · ring

theorem pair_prime_power_survivor_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hqP : q ∉ P)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun t => q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r))
      (productBad N c d r) : ℝ) ≤
      (if q^k ∣ N then (1 : ℝ) else 2)*
        (((L : ℝ)/(q^k : ℕ))/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2) := by
  have hE : 0 ≤ (if q^k ∣ N then (1 : ℝ) else 2) := by split_ifs <;> norm_num
  refine (goldbach_survivor_bound N hP hW _ _ _
    ((if q^k ∣ N then (1 : ℝ) else 2)*((L : ℝ)/(q^k : ℕ))) hE ?_).trans_eq ?_
  · intro s hs
    exact pair_intersection_discrepancy N c d r L
      (fun p hp => (hP p (hs hp)).1) hq hk (fun h => hqP (hs h)) hcq hdq
      (fun p hp => hc p (hs hp)) (fun p hp => hd p (hs hp)) hwindow
  · ring

end SelbergCounting
end Goldbach
