import Goldbach.ConditionedProductCounts

/-! Conditioning after a coprime scaling, including the odd Goldbach bucket
alpha*(N-2*alpha) with alpha=6*t+r. -/
open scoped BigOperators
namespace Goldbach
namespace ProductCRT

def scaledLeftPrimePowerCount (S : Finset ℕ) (N c d r L q k : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => q^k ∣ d*t+r ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r))).card

def scaledRightPrimePowerCount (S : Finset ℕ) (N c d r L q k : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => q^k ∣ N-c*(d*t+r) ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r))).card

theorem scaledLeftPrimePowerCount_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N c d r L q k : ℕ) (hcq : c.Coprime q) (hcS : ∀ p ∈ S, c.Coprime p) :
    scaledLeftPrimePowerCount S N c d r L q k =
      leftPrimePowerCount S N (c*d) (c*r) L q k := by
  unfold scaledLeftPrimePowerCount leftPrimePowerCount
  congr 1
  apply Finset.filter_congr
  intro t _
  rw [show (c*d)*t+c*r = c*(d*t+r) by ring]
  apply and_congr ((hcq.symm.pow_left k).dvd_mul_left).symm
  apply forall₂_congr
  intro p hp
  exact (scaled_product_dvd_iff (hS p hp) (hcS p hp)).symm

theorem scaledRightPrimePowerCount_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (N c d r L q k : ℕ) (hcS : ∀ p ∈ S, c.Coprime p) :
    scaledRightPrimePowerCount S N c d r L q k =
      rightPrimePowerCount S N (c*d) (c*r) L q k := by
  unfold scaledRightPrimePowerCount rightPrimePowerCount
  congr 1
  apply Finset.filter_congr
  intro t _
  rw [show (c*d)*t+c*r = c*(d*t+r) by ring]
  apply and_congr Iff.rfl
  apply forall₂_congr
  intro p hp
  exact (scaled_product_dvd_iff (hS p hp) (hcS p hp)).symm

theorem scaledLeftPrimePowerCount_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N c d r L : ℕ)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcS : ∀ p ∈ S, c.Coprime p) (hdS : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(scaledLeftPrimePowerCount S N c d r L q k : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      ∏ p ∈ S.erase q, (nu N p : ℚ) := by
  rw [scaledLeftPrimePowerCount_eq S hS N c d r L q k hcq hcS]
  apply leftPrimePowerCount_discrepancy S hS hq hk N (c*d) (c*r) L
    (Nat.coprime_mul_iff_left.mpr ⟨hcq, hdq⟩)
    (fun p hp => Nat.coprime_mul_iff_left.mpr ⟨hcS p hp, hdS p hp⟩)
  intro t ht
  simpa only [mul_add, mul_assoc] using hwindow t ht

theorem scaledRightPrimePowerCount_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N c d r L : ℕ)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcS : ∀ p ∈ S, c.Coprime p) (hdS : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(scaledRightPrimePowerCount S N c d r L q k : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      ∏ p ∈ S.erase q, (nu N p : ℚ) := by
  rw [scaledRightPrimePowerCount_eq S hS N c d r L q k hcS]
  apply rightPrimePowerCount_discrepancy S hS hq hk N (c*d) (c*r) L
    (Nat.coprime_mul_iff_left.mpr ⟨hcq, hdq⟩)
    (fun p hp => Nat.coprime_mul_iff_left.mpr ⟨hcS p hp, hdS p hp⟩)
  intro t ht
  simpa only [mul_add, mul_assoc] using hwindow t ht

theorem two_coprime_prime_of_ge_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Nat.Coprime 2 p := by
  apply Nat.Coprime.symm
  apply (hp.coprime_iff_not_dvd).mpr
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

theorem even_wheel_prime_power_discrepancies
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hk : 0 < k) (N r L : ℕ)
    (hwindow : ∀ t < L, 6*t+r ≤ N) :
    (|(leftPrimePowerCount S N 6 r L q k : ℚ) -
        ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
        ∏ p ∈ S.erase q, (nu N p : ℚ)) ∧
    (|(rightPrimePowerCount S N 6 r L q k : ℚ) -
        ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
        ∏ p ∈ S.erase q, (nu N p : ℚ)) := by
  have hd := fun p hp => six_coprime_prime (hS p hp).1 (hS p hp).2
  exact ⟨leftPrimePowerCount_discrepancy S (fun p hp => (hS p hp).1) hq hk N 6 r L
    (six_coprime_prime hq hq5) hd hwindow,
    rightPrimePowerCount_discrepancy S (fun p hp => (hS p hp).1) hq hk N 6 r L
    (six_coprime_prime hq hq5) hd hwindow⟩

theorem odd_wheel_prime_power_discrepancies
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 ≤ p)
    {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hk : 0 < k) (N r L : ℕ)
    (hwindow : ∀ t < L, 2*(6*t+r) ≤ N) :
    (|(scaledLeftPrimePowerCount S N 2 6 r L q k : ℚ) -
        ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
        ∏ p ∈ S.erase q, (nu N p : ℚ)) ∧
    (|(scaledRightPrimePowerCount S N 2 6 r L q k : ℚ) -
        ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
        ∏ p ∈ S.erase q, (nu N p : ℚ)) := by
  have hc := fun p hp => two_coprime_prime_of_ge_five (hS p hp).1 (hS p hp).2
  have hd := fun p hp => six_coprime_prime (hS p hp).1 (hS p hp).2
  exact ⟨scaledLeftPrimePowerCount_discrepancy S (fun p hp => (hS p hp).1) hq hk N 2 6 r L
    (two_coprime_prime_of_ge_five hq hq5) (six_coprime_prime hq hq5) hc hd hwindow,
    scaledRightPrimePowerCount_discrepancy S (fun p hp => (hS p hp).1) hq hk N 2 6 r L
    (two_coprime_prime_of_ge_five hq hq5) (six_coprime_prime hq hq5) hc hd hwindow⟩

end ProductCRT
end Goldbach
