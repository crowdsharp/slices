import Goldbach.ScaledPrimePowerCounts

/-! Exact overlap handling when a prime power divides either component.
The two conditions coincide if q^k divides N and are disjoint otherwise. -/
open scoped BigOperators
namespace Goldbach
namespace ProductCRT

def pairPrimePowerCount (S : Finset ℕ) (N c d r L q k : ℕ) : ℕ :=
  ((Finset.range L).filter fun t =>
    (q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r)) ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r))).card

theorem prime_power_sides_equivalent {N c x q k : ℕ}
    (hcq : c.Coprime q) (hN : q^k ∣ N) (hx : c*x ≤ N) :
    q^k ∣ x ↔ q^k ∣ N-c*x := by
  constructor
  · intro h
    exact Nat.dvd_sub hN (dvd_mul_of_dvd_right h c)
  · intro h
    have hc : q^k ∣ c*x := by
      have hh := Nat.dvd_sub hN h
      simpa only [Nat.sub_sub_self hx] using hh
    exact (hcq.symm.pow_left k).dvd_of_dvd_mul_left hc

theorem prime_power_sides_force_total {N c x q k : ℕ}
    (hx : c*x ≤ N) (hl : q^k ∣ x) (hr : q^k ∣ N-c*x) : q^k ∣ N := by
  have h := Nat.dvd_add (dvd_mul_of_dvd_right hl c) hr
  simpa only [Nat.add_sub_of_le hx] using h

theorem pairPrimePowerCount_eq_left_of_dvd (S : Finset ℕ) (N c d r L q k : ℕ)
    (hcq : c.Coprime q) (hN : q^k ∣ N)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    pairPrimePowerCount S N c d r L q k = scaledLeftPrimePowerCount S N c d r L q k := by
  unfold pairPrimePowerCount scaledLeftPrimePowerCount
  congr 1
  apply Finset.filter_congr
  intro t ht
  rw [← prime_power_sides_equivalent hcq hN (hwindow t (Finset.mem_range.mp ht)), or_self]

theorem pairPrimePowerCount_eq_sum_of_not_dvd (S : Finset ℕ) (N c d r L q k : ℕ)
    (hN : ¬ q^k ∣ N) (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    pairPrimePowerCount S N c d r L q k =
      scaledLeftPrimePowerCount S N c d r L q k+
      scaledRightPrimePowerCount S N c d r L q k := by
  let A := (Finset.range L).filter (fun t => q^k ∣ d*t+r ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r)))
  let B := (Finset.range L).filter (fun t => q^k ∣ N-c*(d*t+r) ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r)))
  have he : (Finset.range L).filter (fun t =>
      (q^k ∣ d*t+r ∨ q^k ∣ N-c*(d*t+r)) ∧
      ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r))) = A ∪ B := by
    ext t
    simp only [A, B, Finset.mem_filter, Finset.mem_union]
    tauto
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro t htA htB
    obtain ⟨ht, hl, _⟩ := Finset.mem_filter.mp htA
    obtain ⟨_, hr, _⟩ := Finset.mem_filter.mp htB
    exact hN (prime_power_sides_force_total (hwindow t (Finset.mem_range.mp ht)) hl hr)
  change ((Finset.range L).filter _).card = A.card+B.card
  rw [he, Finset.card_union_of_disjoint hd]

/-- Both-sided prime-power deletion has one root if the power divides N,
and two disjoint roots otherwise. This distinction is at q^k, not just q. -/
theorem pairPrimePowerCount_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N c d r L : ℕ)
    (hcq : c.Coprime q) (hdq : d.Coprime q)
    (hcS : ∀ p ∈ S, c.Coprime p) (hdS : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(pairPrimePowerCount S N c d r L q k : ℚ) -
      (if q^k ∣ N then (1 : ℚ) else 2)*
        (((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p))| <
      (if q^k ∣ N then (1 : ℚ) else 2)*(∏ p ∈ S.erase q, (nu N p : ℚ)) := by
  have hl := scaledLeftPrimePowerCount_discrepancy S hS hq hk N c d r L hcq hdq hcS hdS hwindow
  by_cases hN : q^k ∣ N
  · rw [if_pos hN, one_mul, one_mul,
      pairPrimePowerCount_eq_left_of_dvd S N c d r L q k hcq hN hwindow]
    exact hl
  · have hr := scaledRightPrimePowerCount_discrepancy S hS hq hk N c d r L hcq hdq hcS hdS hwindow
    rw [if_neg hN, pairPrimePowerCount_eq_sum_of_not_dvd S N c d r L q k hN hwindow,
      Nat.cast_add]
    have htri := abs_add
      ((scaledLeftPrimePowerCount S N c d r L q k : ℚ)-
        ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p))
      ((scaledRightPrimePowerCount S N c d r L q k : ℚ)-
        ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p))
    have he : (scaledLeftPrimePowerCount S N c d r L q k : ℚ)+
        (scaledRightPrimePowerCount S N c d r L q k : ℚ)-
        2*(((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)) =
        ((scaledLeftPrimePowerCount S N c d r L q k : ℚ)-
          ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p))+
        ((scaledRightPrimePowerCount S N c d r L q k : ℚ)-
          ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)) := by ring
    rw [he]
    linarith

end ProductCRT
end Goldbach
