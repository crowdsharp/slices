import TwinJacobsthal.GoldbachPadding

namespace TwinJacobsthal

/-- The colliding support consists precisely of the prime factors of the midpoint gcd. -/
theorem goldbach_colliding_factors {P N : ℕ} (hP : Squarefree P) (hN : 2 ≤ N) :
    (Nat.gcd P (N/2)).primeFactors = P.primeFactors ∩ (N/2).primeFactors :=
  Nat.primeFactors_gcd hP.ne_zero (by omega)

/-- Splitting off the colliding gcd leaves a squarefree factor coprime to the midpoint. -/
theorem goldbach_support_split {P N : ℕ} (hP : Squarefree P) (hN : 2 ≤ N) :
    Squarefree (Nat.gcd P (N/2)) ∧
    Squarefree (P / Nat.gcd P (N/2)) ∧
    Nat.Coprime (P / Nat.gcd P (N/2)) (N/2) ∧
    Nat.gcd P (N/2) * (P / Nat.gcd P (N/2)) = P := by
  have hmul : Nat.gcd P (N/2) * (P / Nat.gcd P (N/2)) = P :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left P (N/2))
  have hs : Squarefree (Nat.gcd P (N/2) * (P / Nat.gcd P (N/2))) := by rwa [hmul]
  exact ⟨hs.of_mul_left, hs.of_mul_right,
    Nat.coprime_div_gcd_of_squarefree hP (by omega), hmul⟩

/-- The two disjoint parts of the support account for every prime factor. -/
theorem goldbach_support_card_partition {P N : ℕ} (hP : Squarefree P) (hN : 2 ≤ N) :
    (Nat.gcd P (N/2)).primeFactors.card +
      (P / Nat.gcd P (N/2)).primeFactors.card = P.primeFactors.card := by
  rw [goldbach_colliding_factors hP hN, Nat.primeFactors_div_gcd hP (by omega)]
  exact Finset.card_inter_add_card_sdiff _ _

/-- The midpoint is at least the colliding product, including when it equals one. -/
theorem goldbach_twice_colliding_le {P N : ℕ} (hN : 2 ≤ N) :
    2 * Nat.gcd P (N/2) ≤ N := by
  have hd := Nat.gcd_dvd_right P (N/2)
  have hl := Nat.le_of_dvd (by omega : 0 < N/2) hd
  omega

theorem prime_ge_five_of_coprime_six {p : ℕ} (hp : Nat.Prime p)
    (h6 : Nat.Coprime p 6) : 5 ≤ p := by
  by_contra hn
  have hp2 := hp.two_le
  interval_cases p <;> norm_num [Nat.Coprime, Nat.gcd] at hp h6

theorem goldbach_support_prime_ge_five {P p : ℕ} (hP : Squarefree P)
    (h6 : Nat.Coprime P 6) (hp : p ∈ P.primeFactors) : 5 ≤ p := by
  obtain ⟨hpp, hd⟩ := (Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mp hp
  exact prime_ge_five_of_coprime_six hpp (Nat.Coprime.of_dvd_left hd h6)

/-- For primes at least five, collision with N is equivalent to collision with N/2. -/
theorem goldbach_prime_dvd_iff_midpoint {p N : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (he : N % 2 = 0) : p ∣ N ↔ p ∣ N/2 := by
  have hN : N = 2*(N/2) := by omega
  conv_lhs => rw [hN]
  rw [hp.dvd_mul]
  have hnot : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  simp only [hnot, false_or]

/-- A colliding prime contributes one forbidden class, not two. -/
theorem goldbach_colliding_hit_iff {p N x : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (he : N % 2 = 0) (hpn : p ∣ N/2) (hx : x ≤ N) :
    p ∣ x*(N-x) ↔ p ∣ x := by
  have hpN := (goldbach_prime_dvd_iff_midpoint hp hp5 he).mpr hpn
  rw [hp.dvd_mul]
  constructor
  · rintro (h | h)
    · exact h
    · have hd := Nat.dvd_sub hpN h
      simpa only [Nat.sub_sub_self hx] using hd
  · exact Or.inl

/-- A noncolliding prime cannot divide both sides of an interior pair. -/
theorem goldbach_noncolliding_sides_disjoint {p N x : ℕ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (he : N % 2 = 0) (hpn : ¬ p ∣ N/2) (hx : x ≤ N) :
    ¬ (p ∣ x ∧ p ∣ N-x) := by
  rintro ⟨hl, hr⟩
  have hd : p ∣ N := by simpa only [Nat.add_sub_of_le hx] using Nat.dvd_add hl hr
  exact hpn ((goldbach_prime_dvd_iff_midpoint hp hp5 he).mp hd)

end TwinJacobsthal
