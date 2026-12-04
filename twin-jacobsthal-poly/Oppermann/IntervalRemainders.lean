import Oppermann.Intervals
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Positivity

/-! Exact divisibility counts and sieve remainders for consecutive positive integers.
The bounds are proved from integer division, not assumed as analytic inputs. -/
namespace Oppermann
open scoped BigOperators

def ConsecutivePositive (A : Finset ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ A = Finset.Ioc a b

theorem divisibleSet_Ioc_card {a b d : ℕ} (hab : a ≤ b) :
    (divisibleSet (Finset.Ioc a b) d).card = b / d - a / d := by
  have he : divisibleSet (Finset.Ioc a b) d =
      divisibleSet (Finset.Ioc 0 b) d \ divisibleSet (Finset.Ioc 0 a) d := by
    ext n
    simp only [divisibleSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    omega
  have hsub : divisibleSet (Finset.Ioc 0 a) d ⊆ divisibleSet (Finset.Ioc 0 b) d := by
    intro n hn
    simp only [divisibleSet, Finset.mem_filter, Finset.mem_Ioc] at *
    exact ⟨⟨hn.1.1, hn.1.2.trans hab⟩, hn.2⟩
  rw [he, Finset.card_sdiff hsub]
  simp only [divisibleSet, Nat.Ioc_filter_dvd_card_eq_div]

theorem nat_div_real_error {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) = (d : ℝ) * (n / d : ℕ) + (n % d : ℕ) ∧
      (0 : ℝ) ≤ (n % d : ℕ) ∧ (n % d : ℝ) < d := by
  refine ⟨?_, Nat.cast_nonneg _, ?_⟩
  · exact_mod_cast (Nat.mod_add_div n d).symm.trans (by omega)
  · exact_mod_cast Nat.mod_lt n hd

/-- The count of multiples in an interval differs from length/d by strictly less than one. -/
theorem interval_divisibility_error {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    |((divisibleSet (Finset.Ioc a b) d).card : ℝ) -
      ((Finset.Ioc a b).card : ℝ) / d| < 1 := by
  have hdiv : a / d ≤ b / d := Nat.div_le_div_right hab
  rw [divisibleSet_Ioc_card hab, Nat.card_Ioc, Nat.cast_sub hdiv, Nat.cast_sub hab]
  obtain ⟨ha, ha0, had⟩ := nat_div_real_error (n := a) hd
  obtain ⟨hb, hb0, hbd⟩ := nat_div_real_error (n := b) hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (b / d : ℕ) - (a / d : ℕ) - ((b : ℝ) - a) / d =
      ((a % d : ℕ) - (b % d : ℕ) : ℝ) / d := by
    apply (eq_div_iff hdR.ne').mpr
    field_simp
    nlinarith
  rw [he, abs_lt]
  constructor
  · apply (lt_div_iff₀ hdR).mpr
    linarith
  · apply (div_lt_iff₀ hdR).mpr
    linarith

theorem consecutive_divisibility_error {A : Finset ℕ} (hA : ConsecutivePositive A)
    {d : ℕ} (hd : 0 < d) :
    |((divisibleSet A d).card : ℝ) - (A.card : ℝ) / d| < 1 := by
  obtain ⟨a,b,hab,rfl⟩ := hA
  exact interval_divisibility_error hab hd

theorem consecutive_divisibility_upper {A : Finset ℕ} (hA : ConsecutivePositive A)
    {d : ℕ} (hd : 0 < d) :
    ((divisibleSet A d).card : ℝ) < (A.card : ℝ) / d + 1 := by
  have := (abs_lt.mp (consecutive_divisibility_error hA hd)).2
  linarith

/-- Counting multiples of pd is exactly counting multiples of d in the quotient interval. -/
theorem interval_nested_divisibility_card {a b p d : ℕ} (hab : a ≤ b) :
    (divisibleSet (Finset.Ioc a b) (p*d)).card =
      (divisibleSet (Finset.Ioc (a/p) (b/p)) d).card := by
  rw [divisibleSet_Ioc_card hab, divisibleSet_Ioc_card (Nat.div_le_div_right hab),
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

noncomputable def sieveRemainder (A : Finset ℕ) (p d : ℕ) : ℝ :=
  (divisibleSet A (p*d)).card - ((divisibleSet A p).card : ℝ) / d

/-- The paper's |r_p(d)| <= 1, strengthened to strict inequality for every positive p,d.
No coprimality assumption on p,d is needed for this product-divisibility count. -/
theorem consecutive_sieveRemainder_lt_one {A : Finset ℕ} (hA : ConsecutivePositive A)
    {p d : ℕ} (_hp : 0 < p) (hd : 0 < d) : |sieveRemainder A p d| < 1 := by
  obtain ⟨a,b,hab,rfl⟩ := hA
  have hquot : a/p ≤ b/p := Nat.div_le_div_right hab
  have h := interval_divisibility_error hquot hd
  dsimp [sieveRemainder]
  rw [interval_nested_divisibility_card hab, divisibleSet_Ioc_card hab]
  simpa only [Nat.card_Ioc] using h

theorem consecutive_sieveRemainder_sum_le_card {A T : Finset ℕ}
    (hA : ConsecutivePositive A) {p : ℕ} (hp : 0 < p)
    (hT : ∀ d ∈ T, 0 < d) :
    ∑ d ∈ T, |sieveRemainder A p d| ≤ (T.card : ℝ) := by
  calc
    _ ≤ ∑ _d ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun d hd =>
      (consecutive_sieveRemainder_lt_one hA hp (hT d hd)).le)
    _ = _ := by simp

theorem card_positive_below_real {T : Finset ℕ} {L : ℝ} (hL : 0 < L)
    (hT : ∀ d ∈ T, 0 < d ∧ (d : ℝ) < L) : (T.card : ℝ) < L := by
  have hsub : T ⊆ Finset.Ioo 0 (Nat.ceil L) := by
    intro d hd
    exact Finset.mem_Ioo.mpr ⟨(hT d hd).1, Nat.lt_ceil.mpr (hT d hd).2⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ioo, Nat.sub_zero] at hc
  have hn : 1 ≤ Nat.ceil L := by
    have : 0 < Nat.ceil L := Nat.lt_ceil.mpr (by simpa using hL)
    omega
  have hcR : (T.card : ℝ) ≤ (Nat.ceil L : ℝ) - 1 := by
    exact_mod_cast hc
  have hceil := Nat.ceil_lt_add_one hL.le
  linarith

/-- A finite remainder sum below level L is bounded by L, even when L is not integral. -/
theorem consecutive_sieveRemainder_sum_lt_level {A T : Finset ℕ}
    (hA : ConsecutivePositive A) {p : ℕ} (hp : 0 < p) {L : ℝ} (hL : 0 < L)
    (hT : ∀ d ∈ T, 0 < d ∧ (d : ℝ) < L) :
    ∑ d ∈ T, |sieveRemainder A p d| < L := by
  exact (consecutive_sieveRemainder_sum_le_card hA hp (fun d hd => (hT d hd).1)).trans_lt
    (card_positive_below_real hL hT)

theorem lowerInterval_consecutive {n : ℕ} (hn : 2 ≤ n) :
    ConsecutivePositive (lowerInterval n) := by
  refine ⟨n^2, n*(n+1)-1, ?_, ?_⟩
  · have : n^2 + 1 ≤ n*(n+1) := by nlinarith
    omega
  · ext a
    simp only [lowerInterval, Finset.mem_Ioo, Finset.mem_Ioc]
    have : 0 < n*(n+1) := by positivity
    omega

theorem upperInterval_consecutive {n : ℕ} (_hn : 1 ≤ n) :
    ConsecutivePositive (upperInterval n) := by
  refine ⟨n*(n+1), (n+1)^2-1, ?_, ?_⟩
  · have : n*(n+1)+1 ≤ (n+1)^2 := by nlinarith
    omega
  · ext a
    simp only [upperInterval, Finset.mem_Ioo, Finset.mem_Ioc]
    have : 0 < (n+1)^2 := by positivity
    omega

theorem lowerInterval_divisibility_upper {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) :
    ((divisibleSet (lowerInterval n) d).card : ℝ) < (n : ℝ) / d + 1 := by
  have h := consecutive_divisibility_upper (lowerInterval_consecutive hn) hd
  have hc : ((lowerInterval n).card : ℝ) ≤ n := by
    rw [lowerInterval_card]
    exact_mod_cast Nat.sub_le n 1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  exact h.trans_le (add_le_add_right (div_le_div_of_nonneg_right hc hdR.le) 1)

theorem upperInterval_divisibility_upper {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d) :
    ((divisibleSet (upperInterval n) d).card : ℝ) < (n : ℝ) / d + 1 := by
  simpa only [upperInterval_card] using
    consecutive_divisibility_upper (upperInterval_consecutive hn) hd

/-- The weighted remainder part of Proposition 4.4, once a reciprocal prime-sum
bound is supplied. The input is explicit; this theorem does not assume a sieve bound. -/
theorem consecutive_weighted_remainder_bound_of_prime_sum
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {T : ℕ → Finset ℕ} {z y L W : ℝ} (hy : 1 < y) (hL : 0 < L)
    (hT : ∀ p ∈ primeWindow z y, ∀ d ∈ T p, 0 < d ∧ (d : ℝ) < L / p)
    (hprime : ∑ p ∈ primeWindow z y, logWeight y p / p ≤ W) :
    ∑ p ∈ primeWindow z y, logWeight y p * (∑ d ∈ T p, |sieveRemainder A p d|) ≤ L * W := by
  calc
    _ ≤ ∑ p ∈ primeWindow z y, L * (logWeight y p / p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hppos := (mem_primeWindow.mp hp).1.pos
      have hpR : (0 : ℝ) < p := by exact_mod_cast hppos
      have hr := consecutive_sieveRemainder_sum_lt_level hA hppos (div_pos hL hpR) (hT p hp)
      calc
        _ ≤ logWeight y p * (L / p) :=
          mul_le_mul_of_nonneg_left hr.le (logWeight_nonneg hy hp)
        _ = _ := by ring
    _ = L * (∑ p ∈ primeWindow z y, logWeight y p / p) := by rw [Finset.mul_sum]
    _ ≤ L * W := mul_le_mul_of_nonneg_left hprime hL.le

theorem consecutive_prime_square_loss_bound {A : Finset ℕ} (hA : ConsecutivePositive A)
    {z y : ℝ} :
    (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ)) ≤
      (A.card : ℝ) * (∑ p ∈ primeWindow z y, 1 / (p : ℝ)^2) + (primeWindow z y).card := by
  calc
    _ ≤ ∑ p ∈ primeWindow z y, ((A.card : ℝ) / (p : ℝ)^2 + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hppos := (mem_primeWindow.mp hp).1.pos
      have h := (consecutive_divisibility_upper hA (pow_pos hppos 2)).le
      simpa only [Nat.cast_pow] using h
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring

noncomputable def sieveProduct (z : ℝ) : ℕ := ∏ p ∈ primeWindow 0 z, p

noncomputable def remainderDivisors (z L : ℝ) : Finset ℕ := by
  classical
  exact (sieveProduct z).divisors.filter (fun d => (d : ℝ) < L)

theorem sieveProduct_pos (z : ℝ) : 0 < sieveProduct z := by
  exact Finset.prod_pos (fun p hp => (mem_primeWindow.mp hp).1.pos)

theorem mem_remainderDivisors {z L : ℝ} {d : ℕ} :
    d ∈ remainderDivisors z L ↔ d ∣ sieveProduct z ∧ (d : ℝ) < L := by
  classical
  rw [remainderDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hL⟩
    exact ⟨hd, hL⟩
  · rintro ⟨hd, hL⟩
    exact ⟨⟨hd, (sieveProduct_pos z).ne'⟩, hL⟩

theorem remainderDivisors_positive_below {z L : ℝ} {d : ℕ}
    (hd : d ∈ remainderDivisors z L) : 0 < d ∧ (d : ℝ) < L := by
  classical
  obtain ⟨hm, hL⟩ := Finset.mem_filter.mp hd
  exact ⟨Nat.pos_of_mem_divisors hm, hL⟩

theorem sieveRemainder_divisor_sum_lt {A : Finset ℕ} (hA : ConsecutivePositive A)
    {p : ℕ} (hp : 0 < p) {z L : ℝ} (hL : 0 < L) :
    ∑ d ∈ remainderDivisors z L, |sieveRemainder A p d| < L := by
  exact consecutive_sieveRemainder_sum_lt_level hA hp hL
    (fun _ hd => remainderDivisors_positive_below hd)

/-- The actual divisor-indexed weighted sieve remainder. Setting L=Q*X^(1/2-alpha)
gives the E(X) contribution, conditional only on the stated reciprocal prime sum. -/
theorem weighted_sieve_remainder_bound {A : Finset ℕ} (hA : ConsecutivePositive A)
    {z y L W : ℝ} (hy : 1 < y) (hL : 0 < L)
    (hprime : ∑ p ∈ primeWindow z y, logWeight y p / p ≤ W) :
    ∑ p ∈ primeWindow z y, logWeight y p *
      (∑ d ∈ remainderDivisors z (L/p), |sieveRemainder A p d|) ≤ L*W := by
  exact consecutive_weighted_remainder_bound_of_prime_sum hA hy hL
    (fun _ _ _ hd => remainderDivisors_positive_below hd) hprime

end Oppermann
