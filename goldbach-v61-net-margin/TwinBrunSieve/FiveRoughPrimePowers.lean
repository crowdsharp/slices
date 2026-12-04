import TwinBrunSieve.FiveRoughKernel

namespace TwinBrunSieve
open scoped BigOperators ArithmeticFunction
open ArithmeticFunction Finset

theorem coprime_six_iff (n : ℕ) : Nat.Coprime n 6 ↔ ¬2∣n ∧ ¬3∣n := by
  rw [Nat.coprime_comm]
  change Nat.Coprime (2*3) n ↔ _
  rw [Nat.coprime_mul_iff_left, Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]

theorem fiveRoughSieve_apply (n : ℕ) :
    fiveRoughSieve n = if Squarefree n ∧ Nat.Coprime n 6 then
      ∏ p ∈ n.primeFactors, (2/((p : ℚ)-2)) else 0 := by
  have hm : ((ArithmeticFunction.moebius n : ℤ) : ℚ)^2 =
      if Squarefree n then 1 else 0 := by
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
    split_ifs <;> norm_num
  by_cases hs : Squarefree n
  · have hn := hs.ne_zero
    simp only [fiveRoughSieve, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.ppow_apply (by decide : 0 < 2), ArithmeticFunction.intCoe_apply,
      hm, if_pos hs, one_mul, ArithmeticFunction.prodPrimeFactors_apply hn]
    by_cases hc : Nat.Coprime n 6
    · rw [if_pos ⟨hs,hc⟩]
      apply Finset.prod_congr rfl
      intro p hp
      have hd := (Nat.mem_primeFactors.mp hp).2.1
      have hc' := (coprime_six_iff n).mp hc
      have h23 : ¬ (p=2 ∨ p=3) := by
        rintro (rfl | rfl)
        · exact hc'.1 hd
        · exact hc'.2 hd
      simp [sieveLocal,h23]
    · rw [if_neg (by tauto)]
      have hbad : 2∣n ∨ 3∣n := by rw [coprime_six_iff] at hc; tauto
      rcases hbad with hd | hd
      · apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩)
        simp [sieveLocal]
      · apply Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hn⟩)
        simp [sieveLocal]
  · simp only [fiveRoughSieve, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.ppow_apply (by decide : 0<2), ArithmeticFunction.intCoe_apply,
      hm, if_neg hs, zero_mul]
    rw [if_neg (by tauto)]

theorem fiveRoughSieve_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    fiveRoughSieve (p^k) = if k=0 then 1 else if k=1 then sieveLocal p else 0 := by
  by_cases h0 : k=0
  · subst k; simpa using fiveRoughSieve_multiplicative.map_one
  · simp only [fiveRoughSieve, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.ppow_apply (by decide : 0<2), ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.moebius_apply_prime_pow hp h0,
      ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow h0 hp, Finset.prod_singleton, if_neg h0]
    split_ifs <;> norm_num

theorem mobiusOverN_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mobiusOverN (p^k) = if k=0 then 1 else if k=1 then -1/(p : ℚ) else 0 := by
  by_cases h0 : k=0
  · subst k; simp [mobiusOverN_apply]
  · rw [mobiusOverN_apply, ArithmeticFunction.moebius_apply_prime_pow hp h0, if_neg h0]
    by_cases h1 : k=1
    · simp [h1]
    · simp [h1]

theorem convolution_prime_pow (f g : ArithmeticFunction ℚ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f*g) (p^k) = ∑ i ∈ Finset.range (k+1), f (p^i)*g (p^(k-i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y), Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by have hh := Finset.mem_range.mp hi; omega) hp.pos]

theorem mobiusOverN_square_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (mobiusOverN*mobiusOverN) (p^k) =
      if k=0 then 1 else if k=1 then -2/(p : ℚ) else if k=2 then 1/(p : ℚ)^2 else 0 := by
  rw [convolution_prime_pow _ _ hp]
  by_cases h0 : k=0
  · subst k; simp [mobiusOverN_prime_pow hp, mobiusOverN_apply]
  by_cases h1 : k=1
  · subst k; simp [Finset.sum_range_succ, mobiusOverN_prime_pow hp]; ring
  by_cases h2 : k=2
  · subst k; simp [Finset.sum_range_succ, mobiusOverN_prime_pow hp]; ring
  rw [if_neg h0, if_neg h1, if_neg h2]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hi0 : i=0
  · subst i
    simp [mobiusOverN_prime_pow hp,h0,h1]
  by_cases hi1 : i=1
  · subst i
    have hk0 : k-1 ≠ 0 := by omega
    have hk1 : k-1 ≠ 1 := by omega
    simp [mobiusOverN_prime_pow hp,hk0,hk1]
  · simp [mobiusOverN_prime_pow hp,hi0,hi1]

theorem fiveRoughKernel_prime_step {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) :
    fiveRoughKernel (p^k) = (mobiusOverN*mobiusOverN) (p^k) +
      sieveLocal p * (mobiusOverN*mobiusOverN) (p^(k-1)) := by
  rw [fiveRoughKernel, convolution_prime_pow _ _ hp]
  have hsub : ({0,1} : Finset ℕ) ⊆ Finset.range (k+1) := by
    intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  rw [← Finset.sum_subset hsub]
  · simp [fiveRoughSieve_prime_pow hp]
  · intro i _ hi
    have h0 : i≠0 := by intro h; subst i; simp at hi
    have h1 : i≠1 := by intro h; subst i; simp at hi
    simp [fiveRoughSieve_prime_pow hp,h0,h1]

theorem fiveRoughKernel_prime_one {p : ℕ} (hp : p.Prime) :
    fiveRoughKernel p = sieveLocal p - 2/(p : ℚ) := by
  have h := fiveRoughKernel_prime_step hp (k:=1) (by decide)
  rw [mobiusOverN_square_prime_pow hp, mobiusOverN_square_prime_pow hp] at h
  simpa [sub_eq_add_neg,add_comm,neg_div] using h

theorem fiveRoughKernel_prime_two {p : ℕ} (hp : p.Prime) :
    fiveRoughKernel (p^2) = 1/(p : ℚ)^2 - 2*sieveLocal p/(p : ℚ) := by
  rw [fiveRoughKernel_prime_step hp (by decide), mobiusOverN_square_prime_pow hp,
    mobiusOverN_square_prime_pow hp]
  norm_num
  ring

theorem fiveRoughKernel_prime_three {p : ℕ} (hp : p.Prime) :
    fiveRoughKernel (p^3) = sieveLocal p/(p : ℚ)^2 := by
  rw [fiveRoughKernel_prime_step hp (by decide), mobiusOverN_square_prime_pow hp,
    mobiusOverN_square_prime_pow hp]
  norm_num
  ring

theorem fiveRoughKernel_prime_ge_four {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    fiveRoughKernel (p^k) = 0 := by
  rw [fiveRoughKernel_prime_step hp (by omega), mobiusOverN_square_prime_pow hp,
    mobiusOverN_square_prime_pow hp]
  have h0 : k≠0 := by omega
  have h1 : k≠1 := by omega
  have h2 : k≠2 := by omega
  have h3 : k-1≠0 := by omega
  have h4 : k-1≠1 := by omega
  have h5 : k-1≠2 := by omega
  simp [h0,h1,h2,h3,h4,h5]

theorem fiveRoughKernel_two_coefficients :
    fiveRoughKernel 2 = -1 ∧ fiveRoughKernel 4 = 1/4 ∧ fiveRoughKernel 8 = 0 := by
  constructor
  · rw [fiveRoughKernel_prime_one Nat.prime_two]; norm_num [sieveLocal]
  constructor
  · have h := fiveRoughKernel_prime_two Nat.prime_two
    norm_num [sieveLocal] at h ⊢; exact h
  · have h := fiveRoughKernel_prime_three Nat.prime_two
    norm_num [sieveLocal] at h ⊢; exact h

theorem fiveRoughKernel_three_coefficients :
    fiveRoughKernel 3 = -2/3 ∧ fiveRoughKernel 9 = 1/9 ∧ fiveRoughKernel 27 = 0 := by
  constructor
  · rw [fiveRoughKernel_prime_one Nat.prime_three]; norm_num [sieveLocal]
  constructor
  · have h := fiveRoughKernel_prime_two Nat.prime_three
    norm_num [sieveLocal] at h ⊢; exact h
  · have h := fiveRoughKernel_prime_three Nat.prime_three
    norm_num [sieveLocal] at h ⊢; exact h

theorem fiveRoughKernel_large_prime_coefficients {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    fiveRoughKernel p = 4/((p : ℚ)*((p : ℚ)-2)) ∧
    fiveRoughKernel (p^2) = -(3*(p : ℚ)+2)/((p : ℚ)^2*((p : ℚ)-2)) ∧
    fiveRoughKernel (p^3) = 2/((p : ℚ)^2*((p : ℚ)-2)) := by
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq5 : (5 : ℚ) ≤ p := by exact_mod_cast h5
  have hn2 : (p : ℚ)-2 ≠ 0 := by linarith
  have hl : sieveLocal p = 2/((p : ℚ)-2) := by simp [sieveLocal,show p≠2 by omega,show p≠3 by omega]
  rw [fiveRoughKernel_prime_one hp, fiveRoughKernel_prime_two hp, fiveRoughKernel_prime_three hp,hl]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

end TwinBrunSieve
