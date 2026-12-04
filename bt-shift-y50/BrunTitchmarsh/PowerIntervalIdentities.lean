import BrunTitchmarsh.OpenPrimeIntervals

/-! Exact lengths after removing the open integer right endpoint. -/
namespace BrunTitchmarsh

theorem oppermann_right_endpoint_composite {n : ℕ} (hn : 2 ≤ n) :
    ¬(n*(n+1)).Prime := Nat.not_prime_mul (by omega) (by omega)

theorem square_right_endpoint_composite (n : ℕ) : ¬((n+1)^2).Prime :=
  Nat.Prime.not_prime_pow (by norm_num)

theorem cube_right_endpoint_composite (n : ℕ) : ¬((n+1)^3).Prime :=
  Nat.Prime.not_prime_pow (by norm_num)

theorem oppermann_lower_count_eq {n : ℕ} (hn : 2 ≤ n) :
    openNatPrimeCount (n^2) (n*(n+1)) = intervalPrimeCount ((n : ℝ)^2) (n : ℝ) := by
  have he : n*(n+1) = n^2+n := by ring
  have h := openNatPrimeCount_close (a := n^2) (L := n)
    (by rw [← he]; exact oppermann_right_endpoint_composite hn)
  simpa only [← he, Nat.cast_pow] using h

theorem oppermann_upper_count_eq (n : ℕ) :
    openNatPrimeCount (n*(n+1)) ((n+1)^2) = intervalPrimeCount ((n : ℝ)*(n+1)) (n : ℝ) := by
  have he : (n+1)^2 = n*(n+1)+n+1 := by ring
  have h := openNatPrimeCount_trim (n*(n+1)) n
  simpa only [← he, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h

theorem square_interval_count_eq (n : ℕ) :
    openNatPrimeCount (n^2) ((n+1)^2) = intervalPrimeCount ((n : ℝ)^2) (2*(n : ℝ)) := by
  have he : (n+1)^2 = n^2+2*n+1 := by ring
  have h := openNatPrimeCount_trim (n^2) (2*n)
  simpa only [← he, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using h

theorem cubic_interval_count_eq (n : ℕ) :
    openNatPrimeCount (n^3) ((n+1)^3) = intervalPrimeCount ((n : ℝ)^3) (3*(n : ℝ)*(n+1)) := by
  have he : (n+1)^3 = n^3+3*n*(n+1)+1 := by ring
  have h := openNatPrimeCount_trim (n^3) (3*n*(n+1))
  simpa only [← he, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h

end BrunTitchmarsh
