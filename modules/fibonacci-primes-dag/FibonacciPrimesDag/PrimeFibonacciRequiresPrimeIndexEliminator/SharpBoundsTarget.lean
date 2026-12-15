import FibonacciPrimesDag.Specs

open scoped Classical

namespace FibonacciPrimesDag.PrimeFibonacciRequiresPrimeIndexEliminator


theorem fib_prime_index_prime_ok : FibonacciPrimesDag.Specs.PrimeFibonacciRequiresPrimeIndexEliminatorSpec := by
  intro k hk hf
  have no_factor (j : ℕ) (hj : 3 ≤ j) (hlt : j < k) (hd : j ∣ k) : False := by
    have hbig := Nat.fib_mono hj
    change 2 ≤ Nat.fib j at hbig
    have hlt' := (Nat.fib_lt_fib (show 2 ≤ j by omega)).mpr hlt
    have hd' : Nat.fib j ∣ Nat.fib k := Nat.fib_dvd j k hd
    rcases hf.eq_one_or_self_of_dvd _ hd' with he | he <;> omega
  by_contra hn
  have hp := Nat.minFac_prime (show k ≠ 1 by omega)
  have hd := Nat.minFac_dvd k
  have hlt : k.minFac < k := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun h => hn (h ▸ hp))
  by_cases h₂ : k.minFac = 2
  · rw [h₂] at hd
    obtain ⟨j, hj⟩ := hd
    exact no_factor j (by omega) (by omega) ⟨2, by omega⟩
  · have hmin := hp.two_le
    exact no_factor k.minFac (by omega) hlt hd

end FibonacciPrimesDag.PrimeFibonacciRequiresPrimeIndexEliminator
