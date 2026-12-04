import H612.Primes
import H612.Wheel
import JacobsthalFormal.Parity

namespace JacobsthalH612

open JacobsthalLean JacobsthalFormal

private theorem wheel_eq : oddPrimorial 4 = wheel := by
  rw [oddPrimorial_succ (x := 3) (by decide), oddPrimorial_succ (x := 2) (by decide),
    oddPrimorial_succ (x := 1) (by decide), oddPrimorial_one]
  norm_num [prime_3, prime_2, prime_1, wheel]

private theorem wheel_totient : coprimeCount wheel 0 wheel = 48 := by decide +kernel

theorem lower_base (n l : ℕ) (h : Lower wheel (n % wheel) l) :
    Lower (oddPrimorial 4) n (n / wheel * 48 + l) := by
  rw [wheel_eq]
  simpa only [wheel_totient] using lower_period_extension h

theorem upper_base (n u : ℕ) (h : Upper wheel (n % wheel) u) :
    Upper (oddPrimorial 4) n (n / wheel * 48 + u) := by
  rw [wheel_eq]
  simpa only [wheel_totient] using upper_period_extension h

theorem lower_step (k p n l u : ℕ) (hk : 0 < k) (hp : primeAt k = p)
    (hl : Lower (oddPrimorial k) n l)
    (hu : Upper (oddPrimorial k) ((n + p - 1) / p) u) :
    Lower (oddPrimorial (k + 1)) n (l - u) := by
  subst p
  rw [oddPrimorial_succ hk]
  exact lower_delete _ _ _ _ _ (primeAt_prime k) (primeAt_coprime_oddPrimorial k) hl hu

theorem upper_step (k p n u l : ℕ) (hk : 0 < k) (hp : primeAt k = p)
    (hu : Upper (oddPrimorial k) n u)
    (hl : Lower (oddPrimorial k) (n / p) l) :
    Upper (oddPrimorial (k + 1)) n (u - l) := by
  subst p
  rw [oddPrimorial_succ hk]
  exact upper_delete _ _ _ _ _ (primeAt_prime k) (primeAt_coprime_oddPrimorial k) hu hl

end JacobsthalH612

