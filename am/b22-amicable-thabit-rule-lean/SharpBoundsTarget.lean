module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `n ≥ N₀` (`N₀ = 2`), if `p = 3·2^(n-1)-1`,
    `q = 3·2^n-1`, and `r = 9·2^(2n-1)-1` are prime, then `(2^n p q, 2^n r)` is an amicable pair. -/
def B22AmicableThabitRuleLeanBound (N₀ : ℝ) : Prop :=
  2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ (n : ℝ) →
    let p := 3 * 2 ^ (n - 1) - 1
    let q := 3 * 2 ^ n - 1
    let r := 9 * 2 ^ (2 * n - 1) - 1
    p.Prime → q.Prime → r.Prime →
      let a := 2 ^ n * p * q
      let b := 2 ^ n * r
      a ≠ b ∧ (∑ d ∈ a.divisors, d) = a + b ∧ (∑ d ∈ b.divisors, d) = a + b

open ArithmeticFunction Finset

private theorem prime_sigma {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  rw [sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm, Nat.add_comm]

private theorem two_sigma (n : ℕ) : sigma 1 (2^n) + 1 = 2 * 2^n := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, ← pow_succ']
  simpa only [Nat.reduceAdd, Nat.mul_one] using geom_sum_mul_add (1 : ℕ) (n + 1)

private theorem thabit (n x p q r : ℕ) (hx : 2 ≤ x) (ht : 2^n = 2*x)
    (hp : p+1 = 3*x) (hq : q+1 = 6*x) (hr : r+1 = 18*x^2)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) :
    2^n*p*q ≠ 2^n*r ∧ sigma 1 (2^n*p*q) = 2^n*p*q + 2^n*r ∧
      sigma 1 (2^n*r) = 2^n*p*q + 2^n*r := by
  have prod : (p+1)*(q+1) = r+1 := by rw [hp, hq, hr]; ring
  have rel : p*q + p + q = r := by
    rw [add_mul, mul_add, one_mul, mul_one] at prod
    omega
  have total : 2^n * (p+q+2) = r+1 := by
    rw [show p+q+2 = p+1+(q+1) by omega, hp, hq, ht, hr]
    ring
  have eq : sigma 1 (2^n) * (r+1) = 2^n*p*q + 2^n*r := by
    have h := congrArg (fun a => a*(r+1)) (two_sigma n)
    have g := congrArg (fun a => 2^n*a) rel
    linarith only [h,g,total]
  have pow_coprime {z : ℕ} (hz : z.Prime) (h2 : 2 ≠ z) : (2^n).Coprime z :=
    ((Nat.coprime_primes Nat.prime_two hz).mpr h2).pow_left n
  have cp := pow_coprime pp (by omega)
  have cq := (pow_coprime pq (by omega)).mul_left ((Nat.coprime_primes pp pq).mpr (by omega))
  have cr := pow_coprime pr (by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime cq, isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime cr, prime_sigma pp, prime_sigma pq, prime_sigma pr,
    mul_assoc (sigma 1 (2^n)), prod]
  refine ⟨?_, eq, eq⟩
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (by omega : p*q < r) (Nat.two_pow_pos _)).ne

theorem target_bound : B22AmicableThabitRuleLeanBound (2/1) := by
  rw [div_one]
  refine ⟨le_rfl, ?_⟩
  intro n hn
  have hn' : 2 ≤ n := by exact_mod_cast hn
  let x := 2^(n-1)
  have hx : 2 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n-1 by omega)
  have ht : 2^n = 2*x := by
    conv_lhs => rw [show n = n-1+1 by omega, pow_succ']
  have hu : 2^(2*n-1) = 2*x^2 := by
    rw [show 2*n-1 = n + (n-1) by omega, pow_add, ht]
    change 2*x*x = 2*x^2
    ring
  dsimp only
  intro pp pq pr
  rw [← sigma_one_apply, ← sigma_one_apply]
  apply thabit n x _ _ _ hx ht _ _ _ pp pq pr
  · change 3*x-1+1 = 3*x
    omega
  · rw [ht]
    omega
  · rw [hu]
    have : 0 < x^2 := Nat.pow_pos (by omega)
    omega

end SharpBounds

#print axioms SharpBounds.target_bound
