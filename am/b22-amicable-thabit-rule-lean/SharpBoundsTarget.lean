module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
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
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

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
  have cp : (2^n).Coprime p :=
    ((Nat.coprime_primes Nat.prime_two pp).mpr (by omega)).pow_left n
  have cq : (2^n*p).Coprime q :=
    (((Nat.coprime_primes Nat.prime_two pq).mpr (by omega)).pow_left n).mul_left
      ((Nat.coprime_primes pp pq).mpr (by omega))
  have cr : (2^n).Coprime r :=
    ((Nat.coprime_primes Nat.prime_two pr).mpr (by omega)).pow_left n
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
    calc 2^n = 2^(n-1+1) := by rw [Nat.sub_add_cancel (by omega)]
         _ = 2*x := by rw [pow_succ, mul_comm]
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
