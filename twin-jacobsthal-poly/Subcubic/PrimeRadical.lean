import Subcubic.SelbergDenominator
import Mathlib.Algebra.Order.Ring.Abs

/-! Elementary radical identities used by the radical-grouped denominator
argument. The radical of 0 is defined by the empty product; all bounds that
need positivity state it explicitly. -/
namespace Subcubic
open scoped BigOperators

def primeRadical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem primeRadical_pos (n : ℕ) : 0 < primeRadical n :=
  Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp)

theorem primeRadical_dvd (n : ℕ) : primeRadical n ∣ n := Nat.prod_primeFactors_dvd n

theorem primeRadical_le {n : ℕ} (hn : 0 < n) : primeRadical n ≤ n :=
  Nat.le_of_dvd hn (primeRadical_dvd n)

theorem primeRadical_of_squarefree {n : ℕ} (hn : Squarefree n) : primeRadical n = n :=
  Nat.prod_primeFactors_of_squarefree hn

theorem primeRadical_odd {n : ℕ} (hn : Odd n) : Odd (primeRadical n) :=
  hn.of_dvd_nat (primeRadical_dvd n)

theorem primeRadical_pow {n k : ℕ} (hk : 0 < k) : primeRadical (n^k) = primeRadical n := by
  unfold primeRadical
  rw [Nat.primeFactors_pow n hk.ne']

theorem primeRadical_mul_prime_pow {p u e : ℕ} (hp : p.Prime) (hu : 0 < u) (he : 0 < e) :
    primeRadical (p^e*u) = primeRadical (p*u) := by
  unfold primeRadical
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hu.ne',
    Nat.primeFactors_mul hp.ne_zero hu.ne', Nat.primeFactors_pow p he.ne']

theorem squarefree_prime_product {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have hq : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps]
    apply (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr ?_)).mpr
    · exact ⟨hp.squarefree, ih hq⟩
    · intro hd
      obtain ⟨q,hqs,hpq⟩ := (hp.prime.dvd_finset_prod_iff _).mp hd
      have he := ((hq q hqs).dvd_iff_eq hp.ne_one).mp hpq
      exact hps (he ▸ hqs)

theorem primeRadical_squarefree (n : ℕ) : Squarefree (primeRadical n) :=
  squarefree_prime_product (fun _ hp => Nat.prime_of_mem_primeFactors hp)

theorem primeRadical_primeFactors (n : ℕ) : (primeRadical n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)

theorem primeRadical_idempotent (n : ℕ) : primeRadical (primeRadical n) = primeRadical n :=
  primeRadical_of_squarefree (primeRadical_squarefree n)

theorem primeRadical_eq_iff {m n : ℕ} :
    primeRadical m = primeRadical n ↔ m.primeFactors = n.primeFactors := by
  constructor
  · intro h
    rw [← primeRadical_primeFactors m, ← primeRadical_primeFactors n, h]
  · intro h; unfold primeRadical; rw [h]

end Subcubic
