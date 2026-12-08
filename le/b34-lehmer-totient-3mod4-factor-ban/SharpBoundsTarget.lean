import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
open Classical

namespace SharpBounds

/-- Lehmer (1932) Prime-Factor Congruence Obstruction: If φ(n) | (n − 1), Count of Pairs p, q | n With q ≡ 1 (mod p) (`For every n >= 2 with phi(n) | (n - 1), #{(p, q) prime factors of n : p | (q - 1)} = C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → Nat.totient n ∣ (n - 1) → (((n.primeFactors ×ˢ n.primeFactors).filter (fun pq => pq.1 ∣ (pq.2 - 1))).card : ℝ) ≤ C ∧ 0 ≤ C

end SharpBounds

namespace SharpBounds
private theorem no_pair {n : ℕ} (hn : 2≤n) (hd : n.totient ∣ n-1)
    {p q : ℕ} (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) : ¬ p ∣ q-1 := by
  intro h
  have qp := Nat.prime_of_mem_primeFactors hq
  have t := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.totient_prime qp] at t
  have u := (h.trans t).trans hd
  have v := Nat.dvd_of_mem_primeFactors hp
  have w := Nat.dvd_sub v u
  rw [show n-(n-1)=1 by omega] at w
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one w
theorem target_bound : target_pred (0/1) := by
  intro n hn hd
  have he : ((n.primeFactors ×ˢ n.primeFactors).filter (fun pq => pq.1 ∣ pq.2-1)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro pq h
    exact no_pair hn hd (Finset.mem_product.mp h).1 (Finset.mem_product.mp h).2
  simp only [he,Finset.card_empty,Nat.cast_zero,zero_div,le_refl,and_self]
end SharpBounds
#print axioms SharpBounds.target_bound
