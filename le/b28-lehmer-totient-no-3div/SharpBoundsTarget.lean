import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic
namespace SharpBounds

/-- Lehmer's (1932) prime-divisor exclusion: upper bound `C ≥ 0` on the count of triples `(n, p, q)`
    where `n` is a Lehmer totient solution `φ(n) ∣ (n - 1)` and prime divisors `p, q ∣ n` satisfy
    `q ≡ 1 (mod p)` (`C = 0` exact). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ S : Finset (ℕ × ℕ × ℕ),
    (∀ t ∈ S, 2 ≤ t.1 ∧ Nat.Prime t.2.1 ∧ Nat.Prime t.2.2 ∧
      t.2.1 ∣ t.1 ∧ t.2.2 ∣ t.1 ∧ Nat.totient t.1 ∣ (t.1 - 1) ∧ t.2.2 % t.2.1 = 1) →
    (S.card : ℝ) ≤ C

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
  refine ⟨by norm_num,?_⟩
  intro S hs
  have e : S=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨hn,hp,hq,hpn,hqn,hd,hm⟩ := hs t ht
    have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩
    have hq' := Nat.mem_primeFactors.mpr ⟨hq,hqn,by omega⟩
    apply no_pair hn hd hp' hq'
    refine ⟨t.2.2 / t.2.1,?_⟩
    have := Nat.mod_add_div t.2.2 t.2.1
    omega
  simp [e]
end SharpBounds
#print axioms SharpBounds.target_bound
