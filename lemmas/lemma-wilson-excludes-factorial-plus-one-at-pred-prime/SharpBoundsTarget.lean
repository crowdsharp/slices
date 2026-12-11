import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Factorial.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Wilson Exclusion Lemma for n! + 1 (If p = n + 1 ≥ 5 Is Prime, Then p ∣ (n! + 1) and n! + 1 Is Composite) (`lemma-wilson-excludes-factorial-plus-one-at-pred-prime`): Proves via Wilson's Theorem that n! + 1 is automatically composite whenever n + 1 ≥ 5 is prime (explaining why n! + 1 can only be prime at n ∈ {1, 2} or when n + 1 is composite, such as n = 3, 11, 27, 37, 41!). -/
def lemma_wilson_excludes_factorial_plus_one_at_pred_prime_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → 5 ≤ p → ¬ Nat.Prime (Nat.factorial (p - 1) + 1)

theorem target_lemma : lemma_wilson_excludes_factorial_plus_one_at_pred_prime_spec := by
  intro p hp hlo h
  have hz := (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp
  have hd : p ∣ Nat.factorial (p - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hz, neg_add_cancel]
  have hlt := Nat.lt_factorial_self (show 3 ≤ p - 1 by omega)
  rcases h.eq_one_or_self_of_dvd p hd with he | he <;> omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
