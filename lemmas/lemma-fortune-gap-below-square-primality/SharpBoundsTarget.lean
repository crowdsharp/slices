/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_fortune_gap_below_square_primality_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_fortune_gap_below_square_primality_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-fortune-gap-below-square-primality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-fortune-gap-below-square-primality/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fortune's Conditional Reduction: Any Offset 1 < m < p_{n+1}² With P_n + m Prime Is Automatically Prime (`lemma-fortune-gap-below-square-primality`): Explains why Fortune's Conjecture follows immediately from bounding prime gaps after primorials below p_{n+1}^2: if P_n is divisible by every prime <= p_n and P_n + m is prime (> P_n >= p_n), then gcd(m, P_n) = 1 so m has no prime factor <= p_n; thus 1 < m < p_{n+1}^2 forces m itself to be prime! -/
def lemma_fortune_gap_below_square_primality_spec : Prop :=
  ∀ (P p_curr p_next m : ℕ),
    2 ≤ p_curr → p_curr < p_next →
    (∀ q : ℕ, Nat.Prime q → q < p_next → q ∣ P) →
    1 < m → m < p_next ^ 2 →
    Nat.Prime (P + m) →
    Nat.Prime m

theorem target_lemma : lemma_fortune_gap_below_square_primality_spec := by
  intro P p_curr p_next m _ _ hP hm hsq hprime
  by_cases hzero : P = 0
  · simpa [hzero] using hprime
  by_contra hcomposite
  have hf := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.minFac_dvd m
  have hsmall : m.minFac < p_next := by
    by_contra! hlarge
    have hpow := Nat.pow_le_pow_left hlarge 2
    have hbound := Nat.minFac_sq_le_self (by omega : 0 < m) hcomposite
    omega
  have hproper : m.minFac < P + m := by
    have hle := Nat.le_of_dvd (by omega : 0 < m) hd
    omega
  exact hf.ne_one ((Nat.prime_def_lt.mp hprime).2 _ hproper (Nat.dvd_add (hP _ hf hsmall) hd))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
