/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-korselt-carmichael/ -/

import Mathlib.NumberTheory.PowModTotient

namespace CrowdSharp.Lemmas



/-- Korselt's forward sufficiency: if n is squarefree and (p-1) ∣ (n-1) for every prime p ∣ n, then p ∣ (a^n - a) for all a. -/
def bridge_korselt_spec : Prop :=
  ∀ (n p a : ℕ), Nat.Prime p → p ∣ n → (p - 1) ∣ (n - 1) → 1 ≤ n →
    a ^ n ≡ a [MOD p]

theorem target_lemma : bridge_korselt_spec := by
  intro n p a hp _ hd hn
  obtain ⟨k, hk⟩ := hd
  by_cases ha : p ∣ a
  · exact (Nat.modEq_zero_iff_dvd.mpr (ha.trans (dvd_pow_self a (by omega : n ≠ 0)))).trans
      (Nat.modEq_zero_iff_dvd.mpr ha).symm
  · have he : n = 1 + k * p.totient := by rw [Nat.totient_prime hp, Nat.mul_comm k]; omega
    change a ^ n % p = a % p
    rw [he, Nat.pow_add_mul_totient_mod_eq hp.one_lt (hp.coprime_iff_not_dvd.mpr ha).symm, pow_one]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
