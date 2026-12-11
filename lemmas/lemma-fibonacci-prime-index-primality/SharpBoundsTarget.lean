/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_fibonacci_prime_index_primality/ -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fibonacci Prime Index Necessity Lemma (For Every k ≠ 4, Prime(F_k) ⇒ Prime(k)) (`lemma-fibonacci-prime-index-primality`): Because d | k implies F_d | F_k and F_d > 1 for every d ≥ 3, any composite k ≠ 4 has a proper divisor d ≥ 3 (with F_d < F_k), forcing F_k to be composite. -/
def lemma_fibonacci_prime_index_primality_spec : Prop :=
  ∀ k : ℕ, k ≠ 4 → Nat.Prime (Nat.fib k) → Nat.Prime k

private theorem prime_index (k : ℕ) (h4 : k≠4) (hf : Nat.Prime (Nat.fib k)) : Nat.Prime k := by
  have hk : 3≤k := by
    by_contra! h
    interval_cases k <;> norm_num at hf
  have no_factor (j : ℕ) (hj : 3≤j) (hlt : j<k) (hd : j∣k) : False := by
    have hbig := Nat.fib_mono hj
    norm_num at hbig
    have hlt' := (Nat.fib_lt_fib (show 2≤j by omega)).mpr hlt
    have hdiv : Nat.fib j ∣ Nat.fib k := Nat.fib_dvd j k hd
    rcases hf.eq_one_or_self_of_dvd _ hdiv with he|he <;> omega
  by_contra h
  have hp := Nat.minFac_prime (show k≠1 by omega)
  have hd := Nat.minFac_dvd k
  have hlt : k.minFac<k := lt_of_le_of_ne (Nat.minFac_le (by omega))
    (fun he => h (he ▸ hp))
  by_cases h₂ : k.minFac=2
  · rw [h₂] at hd
    obtain ⟨j,hj⟩ := hd
    exact no_factor j (by omega) (by omega) ⟨2,by omega⟩
  · have ht := hp.two_le
    exact no_factor k.minFac (by omega) hlt hd

theorem target_lemma : lemma_fibonacci_prime_index_primality_spec := prime_index

#print axioms target_lemma

end CrowdSharp.Lemmas
