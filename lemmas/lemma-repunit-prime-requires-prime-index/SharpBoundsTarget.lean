import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Repunit Prime-Index Necessity Lemma (R_n = (10^n − 1)/9 Prime ⟹ n Is Prime) (`lemma-repunit-prime-requires-prime-index`): Proves by geometric factorization (10^{ab} − 1)/(10^a − 1) = ∑_{j=0}^{b-1} 10^{aj} > 1 that whenever R_n = (10^n − 1)/9 is prime, its digit length n must itself be prime. -/
def lemma_repunit_prime_requires_prime_index_spec : Prop :=
  ∀ n : ℕ, Nat.Prime ((10 ^ n - 1) / 9) → Nat.Prime n

private theorem nineDvd (t : ℕ) : 9 ∣ 10 ^ t - 1 := by
  have hp := pow_pos (show 0 < (10 : ℕ) by decide) t
  have h := (show 1 ≡ 10 [MOD 9] by decide).pow t
  exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ 10 ^ t)).mp (by simpa using h)

private theorem repunitStrict : StrictMono (fun t : ℕ => (10 ^ t - 1) / 9) := by
  intro a b hab
  have h := Nat.pow_lt_pow_right (show 1 < (10 : ℕ) by decide) hab
  have ha0 : 0 < (10 : ℕ)^a := pow_pos (by decide) a
  have ha := Nat.div_mul_cancel (nineDvd a)
  have hb := Nat.div_mul_cancel (nineDvd b)
  change (10 ^ a - 1) / 9 < (10 ^ b - 1) / 9
  omega

private theorem repunitDvd {a b : ℕ} (hab : a ∣ b) : (10 ^ a - 1) / 9 ∣ (10 ^ b - 1) / 9 :=
  (Nat.div_dvd_div_iff_right (nineDvd a) (nineDvd b)).mpr
    ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < (10 : ℕ))).mpr hab)

theorem target_lemma : lemma_repunit_prime_requires_prime_index_spec := by
  intro n hp
  have hn : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at hp
  refine Nat.prime_def_lt'.mpr ⟨hn, ?_⟩
  intro d hd hdn hdvd
  have hsize := repunitStrict (show (1 : ℕ) < d by omega)
  change 1 < (10 ^ d - 1) / 9 at hsize
  exact (Nat.prime_def_lt'.mp hp).2 _ hsize (repunitStrict hdn) (repunitDvd hdvd)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
