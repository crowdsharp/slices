import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.NormNum


/-!
# Deligne's Ramanujan–Petersson Bound Check for p = 2, 3: τ(2)² ≤ 4·2¹¹ and τ(3)² ≤ 4·3¹¹
CrowdSharp Structural Lemma `lemma-lang-deligne-tau-small-primes` (Langlands Program — `summit-deligne-weil-ramanujan-petersson`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-deligne-tau-small-primes`. -/
def lang_deligne_tau_small_primes : Prop :=
  ((-24 : ℤ) ^ 2 ≤ 4 * (2 : ℤ) ^ 11) ∧ ((252 : ℤ) ^ 2 ≤ 4 * (3 : ℤ) ^ 11)

theorem target_lemma : lang_deligne_tau_small_primes := by
  norm_num [lang_deligne_tau_small_primes]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
