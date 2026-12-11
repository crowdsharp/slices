/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_4digit_decimal_palindrome_divisible_by_11/ -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Even-Length Decimal Palindrome Obstruction: Every 4-Digit Base-10 Palindrome 1001 a + 110 b Is Divisible by 11 (Hence Composite)! (`lemma-4digit-decimal-palindrome-divisible-by-11`): Because 10^{2k+1} + 1 ≡ (−1)^{2k+1} + 1 = 0 (mod 11), every 2m-digit base-10 palindrome is a multiple of 11; thus 11 is the ONLY even-digit base-10 palindromic prime, forcing all larger palindromic primes to have odd digit length 2m + 1! -/
def lemma_4digit_decimal_palindrome_divisible_by_11_spec : Prop :=
  ∀ a b : ℕ, 1 ≤ a → a ≤ 9 → b ≤ 9 →
    let n := 1000 * a + 100 * b + 10 * b + a
    (11 ∣ n) ∧ ¬ Nat.Prime n

theorem target_lemma : lemma_4digit_decimal_palindrome_divisible_by_11_spec := by
  intro a b ha _ _
  dsimp only
  have hd : 11 ∣ 1000*a + 100*b + 10*b + a := ⟨91*a+10*b, by omega⟩
  refine ⟨hd, ?_⟩
  intro hp
  have h := (Nat.dvd_prime hp).1 hd
  omega

#print axioms target_lemma

end CrowdSharp.Lemmas
