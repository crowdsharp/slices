import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Ring.Int

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/spec_lemma_bunyakovsky_admissibility_landau/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Local Admissibility & Degree-2 Bunyakovsky Reduction for Landau's n² + 1 Primes (`lemma-bunyakovsky-admissibility-landau`): Proves that f(n) = n^2 + 1 has no fixed prime divisor (since f(0) = 1) and is never factors into smaller positive integers on all large n, formally reducing Landau's 4th Problem to the degree-2 monic Bunyakovsky Conjecture. -/
def lemma_bunyakovsky_admissibility_landau_spec : Prop :=
  (∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p ∣ (n ^ 2 + 1))) ∧
  ((∀ c : ℕ, 1 ≤ c →
      (¬ ∃ r : ℤ, r ^ 2 + (c : ℤ) = 0) →
      (∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p ∣ (n ^ 2 + c))) →
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Prime (n ^ 2 + c)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Prime (n ^ 2 + 1))

theorem target_lemma : lemma_bunyakovsky_admissibility_landau_spec := by
  have hadmissible : ∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ p ∣ n ^ 2 + 1 := by
    intro p hp
    refine ⟨0, ?_⟩
    intro hdiv
    change p ∣ 1 at hdiv
    exact hp.ne_one (Nat.dvd_one.mp hdiv)
  refine ⟨hadmissible, fun hb => hb 1 le_rfl ?_ hadmissible⟩
  rintro ⟨r, hr⟩
  have hn : 0 ≤ r ^ 2 := sq_nonneg r
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
