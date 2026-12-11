/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_hoffman_singleton_trace_divides_15/ -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hoffman–Singleton Multiplicities Irrational-vs-Integer Elimination (d ∈ {2, 3, 7, 57}) (`lemma-hoffman-singleton-trace-divides-15`): Multiplying Tr(A) = 0 by 2 gives d² − 2d = (m₁ − m₂)√(4d − 3); either m₁ = m₂ (forcing d = 2) or 4d − 3 = s² is an odd square with 16(d² − 2d) = (s² + 3)(s² − 5) = s⁴ − 2s² − 15 divisible by s, so s | 15 ⇒ s ∈ {3, 5, 15} ⇒ d ∈ {3, 7, 57}! -/
def lemma_hoffman_singleton_trace_divides_15_spec : Prop :=
  ∀ (d s k : ℕ),
    2 ≤ d → 1 ≤ s → 4 * d = s ^ 2 + 3 →
    ((d : ℤ) ^ 2 - 2 * (d : ℤ) = (k : ℤ) * (s : ℤ) ∨ (2 * (d : ℤ) - (d : ℤ) ^ 2 = (k : ℤ) * (s : ℤ))) →
    d = 3 ∨ d = 7 ∨ d = 57

theorem target_lemma : lemma_hoffman_singleton_trace_divides_15_spec := by
  intro d s k hd hs heq hmul
  have hs' : (4 : ℤ) * d = (s : ℤ)^2 + 3 := by exact_mod_cast heq
  have hdiv : (s : ℤ) ∣ 15 := by
    have hex : ∃ z : ℤ, (d : ℤ)^2 - 2 * (d : ℤ) = (s : ℤ) * z := by
      rcases hmul with h | h
      · exact ⟨k, by simpa only [mul_comm (k : ℤ) (s : ℤ)] using h⟩
      · exact ⟨-(k : ℤ), by linear_combination -h⟩
    obtain ⟨z, hz⟩ := hex
    refine ⟨(s : ℤ)^3 - 2 * (s : ℤ) - 16*z, ?_⟩
    linear_combination (4 * (d : ℤ) + (s : ℤ)^2 - 5) * hs' - 16 * hz
  have hnat : s ∣ 15 := by exact_mod_cast hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 15) hnat
  interval_cases s <;> norm_num at hnat <;> norm_num at heq <;> omega

#print axioms target_lemma

end CrowdSharp.Lemmas
