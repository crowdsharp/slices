import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_schinzel_h_implies_twins_and_germain/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Conditional Reduction: Linear 2-Tuple Schinzel Hypothesis H Implies Twin & Sophie Germain Primes (`lemma-schinzel-h-implies-twins-and-germain`): Formal Lean 4 bridge verifying that {X, X + 2} and {X, 2X + 1} satisfy Bunyakovsky–Schinzel local admissibility (no prime p divides f₁(n)·f₂(n) for every n ∈ ℕ), so 2-tuple linear Hypothesis H immediately implies both the Twin Prime and Sophie Germain Prime Conjectures. -/
def lemma_schinzel_h_implies_twins_and_germain_spec : Prop :=
  (∀ (a₁ b₁ a₂ b₂ : ℕ),
    1 ≤ a₁ → 1 ≤ a₂ →
    (∀ p : ℕ, Nat.Prime p → ∃ n : ℕ, ¬ (p ∣ (a₁ * n + b₁) * (a₂ * n + b₂))) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Prime (a₁ * n + b₁) ∧ Nat.Prime (a₂ * n + b₂)) →
  (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)) ∧
  (∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ Nat.Prime p ∧ Nat.Prime (2 * p + 1))

theorem target_lemma : lemma_schinzel_h_implies_twins_and_germain_spec := by
  intro H
  have notOne {p : ℕ} (hp : p.Prime) : ¬ p ∣ 1 := fun hd => hp.ne_one (Nat.dvd_one.mp hd)
  have noDiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ¬ p ∣ q :=
    fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
  constructor
  · intro N
    obtain ⟨p, hp, h₁, h₂⟩ := H 1 0 1 2 le_rfl le_rfl (by
      intro q hq
      by_cases heq : q = 3
      · subst q
        exact ⟨2, by decide⟩
      · refine ⟨1, ?_⟩
        change ¬ q ∣ 1 * 3
        rw [hq.dvd_mul, not_or]
        exact ⟨notOne hq, noDiv hq (by norm_num) heq⟩) N
    exact ⟨p, hp, by simpa only [one_mul, add_zero] using h₁, by simpa only [one_mul] using h₂⟩
  · intro N
    obtain ⟨p, hp, h₁, h₂⟩ := H 1 0 2 1 le_rfl (by decide) (by
      intro q hq
      by_cases h₂ : q = 2
      · subst q
        exact ⟨1, by decide⟩
      by_cases h₅ : q = 5
      · subst q
        exact ⟨1, by decide⟩
      refine ⟨2, ?_⟩
      change ¬ q ∣ 2 * 5
      rw [hq.dvd_mul, not_or]
      exact ⟨noDiv hq Nat.prime_two h₂, noDiv hq (by norm_num) h₅⟩) N
    exact ⟨p, hp, by simpa only [one_mul, add_zero] using h₁, h₂⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
