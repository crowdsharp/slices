/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-ingham-cubic-prime-gaps/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Ingham cubic prime-gap bridge: if every (x, x + 3 x^(2/3)] contains a prime for x ≥ N₀³, then every (n³, (n+1)³) contains a prime for n ≥ N₀. -/
def bridge_ingham_cubic_spec : Prop :=
  ∀ N₀ : ℕ, 1 ≤ N₀ →
    (∀ x : ℝ, ((N₀ ^ 3 : ℕ) : ℝ) ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + 3 * x ^ ((2 : ℝ) / 3)) →
    ∀ n : ℕ, N₀ ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3

theorem target_lemma : bridge_ingham_cubic_spec := by
  intro N₀ h₀ h n hn
  have hn' : 1 ≤ n := h₀.trans hn
  have hN : ((N₀ ^ 3 : ℕ) : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left hn 3
  obtain ⟨p, hprime, hlt, hup⟩ := h ((n ^ 3 : ℕ) : ℝ) hN
  refine ⟨p, hprime, by exact_mod_cast hlt, ?_⟩
  have hr : (((n ^ 3 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ 2 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg n) 3]
    norm_num
  have hs : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hstrong : (p : ℝ) < ((n + 1 : ℕ)^3 : ℕ) := by
    rw [hr, Nat.cast_pow] at hup
    push_cast
    nlinarith
  exact_mod_cast hstrong

#print axioms target_lemma

end CrowdSharp.Lemmas
