import Mathlib.Data.Nat.Prime.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_furstenberg_2a_3b_log_irrationality/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Multiplicative Independence of 2 and 3 (2ᵃ ≠ 3ᵇ for All Positive Natural Exponents a, b ≥ 1) (`lemma-furstenberg-2a-3b-log-irrationality`): Parity mod 2 separates 2ᵃ (even for a ≥ 1) from 3ᵇ (odd for all b), establishing multiplicative independence of ⟨2⟩ and ⟨3⟩ and irrationality of ln 3 / ln 2. -/
def lemma_furstenberg_2a_3b_log_irrationality_spec : Prop :=
  ∀ a b : ℕ, (1 ≤ a ∨ 1 ≤ b) → (2 : ℕ) ^ a ≠ (3 : ℕ) ^ b

private theorem powers_two_ne_three (a b : ℕ) (h : 1 ≤ a ∨ 1 ≤ b) : (2 : ℕ)^a ≠ 3^b := by
  intro he
  cases a with
  | zero =>
    have hb : 1 ≤ b := h.resolve_left (by decide)
    have hb' : 3 ≤ (3 : ℕ)^b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hb
    simp only [pow_zero] at he
    omega
  | succ a =>
    have hd : 2 ∣ (3 : ℕ)^b := he ▸ dvd_pow_self 2 (Nat.succ_ne_zero a)
    exact (by decide : ¬ (2 ∣ 3)) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem target_lemma : lemma_furstenberg_2a_3b_log_irrationality_spec := by
  exact powers_two_ne_three

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
