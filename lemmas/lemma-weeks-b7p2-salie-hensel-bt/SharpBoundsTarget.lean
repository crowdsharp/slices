/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.salie_hensel_prime_power_bt : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : salie_hensel_prime_power_bt := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-weeks-b7p2-salie-hensel-bt`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-weeks-b7p2-salie-hensel-bt/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Elementary Salié–Hensel Prime-Power Brun–Titchmarsh Lemma (0 Weil Axioms, θ < 2/3) (`lemma-weeks-b7p2-salie-hensel-bt`):
    Excludes the m = 1 Weil layer automatically for q = p^e (e ≥ 3) on [1/2, 2/3), yielding C_pp(1/2) = 16/5 and C_pp(3/5) = 40/9 with 0 Weil axioms. -/
def salie_hensel_prime_power_bt : Prop :=
  ∀ θ : ℝ, (1 : ℝ) / 2 ≤ θ → θ < (2 : ℝ) / 3 → 8 / (6 - 7 * θ) < 2 / (1 - θ)

theorem target_lemma : salie_hensel_prime_power_bt := by
  intro θ _ hu
  have h₁ : 0 < 6 - 7*θ := by linarith
  have h₂ : 0 < 1 - θ := by linarith
  apply (div_lt_div_iff₀ h₁ h₂).2
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
