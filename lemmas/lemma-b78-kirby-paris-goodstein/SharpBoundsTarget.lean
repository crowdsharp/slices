import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b78_kirby_paris_goodstein_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b78_kirby_paris_goodstein_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b78-kirby-paris-goodstein`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b78-kirby-paris-goodstein/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Kirby–Paris Independence of Goodstein's Theorem from PA: Connects ordinal ε₀ induction to hereditary base-bumping sequences. -/
noncomputable def lemma_b78_kirby_paris_goodstein_spec : Prop :=
  ∀ (b : ℕ), 2 ≤ b → (b + 1) ^ (b + 1) > b ^ b + 1

theorem target_lemma : lemma_b78_kirby_paris_goodstein_spec := by
  intro b hb
  have hle : b^b ≤ (b+1)^b := pow_le_pow_left₀ (Nat.zero_le _) (Nat.le_succ _) _
  have hpow : 1 < (b + 1)^b := by
    simpa only [pow_zero] using (pow_lt_pow_right₀ (show 1 < b + 1 by omega)
      (show 0 < b by omega))
  rw [pow_succ]
  have hmul := Nat.mul_le_mul_left ((b + 1)^b) (show 3 ≤ b + 1 by omega)
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
