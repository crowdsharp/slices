import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_ext_hamming_rate_lt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_ext_hamming_rate_lt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-ext-hamming-rate-lt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-ext-hamming-rate-lt-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Extended Hamming Rate Strictly Below 1. -/
noncomputable def lemma_w10_ext_hamming_rate_lt_one_spec : Prop :=
  ∀ r : ℕ, 3 ≤ r → ((2 ^ r - r - 1 : ℕ) : ℝ) / ((2 ^ r : ℕ) : ℝ) < 1

theorem target_lemma : lemma_w10_ext_hamming_rate_lt_one_spec := by
  intro r _
  have hb : (0 : ℝ) < ((2^r : ℕ) : ℝ) := by positivity
  apply (div_lt_one hb).2
  have h : 2^r - r - 1 < 2^r := by
    rw [Nat.sub_sub]
    exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (Nat.succ_pos r)
  exact_mod_cast h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
