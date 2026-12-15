import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_harmonic_star_lt_two_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_harmonic_star_lt_two_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-harmonic-star-lt-two`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-harmonic-star-lt-two/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Star Harmonic Index Upper Ceiling H(K_{1,n}) < 2. -/
noncomputable def lemma_w10_harmonic_star_lt_two_spec : Prop :=
  ∀ n : ℕ, (2 * (n : ℝ)) / ((n : ℝ) + 1) < 2

theorem target_lemma : lemma_w10_harmonic_star_lt_two_spec := by
  intro n
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (div_lt_iff₀ h).2
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
