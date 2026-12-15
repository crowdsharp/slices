import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_harmonic_star_ge_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_harmonic_star_ge_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-harmonic-star-ge-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-harmonic-star-ge-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Star Harmonic Index Lower Bound H(K_{1,n}) ≥ 1. -/
noncomputable def lemma_w10_harmonic_star_ge_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ (2 * (n : ℝ)) / ((n : ℝ) + 1)

theorem target_lemma : lemma_w10_harmonic_star_ge_one_spec := by
  intro n hn
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ h).2
  linarith only [hc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
