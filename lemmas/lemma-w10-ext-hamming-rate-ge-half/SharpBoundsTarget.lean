import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_ext_hamming_rate_ge_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_ext_hamming_rate_ge_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-ext-hamming-rate-ge-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-ext-hamming-rate-ge-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Extended Hamming Rate At Least 1/2 for r ≥ 3. -/
noncomputable def lemma_w10_ext_hamming_rate_ge_half_spec : Prop :=
  ∀ r : ℕ, 3 ≤ r → (1 / 2 : ℝ) ≤ ((2 ^ r - r - 1 : ℕ) : ℝ) / ((2 ^ r : ℕ) : ℝ)

theorem target_lemma : lemma_w10_ext_hamming_rate_ge_half_spec := by
  intro r hr
  have h : 2*(r+1) ≤ 2^r := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hs : 3 ≤ r
      · have he := ih hs
        rw [pow_succ]
        omega
      · have he : r = 2 := by omega
        subst r
        decide
  have hn : 2^r ≤ 2*(2^r-r-1) := by omega
  have hc : ((2^r : ℕ) : ℝ) ≤ 2*((2^r-r-1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hb : (0 : ℝ) < ((2^r : ℕ) : ℝ) := by positivity
  apply (le_div_iff₀ hb).2
  linarith only [hc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
